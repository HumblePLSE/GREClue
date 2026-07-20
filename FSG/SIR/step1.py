
from __future__ import annotations
import argparse
import re
from pathlib import Path
from typing import Dict, Set, List, Tuple
from collections import defaultdict, deque
from tree_sitter import Parser

LOC_RE = re.compile(
    r"""
    ^
    (?P<pkg>[A-Za-z_][\w\.]*)     
    \$
    (?P<filebase>[A-Za-z_]\w*)    
    \#
    (?P<func>[A-Za-z_]\w*)         
    \(\)
    :
    (?P<line>\d+)
    ;
    (?P<sus>\d+(?:\.\d+)?)
    $
    """,
    re.VERBOSE
)

class Susp:
    def __init__(self, raw: str, pkg: str, filebase: str, func: str, line: int, sus: float):
        self.raw = raw
        self.pkg = pkg
        self.filebase = filebase
        self.func = func
        self.line = line
        self.sus = sus

    @property
    def rel_hint(self) -> Path:
        return Path(*self.pkg.split(".")) / f"{self.filebase}.c"

def parse_loc_line(s: str) -> Susp:
    m = LOC_RE.match(s.strip())
    if not m:
        raise ValueError(f"error：{s}")
    return Susp(
        raw=s.strip(),
        pkg=m.group("pkg"),
        filebase=m.group("filebase"),
        func=m.group("func"),
        line=int(m.group("line")),
        sus=float(m.group("sus")),
    )


def load_c_language():
    try:
        from tree_sitter_languages import get_language
        return get_language("c")
    except Exception:
        raise RuntimeError("pip install tree_sitter tree_sitter_languages")

def node_text(src: bytes, node) -> str:
    return src[node.start_byte:node.end_byte].decode("utf-8", errors="ignore").strip()

def walk(node):
    yield node
    for i in range(node.named_child_count):
        yield from walk(node.named_child(i))

def _norm_type(s: str) -> str:
    s = re.sub(r"\s+", " ", s or "").strip()
    s = s.replace(" *", "*").replace("* ", "*")
    return s


def _collect_param_types(param_list, src: bytes) -> Tuple[str, ...]:
    if param_list is None:
        return ()
    params: List[str] = []
    for j in range(param_list.named_child_count):
        pd = param_list.named_child(j)
        if pd.type != "parameter_declaration":
            continue
        type_parts: List[str] = []
        for k in range(pd.named_child_count):
            pc = pd.named_child(k)
            if pc.type in ("identifier", "declarator", "array_declarator", "function_declarator", "init_declarator"):
                break
            if pc.type == "pointer_declarator":
                type_parts.append("*")
                break
            type_parts.append(node_text(src, pc))
        params.append(_norm_type(" ".join(type_parts)) or "?")
    return tuple(params)


def _find_inner_function_declarator(node):
    cur = node
    while cur is not None:
        if cur.type == "function_declarator":
            return cur
        nxt = None
        for j in range(cur.named_child_count):
            cc = cur.named_child(j)
            if cc.type in ("function_declarator", "parenthesized_declarator", "pointer_declarator", "declarator"):
                nxt = cc
                break
        cur = nxt
    return None


def _function_signature(defn, src: bytes) -> Tuple[str, Tuple[str, ...]]:
    return_type_parts: List[str] = []
    decl_node = None
    for i in range(defn.named_child_count):
        ch = defn.named_child(i)
        if ch.type in ("function_declarator", "declarator", "pointer_declarator", "parenthesized_declarator"):
            decl_node = ch
            break
        return_type_parts.append(node_text(src, ch))
    return_type = _norm_type(" ".join(return_type_parts)) or "void"

    fdecl = _find_inner_function_declarator(decl_node) if decl_node is not None else None
    if fdecl is None:
        return return_type, ()
    param_list = None
    for j in range(fdecl.named_child_count):
        cc = fdecl.named_child(j)
        if cc.type == "parameter_list":
            param_list = cc
            break
    return return_type, _collect_param_types(param_list, src)


def _extract_fp_var_signatures(body, src: bytes) -> Dict[str, Tuple[str, Tuple[str, ...]]]:
    fp_vars: Dict[str, Tuple[str, Tuple[str, ...]]] = {}
    for n in walk(body):
        if n.type not in ("declaration", "parameter_declaration"):
            continue
        type_parts: List[str] = []
        decls = []
        for i in range(n.named_child_count):
            ch = n.named_child(i)
            if ch.type in ("init_declarator", "declarator", "function_declarator", "pointer_declarator", "parenthesized_declarator"):
                decls.append(ch)
            else:
                type_parts.append(node_text(src, ch))
        return_type = _norm_type(" ".join(type_parts)) or "void"
        for d in decls:
            target = d
            if target.type == "init_declarator" and target.named_child_count > 0:
                target = target.named_child(0)
            fdecl = None
            for cn in walk(target):
                if cn.type == "function_declarator":
                    fdecl = cn
                    break
            if fdecl is None:
                continue
            has_pointer = False
            ident = None
            for cn in walk(fdecl):
                if cn.type == "pointer_declarator":
                    has_pointer = True
                if cn.type == "identifier" and ident is None:
                    ident = node_text(src, cn).strip()
            if not has_pointer or not ident:
                continue
            param_list = None
            for j in range(fdecl.named_child_count):
                cc = fdecl.named_child(j)
                if cc.type == "parameter_list":
                    param_list = cc
                    break
            fp_vars[ident] = (return_type, _collect_param_types(param_list, src))
    return fp_vars


def _indirect_callee_names(body, src: bytes, fp_vars: Set[str]) -> List[str]:
    out: List[str] = []
    for n in walk(body):
        if n.type != "call_expression" or n.named_child_count == 0:
            continue
        fn = n.named_child(0)
        cand: Optional[str] = None
        if fn.type == "identifier":
            cand = node_text(src, fn).strip()
        elif fn.type == "parenthesized_expression" and fn.named_child_count > 0:
            inner = fn.named_child(0)
            if inner.type == "pointer_expression" and inner.named_child_count > 0:
                tgt = inner.named_child(0)
                if tgt.type == "identifier":
                    cand = node_text(src, tgt).strip()
        elif fn.type == "field_expression":
            for j in range(fn.named_child_count):
                cn = fn.named_child(j)
                if cn.type == "field_identifier":
                    cand = node_text(src, cn).strip()
        if cand and cand in fp_vars:
            out.append(cand)
    return out


def extract_functions_and_calls_c(src_path: Path, parser: Parser):
    """Returns (fmap, sig_map, indirect_calls)
    fmap: {func: (start_line, end_line, callees)}
    sig_map: {func: (return_type, (param_types,...))}
    indirect_calls: {func: [expected_signature, ...]}
    """
    source = src_path.read_bytes()
    tree = parser.parse(source)
    root = tree.root_node
    out: Dict[str, Tuple[int, int, Set[str]]] = {}
    sig_map: Dict[str, Tuple[str, Tuple[str, ...]]] = {}
    indirect_calls: Dict[str, List[Tuple[str, Tuple[str, ...]]]] = {}

    for defn in walk(root):
        if defn.type != "function_definition":
            continue

        func_name = None
        decl = None
        for i in range(defn.named_child_count):
            ch = defn.named_child(i)
            if ch.type in ("function_declarator", "declarator"):
                decl = ch
                break
        if decl is not None:
            stack = [decl]
            while stack:
                n = stack.pop()
                if n.type == "identifier":
                    func_name = node_text(source, n)
                    break
                for j in range(n.named_child_count):
                    stack.append(n.named_child(j))
        if not func_name:
            continue

        body = None
        for i in range(defn.named_child_count):
            ch = defn.named_child(i)
            if ch.type == "compound_statement":
                body = ch
                break
        if body is None:
            continue

        start_line = body.start_point[0] + 1
        end_line = body.end_point[0] + 1

        sig_map[func_name] = _function_signature(defn, source)

        fp_vars_sig = _extract_fp_var_signatures(body, source)
        fp_var_names = set(fp_vars_sig.keys())

        callees: Set[str] = set()
        for inner in walk(body):
            if inner.type == "call_expression" and inner.named_child_count > 0:
                fn = inner.named_child(0)
                if fn.type == "identifier":
                    callee = node_text(source, fn)
                    if callee and callee not in fp_var_names:
                        callees.add(callee)

        ind_names = _indirect_callee_names(body, source, fp_var_names)
        ind_sigs = [fp_vars_sig[v] for v in ind_names if v in fp_vars_sig]
        if ind_sigs:
            indirect_calls[func_name] = ind_sigs

        out[func_name] = (start_line, end_line, callees)

    return out, sig_map, indirect_calls


def _sigs_compatible(a: Tuple[str, Tuple[str, ...]], b: Tuple[str, Tuple[str, ...]]) -> bool:
    """Lightweight type-driven match: equal arity; element-wise loose compare on type strings."""
    ar, ap = a
    br, bp = b
    if len(ap) != len(bp):
        return False

    def loose(x: str, y: str) -> bool:
        if not x or not y or x == "?" or y == "?":
            return True
        x = x.replace("const ", "").replace("static ", "").strip()
        y = y.replace("const ", "").replace("static ", "").strip()
        return x == y or x.endswith(y) or y.endswith(x)

    if not loose(ar, br):
        return False
    return all(loose(x, y) for x, y in zip(ap, bp))


def resolve_indirect_calls(file_to_funcs: Dict[str, Dict[str, Tuple[int, int, Set[str]]]],
                           sigs_per_file: Dict[str, Dict[str, Tuple[str, Tuple[str, ...]]]],
                           indirect_per_file: Dict[str, Dict[str, List[Tuple[str, Tuple[str, ...]]]]]) -> int:
    """Add type-compatible callees for indirect call sites. Returns number of edges added."""
    all_sigs: List[Tuple[str, Tuple[str, Tuple[str, ...]]]] = []
    for _rel, sm in sigs_per_file.items():
        for fn, sig in sm.items():
            all_sigs.append((fn, sig))

    added = 0
    for rel, fmap in file_to_funcs.items():
        ind = indirect_per_file.get(rel, {})
        for caller, ind_sigs in ind.items():
            if caller not in fmap:
                continue
            _s, _e, callees = fmap[caller]
            for esig in ind_sigs:
                for tgt_name, tgt_sig in all_sigs:
                    if tgt_name == caller:
                        continue
                    if _sigs_compatible(esig, tgt_sig) and tgt_name not in callees:
                        callees.add(tgt_name)
                        added += 1
    return added


def read_lines(p: Path) -> List[str]:
    try:
        return p.read_text(encoding="utf-8", errors="ignore").splitlines()
    except Exception:
        return p.read_text(encoding="latin-1", errors="ignore").splitlines()

def find_c_file(project_root: Path, rel_hint: Path, filebase: str) -> Path | None:
    cand = [
        project_root / rel_hint,
        project_root / "src" / rel_hint,
        project_root / "source" / rel_hint,
        project_root / "lib" / rel_hint,
        project_root / "src" / "c" / rel_hint,
    ]
    for p in cand:
        if p.is_file():
            return p
    for p in project_root.rglob(f"{filebase}.c"):
        return p
    return None

def index_project(project_root: Path):
    """Returns (file_to_funcs, func_to_fullname, sigs_per_file, indirect_per_file)."""
    LANG_C = load_c_language()
    parser = Parser()
    parser.set_language(LANG_C)

    file_to_funcs: Dict[str, Dict[str, Tuple[int,int,Set[str]]]] = {}
    func_to_fullname: Dict[str, str] = {}
    sigs_per_file: Dict[str, Dict[str, Tuple[str, Tuple[str, ...]]]] = {}
    indirect_per_file: Dict[str, Dict[str, List[Tuple[str, Tuple[str, ...]]]]] = {}

    for cfile in sorted(project_root.rglob("*.c")):
        try:
            fmap, sig_map, ind_map = extract_functions_and_calls_c(cfile, parser)
        except Exception:
            continue
        if not fmap:
            continue
        rel = str(cfile.relative_to(project_root))
        file_to_funcs[rel] = fmap
        sigs_per_file[rel] = sig_map
        if ind_map:
            indirect_per_file[rel] = ind_map
        base_no_ext = str(Path(rel).with_suffix(""))
        for fn in fmap.keys():
            func_to_fullname.setdefault(fn, f"{base_no_ext}#{fn}")
    return file_to_funcs, func_to_fullname, sigs_per_file, indirect_per_file

def build_direct_graph(file_to_funcs: Dict[str, Dict[str, Tuple[int,int,Set[str]]]]) -> Dict[str, Set[str]]:
    g: Dict[str, Set[str]] = defaultdict(set)
    for _rel, fmap in file_to_funcs.items():
        for fn, (_s,_e,callees) in fmap.items():
            g[fn].update(callees)
    return g


def locate_owner_func_for_line(cfile: Path, target_line: int, fmap: Dict[str, Tuple[int,int,Set[str]]]) -> str | None:
    for fn, (s, e, _c) in fmap.items():
        if s <= target_line <= e:
            return fn
    return None

def seeds_from_locs(project_root: Path,
                    file_to_funcs: Dict[str, Dict[str, Tuple[int,int,Set[str]]]],
                    suspicious: List[Susp]) -> Set[str]:
    seeds: Set[str] = set()

    for sp in suspicious:
        cpath = find_c_file(project_root, sp.rel_hint, sp.filebase)
        if not cpath:

            seeds.add(sp.func)
            continue
        rel = str(cpath.relative_to(project_root))
        fmap = file_to_funcs.get(rel)
        if not fmap:

            seeds.add(sp.func)
            continue
        owner = locate_owner_func_for_line(cpath, sp.line, fmap)
        seeds.add(owner if owner else sp.func)
    return seeds


def reachable_subgraph_from(seeds: Set[str],
                            g: Dict[str, Set[str]]) -> Set[str]:

    reach: Set[str] = set()
    q = deque(seeds)
    reach.update(seeds)
    while q:
        u = q.popleft()
        for v in g.get(u, ()):
            if v not in reach:
                reach.add(v)
                q.append(v)
    return reach


def main():
    ap = argparse.ArgumentParser(description="Static Analysis")
    ap.add_argument("--project", required=True, type=Path)
    ap.add_argument("--locs", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path)
    args = ap.parse_args()

    project_root = args.project.resolve()
    loc_lines = [ln.strip() for ln in args.locs.read_text(encoding="utf-8").splitlines() if ln.strip()]
    suspicious = [parse_loc_line(s) for s in loc_lines]


    file_to_funcs, func_to_fullname, sigs_per_file, indirect_per_file = index_project(project_root)

    added = resolve_indirect_calls(file_to_funcs, sigs_per_file, indirect_per_file)
    if added:
        print(f"[indirect] +{added} edges via signature matching")

    g = build_direct_graph(file_to_funcs)


    seeds = seeds_from_locs(project_root, file_to_funcs, suspicious)


    keep_funcs = reachable_subgraph_from(seeds, g)


    fullname_to_id: Dict[str, int] = {}
    nodes_out: List[str] = []
    next_id = 1


    for rel in sorted(file_to_funcs.keys()):
        base_no_ext = str(Path(rel).with_suffix(""))
        for fn in sorted(file_to_funcs[rel].keys()):
            if fn not in keep_funcs:
                continue
            fullname = f"{base_no_ext}#{fn}"
            if fullname not in fullname_to_id:
                fullname_to_id[fullname] = next_id
                nodes_out.append(f"{next_id} method: {{content: {fullname}}}")
                next_id += 1


    edges_out: List[str] = []

    def fn_to_full(fn: str) -> str | None:

        return func_to_fullname.get(fn)

    def full_to_id(full: str) -> int | None:
        return fullname_to_id.get(full)

    for rel, fmap in file_to_funcs.items():
        base_no_ext = str(Path(rel).with_suffix(""))
        for fn, (_s,_e,callees) in fmap.items():
            if fn not in keep_funcs:
                continue
            src_full = f"{base_no_ext}#{fn}"
            src_id = full_to_id(src_full)
            if not src_id:
                continue
            for cal in sorted(callees):
                if cal not in keep_funcs:
                    continue
                dst_full = fn_to_full(cal)
                if not dst_full:
                    continue
                dst_id = full_to_id(dst_full)
                if dst_id:
                    edges_out.append(f"{src_id}->{dst_id}")


    out_lines: List[str] = []
    out_lines.append("methodnodes:")
    out_lines.extend(nodes_out)
    out_lines.append("edge:")
    out_lines.extend(edges_out)

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
    print(f"finish：{args.out}")

if __name__ == "__main__":
    main()
