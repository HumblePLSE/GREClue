
from __future__ import annotations
import argparse
import re
from collections import defaultdict, deque
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

import javalang


# ---------------------------------------------------------------------------
# Suspicious-location parsing (same format as step1/step2 of this folder)
# ---------------------------------------------------------------------------
LOC_RE = re.compile(
    r"""
    ^
    (?P<pkg>[a-zA-Z_][\w\.]*)
    \$
    (?P<class_full>[A-Za-z_]\w*(?:\$(?:[A-Za-z_]\w*|\d+))*)
    \#
    (?P<meth>[A-Za-z_][\w$]*|<clinit>|<init>)
    \(
        (?P<params>[^)]*)
    \)
    :
    (?P<line>\d+)
    ;
    (?P<score>\d+(?:\.\d+)?)
    $
    """,
    re.VERBOSE,
)


@dataclass(frozen=True)
class SuspiciousLoc:
    package: str
    class_full: str
    method: str
    line: int
    score: float

    def method_key(self) -> str:
        return f"{self.package}.{self.class_full}#{self.method}"


def parse_suspicious_loc(s: str) -> SuspiciousLoc:
    m = LOC_RE.match(s.strip())
    if not m:
        raise ValueError(f"bad loc: {s}")
    return SuspiciousLoc(
        package=m.group("pkg"),
        class_full=m.group("class_full"),
        method=m.group("meth"),
        line=int(m.group("line")),
        score=float(m.group("score")),
    )


# ---------------------------------------------------------------------------
# Project model
# ---------------------------------------------------------------------------
@dataclass
class MethodSig:
    """A method declared in a class; key = pkg.Class#name."""
    owner_full: str           # pkg.Class$Inner
    name: str                 # method or <init>
    arity: int
    file_path: Path
    start_line: int
    end_line: int
    invocations: List["Invocation"] = field(default_factory=list)
    instantiations: Set[str] = field(default_factory=set)  # simple class names

    @property
    def key(self) -> str:
        return f"{self.owner_full}#{self.name}"


@dataclass
class Invocation:
    callee_name: str          # method short name (e.g. "foo" or "<init>")
    arity: int
    receiver_hint: Optional[str] = None  # static type name guess (simple)


@dataclass
class ClassInfo:
    pkg: str
    name: str                 # simple name, may include $Inner
    extends: Optional[str] = None
    implements: List[str] = field(default_factory=list)
    methods: List[MethodSig] = field(default_factory=list)

    @property
    def full(self) -> str:
        return f"{self.pkg}.{self.name}" if self.pkg else self.name


def _read(p: Path) -> str:
    try:
        return p.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        return p.read_text(encoding="latin-1", errors="ignore")


def _max_body_line(body) -> Optional[int]:
    if body is None:
        return None
    nodes = body if isinstance(body, list) else getattr(body, "statements", []) or []
    mx = None
    for n in nodes:
        pos = getattr(n, "position", None)
        if pos and pos.line:
            mx = pos.line if mx is None else max(mx, pos.line)
    return mx


def _extract_invocations(decl) -> Tuple[List[Invocation], Set[str]]:
    invs: List[Invocation] = []
    new_simple: Set[str] = set()
    try:
        for _path, node in decl:
            cls_name = node.__class__.__name__
            if cls_name in ("MethodInvocation", "SuperMethodInvocation"):
                arity = len(getattr(node, "arguments", []) or [])
                hint = None
                qual = getattr(node, "qualifier", None)
                if isinstance(qual, str) and qual:
                    hint = qual.split(".")[0]
                invs.append(Invocation(node.member, arity, hint))
            elif cls_name == "ExplicitConstructorInvocation":
                arity = len(getattr(node, "arguments", []) or [])
                invs.append(Invocation("<init>", arity))
            elif cls_name == "ClassCreator":
                arity = len(getattr(node, "arguments", []) or [])
                tname = getattr(getattr(node, "type", None), "name", None)
                if tname:
                    new_simple.add(tname)
                    invs.append(Invocation("<init>", arity, tname))
    except Exception:
        pass
    return invs, new_simple


def _walk_types(t, pkg: str, stack: List[str], file_path: Path,
                classes: Dict[str, ClassInfo]):
    if not hasattr(t, "name") or not isinstance(t.name, str):
        return
    stack = stack + [t.name]
    full_simple = "$".join(stack)
    full = f"{pkg}.{full_simple}" if pkg else full_simple
    ci = classes.setdefault(full, ClassInfo(pkg=pkg, name=full_simple))

    ext = getattr(t, "extends", None)
    if ext is not None:
        if isinstance(ext, list) and ext:
            ext = ext[0]
        nm = getattr(ext, "name", None)
        if isinstance(nm, str):
            ci.extends = nm

    imps = getattr(t, "implements", None) or []
    for im in imps:
        nm = getattr(im, "name", None)
        if isinstance(nm, str) and nm not in ci.implements:
            ci.implements.append(nm)

    for decl in getattr(t, "methods", []) or []:
        pos = getattr(decl, "position", None)
        s = pos.line if pos else 1
        e = _max_body_line(getattr(decl, "body", None)) or s
        ms = MethodSig(
            owner_full=full,
            name=decl.name,
            arity=len(getattr(decl, "parameters", []) or []),
            file_path=file_path,
            start_line=s,
            end_line=e,
        )
        ms.invocations, ms.instantiations = _extract_invocations(decl)
        ci.methods.append(ms)

    for ctor in getattr(t, "constructors", []) or []:
        pos = getattr(ctor, "position", None)
        s = pos.line if pos else 1
        e = _max_body_line(getattr(ctor, "body", None)) or s
        ms = MethodSig(
            owner_full=full,
            name="<init>",
            arity=len(getattr(ctor, "parameters", []) or []),
            file_path=file_path,
            start_line=s,
            end_line=e,
        )
        ms.invocations, ms.instantiations = _extract_invocations(ctor)
        ci.methods.append(ms)

    for inner in getattr(t, "types", []) or []:
        _walk_types(inner, pkg, stack, file_path, classes)


def index_project(project_root: Path) -> Dict[str, ClassInfo]:
    classes: Dict[str, ClassInfo] = {}
    for jfile in sorted(project_root.rglob("*.java")):
        try:
            cu = javalang.parse.parse(_read(jfile))
        except Exception:
            continue
        pkg = cu.package.name if cu.package else ""
        for t in cu.types or []:
            _walk_types(t, pkg, [], jfile, classes)
    return classes


# ---------------------------------------------------------------------------
# RTA call-graph construction
# ---------------------------------------------------------------------------
def _simple_name_to_fulls(classes: Dict[str, ClassInfo]) -> Dict[str, List[str]]:
    out: Dict[str, List[str]] = defaultdict(list)
    for full, ci in classes.items():
        out[ci.name.split("$")[0]].append(full)
        out[ci.name].append(full)
    return out


def _children(classes: Dict[str, ClassInfo]) -> Dict[str, List[str]]:
    """parent simple name -> list of child full names."""
    out: Dict[str, List[str]] = defaultdict(list)
    for full, ci in classes.items():
        if ci.extends:
            out[ci.extends].append(full)
        for im in ci.implements:
            out[im].append(full)
    return out


def _resolve_method(classes: Dict[str, ClassInfo],
                    receiver_full: str,
                    name: str, arity: int) -> Optional[str]:
    cur = receiver_full
    while cur:
        ci = classes.get(cur)
        if ci is None:
            return None
        for m in ci.methods:
            if m.name == name and m.arity == arity:
                return f"{cur}#{name}"
        if ci.extends:
            # climb hierarchy by simple name -> full
            parent_simple = ci.extends
            parents = [f for f in classes
                       if classes[f].name == parent_simple
                       or classes[f].name.split("$")[-1] == parent_simple]
            cur = parents[0] if parents else None
        else:
            cur = None
    return None


def build_rta_call_graph(classes: Dict[str, ClassInfo]) -> Tuple[Set[str], Dict[str, Set[str]]]:
    instantiated: Set[str] = set()
    simple_to_fulls = _simple_name_to_fulls(classes)
    children = _children(classes)

    for ci in classes.values():
        for m in ci.methods:
            for sn in m.instantiations:
                for full in simple_to_fulls.get(sn, []):
                    instantiated.add(full)

    def hierarchy_closure(simple: str) -> Set[str]:
        roots = list(simple_to_fulls.get(simple, []))
        seen: Set[str] = set(roots)
        q = deque(roots)
        while q:
            u = q.popleft()
            ci = classes.get(u)
            if ci is None:
                continue
            for ch_full in children.get(ci.name, []) + children.get(ci.name.split("$")[-1], []):
                if ch_full not in seen:
                    seen.add(ch_full)
                    q.append(ch_full)
        return seen

    edges: Dict[str, Set[str]] = defaultdict(set)
    for ci in classes.values():
        for m in ci.methods:
            src = m.key
            for inv in m.invocations:
                cand_recvs: Set[str]
                if inv.receiver_hint:
                    cand_recvs = hierarchy_closure(inv.receiver_hint) or set(simple_to_fulls.get(inv.receiver_hint, []))
                else:
                    cand_recvs = set(classes.keys())
                cand_recvs = {c for c in cand_recvs if c in instantiated} or cand_recvs
                for full in cand_recvs:
                    tgt_key = _resolve_method(classes, full, inv.callee_name, inv.arity)
                    if tgt_key:
                        edges[src].add(tgt_key)
    return instantiated, edges


# ---------------------------------------------------------------------------
# Seeding & reachability from suspicious locations
# ---------------------------------------------------------------------------
def seeds_from_locs(classes: Dict[str, ClassInfo],
                    locs: List[SuspiciousLoc]) -> Set[str]:
    seeds: Set[str] = set()
    for loc in locs:
        owner = f"{loc.package}.{loc.class_full}"
        ci = classes.get(owner)
        if ci is None:
            seeds.add(loc.method_key())
            continue
        for m in ci.methods:
            if m.name == loc.method or (loc.method == loc.class_full.split("$")[-1] and m.name == "<init>"):
                if m.start_line <= loc.line <= max(m.end_line, m.start_line):
                    seeds.add(m.key)
                    break
        else:
            seeds.add(loc.method_key())
    return seeds


def reachable(seeds: Set[str], g: Dict[str, Set[str]]) -> Set[str]:
    out: Set[str] = set(seeds)
    q = deque(seeds)
    while q:
        u = q.popleft()
        for v in g.get(u, ()):
            if v not in out:
                out.add(v)
                q.append(v)
    return out


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description="RTA-based Java call graph for FSG --g1")
    ap.add_argument("--project", required=True, type=Path)
    ap.add_argument("--locs", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path)
    args = ap.parse_args()

    project_root = args.project.resolve()
    locs = [parse_suspicious_loc(s) for s in
            args.locs.read_text(encoding="utf-8").splitlines() if s.strip()]

    classes = index_project(project_root)
    inst, g = build_rta_call_graph(classes)
    print(f"[rta] {len(classes)} classes, {len(inst)} instantiated, "
          f"{sum(len(v) for v in g.values())} call edges")

    seeds = seeds_from_locs(classes, locs)
    keep = reachable(seeds, g)

    method_to_id: Dict[str, int] = {}
    nodes_out: List[str] = []
    nid = 1
    for ci in sorted(classes.values(), key=lambda c: c.full):
        for m in sorted(ci.methods, key=lambda x: x.name):
            if m.key not in keep:
                continue
            method_to_id[m.key] = nid
            nodes_out.append(f"{nid} method: {{content: {m.key}}}")
            nid += 1
    for s in seeds:
        if s not in method_to_id:
            method_to_id[s] = nid
            nodes_out.append(f"{nid} method: {{content: {s}}}")
            nid += 1

    edges_out: List[str] = []
    for u, vs in g.items():
        if u not in keep:
            continue
        ui = method_to_id.get(u)
        if not ui:
            continue
        for v in sorted(vs):
            if v not in keep:
                continue
            vi = method_to_id.get(v)
            if vi:
                edges_out.append(f"{ui}->{vi}")

    out_lines: List[str] = ["methodnodes:"] + nodes_out + ["edge:"] + edges_out
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
    print(f"finish {args.out}")


if __name__ == "__main__":
    main()
