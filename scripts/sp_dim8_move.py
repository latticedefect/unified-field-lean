#!/usr/bin/env python3
"""Move Math Inc's dimension-8 sphere-packing port (Viazovska) into the build under `SPPort`.

Source: intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/ (Math Inc's Sphere-Packing-Lean, ported to Lean v4.33.1 /
Mathlib 0df444a on 2026-11-02; closure of `SpherePacking.Dim8.MainTheorem`, listed in closure_order.txt).
Destination: Vendor/Whole/Dec14/LeechLattice/SP/, the Dec14 port of the same corpus, with its conventions
(intake/raw/plans_2026-12-14/leech_lattice/NOTES.md): `module` dropped, `public import` -> `import` with
`SpherePacking.*` mapped to `Vendor.Whole.Dec14.LeechLattice.SP.*`, `public` / `@[expose]` dropped, every file wrapped in
`namespace SPPort`, every change marked `-- PORT:`.

Inside `namespace SPPort` a name `N` that exists both as `SPPort.N` (the port's own extensions) and as Mathlib's `N`
resolves to `SPPort.N` only. The script restores what the files meant:
- `open N` also opens `_root_.N`; `open N hiding ...` hides in `_root_.N` and opens `N` separately;
- after `namespace N` (N a Mathlib namespace), `open _root_.N`, and before a declaration `P.x` (P a Mathlib namespace),
  `open _root_.P in`, so the body sees Mathlib's `P` as it did;
- `_root_.N` for a namespace only the port has becomes `_root_.SPPort.N`;
- at the end of each file, `export` aliases `P.x` -> `SPPort.P.x` for its extensions of Mathlib namespaces, so that dot
  notation `h.x` in later files finds them.
`EXCLUDE` lists, per file, namespaces that file does not import (an `open _root_.N` there is an error).

Modules the Dec14 port already has are not copied (the Dec14 file is used). The 15 modular-forms modules that the
2026-11-02 session moved to Vendor/Whole/Nov02/SpherePackingMathinc/ are imported from there, as they are.

Usage: python3 scripts/sp_dim8_move.py [--write]   (without --write: report only). Prints the build order of the new
modules, one per line.
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "intake/raw/plans_2026-11-02/sphere_packing_mathinc")
DST = os.path.join(ROOT, "Vendor/Whole/Dec14/LeechLattice/SP")
NOV02 = os.path.join(ROOT, "Vendor/Whole/Nov02/SpherePackingMathinc")
SRC_REL = "intake/raw/plans_2026-11-02/sphere_packing_mathinc/port"
RENAME = {"SpherePacking.Basic.PeriodicPacking.AuxLemmas": "SpherePacking.Basic.PeriodicPacking.Auxiliary"}
DECL = r"(lemma|theorem|instance|def|noncomputable|structure|abbrev|class|inductive|opaque|irreducible_def)"
NAME = r"[A-Za-z_][\w'₀-₉ℝℤℕℂ]*(?:\.[A-Za-z_][\w'₀-₉ℝℤℕℂ]*)*"
DECL_LINE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected|noncomputable|nonrec)\s+)*"
                       r"(?:lemma|theorem|def|abbrev|instance|structure|class)\s+(" + NAME + r")")
EXCLUDE = {
    "CohnElkies/PoissonSummationLattices/UnitAddTorus.lean": {"SchwartzMap"},
    "Tactic/NormNumI.lean": {"NormNum"},
}


def rel(m):
    return m.split(".", 1)[1].replace(".", "/") + ".lean"


def target(m):
    """The module name in the tree for a source module name."""
    if os.path.exists(os.path.join(NOV02, m.replace(".", "/") + ".lean")):
        return "Vendor.Whole.Nov02.SpherePackingMathinc." + m
    m = RENAME.get(m, m)
    return "Vendor.Whole.Dec14.LeechLattice.SP." + m.split(".", 1)[1]


def prefixes(n):
    parts = n.split(".")
    return [".".join(parts[:k]) for k in range(1, len(parts) + 1)]


def sp_namespaces(texts):
    """Namespaces the port's files create (they become `SPPort.<N>`): `namespace N` lines and dotted declaration names."""
    ns = set()
    for t in texts:
        for n in re.findall(r"^\s*namespace\s+(\S+)", t, re.M):
            ns.update(prefixes(n))
        for l in t.split("\n"):
            md = DECL_LINE.match(l.strip())
            if md and "." in md.group(1):
                ns.update(prefixes(md.group(1).rsplit(".", 1)[0]))
    return ns


def mathlib_namespaces():
    ns = set()
    out = subprocess.run(["rg", "--no-ignore", "-I", "-o", "-N", r"^\s*namespace\s+\S+", "--glob", "*.lean",
                          os.path.join(ROOT, ".lake/packages/mathlib/Mathlib")], capture_output=True, text=True).stdout
    for l in out.split("\n"):
        if l.strip():
            ns.update(prefixes(l.split()[1]))
    return ns


SP_NS, ML_NS = set(), set()


def fix_open(l, excl):
    """`open N` inside `SPPort` opens only `SPPort.N` when that exists; open the root `N` as well."""
    mo = re.match(r"^(\s*open\s+(?:scoped\s+)?)(.*?)(\s+in)?(\s*--.*)?$", l)
    if not mo:
        return l
    body = mo.group(2)
    mh = re.match(r"^(\S+)\s+(hiding\s+.*)$", body)
    if mh:
        n = mh.group(1)
        if n in SP_NS and n in ML_NS and n not in excl:
            return (mo.group(1) + f"_root_.{n} {mh.group(2)}" + (mo.group(3) or "") + (mo.group(4) or "")
                    + f"  -- PORT: was `open {n} {mh.group(2)}`; Mathlib's `{n}` is `_root_.{n}` inside `SPPort`"
                    + (f"\n{mo.group(1)}{n}{mo.group(3) or ''}  -- PORT: and the port's own `{n}`" if not mo.group(3) else ""))
        return l
    if re.search(r"\(|\brenaming\b|→", body):
        return l
    names = body.split()
    extra = [f"_root_.{n}" for n in names if n in SP_NS and n in ML_NS and n not in excl and f"_root_.{n}" not in names]
    if not extra:
        return l
    return (mo.group(1) + " ".join(names + extra) + (mo.group(3) or "") + (mo.group(4) or "")
            + "  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)")


def fix_root_refs(l):
    """`_root_.N...` for a namespace only the port has: it is `_root_.SPPort.N...` now."""
    def rep(mt):
        name = mt.group(1)
        first = name.split(".")[0]
        if first in SP_NS and first not in ML_NS:
            return "_root_.SPPort." + name
        return mt.group(0)
    return re.sub(r"_root_\.(" + NAME + ")", rep, l)


def preamble_start(out):
    """Index in `out` where the attributes and docstring of the declaration about to be appended begin."""
    j = len(out)
    while j > 0 and out[j - 1].lstrip().startswith("@["):
        j -= 1
    if j > 0 and out[j - 1].rstrip().endswith("-/"):
        k = j - 1
        while k >= 0 and not out[k].lstrip().startswith("/--"):
            k -= 1
        if k >= 0:
            j = k
            while j > 0 and out[j - 1].lstrip().startswith("@["):
                j -= 1
    return j


def transform(m, text):
    excl = EXCLUDE.get(rel(RENAME.get(m, m)), set())
    out = [
        f"-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `{SRC_REL}/{m.replace('.', '/')}.lean`",
        "-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: \"Viazovska packing\", \"Move it in\".",
        "-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.",
    ]
    lines = text.split("\n")
    last_import = max((i for i, l in enumerate(lines) if re.match(r"(public )?import ", l)), default=-1)
    marks = 0
    depth = 0          # namespaces and sections opened inside SPPort
    aliases = {}       # Mathlib namespace -> extension names declared at the top of SPPort (for `export`)
    for i, l in enumerate(lines):
        if l.strip() == "module":
            out.append("-- PORT: `module` dropped (the tree's Vendor files are not on the module system)")
            marks += 1
            continue
        mi = re.match(r"(public )?import (\S+)(.*)$", l)
        if mi:
            name = mi.group(2)
            new = target(name) if name.startswith("SpherePacking.") else name
            if mi.group(1) or new != name:
                out.append(f"import {new}{mi.group(3)}  -- PORT: was `{l.strip()}`")
                marks += 1
            else:
                out.append(l)
            if i == last_import:
                out.append("")
                out.append("namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)")
                marks += 1
            continue
        if i < last_import:
            out.append(l)
            continue
        if re.match(r"^\s*open\s", l):
            fixed = fix_open(l, excl)
            if fixed != l:
                marks += 1
            out.append(fixed)
            continue
        if re.match(r"^\s*(noncomputable\s+)?section\b", l):
            depth += 1
        elif re.match(r"^\s*end\b", l):
            depth = max(depth - 1, 0)
        mn = re.match(r"^(\s*)namespace\s+(\S+)", l)
        if mn:
            depth += 1
            roots = [p for p in prefixes(mn.group(2)) if p in ML_NS and p not in excl]
            out.append(l)
            if roots:
                out.append(mn.group(1) + "open " + " ".join("_root_." + p for p in roots)
                           + "  -- PORT: inside `SPPort.<name>` the root namespace's names and notation are not in scope; open them")
                marks += 1
            continue
        new = fix_root_refs(l)
        new = re.sub(r"@\[expose\]\s*", "", new)
        new = re.sub(r"@\[expose,\s*", "@[", new)
        new = re.sub(r"^(\s*)public (?=" + DECL + r"\b)", r"\1", new)
        new = re.sub(r"(\]\s*)public (?=" + DECL + r"\b)", r"\1", new)
        if new != l:
            what = []
            if "_root_." in l and new.count("_root_.SPPort.") > l.count("_root_.SPPort."):
                what.append("`_root_.N` -> `_root_.SPPort.N` (the port's own namespace)")
            if "@[expose" in l:
                what.append("dropped `@[expose]`")
            if re.search(r"(^|\]\s*)\s*public ", l):
                what.append("dropped `public`")
            new = new.rstrip() + "  -- PORT: " + ", ".join(what)
            marks += 1
        md = DECL_LINE.match(new) if not new.startswith((" ", "\t")) else None
        if md and "." in md.group(1):
            p = md.group(1).rsplit(".", 1)[0]
            roots = [q for q in prefixes(p) if q in ML_NS and q not in excl]
            if roots:
                out.insert(preamble_start(out), "open " + " ".join("_root_." + q for q in roots)
                           + " in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`")
                marks += 1
                if depth == 0 and not re.search(r"\bprivate\b", new) and not new.lstrip().startswith(("instance",)):
                    aliases.setdefault(p, []).append(md.group(1).rsplit(".", 1)[1])
        out.append(new)
    while out and out[-1] == "":
        out.pop()
    out.append("")
    out.append("end SPPort  -- PORT: see the namespace line")
    for p, names in aliases.items():
        out.append("")
        out.append(f"namespace {p}  -- PORT: aliases for dot notation on the port's extensions of `{p}`")
        out.append(f"export SPPort.{p} ({' '.join(dict.fromkeys(names))})")
        out.append(f"end {p}")
        marks += 1
    out.append("")
    return "\n".join(out), marks


def main():
    write = "--write" in sys.argv
    order = [l.strip() for l in open(os.path.join(SRC, "closure_order.txt")) if l.strip()]
    texts = []
    for d in (os.path.join(SRC, "port/SpherePacking"), DST):
        for dp, _, fs in os.walk(d):
            texts += [open(os.path.join(dp, f)).read() for f in fs if f.endswith(".lean")]
    SP_NS.update(sp_namespaces(texts))
    ML_NS.update(mathlib_namespaces())
    new, reused, nov02, total_marks = [], [], [], 0
    for m in order:
        t = target(m)
        if t.startswith("Vendor.Whole.Nov02."):
            nov02.append(m)
            continue
        dst = os.path.join(DST, rel(RENAME.get(m, m)))
        if os.path.exists(dst) and "as ported to this pin on 2026-11-02" not in open(dst).read(200):
            reused.append(m)  # a file of the Dec14 port, not one this script wrote
            continue
        src = os.path.join(SRC, "port", m.replace(".", "/") + ".lean")
        text, marks = transform(m, open(src).read())
        total_marks += marks
        new.append(t)
        if write:
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            open(dst, "w").write(text)
    print(f"# closure {len(order)}: new {len(new)}, already in the Dec14 port {len(reused)}, Vendor/Whole/Nov02 {len(nov02)}; "
          f"{total_marks} PORT marks; {'written' if write else 'not written (no --write)'}", file=sys.stderr)
    print("# reused from the Dec14 port: " + ", ".join(reused), file=sys.stderr)
    for t in new:
        print(t)


if __name__ == "__main__":
    main()
