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

After the copy (2026-12-24) the remaining errors are fixed by hand in the moved files, each change marked `-- PORT:`;
`--write` no longer overwrites a file that exists.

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
}
# Files whose `open ModularForm hiding E₄ E₆` names a constant they do not import (Mathlib's `ModularForm.E₄`): the
# hiding is dropped there.
NO_HIDING = {"ModularForms/QExpansionLemmas/LimitsAtInfinity.lean", "ForMathlib/SlashActions.lean",
             "ModularForms/DimGenCongLevels/AuxLemmas.lean", "ModularForms/DimGenCongLevels/Basic.lean",
             "ModularForms/IsCuspForm.lean", "ModularForms/QExpansionLemmas/QExpansionAlgebra.lean",
             "ModularForms/DimGenCongLevels/FiniteDimensional.lean", "ModularForms/DimGenCongLevels/NormTransfer.lean"}
# Dot notation on a lemma declared earlier in the same file: the root alias comes only at the end of the file, so the
# use is written as an application. (file, old, new)
PATCHES = [
    ("CohnElkies/Prereqs.lean", "(hf₁.pos_iff_exists_nhd_pos x)", "(Continuous.pos_iff_exists_nhd_pos hf₁ x)"),
    ("Dim8/E8/Basic.lean", "(ha.zsmul' (n := c))", "(AddCommGroup.ModEq.zsmul' (n := c) ha)"),
    ("Dim8/E8/Basic.lean", "(has.zsmul' (n := c))", "(AddCommGroup.ModEq.zsmul' (n := c) has)"),
    ("ModularForms/MultipliableLemmas.lean", "hg.hasProd.le_one_nonneg g h h0", "HasProd.le_one_nonneg g h h0 hg.hasProd"),
]
# Proofs over the default heartbeat limit outside the module system (where every definition unfolds): the limit is raised
# for that declaration only. (file, declaration name)
HEARTBEATS = [("ModularForms/Eta.lean", "eta_logDeriv_eql"), ("ModularForms/Delta/Basic.lean", "Discriminant_T_invariant")]
# Same, by pattern: `<ident>.name` -> `(name <ident>)` for a definition whose first explicit argument is the dotted one.
DOT_FIRST = {"Dim8/E8/Packing.lean": ["Matrix.myDet"]}
# A top-level `namespace N` block kept at the root, outside `SPPort`: its declarations extend Mathlib's `N` and are used
# by dot notation on functions (`F.resToImagAxis`), which needs a root declaration (an exported alias does not serve it).
# Nothing else in the tree declares these names.
ROOT_BLOCKS = {"ModularForms/ResToImagAxis.lean": "Function"}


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


def fix_open(l, excl, no_hiding=False):
    """`open N` inside `SPPort` opens only `SPPort.N` when that exists; open the root `N` as well."""
    mo = re.match(r"^(\s*open\s+(?:scoped\s+)?)(.*?)(\s+in)?(\s*--.*)?$", l)
    if not mo:
        return l
    body = mo.group(2)
    mh = re.match(r"^(\S+)\s+(hiding\s+.*)$", body)
    if mh:
        n = mh.group(1)
        if n in SP_NS and n in ML_NS and n not in excl:
            if no_hiding:
                return (mo.group(1) + f"_root_.{n}" + (mo.group(3) or "") + (mo.group(4) or "")
                        + f"  -- PORT: was `open {n} {mh.group(2)}`; the hidden names are not imported by this file, and "
                          f"Mathlib's `{n}` is `_root_.{n}` inside `SPPort`")
            return (mo.group(1) + f"_root_.{n} {mh.group(2)}" + (mo.group(3) or "") + (mo.group(4) or "")
                    + f"  -- PORT: was `open {n} {mh.group(2)}`; Mathlib's `{n}` is `_root_.{n}` inside `SPPort`")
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
    fname = rel(RENAME.get(m, m))
    for f, old, new in PATCHES:
        if f == fname:
            assert old in text, (f, old)
            text = "\n".join(l.replace(old, new) + "  -- PORT: was `" + old + "` (dot notation on a lemma of this file)"
                             if old in l else l for l in text.split("\n"))
    for fn in DOT_FIRST.get(fname, []):
        name = fn.rsplit(".", 1)[-1]   # the field; `fn` is the function written in its place
        text = re.sub(r"\(([^()]*)\)\." + re.escape(name) + r"\b", lambda mt: "(" + fn + " (" + mt.group(1) + "))", text)
        text = re.sub(r"(?<![\w.])([A-Za-z_][\w']*)\." + re.escape(name) + r"\b",
                      lambda mt: mt.group(0) if (mt.group(1) in ML_NS or mt.group(1) in SP_NS)
                      else "(" + fn + " " + mt.group(1) + ")", text)
    # an `open` whose namespaces continue on the following lines
    ls = text.split("\n"); merged = []
    for l in ls:
        if merged and re.match(r"^\s*open\s", merged[-1]) and "--" not in merged[-1] and \
                re.match(r"^\s+[A-Za-z_][\w.'₀-₉]*(\s+[A-Za-z_][\w.'₀-₉]*)*\s*$", l):
            merged[-1] = merged[-1].rstrip() + " " + l.strip()
        else:
            merged.append(l)
    text = "\n".join(merged)
    # an `import` whose module name is on the next line
    text = re.sub(r"^((?:public )?import)\s*\n\s*(\S+)", r"\1 \2", text, flags=re.M)
    lines = text.split("\n")
    last_import = max((i for i, l in enumerate(lines) if re.match(r"(public )?import ", l)), default=-1)
    marks = 0
    stack = []         # open scopes inside SPPort: ("ns", [components]) or ("sec", None)
    aliases = {}       # Mathlib namespace -> the port's declarations in it (for `export` at the end)
    in_comment = False
    root_block = False
    orig_opens, sp_opens = [], []   # the file's top-level `open`s, as written and as rewritten for `SPPort`
    for i, l in enumerate(lines):
        if in_comment:
            out.append(l)
            if "-/" in l:
                in_comment = False
            continue
        if i > last_import and re.match(r"^\s*/-", l) and "-/" not in l:
            in_comment = True
            out.append(l)
            continue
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
            fixed = l if root_block else fix_open(l, excl, fname in NO_HIDING)
            if fixed != l:
                marks += 1
            if not stack:
                orig_opens.append(l)
                sp_opens.append(fixed)
            out.append(fixed)
            continue
        msec = re.match(r"^(\s*)(@\[expose\]\s*)?(public\s+)?((?:meta\s+)?(?:noncomputable\s+)?section\b.*)$", l)
        if msec:
            stack.append(("sec", None))
            if msec.group(2) or msec.group(3):
                out.append(msec.group(1) + msec.group(4) + "  -- PORT: dropped `@[expose]` / `public` (module visibility)")
                marks += 1
                continue
        me = re.match(r"^\s*end(?:\s+(\S+))?\s*(--.*)?$", l)
        if me:
            k = len(me.group(1).split(".")) if me.group(1) else 1
            for _ in range(k):
                if stack:
                    stack.pop()
            if root_block and not stack:
                root_block = False
                out.append(l)
                out.append("namespace SPPort  -- PORT: back under `SPPort` after the root block")
                out.extend(sp_opens)
                marks += 1
                continue
        mn = re.match(r"^(\s*)namespace\s+(\S+)", l)
        if mn and not stack and ROOT_BLOCKS.get(fname) == mn.group(2):
            out.append(f"end SPPort  -- PORT: the `{mn.group(2)}` block below is Mathlib's root `{mn.group(2)}`, so that dot "
                       "notation on functions finds its declarations; it sees the port through `open SPPort`")
            out.append("open SPPort")
            out.extend(orig_opens)
            out.append(l)
            stack.extend(("rootns", [c]) for c in mn.group(2).split("."))
            root_block = True
            marks += 1
            continue
        if mn:
            stack.extend(("ns", [c]) for c in mn.group(2).split("."))
            cur = ".".join(c for kind, cs in stack if kind == "ns" for c in cs)
            roots = [p for p in prefixes(cur) if p in ML_NS and p.split(".")[-1] not in excl and p not in excl]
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
        md = DECL_LINE.match(new) if not new.startswith((" ", "\t")) and not root_block else None
        if md and (fname, md.group(1)) in HEARTBEATS:
            out.insert(preamble_start(out), "set_option maxHeartbeats 1000000 in  -- PORT: over the default limit here, "
                       "where the module system's definitions all unfold")
            marks += 1
        if md and not re.search(r"\b(private|instance)\b", new.split(md.group(1))[0]):
            cur = [c for kind, cs in stack if kind == "ns" for c in cs]
            full = cur + md.group(1).split(".")
            p = ".".join(full[:-1])
            if "." in md.group(1):
                roots = [q for q in prefixes(p) if q in ML_NS and q not in excl and q not in prefixes(".".join(cur))]
                if roots:
                    out.insert(preamble_start(out), "open " + " ".join("_root_." + q for q in roots)
                               + " in  -- PORT: the body sees Mathlib's namespace, as it did outside `SPPort`")
                    marks += 1
            if p and p in ML_NS and not md.group(1).startswith("_root_"):
                aliases.setdefault(p, []).append(full[-1])
        out.append(new)
    while out and out[-1] == "":
        out.pop()
    open_secs = sum(1 for kind, _ in stack if kind == "sec") if all(k == "sec" for k, _ in stack) else 0
    for _ in range(open_secs):
        out.append("end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`")
        marks += 1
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
            if os.path.exists(dst):
                continue  # copied already; from 2026-12-24 the remaining errors are fixed by hand in the file
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            open(dst, "w").write(text)
    print(f"# closure {len(order)}: new {len(new)}, already in the Dec14 port {len(reused)}, Vendor/Whole/Nov02 {len(nov02)}; "
          f"{total_marks} PORT marks; {'written' if write else 'not written (no --write)'}", file=sys.stderr)
    print("# reused from the Dec14 port: " + ", ".join(reused), file=sys.stderr)
    for t in new:
        print(t)


if __name__ == "__main__":
    main()
