#!/usr/bin/env python3
"""Move Math Inc's dimension-24 sphere-packing proof (Cohn-Kumar-Miller-Radchenko-Viazovska) into the build under `SPPort`.

Source: intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/ (Math Inc's Sphere-Packing-Lean, the thesis
copy at Lean v4.31; the text is the pristine corpus but for 7 files), the import closure of `SpherePacking.Dim24.MainTheorem`
(optimality of the Leech packing and its uniqueness among periodic packings). Destination: Vendor/Whole/Dec14/LeechLattice/SP/,
with the transform of `scripts/sp_dim8_move.py` (module system dropped, `public` / `@[expose]` dropped, every file wrapped in
`namespace SPPort`, `open`s and `namespace`s pointed at the root where they meant Mathlib, every change marked `-- PORT:`).
Modules of the closure already in the build (the dimension-8 move, the Dec14 Leech port, Vendor/Whole/Nov02) are not copied;
the reserved file name `Aux` maps to the names used there.

A file that exists is never overwritten: after the copy the remaining errors are fixed by hand in the moved files.

Usage: python3 scripts/sp_dim24_move.py [--write]   (prints the new modules in build order)
"""
import importlib.util, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location("mv", os.path.join(ROOT, "scripts/sp_dim8_move.py"))
mv = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mv)

SRC = os.path.join(ROOT, "intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored")
SRC_REL = "intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored"
DST = mv.DST
NOV02 = mv.NOV02
RENAME = {"SpherePacking.Basic.PeriodicPacking.Aux": "SpherePacking.Basic.PeriodicPacking.Auxiliary",
          "SpherePacking.ModularForms.DimGenCongLevels.Aux": "SpherePacking.ModularForms.DimGenCongLevels.AuxLemmas",
          "SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.WittDesignUniqueTheory.Step4.Aux":
              "SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.WittDesignUniqueTheory.Step4.AuxLemmas",
          "SpherePacking.Dim24.MagicFunction.F.Sign.Aux": "SpherePacking.Dim24.MagicFunction.F.Sign.AuxLemmas",
          "SpherePacking.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44.Aux":
              "SpherePacking.Dim24.Uniqueness.BS81.Thm14.CommonNeighbors44.AuxLemmas",
          "SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.Aux":
              "SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.Shell4.AuxLemmas"}
SEED = "SpherePacking.Dim24.MainTheorem"
MARK = "from the lean_clean thesis copy (Lean v4.31)"


def src_path(m):
    return os.path.join(SRC, *m.split(".")) + ".lean"


def imports(m):
    p = src_path(m)
    if not os.path.exists(p):
        return []
    return re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+(\S+)", open(p).read(), re.M)


def closure():
    """The closure of SEED, in build order (each module after the modules it imports)."""
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for i in imports(m):
            if i.startswith("SpherePacking."):
                visit(i)
        order.append(m)
    sys.setrecursionlimit(10000)
    visit(SEED)
    return order


def dst_rel(m):
    m = RENAME.get(m, m)
    return m.split(".", 1)[1].replace(".", "/") + ".lean"


def exists_in_build(m):
    m2 = RENAME.get(m, m)
    return (os.path.exists(os.path.join(DST, dst_rel(m))) and MARK not in open(os.path.join(DST, dst_rel(m))).read(300)) or \
        os.path.exists(os.path.join(NOV02, m2.replace(".", "/") + ".lean"))


def main():
    write = "--write" in sys.argv
    mv.SRC_REL = SRC_REL
    mv.RENAME.update(RENAME)
    texts = []
    for d in (os.path.join(SRC, "SpherePacking"), DST):
        for dp, _, fs in os.walk(d):
            texts += [open(os.path.join(dp, f)).read() for f in fs if f.endswith(".lean")]
    mv.SP_NS.update(mv.sp_namespaces(texts))
    mv.ML_NS.update(mv.mathlib_namespaces())
    new, reused, marks = [], 0, 0
    for m in closure():
        if exists_in_build(m):
            reused += 1
            continue
        dst = os.path.join(DST, dst_rel(m))
        new.append("Vendor.Whole.Dec14.LeechLattice.SP." + RENAME.get(m, m).split(".", 1)[1])
        if write and not os.path.exists(dst):
            text, k = mv.transform(m, open(src_path(m)).read())
            text = text.replace("from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02",
                                "from the math.inc Sphere-Packing-Lean corpus, " + MARK, 1)
            text = text.replace("(Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: \"Viazovska packing\", \"Move it in\".",
                                "(Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: \"Move the dimension 24 proof in too\".", 1)
            marks += k
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            open(dst, "w").write(text)
    print(f"# closure of {SEED}: {len(new) + reused} modules, {reused} already in the build, {len(new)} new; "
          f"{marks} PORT marks written", file=sys.stderr)
    for t in new:
        print(t)


if __name__ == "__main__":
    main()
