# Calculus: verification

Read in full: `Defs.lean`, `Calculus.lean`, `Calculus/{Partial,Curvature,Diagonal}.lean`, `Axioms/Calculus.lean`, `notes/Calculus.md`.
Scratch: `compute/sage/gravity_law/Calculus/verify/`.

## Build, axioms, forbidden constructs

- `scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Calculus`: `Build completed successfully (2272 jobs).`, exit 0 (`build.out`).
- `scripts/lean_queue.sh …/Axioms/Calculus.lean`: exit 0, 91 theorems, each `[propext, Classical.choice, Quot.sound]` (`axioms.out`).
  The 91 names are exactly the public theorems of the three files; the 4 private ones (`Diagonal.lean:195-212`) are used by
  `ricci_diagExp`, which is listed.
- No `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `#eval`, `admit`.

## Targets

| # | verdict | where |
|---|---|---|
| 1 | ok | `Partial.lean:34-218`; one-coordinate rule `:102`, chain rule `:85`, `:179`, symmetry `:142` (C² at `p`) |
| 2 | ok | `Curvature.lean:28` |
| 3 | ok | `Curvature.lean:43-64` |
| 4 | ok | `Curvature.lean:83`, `:89`; no differentiability of `G` asked, so stronger than the target |
| 5 | ok | `Curvature.lean:117`, `:124`, `:132`, `:139`; `[NeZero n]` is `n ≥ 1` |
| 6 | ok | `Curvature.lean:271`, `:276`; only `c ≠ 0` |
| 7 | ok | `Curvature.lean:150`, `:159`, `:189-213`; see the simp notes below |
| 8 | ok | `Diagonal.lean:109`, `:253`, `:308`, `:327`, `:374`, `:391`, `:403`, `:421`, `:434` |

No named Prop is a hypothesis. The curvature on every left side is `RH.GravityLaw`'s `christoffel`, `riemann`, `ricci`;
the closed formulas (`diagGamma`, `ratio`) are only right sides.

## Attempts to refute

- `check_formulas.sage` (own code, curvature from the definitions, random signs and random functions at random rational points, 120
  bits): `diagGamma`, `ricci_diagExp`, `_of_ne`, `_self` in dimensions 1 to 4 with functions of all coordinates, the four
  `diagTime` formulas in dimensions 4 and 5: largest error 3.6e-35. Scaling by -5/2 of a non-diagonal metric in dimension 3:
  Ricci unchanged, scalar divided by -5/2. `inverseMetric_rotating`: exact. Unit 2-sphere: Ricci = metric, the usual sign.
- `Use.lean` (compiles): Minkowski for `n = 1`, `n = 4` and every `n ≥ 1`; `ricci_diagTime_eq_zero_iff` applied to Kasner with
  exponents (-1/3, 2/3, 2/3) at `x_0 > 0` gives `ricci = 0`, standard axioms. So the hypotheses of target 8 are met by a
  non-constant metric.

## Defects (none changes a verdict)

- `Curvature.lean:195, 200, 205, 210`: the `@[simp]` block lemmas do not fire under `simp [hA, hB]` with `hA : IsUnit (A p).det`,
  the form in which they state their hypotheses; tested for `:195, :200, :205` (`Simp.lean`, `t1`, `t5`, `t6`, left failing on purpose).
  They work with `rw`, with `simp only [lemma, hA, hB]` (`t4`), and `:195` with `simp` when the hypothesis is `(A p).det ≠ 0` (`t2`).
- `Curvature.lean:177, 180`: with literal block sizes (`2 + 2`), `simp` turns `Fin.natAdd 2 j` into `j.addNat 2` first; the
  `castAdd`/`natAdd` lemma then did not apply in the one case tested.
- Docstrings that say more than the statement: `Curvature.lean:8`, `:270`, `:275`, `:281` leave out `c ≠ 0` (at `c = 0` the claim
  on the Ricci tensor is false); `Diagonal.lean:9-10` says every hole in a diagonal chart is of this form and that its field
  equations are read off here, but no hole is stated in the module, and the form needs signs that are constant near `p`;
  `Curvature.lean:10-11` says the holes, Kasner epochs and billiard are computed through its lemmas, and the module states none.
