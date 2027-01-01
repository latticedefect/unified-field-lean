# Einstein's equation from symmetry alone (lead 31)

2027-01-01. Question: how little has to be assumed of a law in the curvature to get Einstein's?

## Searched
`search_tree.sh`, `find` and `rg` over `Vendor`, `docs`, `dag`, the ports and `.lake/ym_gap`: isotropic tensor, invariant tensor, invariant bilinear, equivariant (linear map, and near Ricci, curvature, orthogonal, Lorentz), first fundamental theorem, Weyl invariants, naturality, Lovelock, separately affine, Schur, Ricci tensor, algebraic curvature, sectional curvature, Kulkarni, Sylvester, general covariance, "by every turn".

| found | what it is | use |
|---|---|---|
| `Dec31/CascadeBoxes/OnlyFourAll` (`Resp`, `resp_zero`, `only_four_all`) | starts from coefficients that never use a direction twice | the start replaced here |
| `OnlyFour` (`Cu`, `second_vacuum`), `TwentyNumbers` (`Curv`, `ricL`) | curvatures at a point | used: `Cu`, `Curv`, `ricL` |
| `Dec24/GravityLaw/Identities` (`riemannLow_*`, `contracted_bianchi`, `schur`, `scalarCurvature_of_einstein`) | the curvature of a metric | used |
| `Dec24/GravityLaw/Covariance` | Einstein's tensor does not depend on the coordinates | the converse of the question |
| `Dec30/WaysJoins/LightEinstein`, `Dec30/ThesisDirac/WaysEinstein` | Einstein from light, or from 24 ways, and a kept load | Ricci is put in by hand there |
| `Jan01/LeadJoins/Across` (`across_iff`) | Einstein as the plane across | joined: `flux_across` |
| `Dec27/CMTorus/HodgeFFT` (`fft`) | first fundamental theorem for SL₂ on an exterior algebra | other group, other space |
| `.lake/ym_gap/YM/Next/MAXWELL/Simple` (`invariant_two`) | invariant forms of a gauge algebra | other group |

Not found: that Ricci and the scalar are the only linear covariants of the curvature, in any form.

## Proved (all built, standard axioms)
- `planes_make_all`: `12 R = Σ R_abcd G_abcd`, every curvature from four directions.
- `two_numbers`: `n ≥ 3`, any signs. A linear law kept by *enough* turns is `α Ric + β R g`. Enough: for any two directions a half-turn that reverses just one of them, and one slanted turn in their plane. The turns by 3, 4, 5 do, so finitely many.
- `enough_special` (determinant one, `n ≥ 3`), `enough_lorentz` (sign of time kept, `n ≥ 4`), `law_kept` (both numbers are there).
- `covariant_three_numbers`: a law that does not depend on the coordinates and is linear in the curvature is `α Ric + β R g + λ g`, one triple for all metrics of a signature; `three_numbers_covariant` is the converse.
- `empty_is_einstein`: then zero law ⟺ `Ric = c g` on every space-time, if the law is not always a multiple of `g` and its trace is not constant.
- `what_keeping_adds`: `∇·E = (α/2 + β) ∂R`.
- `form_affine`, `flux_einstein`, `natural_einstein`, `natural_empty`: four dimensions, **no linearity asked**. A law that is a form and turns with the frame is `α (Ric − ½ R g) + λ g`.
- `bend`, `bend_form`, `bend_turns`, `bend_reads`, `bend_empty`: such a law exists.
- `flux_across`: the join with `across_iff`.

## The two roads
Both end at Ricci, the scalar and the metric, and neither asks for symmetric indices or a kept load.
- Turns and linear: every dimension from three. Linearity has to be put in: Lovelock's second tensor turns with the frame too and is not linear (`second_vacuum` shows a second empty space from five on). `β` stays free; a kept load fixes it, unless the scalar curvature has no slope.
- Turns and a form: four dimensions. Linearity comes out, because three directions have room for one curvature. `β = −α/2` also comes out: a bent plane has no flux across itself (`reads_own`).

## Triviality check
The hypotheses do not name Ricci or any coefficient. `bend` satisfies all of them. `law_kept` and `three_numbers_covariant` show that no number can be dropped on the linear road.

## What it is not
- The result for linear laws is classical (Weyl, Cartan; Lovelock for the next step).
- Torsion is zero throughout; the outside version also finds zero torsion from a second row.
- `IsForm` is asked for degenerate frames too, as in the outside version.
- In two dimensions determinant one is not enough (the area form times `R` turns too): said here, not proved.

## From outside
`Physics/Cartan` (github.com/emad-ii/physics): the question, and restriction to fewer directions in place of a formula. The proofs here are different: no complex frames, no polynomials.

## Left
A form in `n` dimensions should be a sum of `Resp` of orders up to `(n−1)/2`, which would put `only_four_all` on the same footing. Torsion. **Both done in `Jan01/TorsionForms/`** (`form_resp`, `only_four_lorentz`, `cartan_empty`).
