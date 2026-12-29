import Vendor.Whole.Dec29.SU3Floor.Floor
import Vendor.Whole.Dec29.GapStrip.Lattice

/-!
# No zeros of the `SU(3)` partition function near the real couplings below `2/27`

`RH.GapStrip.strip_sites` proves the strip for every `SU(N)` when `d k |Re z| < 1`, `d = 6` plaquettes through a link and `k = 3`
other links in a plaquette, for plaquette functions with `|f| ≤ 1`: that is `|Re z| < 1/18`. On `SU(3)` the plaquette function
`Re tr/3` lies in `[−1/2, 1]` (`RH.SU3Floor.re_trace_ge`), so after centring at `1/4` it lies in `[−3/4, 3/4]`, and the
partition function at `z` is a non-vanishing factor times the partition function of `(4/3)(Re tr/3 − 1/4)` at `3z/4`.

* **`trC`**, **`sys_trC`**: the centred plaquette function, in `[−1, 1]`.
* **`ZZ_trC`**: `ZZ z (Re tr/3) = e^{z |P|/4} ZZ (3z/4) trC`.
* **`strip_su3`**: for every `B < 2/27` one width `δ > 0` such that the Wilson `SU(3)` partition function has no zero at
  `|Re z| ≤ B`, `|Im z| ≤ δ`, for every finite set of sites and every four injective shifts.
* **`noZeros_su3`**: `RH.ZeroFree.NoZeros 3 (−B) B δ` for every `B < 2/27`, with no hypothesis.

**What moved.** The strip of `SU(3)` in the coupling, from `1/18 = 0.0556` to `2/27 = 0.0741`. The gap of `SU(3)` is proved
further, to `2/21` (`RH.SU3Floor.uniformGap_su3`); between `2/27` and `2/21` the gap is proved and the strip is not.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

noncomputable section

namespace RH.SU3Floor

open MeasureTheory StatementsV3 Set RH.TransferOperator RH.OneBox RH.ZeroFree RH.GapStrip

section sites

variable {X : Type} [Fintype X] [DecidableEq X] (sh : Fin 4 → X → X)

/-- **The centred `SU(3)` plaquette**, `(4/3)(Re tr/3 − 1/4)`. -/
def trC (p : X × Pl) (U : X × Fin 4 → SUN 3) : ℝ := 4 / 3 * (trS sh 3 p U - 1 / 4)

theorem trS_bounds (p : X × Pl) (U : X × Fin 4 → SUN 3) : -(1 / 2) ≤ trS sh 3 p U ∧ trS sh 3 p U ≤ 1 := by
  unfold trS
  have h1 := plaq_nonneg 3 (plaq4 sh (Function.curry U) p.1 p.2.1.1 p.2.1.2)
  have h2 := plaq_le_three_halves (plaq4 sh (Function.curry U) p.1 p.2.1.1 p.2.1.2)
  constructor <;> linarith

/-- **The centred plaquette is a system of `RH.GapStrip`**: continuous, in `[−1, 1]`, reading the links of its plaquette. -/
theorem sys_trC : Sys (lkS sh) Finset.univ (trC sh) where
  cont p := continuous_const.mul (((sys_trS (N := 3) sh).cont p).sub continuous_const)
  le p U := by
    obtain ⟨h1, h2⟩ := trS_bounds sh p U
    unfold trC
    rw [abs_le]; constructor <;> linarith
  dep p U V h := by
    unfold trC
    rw [(sys_trS (N := 3) sh).dep p h]

/-- **The partition function at `z` against the centred one at `3z/4`.** -/
theorem ZZ_trC (z : ℂ) : ZZ (sunHaar 3) z (trS sh 3) =
    Complex.exp (z * (Fintype.card (X × Pl) : ℂ) / 4) * ZZ (sunHaar 3) (((3 / 4 : ℝ) : ℂ) * z) (trC sh) := by
  unfold ZZ wt
  rw [← integral_const_mul]
  congr 1
  funext ω
  rw [← Complex.exp_add]
  congr 1
  unfold trC
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end sites

/-- **The strip of `SU(3)`.** One width for every volume, for every `B < 2/27`. -/
theorem strip_su3 {B : ℝ} (hB0 : 0 ≤ B) (hB : B < 2 / 27) : ∃ δ : ℝ, 0 < δ ∧ ∀ (X : Type) [Fintype X] (sh : Fin 4 → X → X),
    (∀ μ, Function.Injective (sh μ)) → ∀ z : ℂ, |z.re| ≤ B → |z.im| ≤ δ → siteZc 3 sh z ≠ 0 := by
  classical
  obtain ⟨θ, δ, h0, h1, hδ, h⟩ := width (d := 6) (k := 3) (B := 3 / 4 * B) (by positivity) (by push_cast; linarith)
  refine ⟨4 / 3 * δ, by positivity, fun X _ sh hsh z hz1 hz2 => ?_⟩
  have hw := h (((3 / 4 : ℝ) : ℂ) * z) (by rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith)
    (by rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith)
  have hne := no_zero (sunHaar 3) (card_through sh hsh) (card_lkS sh) h0 h1 hw (sys_trC sh)
  rw [siteZc_eq_ZZ, ZZ_trC]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.exp_ne_zero _) hne)

/-- **No zeros of the `SU(3)` boxes near the real couplings below `2/27`**, with no hypothesis. -/
theorem noZeros_su3 {B : ℝ} (hB0 : 0 ≤ B) (hB : B < 2 / 27) : ∃ δ : ℝ, 0 < δ ∧ NoZeros 3 (-B) B δ := by
  obtain ⟨δ, hδ, h⟩ := strip_su3 hB0 hB
  refine ⟨δ, hδ, ⟨0, fun a _ z z1 z2 z3 => ⟨?_, ?_⟩⟩⟩
  · exact h _ _ (boxSh_injective _ _ _ _) z (abs_le.2 ⟨z1, z2⟩) z3.le
  · exact h _ _ (boxSh_injective _ _ _ _) z (abs_le.2 ⟨z1, z2⟩) z3.le

end RH.SU3Floor

end

#print axioms RH.SU3Floor.strip_su3
#print axioms RH.SU3Floor.noZeros_su3
