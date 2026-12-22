import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2Moments
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.Basic

/-!
# Haar-native junction lemma (`YMCentre/Toy2D/HaarJunction.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §2.4.

On the repo's `StatementsV3.sunHaar 2` (`Statements.lean:165`), with NO Weyl integration formula:
* `chiK k U = U_k(½ Re tr U)` (Chebyshev `U`, Mathlib `Polynomial.Chebyshev.U`): the character of
  doubled spin `k`, `d_k = k + 1`; `halfReTr` is AG's `Compactified/Basic.lean:27`.
* `plaqWeight β U = exp(β · ½ Re tr U)` is the Wilson plaquette weight `exp(−β(1 − ½ Re tr U))`
  up to the constant `e^{−β}`, which cancels in every normalized expectation.
* `kappa β k = E_ν[χ_k]/d_k` for the one-plaquette measure `ν ∝ plaqWeight β · Haar`.
* `kappa_two_lt_one` — **junction lemma** `κ₂ < 1` for every real `β`: `(3 − χ₂) w = 4(1 − x²) w ≥ 0`
  (`|x| ≤ 1`, `ConcreteHaarSU2.lean:149`) and `= 4 > 0` at `jSU2` (trace 0); Haar is open-positive.
* `integral_conj_invariant` — Haar conjugation invariance (left + right invariance).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory
open YMCentre.Compactified (halfReTr)

/-- `SU(2)` character of doubled spin `k`: `χ_k(U) = U_k(½ Re tr U)`. -/
def chiK (k : ℕ) (U : SUN 2) : ℝ := (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (halfReTr U)

/-- Wilson plaquette weight modulo the constant `e^{-β}`. -/
def plaqWeight (β : ℝ) (U : SUN 2) : ℝ := Real.exp (β * halfReTr U)

/-- One-plaquette normalization `Z_β = ∫ plaqWeight β dHaar`. -/
def Zβ (β : ℝ) : ℝ := ∫ U, plaqWeight β U ∂(sunHaar 2)

/-- `κ_k = E_ν[χ_k]/d_k`. -/
def kappa (β : ℝ) (k : ℕ) : ℝ :=
  (∫ U, plaqWeight β U * chiK k U ∂(sunHaar 2)) / (((k : ℝ) + 1) * Zβ β)

theorem continuous_halfReTr : Continuous halfReTr :=
  (Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)).div_const 2

theorem continuous_chiK (k : ℕ) : Continuous (chiK k) :=
  (Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous.comp continuous_halfReTr

theorem continuous_plaqWeight (β : ℝ) : Continuous (plaqWeight β) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_halfReTr)

theorem abs_halfReTr_le (U : SUN 2) : |halfReTr U| ≤ 1 := by
  have h := YMIRBasin.ConcreteHaar.abs_re_trace_le_two U
  rw [halfReTr, abs_div, abs_two]
  linarith

theorem halfReTr_conj (g U : SUN 2) : halfReTr (g * U * g⁻¹) = halfReTr U := by
  rw [halfReTr, halfReTr, trace_conj_SUN]

/-- `Re tr U⁻¹ = Re tr U` (same proof as `re_trace_inv_SUN`, `Reflection/Symmetry.lean:165`). -/
theorem halfReTr_inv (U : SUN 2) : halfReTr U⁻¹ = halfReTr U := by
  rw [halfReTr, halfReTr]
  congr 1

theorem halfReTr_jSU2 : halfReTr YMIRBasin.ConcreteHaar.jSU2 = 0 := by
  simp [halfReTr, Matrix.trace_fin_two]

theorem chiK_zero (U : SUN 2) : chiK 0 U = 1 := by simp [chiK]

theorem chiK_two (U : SUN 2) : chiK 2 U = 4 * halfReTr U ^ 2 - 1 := by
  simp [chiK, Polynomial.Chebyshev.U_two]

theorem plaqWeight_pos (β : ℝ) (U : SUN 2) : 0 < plaqWeight β U := Real.exp_pos _

theorem plaqWeight_conj (β : ℝ) (g U : SUN 2) : plaqWeight β (g * U * g⁻¹) = plaqWeight β U := by
  rw [plaqWeight, plaqWeight, halfReTr_conj]

theorem plaqWeight_inv (β : ℝ) (U : SUN 2) : plaqWeight β U⁻¹ = plaqWeight β U := by
  rw [plaqWeight, plaqWeight, halfReTr_inv]

theorem chiK_conj (k : ℕ) (g U : SUN 2) : chiK k (g * U * g⁻¹) = chiK k U := by
  rw [chiK, chiK, halfReTr_conj]

theorem integrable_sunHaar {f : SUN 2 → ℝ} (hf : Continuous f) : Integrable f (sunHaar 2) :=
  YMIRBasin.ConcreteHaar.integrable_of_continuous hf

theorem Zβ_pos (β : ℝ) : 0 < Zβ β :=
  (continuous_plaqWeight β).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun U => (plaqWeight_pos β U).le)
    (x := 1) (plaqWeight_pos β 1).ne'

theorem kappa_zero (β : ℝ) : kappa β 0 = 1 := by
  rw [kappa]
  simp only [chiK_zero, mul_one, Nat.cast_zero, zero_add, one_mul]
  exact div_self (Zβ_pos β).ne'

/-- **Junction lemma (Haar-native).** `κ₂ < 1` for every real `β`. -/
theorem kappa_two_lt_one (β : ℝ) : kappa β 2 < 1 := by
  have hZ := Zβ_pos β
  set F : SUN 2 → ℝ := fun U => plaqWeight β U * (3 - chiK 2 U) with hF
  have hFc : Continuous F :=
    (continuous_plaqWeight β).mul (continuous_const.sub (continuous_chiK 2))
  have hF0 : 0 ≤ F := by
    intro U
    have h : halfReTr U ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (abs_halfReTr_le U)
    simp only [hF, chiK_two, Pi.zero_apply]
    exact mul_nonneg (plaqWeight_pos β U).le (by linarith)
  have hFx : F YMIRBasin.ConcreteHaar.jSU2 ≠ 0 := by
    simp only [hF, chiK_two, halfReTr_jSU2]
    exact mul_ne_zero (plaqWeight_pos β _).ne' (by norm_num)
  have hpos : 0 < ∫ U, F U ∂(sunHaar 2) :=
    hFc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace F)
      hF0 hFx
  have hsplit : ∫ U, F U ∂(sunHaar 2) =
      3 * Zβ β - ∫ U, plaqWeight β U * chiK 2 U ∂(sunHaar 2) := by
    simp only [hF, mul_sub]
    rw [integral_sub (integrable_sunHaar (f := fun U => plaqWeight β U * 3)
        ((continuous_plaqWeight β).mul continuous_const))
      (integrable_sunHaar (f := fun U => plaqWeight β U * chiK 2 U)
        ((continuous_plaqWeight β).mul (continuous_chiK 2))), integral_mul_const, Zβ]
    ring
  rw [kappa, div_lt_one (by positivity)]
  push_cast
  linarith

/-- Haar conjugation invariance on `SU(2)`. -/
theorem integral_conj_invariant (f : SUN 2 → ℝ) (g : SUN 2) :
    ∫ U, f (g * U * g⁻¹) ∂(sunHaar 2) = ∫ U, f U ∂(sunHaar 2) :=
  (integral_mul_left_eq_self (μ := sunHaar 2) (fun V => f (V * g⁻¹)) g).trans
    (integral_mul_right_eq_self (μ := sunHaar 2) f g⁻¹)

end YMCentre.Toy2D
