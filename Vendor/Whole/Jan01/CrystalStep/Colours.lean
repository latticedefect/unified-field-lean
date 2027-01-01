import Vendor.Whole.Jan01.CrystalStep.Flux
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The eight colours as four complex numbers, and the three relative links

* `io ξ = ∑ (ξ_c g_c − ξ̄_c g_c*)`, `g_c` the gluons `C, S, CS, CS²`. **`io_pr`**: every skew matrix without trace is one of these; **`nsq_io`**: its size is `6 ∑ |ξ_c|²`.
* `Ar i = W₀⁻¹ W_i`: the links of the flux seen from the first one. **`Ar_io`**: each multiplies the colour `c` by a cube root of unity `al i c`. `Ar_comm`: two of them commute up to a number `cf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open Matrix StatementsV3 RH.ColourLattice RH.WallFlux RH.HeckeGauge
open scoped ComplexConjugate

/-- Matrices as functions, which carry a norm. -/
abbrev FF := Fin 3 → Fin 3 → ℂ
/-- The four complex numbers of a gluon. -/
abbrev Col := Fin 4 → ℂ

theorem om_conj : conj om = om ^ 2 := om_star
theorem om_ne : om ≠ 0 := centreSU3_ne_zero

/-- The gluon field with the colours `ξ`. -/
def ioF (ξ : Col) : FF := ![![ξ 0 - conj (ξ 0), ξ 3 - conj (ξ 1) - om ^ 2 * conj (ξ 2), ξ 1 + ξ 2 - om * conj (ξ 3)],
  ![-conj (ξ 3) + ξ 1 + om * ξ 2, om * ξ 0 - om ^ 2 * conj (ξ 0), om * ξ 3 - conj (ξ 1) - om * conj (ξ 2)],
  ![-conj (ξ 1) - conj (ξ 2) + om ^ 2 * ξ 3, -om ^ 2 * conj (ξ 3) + ξ 1 + om ^ 2 * ξ 2, om ^ 2 * ξ 0 - om * conj (ξ 0)]]

/-- The colours of a matrix. -/
def prF (M : FF) : Col := ![(M 0 0 + om ^ 2 * M 1 1 + om * M 2 2) / 3, (M 0 2 + M 1 0 + M 2 1) / 3, (M 0 2 + om ^ 2 * M 1 0 + om * M 2 1) / 3, (M 0 1 + om ^ 2 * M 1 2 + om * M 2 0) / 3]

theorem conj_rsmul (r : ℝ) (z : ℂ) : conj (r • z) = r • conj z := by rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

def io : Col →L[ℝ] FF := LinearMap.toContinuousLinearMap
  { toFun := ioF
    map_add' := fun x y => by
      funext i j; fin_cases i <;> fin_cases j <;> simp only [ioF, Pi.add_apply, map_add, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring
    map_smul' := fun r x => by
      funext i j; fin_cases i <;> fin_cases j <;> simp only [ioF, Pi.smul_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal] <;> ring }

def pr : FF →L[ℝ] Col := LinearMap.toContinuousLinearMap
  { toFun := prF
    map_add' := fun x y => by
      funext i; fin_cases i <;> simp only [prF, Pi.add_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> ring
    map_smul' := fun r x => by
      funext i; fin_cases i <;> simp only [prF, Pi.smul_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, RingHom.id_apply, Complex.real_smul] <;> ring }

theorem io_apply (ξ : Col) : io ξ = ioF ξ := rfl
theorem pr_apply (M : FF) : pr M = prF M := rfl

/-- **Every skew matrix without trace is a gluon field.** -/
theorem io_pr {M : FF} (h1 : ∀ i j, M i j = -conj (M j i)) (h2 : M 0 0 + M 1 1 + M 2 2 = 0) : io (pr M) = M := by
  have hs := om_sum
  have hc := om_conj
  have c : ∀ i j, conj (M i j) = -M j i := fun i j => by rw [h1 j i, neg_neg]
  have c2 : conj (om ^ 2) = om := by rw [map_pow, hc]; linear_combination om * om_cube
  have c3 : conj (3 : ℂ) = 3 := Complex.conj_ofNat 3
  rw [io_apply, pr_apply]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ioF, prF, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, map_div₀, map_add, map_mul, c, hc, c2, c3] <;> grind

theorem pr_io (ξ : Col) : pr (io ξ) = ξ := by
  have hs := om_sum
  rw [io_apply, pr_apply]
  funext i
  fin_cases i <;> simp only [ioF, prF, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> grind

theorem io_inj : Function.Injective io := fun x y h => by rw [← pr_io x, h, pr_io]

/-- The size of a matrix. -/
def nsq (M : FF) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

theorem nsq_c (M : FF) : (nsq M : ℂ) = ∑ i, ∑ j, M i j * conj (M i j) := by
  unfold nsq; push_cast
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- **The size of a gluon field is six times that of its colours.** -/
theorem nsq_io (ξ : Col) : nsq (io ξ) = 6 * ∑ c, ‖ξ c‖ ^ 2 := by
  have hs := om_sum
  have hc := om_conj
  have h : (nsq (io ξ) : ℂ) = ((6 * ∑ c, ‖ξ c‖ ^ 2 : ℝ) : ℂ) := by
    have e : ((6 * ∑ c, ‖ξ c‖ ^ 2 : ℝ) : ℂ) = 6 * ∑ c, ξ c * conj (ξ c) := by
      push_cast; congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [nsq_c, e, io_apply, Fin.sum_univ_four]
    simp only [Fin.sum_univ_three, ioF, Matrix.cons_val, map_add, map_sub, map_neg, map_mul, map_pow, Complex.conj_conj, hc]
    grind
  exact_mod_cast h

/-! ## The relative links -/

/-- `W₀⁻¹ W_i`. -/
def Ar (i : Fin 4) : SUN 3 := (W 0)⁻¹ * W i

/-- What each does to the four colours. -/
def al : Fin 4 → Col := ![![1, 1, 1, 1], ![1, om, om, om ^ 2], ![om ^ 2, om ^ 2, om, 1], ![om, om ^ 2, 1, om ^ 2]]

/-- The matrix of a relative link, written out. -/
theorem Ar_coe (i : Fin 4) : ((Ar i : SUN 3) : M3) = (![!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![1, 0, 0; 0, om, 0; 0, 0, om ^ 2], !![0, 0, 1; om ^ 2, 0, 0; 0, om, 0], !![0, 1, 0; 0, 0, om ^ 2; om, 0, 0]] : Fin 4 → M3) i := by
  have h3 := om_cube
  have e : ((Ar i : SUN 3) : M3) = clockᴴ * Wm i := rfl
  have h4 : om ^ 2 * om ^ 2 = om := by linear_combination om * h3
  have h5 : om * om ^ 2 = 1 := by linear_combination h3
  have h6 : om ^ 2 * om = 1 := by linear_combination h3
  rw [e, clock_star]
  have w := Wm_eq
  fin_cases i <;> ext a b
  · show (!![1, 0, 0; 0, om ^ 2, 0; 0, 0, om] * Wm 0) a b = _
    rw [w.1, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [clock, h5, h6]
  · show (!![1, 0, 0; 0, om ^ 2, 0; 0, 0, om] * Wm 1) a b = _
    rw [w.2.1, clock_star, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [h4, pow_two] <;> linear_combination om * h3
  · show (!![1, 0, 0; 0, om ^ 2, 0; 0, 0, om] * Wm 2) a b = _
    rw [w.2.2.1, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [shift]
  · show (!![1, 0, 0; 0, om ^ 2, 0; 0, 0, om] * Wm 3) a b = _
    rw [w.2.2.2, shift_star, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp

/-- **A relative link multiplies each colour by a cube root of unity.** -/
theorem Ar_io (i : Fin 4) (ξ : Col) : ((Ar i : SUN 3) : M3) * Matrix.of (io ξ) * ((Ar i : SUN 3) : M3)ᴴ = Matrix.of (io fun c => al i c * ξ c) := by
  have hs := om_sum
  have hc := om_conj
  rw [Ar_coe, io_apply, io_apply]
  ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Complex.star_def, Matrix.of_apply]
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [ioF, al, hc] <;> grind

/-- The number by which two relative links fail to commute. -/
def cf : Fin 4 → Fin 4 → ℂ := ![![1, 1, 1, 1], ![1, 1, om ^ 2, om], ![1, om, 1, om], ![1, om ^ 2, om ^ 2, 1]]

/-- **Two relative links commute up to a number.** -/
theorem Ar_comm (i j : Fin 4) : cf i j • (((Ar i : SUN 3) : M3) * ((Ar j : SUN 3) : M3)) = ((Ar j : SUN 3) : M3) * ((Ar i : SUN 3) : M3) := by
  have h3 := om_cube
  rw [Ar_coe, Ar_coe]
  ext a b
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [cf] <;> grind

end RH.CrystalStep
