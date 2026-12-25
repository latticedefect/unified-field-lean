import Vendor.Whole.Dec25.RootIILimit.PlanckLattice
import Vendor.Whole.Nov17.ThesisFinalX16RiemannHypothesis.RHClose.EisensteinFrickeDoor
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# The heat and the entropy of the circle exactly: Cardy's formula is the flip `y ↦ 1/y`

The circle of length `L` with waves of speed `e^{−τ}` at the temperature `T` depends on one number, `y = e^{−τ}/(L T)`: the frequencies over the temperature are `2π y k`. `kos y = ∑ k/(e^{2πyk} − 1)`,
`zed y = ∑ −log (1 − e^{−2πyk})`, over `k ≥ 1`.

* `kos_eq_E2`: `E₂(iy) = 1 − 24 kos y`. **`kos_flip`**: `kos y = 1/24 − 1/(4πy) + 1/(24y²) − kos (1/y)/y²`, from the transformation of `E₂` under `z ↦ −1/z`.
* `zed_eq_eta`: `|η(iy)| = e^{−πy/12 − zed y}`. **`zed_flip`**: `2 zed y = π/(6y) + log y − πy/6 + 2 zed (1/y)`, from the transformation of `η`.
* **`contHeat_flip`**: the heat of the circle is `(π/6) L T² e^τ − T + (π/6) e^{−τ}/L − (4π T/y) kos (1/y)`.
* **`contEnt_flip`**: its entropy is `(π/3) L T e^τ + log y − 1 + (2 zed (1/y) − (4π/y) kos (1/y))`.

So the extensive values of `PlanckLattice.lean` are the images of the lowest state under the flip: `1/24` of `E₂` and of `η`. The next terms, `−T` and `log y − 1`, belong to the mode `k = 0`, which is
left out; `(π/6) e^{−τ}/L` is minus the finite part of the lowest energy of the circle (a reading, not proved here); the rest are sums of `e^{−2πk/y}`.

**Triviality.** These are the classical transformations of `E₂` and `log η` (Mathlib), read on the imaginary axis; the new part is that the thermal sums of the lattice's limit are these functions.

Used by name: `RHClose.EisensteinFricke.E2_S` (`Vendor/Whole/Nov17/ThesisFinalX16RiemannHypothesis/RHClose/EisensteinFrickeDoor.lean`), Mathlib's `E2_eq_tsum_cexp`, `tsum_pow_div_one_sub_eq_tsum_sigma`,
`ModularForm.eta_comp_eq_csqrt_I_inv`; `PlanckLattice.lean`. New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Planck

open Set Filter Topology MeasureTheory RH.GravityLaw.RootIILimit.Heat RH.GravityLaw.RootIILimit.Free
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma

/-- `∑_{k ≥ 1} k/(e^{2πyk} − 1)`. -/
def kos (y : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * bose (2 * Real.pi * y * ((k : ℝ) + 1))

/-- `∑_{k ≥ 1} −log (1 − e^{−2πyk})`: the logarithm of the partition function of the modes that move one way. -/
def zed (y : ℝ) : ℝ := ∑' k : ℕ, logZ (2 * Real.pi * y * ((k : ℝ) + 1))

/-- The point `iy`. -/
def axis (y : ℝ) (hy : 0 < y) : ℍ := ⟨Complex.I * y, by simpa using hy⟩

theorem coe_axis (y : ℝ) (hy : 0 < y) : ((axis y hy : ℍ) : ℂ) = Complex.I * y := rfl

theorem axis_S (y : ℝ) (hy : 0 < y) : ModularGroup.S • axis y hy = axis (1 / y) (one_div_pos.2 hy) := by
  ext1
  rw [UpperHalfPlane.modular_S_smul]
  change (-(Complex.I * (y : ℂ)))⁻¹ = Complex.I * ((1 / y : ℝ) : ℂ)
  have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  rw [inv_neg, mul_inv, Complex.inv_I]
  ring

/-! ## 1. The heat -/

/-- **`E₂` on the imaginary axis is the thermal heat of the modes `k ≥ 1`.** -/
theorem kos_eq_E2 {y : ℝ} (hy : 0 < y) : EisensteinSeries.E2 (axis y hy) = ((1 - 24 * kos y : ℝ) : ℂ) := by
  set r : ℝ := Real.exp (-(2 * Real.pi * y)) with hr
  have h1 : r < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos (mul_pos two_pos Real.pi_pos) hy; linarith)
  have h0 : 0 < r := Real.exp_pos _
  have e1 : Complex.exp (2 * Real.pi * Complex.I * (axis y hy : ℍ)) = (r : ℂ) := by
    rw [coe_axis, hr, Complex.ofReal_exp]; congr 1; push_cast
    linear_combination (2 * Real.pi * y : ℂ) * Complex.I_mul_I
  have h2 := tsum_pow_div_one_sub_eq_tsum_sigma (𝕜 := ℂ) (r := (r : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg h0.le]) 1
  rw [EisensteinSeries.E2_eq_tsum_cexp, e1, ← h2, tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℂ) ^ 1 * (r : ℂ) ^ n / (1 - (r : ℂ) ^ n)), kos]
  push_cast
  congr 2
  refine tsum_congr fun k => ?_
  have hk : 0 < 2 * Real.pi * y * ((k : ℝ) + 1) := by have := Real.pi_pos; positivity
  have e2 : bose (2 * Real.pi * y * ((k : ℝ) + 1)) = r ^ (k + 1) / (1 - r ^ (k + 1)) := by
    have e3 : r ^ (k + 1) = Real.exp (-(2 * Real.pi * y * ((k : ℝ) + 1))) := by rw [hr, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : 1 + bose (2 * Real.pi * y * ((k : ℝ) + 1)) ≠ 0 := by have := bose_pos hk; positivity
    rw [e3, div_eq_mul_inv, ← one_add_bose hk, ← bose_ratio hk, div_mul_cancel₀ _ h3]
  rw [e2]
  push_cast
  ring

/-- **The flip of the heat.** -/
theorem kos_flip {y : ℝ} (hy : 0 < y) : kos y = 1 / 24 - 1 / (4 * Real.pi * y) + 1 / (24 * y ^ 2) - kos (1 / y) / y ^ 2 := by
  have h := RHClose.EisensteinFricke.E2_S (axis y hy)
  rw [axis_S, kos_eq_E2 (one_div_pos.2 hy), kos_eq_E2 hy, coe_axis, riemannZeta_two] at h
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e : (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6))) * (2 * Real.pi * Complex.I * (Complex.I * y)) = ((-(6 * y / Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination (y : ℂ) * Complex.I_sq
  rw [e, mul_pow, Complex.I_sq] at h
  have h' : 1 - 24 * kos (1 / y) = -1 * y ^ 2 * (1 - 24 * kos y) - -(6 * y / Real.pi) := by exact_mod_cast h
  have hp := Real.pi_pos.ne'
  have hy' := hy.ne'
  field_simp
  field_simp at h'
  linear_combination (-4 : ℝ) * h'

/-! ## 2. The partition function -/

theorem nice_logZ_summable {h : ℝ} (hh : 0 < h) : Summable fun k : ℕ => logZ (h * ((k : ℝ) + 1)) := by
  refine ((mesh_summable nice_entF hh).sub (mesh_summable nice_heatF hh)).congr fun k => ?_
  rw [entF_eq (show 0 < h * ((k : ℝ) + 1) by positivity)]; ring

/-- **`|η(iy)| = e^{−πy/12 − zed y}`.** -/
theorem zed_eq_eta {y : ℝ} (hy : 0 < y) : ‖ModularForm.eta (Complex.I * y)‖ = Real.exp (-(Real.pi * y / 12) - zed y) := by
  have hh : 0 < 2 * Real.pi * y := by have := Real.pi_pos; positivity
  have hpos : ∀ k : ℕ, 0 < 1 - Real.exp (-(2 * Real.pi * y * ((k : ℝ) + 1))) := fun k => one_sub_pos (by positivity)
  have hs : HasSum (fun k : ℕ => Real.log (1 - Real.exp (-(2 * Real.pi * y * ((k : ℝ) + 1))))) (-zed y) := by
    refine (nice_logZ_summable hh).hasSum.neg.congr_fun fun k => ?_
    rw [logZ, neg_neg]
  have hp := (Real.hasProd_of_hasSum_log hpos hs).map Complex.ofRealHom Complex.continuous_ofReal
  have e : ∀ k : ℕ, 1 - ModularForm.eta_q k (Complex.I * y) = Complex.ofRealHom (1 - Real.exp (-(2 * Real.pi * y * ((k : ℝ) + 1)))) := fun k => by
    rw [ModularForm.eta_q_eq_cexp, Complex.ofRealHom_eq_coe]
    push_cast
    congr 2
    linear_combination (2 * Real.pi * y * ((k : ℂ) + 1)) * Complex.I_mul_I
  have e2 : ∏' k : ℕ, (1 - ModularForm.eta_q k (Complex.I * y)) = ((Real.exp (-zed y) : ℝ) : ℂ) := by
    simp_rw [e]; exact hp.tprod_eq
  have e3 : Function.Periodic.qParam 24 (Complex.I * y) = ((Real.exp (-(Real.pi * y / 12)) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, Complex.ofReal_exp]
    congr 1; push_cast
    linear_combination (2 * Real.pi * y / 24 : ℂ) * Complex.I_mul_I
  rw [ModularForm.eta, e2, e3, ← Complex.ofReal_mul, Complex.norm_real, ← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le]
  congr 1

/-- **The flip of the partition function.** -/
theorem zed_flip {y : ℝ} (hy : 0 < y) : 2 * zed y = Real.pi / (6 * y) + Real.log y - Real.pi * y / 6 + 2 * zed (1 / y) := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv (show Complex.I * y ∈ upperHalfPlaneSet from (axis y hy).im_pos)
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have e : -1 / (Complex.I * (y : ℂ)) = Complex.I * ((1 / y : ℝ) : ℂ) := by
    push_cast
    rw [div_mul_eq_div_div, Complex.div_I]; ring
  simp only [Function.comp, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  rw [e] at h
  have h2 := congrArg norm h
  rw [norm_mul, norm_mul, norm_inv, zed_eq_eta hy, zed_eq_eta (one_div_pos.2 hy)] at h2
  have n : ∀ z : ℂ, z ≠ 0 → ‖Complex.sqrt z‖ = √‖z‖ := fun z hz => by
    have k : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
      rw [← norm_pow, Complex.sqrt]; congr 1; exact_mod_cast Complex.cpow_nat_inv_pow z two_ne_zero
    rw [← k, Real.sqrt_sq (norm_nonneg _)]
  rw [n _ Complex.I_ne_zero, n _ (mul_ne_zero Complex.I_ne_zero hy'), norm_mul, Complex.norm_I, one_mul, Real.sqrt_one, inv_one, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hy.le] at h2
  have h3 := congrArg Real.log h2
  rw [Real.log_mul (Real.sqrt_pos.2 hy).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, Real.log_sqrt hy.le] at h3
  have e4 : Real.pi / (6 * y) = 2 * (Real.pi * (1 / y) / 12) := by field_simp; ring
  rw [e4]
  linear_combination 2 * h3

/-! ## 3. The circle -/

/-- The one number on which the heat over the temperature, and the entropy, depend. -/
def modY (L τ T : ℝ) : ℝ := Real.exp (-τ) / (L * T)

theorem contW_modY {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (τ : ℝ) (k : ℕ) : contW L τ k / T = 2 * Real.pi * modY L τ T * ((k : ℝ) + 1) := by
  rw [contW, modY]; field_simp

theorem contHeat_kos {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (τ : ℝ) : contHeat L τ T = 4 * Real.pi * T * modY L τ T * kos (modY L τ T) := by
  rw [contHeat, kos, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : contW L τ k = T * (2 * Real.pi * modY L τ T * ((k : ℝ) + 1)) := by rw [← contW_modY hL hT]; field_simp
  rw [contW_modY hL hT, e]; ring

theorem contEnt_kos {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (τ : ℝ) : contEnt L τ T = 4 * Real.pi * modY L τ T * kos (modY L τ T) + 2 * zed (modY L τ T) := by
  have hy : 0 < modY L τ T := by unfold modY; positivity
  have hh : 0 < 2 * Real.pi * modY L τ T := by have := Real.pi_pos; positivity
  have e : ∀ k : ℕ, entr (bose (contW L τ k / T)) = heatF (2 * Real.pi * modY L τ T * ((k : ℝ) + 1)) + logZ (2 * Real.pi * modY L τ T * ((k : ℝ) + 1)) := fun k => by
    rw [contW_modY hL hT]; exact entF_eq (by positivity)
  rw [contEnt]
  simp_rw [e]
  rw [(mesh_summable nice_heatF hh).tsum_add (nice_logZ_summable hh), zed, mul_add, kos]
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun k => by rw [heatF]; ring

/-- **The heat of the circle, exactly**: the extensive term, `−T` for the mode that is left out, the term of the lowest energy, and the flipped sum. -/
theorem contHeat_flip {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (τ : ℝ) :
    contHeat L τ T = L * (Real.pi / 6 * T ^ 2 / Real.exp (-τ)) - T + Real.pi / 6 * Real.exp (-τ) / L - 4 * Real.pi * T / modY L τ T * kos (1 / modY L τ T) := by
  have hy : 0 < modY L τ T := by unfold modY; positivity
  have hp := Real.pi_pos.ne'
  have e1 : L * (Real.pi / 6 * T ^ 2 / Real.exp (-τ)) = Real.pi * T / (6 * modY L τ T) := by
    have := (Real.exp_pos (-τ)).ne'
    rw [modY]; field_simp
  have e2 : Real.pi / 6 * Real.exp (-τ) / L = Real.pi * T * modY L τ T / 6 := by rw [modY]; field_simp
  rw [e1, e2, contHeat_kos hL hT, kos_flip hy]
  have := hy.ne'
  generalize kos (1 / modY L τ T) = c
  field_simp
  ring

/-- **The entropy of the circle, exactly**: Cardy's term, the mode that is left out, and the flipped sums. -/
theorem contEnt_flip {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (τ : ℝ) :
    contEnt L τ T = L * (Real.pi / 3 * T / Real.exp (-τ)) + Real.log (modY L τ T) - 1 + (2 * zed (1 / modY L τ T) - 4 * Real.pi / modY L τ T * kos (1 / modY L τ T)) := by
  have hy : 0 < modY L τ T := by unfold modY; positivity
  have hp := Real.pi_pos.ne'
  have e1 : L * (Real.pi / 3 * T / Real.exp (-τ)) = Real.pi / (3 * modY L τ T) := by
    have := (Real.exp_pos (-τ)).ne'
    rw [modY]; field_simp
  rw [e1, contEnt_kos hL hT, kos_flip hy, zed_flip hy]
  have := hy.ne'
  generalize kos (1 / modY L τ T) = c
  generalize zed (1 / modY L τ T) = d
  field_simp
  ring

end RH.GravityLaw.RootIILimit.Planck

#print axioms RH.GravityLaw.RootIILimit.Planck.kos_eq_E2
#print axioms RH.GravityLaw.RootIILimit.Planck.kos_flip
#print axioms RH.GravityLaw.RootIILimit.Planck.zed_flip
#print axioms RH.GravityLaw.RootIILimit.Planck.contHeat_flip
#print axioms RH.GravityLaw.RootIILimit.Planck.contEnt_flip
