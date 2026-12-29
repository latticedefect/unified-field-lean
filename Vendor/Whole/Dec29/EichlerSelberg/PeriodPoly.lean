import Vendor.Whole.Dec29.EichlerSelberg.EichlerInt
import Vendor.Whole.Dec18.TurokCmHartnollMp.EtaExpansion
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeTauWire

/-!
# `Δ` on the imaginary axis, and the period relation of its Eichler integral there

`g(t) = Δ(it)` (`gΔ`). Proved here:

* `gΔ_hasSum`: `g(t) = Σ τ(n) e^{−2πnt}`; `gΔ_im`: `g` is real (`τ(n) ∈ ℤ`, `RH.RamanujanBlock.tau_eq_tauZ`);
  `gΔ_inv`: `g(1/t) = t¹² g(t)` (Mathlib's `discriminant_S_invariant`); `gΔ_ne_zero`; `continuousOn_gΔ`;
  `integrableOn_gΔ_pow`: `g(t) tʲ` is integrable on `(0, ∞)` for every `j` (Mathlib's `CuspForm.isStrongFEPair`).
* **`eichlerΔ_I_mul`**: `Δ̃(iy) = −i ∫_y^∞ g(t)(t − y)¹⁰ dt` — the Mellin transform of `u ↦ g(y + u)` at `11`, term by
  term (Mathlib's `hasSum_mellin`).
* `integral_inv_Ioi`: `∫_{1/y}^∞ g(t)(t − 1/y)¹⁰ dt = y⁻¹⁰ ∫_0^y g(t)(t − y)¹⁰ dt` (`t ↦ 1/t` and `g(1/t) = t¹² g(t)`).
* **`period_I_mul`**: `Δ̃(iy) − (Δ̃|S)(iy) = −i ∫_0^∞ g(t)(t − y)¹⁰ dt`, the Eichler–Shimura relation on `iℝ₊`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Complex ModularForm Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real MatrixGroups Pointwise

/-- `Δ` on the imaginary axis: `g(t) = Δ(it)`. -/
def gΔ (t : ℝ) : ℂ := ModularForm.discriminant (ofComplex (I * t))

theorem im_I_mul_pos {t : ℝ} (ht : 0 < t) : 0 < (I * (t : ℂ)).im := by simpa using ht

theorem gΔ_eq {t : ℝ} (ht : 0 < t) : gΔ t = ModularForm.discriminant ⟨I * t, im_I_mul_pos ht⟩ := by
  unfold gΔ; rw [ofComplex_apply_of_im_pos (im_I_mul_pos ht)]

theorem qParam_I_mul_pow (t : ℝ) (n : ℕ) :
    Function.Periodic.qParam 1 (I * (t : ℂ)) ^ n = ((Real.exp (-(2 * π * n * t)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **The `q`-series on the imaginary axis**: `g(t) = Σ τ(n) e^{−2πnt}`. -/
theorem gΔ_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => aΔ n * ((Real.exp (-(2 * π * n * t)) : ℝ) : ℂ)) (gΔ t) := by
  have h := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL
    (⟨I * t, im_I_mul_pos ht⟩ : ℍ)
  rw [gΔ_eq ht]
  refine h.congr_fun fun n => ?_
  rw [← qParam_I_mul_pow t n]
  rfl

theorem aΔ_im (n : ℕ) : (aΔ n).im = 0 := by
  show (RH.HeckeTau.tau n).im = 0
  rw [← RH.HeckeTau.leech_tau_eq, RH.RamanujanBlock.tau_eq_tauZ]
  simp

/-- **`Δ(it)` is real.** -/
theorem gΔ_im {t : ℝ} (ht : 0 < t) : (gΔ t).im = 0 := by
  have h := Complex.hasSum_im (gΔ_hasSum ht)
  have h0 : (fun n : ℕ => (aΔ n * ((Real.exp (-(2 * π * n * t)) : ℝ) : ℂ)).im) = fun _ => 0 := by
    funext n; rw [Complex.mul_im, Complex.ofReal_im, aΔ_im n]; ring
  rw [h0] at h
  exact h.unique hasSum_zero

theorem gΔ_ofReal {t : ℝ} (ht : 0 < t) : (((gΔ t).re : ℝ) : ℂ) = gΔ t :=
  Complex.ext (by simp) (by simp [gΔ_im ht])

theorem gΔ_ne_zero {t : ℝ} (ht : 0 < t) : gΔ t ≠ 0 := by
  rw [gΔ_eq ht]; exact ModularForm.discriminant_ne_zero _

/-- **`Δ(i/t) = t¹² Δ(it)`.** -/
theorem gΔ_inv {x : ℝ} (hx : 0 < x) : gΔ x⁻¹ = (x : ℂ) ^ 12 * gΔ x := by
  have h := congrFun ModularForm.discriminant_S_invariant ⟨I * x, im_I_mul_pos hx⟩
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul] at h
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have e : (UpperHalfPlane.mk (-((⟨I * x, im_I_mul_pos hx⟩ : ℍ) : ℂ))⁻¹
      (⟨I * x, im_I_mul_pos hx⟩ : ℍ).im_inv_neg_coe_pos : ℍ) =
      ⟨I * ((x⁻¹ : ℝ) : ℂ), im_I_mul_pos (inv_pos.2 hx)⟩ := by
    ext
    push_cast
    field_simp
    rw [I_sq]
  rw [e] at h
  rw [ModularGroup.denom_S] at h
  rw [gΔ_eq (inv_pos.2 hx), gΔ_eq hx, ← h]
  have hI : (((⟨I * x, im_I_mul_pos hx⟩ : ℍ) : ℂ)) ^ (-12 : ℤ) = ((x : ℂ) ^ 12)⁻¹ := by
    show (I * (x : ℂ)) ^ (-12 : ℤ) = _
    rw [zpow_neg, zpow_ofNat, mul_pow, show (12 : ℕ) = 2 * 6 from rfl, pow_mul, I_sq]
    norm_num
  rw [hI]
  field_simp


theorem continuousOn_gΔ : ContinuousOn gΔ (Ioi 0) := by
  have hd : DifferentiableOn ℂ ((ModularForm.discriminant : ℍ → ℂ) ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.1 (ModularFormClass.holo CuspForm.discriminant)
  exact hd.continuousOn.comp (by fun_prop) (fun t ht => im_I_mul_pos ht)

/-- `Δ(it) tʲ` is integrable on `(0, ∞)`: the Mellin transform of a cusp form converges everywhere. -/
theorem integrableOn_gΔ_pow (j : ℕ) : IntegrableOn (fun t : ℝ => gΔ t * (t : ℂ) ^ j) (Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant).hasMellin
    ((j : ℂ) + 1)).1
  unfold MellinConvergent at h
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [ModularForm.weakFEPair_f, smul_eq_mul, add_sub_cancel_right, Complex.cpow_natCast]
  rw [mul_comm]; rfl

theorem exp_I_mul_pow (y : ℝ) (n : ℕ) :
    cexp (2 * π * I * (I * (y : ℂ))) ^ n = ((Real.exp (-(2 * π * n * y)) : ℝ) : ℂ) := by
  rw [← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **The Eichler integral on the imaginary axis**: `Δ̃(iy) = −i ∫_y^∞ Δ(it)(t − y)¹⁰ dt`. -/
theorem eichlerΔ_I_mul {y : ℝ} (hy : 0 < y) :
    eichlerΔ (I * y) = -I * ∫ t in Ioi y, gΔ t * ((t - y : ℝ) : ℂ) ^ 10 := by
  have hp : ∀ n : ℕ, (fun n : ℕ => aΔ n * ((Real.exp (-(2 * π * n * y)) : ℝ) : ℂ)) n = 0 ∨
      0 < (fun n : ℕ => 2 * π * (n : ℝ)) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · left; simp [aΔ_zero]
    · right; positivity
  have hs : (0 : ℝ) < (11 : ℂ).re := by norm_num
  have hF : ∀ u ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ => (fun n : ℕ => aΔ n * ((Real.exp (-(2 * π * n * y)) : ℝ) : ℂ)) n *
      ((Real.exp (-(fun n : ℕ => 2 * π * (n : ℝ)) n * u) : ℝ) : ℂ)) ((fun u => gΔ (y + u)) u) := by
    intro u hu
    have hu' : 0 < u := hu
    refine (gΔ_hasSum (by linarith : 0 < y + u)).congr_fun fun n => ?_
    simp only [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  have h_sum : Summable fun n : ℕ => ‖(fun n : ℕ => aΔ n * ((Real.exp (-(2 * π * n * y)) : ℝ) : ℂ)) n‖ /
      ((fun n : ℕ => 2 * π * (n : ℝ)) n) ^ ((11 : ℂ).re) := by
    have h11 : ((11 : ℂ).re) = ((11 : ℕ) : ℝ) := by norm_num
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_aΔ_div.mul_right (((2 * π) ^ 11)⁻¹))
    rw [h11, Real.rpow_natCast]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-(2 * π * n * y)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ 2 * π * n * y := by positivity
      linarith)
    calc ‖aΔ n‖ * Real.exp (-(2 * π * n * y)) / (2 * π * (n : ℝ)) ^ 11
        ≤ ‖aΔ n‖ * 1 / (2 * π * (n : ℝ)) ^ 11 := by gcongr
      _ = ‖aΔ n‖ * ((n : ℝ) ^ 11)⁻¹ * ((2 * π) ^ 11)⁻¹ := by rw [mul_pow]; ring
  have hM := hasSum_mellin hp hs hF h_sum
  have hE := (hasSum_eser (z := I * y) (by simp [hy.le])).mul_left KE
  have hval : eichlerΔ (I * y) = -I * mellin (fun u => gΔ (y + u)) 11 := by
    unfold eichlerΔ
    refine hE.unique ?_
    refine (hM.mul_left (-I)).congr_fun fun n => ?_
    rw [exp_I_mul_pow, show (11 : ℂ) = ((10 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial,
      show ((10 : ℕ) : ℂ) + 1 = ((11 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    simp only [KE, cE]
    push_cast
    ring
  have htr : ∫ t in Ioi y, gΔ t * ((t - y : ℝ) : ℂ) ^ 10 = ∫ u in Ioi 0, gΔ (y + u) * (u : ℂ) ^ 10 := by
    have himg : (fun x : ℝ => x + y) '' Ioi 0 = Ioi y := by rw [Set.image_add_const_Ioi, zero_add]
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (f' := fun _ => 1)
      (fun x _ => (hasDerivAt_id' x).add_const y |>.hasDerivWithinAt) (add_left_injective y).injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [add_comm]
  rw [hval, htr, mellin]
  congr 2
  funext u
  rw [show (11 : ℂ) - 1 = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, smul_eq_mul, mul_comm]

/-- **`t ↦ 1/t`**: `∫_{1/y}^∞ g(t)(t − 1/y)¹⁰ dt = y⁻¹⁰ ∫_0^y g(t)(t − y)¹⁰ dt`. -/
theorem integral_inv_Ioi {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi y⁻¹, gΔ t * ((t - y⁻¹ : ℝ) : ℂ) ^ 10 =
      ((y : ℂ) ^ 10)⁻¹ * ∫ t in Ioo 0 y, gΔ t * ((t - y : ℝ) : ℂ) ^ 10 := by
  have himg : (fun x : ℝ => x⁻¹) '' Ioo 0 y = Ioi y⁻¹ := by
    rw [Set.image_inv_eq_inv, Set.inv_Ioo_0_left hy]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := fun x => -(x ^ 2)⁻¹) (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
    (fun a _ b _ h => inv_injective h), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : 0 < x := hx.1
  rw [gΔ_inv hx0, abs_neg, abs_inv, abs_pow, abs_of_pos hx0, Complex.real_smul]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp
  ring

/-- The moments `ρ_j = ∫_0^∞ Δ(it) tʲ dt`. -/
def ρΔ (j : ℕ) : ℂ := ∫ t in Ioi 0, gΔ t * (t : ℂ) ^ j

theorem expand_pow (t y : ℝ) : gΔ t * ((t - y : ℝ) : ℂ) ^ 10 =
    ∑ j ∈ Finset.range 11, ((Nat.choose 10 j : ℂ) * ((-y : ℝ) : ℂ) ^ (10 - j)) * (gΔ t * (t : ℂ) ^ j) := by
  rw [show ((t - y : ℝ) : ℂ) = (t : ℂ) + ((-y : ℝ) : ℂ) by push_cast; ring, add_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem integrableOn_gΔ_sub (y : ℝ) :
    IntegrableOn (fun t : ℝ => gΔ t * ((t - y : ℝ) : ℂ) ^ 10) (Ioi 0) := by
  have e : (fun t : ℝ => gΔ t * ((t - y : ℝ) : ℂ) ^ 10) = fun t => ∑ j ∈ Finset.range 11,
      ((Nat.choose 10 j : ℂ) * ((-y : ℝ) : ℂ) ^ (10 - j)) * (gΔ t * (t : ℂ) ^ j) :=
    funext fun t => expand_pow t y
  rw [e]
  exact integrable_finsetSum _ fun j _ => (integrableOn_gΔ_pow j).const_mul _

theorem integral_gΔ_sub (y : ℝ) : ∫ t in Ioi 0, gΔ t * ((t - y : ℝ) : ℂ) ^ 10 =
    ∑ j ∈ Finset.range 11, ((Nat.choose 10 j : ℂ) * ((-y : ℝ) : ℂ) ^ (10 - j)) * ρΔ j := by
  simp_rw [expand_pow]
  rw [integral_finsetSum _ fun j _ => (integrableOn_gΔ_pow j).const_mul _]
  simp_rw [integral_const_mul, ρΔ]

/-- **Eichler–Shimura on the imaginary axis**: `Δ̃(iy) − (Δ̃|S)(iy) = −i ∫_0^∞ Δ(it)(t − y)¹⁰ dt`. -/
theorem period_I_mul {y : ℝ} (hy : 0 < y) :
    eichlerΔ (I * y) - slashF 10 S eichlerΔ (I * y) =
      -I * ∫ t in Ioi 0, gΔ t * ((t - y : ℝ) : ℂ) ^ 10 := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1 : -1 / (I * (y : ℂ)) = I * ((y⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_iff (mul_ne_zero I_ne_zero hy')]
    push_cast
    field_simp
    rw [I_sq]
  have hsplit : ∫ t in Ioi 0, gΔ t * ((t - y : ℝ) : ℂ) ^ 10 =
      (∫ t in Ioo 0 y, gΔ t * ((t - y : ℝ) : ℂ) ^ 10) + ∫ t in Ioi y, gΔ t * ((t - y : ℝ) : ℂ) ^ 10 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hy.le, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_gΔ_sub y).mono_set Set.Ioc_subset_Ioi_self)
      ((integrableOn_gΔ_sub y).mono_set (Set.Ioi_subset_Ioi hy.le)), integral_Ioc_eq_integral_Ioo]
  rw [slashF_S, h1, eichlerΔ_I_mul hy, eichlerΔ_I_mul (inv_pos.2 hy), integral_inv_Ioi hy, hsplit]
  have hI10 : (I * (y : ℂ)) ^ 10 = -(y : ℂ) ^ 10 := by
    rw [mul_pow, show (10 : ℕ) = 2 * 5 from rfl, pow_mul, I_sq]; ring
  rw [hI10]
  field_simp
  ring

end RH.EichlerSelberg
