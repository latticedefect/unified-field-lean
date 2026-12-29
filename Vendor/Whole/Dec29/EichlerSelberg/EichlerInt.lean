import Vendor.Whole.Dec29.EichlerSelberg.Assemble
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeTau

/-!
# The Eichler integral of `Δ`, and its Hecke relation

`Δ̃(z) = K Σ_{n ≥ 1} τ(n) n⁻¹¹ e^{2πinz}`, `K = −i·10!/(2π)¹¹` (`eichlerΔ`): `1`-periodic, holomorphic on `ℍ`
(Hecke's bound `τ(n) = O(n⁶)`, Mathlib's `CuspFormClass.qExpansion_isBigO`), and **`gsum_eichlerΔ`**:
`Σ_{b < p} p¹⁰ Δ̃((z + b)/p) + Δ̃(pz) = τ(p) Δ̃(z)` on `ℍ` — `T_p` in weight `−10`, from `RH.HeckeTau.hecke_eigen`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Complex ModularForm Filter Asymptotics
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

/-- `τ(n)` as a complex number: the `q`-coefficients of Mathlib's `Δ` (`RH.HeckeTau.tau`). -/
abbrev aΔ (n : ℕ) : ℂ := RH.HeckeTau.tau n

theorem aΔ_zero : aΔ 0 = 0 := by
  have := CuspFormClass.qExpansion_coeff_zero (CuspForm.discriminant) one_pos one_mem_strictPeriods_SL
  simpa [aΔ, RH.HeckeTau.tau, CuspForm.coe_discriminant] using this

theorem aΔ_isBigO : (fun n : ℕ => aΔ n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (6 : ℝ) := by
  have h := CuspFormClass.qExpansion_isBigO CuspForm.discriminant
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  have e : ((12 : ℤ) : ℝ) / 2 = (6 : ℝ) := by norm_num
  rw [e] at h
  simpa [aΔ, RH.HeckeTau.tau, CuspForm.coe_discriminant] using h

/-- `Σ ‖τ(n)‖ n⁻¹¹ < ∞`. -/
theorem summable_aΔ_div : Summable fun n : ℕ => ‖aΔ n‖ * ((n : ℝ) ^ 11)⁻¹ := by
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (show (6 : ℝ) - 11 < -1 by norm_num)) ?_
  have h1 : (fun n : ℕ => ((n : ℝ) ^ 11)⁻¹) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-11 : ℝ) := by
    refine isBigO_of_le _ fun n => le_of_eq ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
    norm_cast
  have := aΔ_isBigO.norm_left.mul h1
  refine this.congr' (Eventually.of_forall fun n => rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.rpow_add (by exact_mod_cast hn)]
  norm_num

/-- The coefficients of the Eichler integral, `τ(n) n⁻¹¹`. -/
def cE (n : ℕ) : ℂ := aΔ n / (n : ℂ) ^ 11

theorem norm_cE (n : ℕ) : ‖cE n‖ = ‖aΔ n‖ * ((n : ℝ) ^ 11)⁻¹ := by
  simp [cE, norm_div, norm_pow, div_eq_mul_inv]

/-- `K = −i·10!/(2π)¹¹`. -/
def KE : ℂ := -I * (Nat.factorial 10 : ℂ) / (2 * π) ^ 11

/-- The `q`-series part `Σ τ(n) n⁻¹¹ e^{2πinz}`. -/
def eser (z : ℂ) : ℂ := ∑' n : ℕ, cE n * cexp (2 * π * I * n * z)

/-- **The Eichler integral of `Δ`**: `Δ̃(z) = K Σ τ(n) n⁻¹¹ e^{2πinz}`. -/
def eichlerΔ (z : ℂ) : ℂ := KE * eser z

theorem exp_period (n : ℕ) (z : ℂ) : cexp (2 * π * I * n * (z + 1)) = cexp (2 * π * I * n * z) := by
  rw [show 2 * π * I * n * (z + 1) = 2 * π * I * n * z + n * (2 * π * I) by ring, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem eichlerΔ_periodic (z : ℂ) : eichlerΔ (z + 1) = eichlerΔ z := by
  simp only [eichlerΔ, eser, exp_period]

theorem norm_exp_le (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) : ‖cexp (2 * π * I * n * z)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.2
  have e : (2 * π * I * n * z).re = -(2 * π * n * z.im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [e]
  have : 0 ≤ 2 * π * n * z.im := by positivity
  linarith

theorem summable_eser {z : ℂ} (hz : 0 ≤ z.im) : Summable fun n : ℕ => cE n * cexp (2 * π * I * n * z) :=
  Summable.of_norm_bounded summable_aΔ_div fun n => by
    rw [norm_mul, ← norm_cE]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_le n hz)

theorem differentiableOn_eichlerΔ : DifferentiableOn ℂ eichlerΔ {z : ℂ | 0 < z.im} := by
  unfold eichlerΔ eser
  refine DifferentiableOn.const_mul ?_ _
  refine differentiableOn_tsum_of_summable_norm summable_aΔ_div (fun n => ?_) (isOpen_lt continuous_const
    Complex.continuous_im) (fun n z hz => ?_)
  · exact (Differentiable.const_mul (Differentiable.cexp (by fun_prop)) _).differentiableOn
  · rw [norm_mul, ← norm_cE]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_le n (le_of_lt hz))

/-! ## The Hecke relation -/

theorem hasSum_eser {z : ℂ} (hz : 0 ≤ z.im) :
    HasSum (fun n : ℕ => cE n * cexp (2 * π * I * z) ^ n) (eser z) := by
  have h := (summable_eser hz).hasSum
  refine h.congr_fun fun n => ?_
  rw [← Complex.exp_nat_mul]; congr 2; ring

theorem cE_hecke (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    (p : ℂ) ^ 11 * cE (p * m) + (if p ∣ m then cE (m / p) else 0) = aΔ p * cE m := by
  have hp0 : (p : ℂ) ≠ 0 := RH.HeckeTau.p_ne_zero p
  have he := RH.HeckeTau.hecke_eigen p m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cE, aΔ_zero]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp.out.pos]
    rw [if_pos (dvd_mul_right p k), Nat.mul_div_cancel_left _ hp.out.pos] at he
    have hk0 : (k : ℂ) ≠ 0 := by
      intro h; apply hm0; push_cast; rw [h, mul_zero]
    have e1 : (p : ℂ) ^ 11 * cE (p * (p * k)) = aΔ (p * (p * k)) / ((p : ℂ) * k) ^ 11 := by
      unfold cE; push_cast; field_simp
    have e2 : cE k = (p : ℂ) ^ 11 * aΔ k / ((p : ℂ) * k) ^ 11 := by
      unfold cE; field_simp
    rw [e1, e2, ← add_div, he]
    unfold cE; push_cast; ring
  · rw [if_neg hd] at he
    unfold cE
    push_cast at he ⊢
    have e1 : (p : ℂ) ^ 11 * (aΔ (p * m) / ((p : ℂ) * m) ^ 11) = aΔ (p * m) / (m : ℂ) ^ 11 := by
      field_simp
    rw [e1, add_zero, mul_div_assoc', ← he]
    simp

/-- **`T_p` in weight `−10` fixes the Eichler integral up to `τ(p)`**: `Δ̃|T^∞ = τ(p) Δ̃` on `ℍ`. -/
theorem gsum_eichlerΔ (p : ℕ) [hp : Fact p.Prime] {z : ℂ} (hz : 0 < z.im) :
    Gsum 10 p eichlerΔ z = aΔ p * eichlerΔ z := by
  have hp0 : (p : ℂ) ≠ 0 := RH.HeckeTau.p_ne_zero p
  have hpinj : Function.Injective (fun n : ℕ => p * n) := fun x y h => Nat.eq_of_mul_eq_mul_left hp.out.pos h
  set q := cexp (2 * π * I * z) with hq
  set r := cexp (2 * π * I * z / p) with hr
  have hrp : r ^ p = q := by
    rw [hr, hq, ← Complex.exp_nat_mul]; congr 1; field_simp
  -- `Δ̃(pz)`
  have hpz : 0 ≤ ((p : ℂ) * z).im := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]; positivity
  have hA : HasSum (fun m : ℕ => if p ∣ m then cE (m / p) * q ^ m else 0) (eser ((p : ℂ) * z)) := by
    have h0 := hasSum_eser hpz
    have hq' : cexp (2 * π * I * ((p : ℂ) * z)) = q ^ p := by
      rw [hq, ← Complex.exp_nat_mul]; congr 1; ring
    rw [hq'] at h0
    rw [← hpinj.hasSum_iff (fun m hm => by
      rw [if_neg]; rintro ⟨c, rfl⟩; exact hm ⟨c, rfl⟩)]
    refine h0.congr_fun fun n => ?_
    simp only [Function.comp_apply, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hp.out.pos, ← pow_mul]
  -- the shifts `Δ̃((z + b)/p)`
  have hzb : ∀ b : ℕ, 0 ≤ ((z + b) / p).im := fun b => by
    rw [show (z + b) / p = ((p : ℝ)⁻¹ : ℝ) * (z + b) by push_cast; ring, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact mul_nonneg (by positivity) hz.le
  have hB : HasSum (fun m : ℕ => (p : ℂ) * cE (p * m) * q ^ m)
      (∑ b ∈ Finset.range p, eser ((z + b) / p)) := by
    have h0 := hasSum_sum (s := Finset.range p) fun b _ => hasSum_eser (hzb b)
    have hterm : ∀ n : ℕ, ∑ b ∈ Finset.range p, cE n * cexp (2 * π * I * ((z + b) / p)) ^ n =
        cE n * r ^ n * (if p ∣ n then (p : ℂ) else 0) := by
      intro n
      rw [← RH.HeckeTau.sum_roots_pow (p := p) n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : cexp (2 * π * I * ((z + b) / p)) = r * cexp (2 * π * I / p) ^ b := by
        rw [hr, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; field_simp
      rw [this, mul_pow, ← pow_mul, ← pow_mul, mul_comm b n]
      ring
    have h1 := h0.congr_fun fun n => (hterm n).symm
    rw [← hpinj.hasSum_iff (fun m hm => by
      rw [if_neg (fun hd => hm (by obtain ⟨c, rfl⟩ := hd; exact ⟨c, rfl⟩)), mul_zero])] at h1
    refine h1.congr_fun fun m => ?_
    simp only [Function.comp_apply, dvd_mul_right, if_true, pow_mul, hrp]
    ring
  have hG : Gsum 10 p eichlerΔ z = KE * ((p : ℂ) ^ 10 * ∑ b ∈ Finset.range p, eser ((z + b) / p) +
      eser ((p : ℂ) * z)) := by
    unfold Gsum slashF eichlerΔ
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_one, one_mul, add_zero, div_one, one_pow, Int.cast_natCast]
    rw [Finset.mul_sum, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  have h := ((hB.mul_left ((p : ℂ) ^ 10)).add hA).mul_left KE
  rw [← hG] at h
  have hE := (hasSum_eser hz.le).mul_left (KE * aΔ p)
  refine h.unique (hE.congr_fun fun m => ?_) |>.trans (by unfold eichlerΔ; ring)
  rw [show KE * aΔ p * (cE m * cexp (2 * π * I * z) ^ m) = KE * ((aΔ p * cE m) * q ^ m) by rw [hq]; ring,
    ← cE_hecke p m]
  split_ifs <;> ring

end RH.EichlerSelberg
