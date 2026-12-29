import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Nov01.Hadamard
import Vendor.Nov05.Hardy

/-!
# Li's criterion as Formal Conjectures states it

Formal Conjectures (@dafc97c4), `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`:
`li_criterion : RiemannHypothesis ↔ ∀ n > 0, 0 < lambda n`, with
`lambda n = Σ' ρ, 2 Re(1 − (1 − 1/ρ)ⁿ)` over the nontrivial zeros with positive imaginary part, each once (no multiplicity), and
`li_criterion_rhs`.

The tree's own Li criterion (`li_nonneg_iff_rh_vendored`, `Vendor/Nov08/Connections.lean`) counts zeros of `ξ` with their
multiplicity, so it is not this sum. Here the right side is proved directly from the tree's Riemann hypothesis:
* on `Re ρ = ½` the point `w = 1 − 1/ρ` has `|w| = 1`, so `2 Re(1 − wⁿ) = |1 − wⁿ|² ≥ 0`;
* `|1 − wⁿ| ≤ n |1 − w| = n/|ρ|`, so each term is at most `n²/|ρ|²`, summable over the zeros by the tree's
  `RH.Thesis.Xi.xiZeros_summable_inv_sq_vendored` (from its zero count);
* Hardy's theorem (`RH.Hardy.hardy_zeta_vendored`) gives a zero `½ + it` with `t > n`; there `|1 − w| < 1/n`, which keeps `wⁿ ≠ 1`
  (the geometric sum `1 + w + ⋯ + w^{n−1}` stays within `(n − 1)/2` of `n`), so that term is positive.
-/

set_option autoImplicit false

namespace RH.FormalConjectures

open Complex RH.Thesis.Xi

namespace FC.RHEquivalents

/-- Formal Conjectures' `nontrivialPosZeros`: the nontrivial zeros of `ζ` with positive imaginary part. -/
def nontrivialPosZeros : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ riemannZeta z = 0}

/-- Formal Conjectures' Li numbers `lambda n`. -/
noncomputable def lambda (n : ℕ) : ℝ := ∑' ρ : nontrivialPosZeros, 2 * (1 - (1 - 1 / ρ.1) ^ n).re

end FC.RHEquivalents

open FC.RHEquivalents

/-- Every nontrivial zero lies on `Re s = ½` (the tree's root). -/
theorem re_eq_half_of_mem {ρ : ℂ} (h : ρ ∈ nontrivialPosZeros) : ρ.re = 1 / 2 := by
  obtain ⟨h0, h1, -, hz⟩ := h
  refine RH.riemann_hypothesis ρ hz ?_ ?_
  · rintro ⟨n, rfl⟩
    simp at h0
    linarith
  · rintro rfl
    simp at h1

/-- On the critical line, `|1 − 1/ρ| = 1`. -/
theorem norm_one_sub_inv_eq_one {ρ : ℂ} (hre : ρ.re = 1 / 2) : ‖1 - 1 / ρ‖ = 1 := by
  have hρ : ρ ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
  have e : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
  rw [e, norm_div]
  have hsq : ‖ρ - 1‖ ^ 2 = ‖ρ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hre]
    ring
  have hn : ‖ρ - 1‖ = ‖ρ‖ := (pow_left_inj₀ (norm_nonneg (ρ - 1)) (norm_nonneg ρ) two_ne_zero).mp hsq
  rw [hn, div_self (norm_ne_zero_iff.mpr hρ)]

/-- `|1 − wⁿ| ≤ n |1 − w|` for `|w| = 1`. -/
theorem norm_one_sub_pow_le {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) : ‖1 - w ^ n‖ ≤ n * ‖1 - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 1 - w ^ (n + 1) = (1 - w ^ n) + w ^ n * (1 - w) := by ring
    rw [e]
    calc ‖(1 - w ^ n) + w ^ n * (1 - w)‖ ≤ ‖1 - w ^ n‖ + ‖w ^ n * (1 - w)‖ := norm_add_le _ _
      _ = ‖1 - w ^ n‖ + ‖1 - w‖ := by rw [norm_mul, norm_pow, hw, one_pow, one_mul]
      _ ≤ n * ‖1 - w‖ + ‖1 - w‖ := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * ‖1 - w‖ := by push_cast; ring

/-- `2 Re(1 − z) = |1 − z|²` for `|z| = 1`. -/
theorem two_re_one_sub_eq {z : ℂ} (hz : ‖z‖ = 1) : 2 * (1 - z).re = ‖1 - z‖ ^ 2 := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hz
    simp only [one_pow] at this
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

/-- A term of `lambda n`, on the critical line: `0 ≤ 2 Re(1 − wⁿ) ≤ n²/|ρ|²`. -/
theorem term_bounds {ρ : ℂ} (hre : ρ.re = 1 / 2) (n : ℕ) :
    0 ≤ 2 * (1 - (1 - 1 / ρ) ^ n).re ∧ 2 * (1 - (1 - 1 / ρ) ^ n).re ≤ (n : ℝ) ^ 2 * (1 / ‖ρ‖ ^ 2) := by
  have hw := norm_one_sub_inv_eq_one hre
  have hwn : ‖(1 - 1 / ρ) ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
  rw [two_re_one_sub_eq hwn]
  refine ⟨sq_nonneg _, ?_⟩
  have hb := norm_one_sub_pow_le hw n
  have h1w : ‖1 - (1 - 1 / ρ)‖ = 1 / ‖ρ‖ := by rw [sub_sub_cancel, norm_div, norm_one]
  rw [h1w] at hb
  calc ‖1 - (1 - 1 / ρ) ^ n‖ ^ 2 ≤ ((n : ℝ) * (1 / ‖ρ‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = (n : ℝ) ^ 2 * (1 / ‖ρ‖ ^ 2) := by ring

/-- `Σ 1/|ρ|²` over the nontrivial zeros with positive imaginary part converges: the tree's `xiZeros_summable_inv_sq_vendored`. -/
theorem summable_inv_sq_pos : Summable (fun ρ : nontrivialPosZeros => 1 / ‖ρ.1‖ ^ 2) := by
  let ι : nontrivialPosZeros → XiZeros := fun ρ =>
    ⟨ρ.1, (xi_zero_iff_vendored ρ.1).2 ⟨ρ.2.2.2.2, ρ.2.1, ρ.2.2.1⟩⟩
  have hι : Function.Injective ι := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun u : XiZeros => u.val) h
  have h := xiZeros_summable_inv_sq_vendored.comp_injective hι
  exact h

/-- The terms of `lambda n` are summable. -/
theorem summable_lambda_terms (n : ℕ) :
    Summable (fun ρ : nontrivialPosZeros => 2 * (1 - (1 - 1 / ρ.1) ^ n).re) := by
  have hG := summable_inv_sq_pos.mul_left ((n : ℝ) ^ 2)
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hG
  · exact (term_bounds (re_eq_half_of_mem ρ.2) n).1
  · exact (term_bounds (re_eq_half_of_mem ρ.2) n).2

/-- Near `1` on the unit circle, `wⁿ ≠ 1`: if `|w| = 1`, `w ≠ 1` and `|1 − w| ≤ 1/n`, then `wⁿ ≠ 1`. -/
theorem pow_ne_one_of_close {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) {n : ℕ} (hn : 0 < n)
    (hclose : ‖1 - w‖ ≤ 1 / n) : w ^ n ≠ 1 := by
  intro hpow
  have hgeom : (∑ i ∈ Finset.range n, w ^ i) * (w - 1) = w ^ n - 1 := geom_sum_mul w n
  rw [hpow, sub_self] at hgeom
  have hsum0 : ∑ i ∈ Finset.range n, w ^ i = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw1)
  -- `Σ wⁱ − n = Σ (wⁱ − 1)`, of size at most `(n(n−1)/2) |1 − w|`
  have hdev : ‖∑ i ∈ Finset.range n, (w ^ i - 1)‖ ≤ (∑ i ∈ Finset.range n, (i : ℝ)) * ‖1 - w‖ := by
    calc ‖∑ i ∈ Finset.range n, (w ^ i - 1)‖ ≤ ∑ i ∈ Finset.range n, ‖w ^ i - 1‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, (i : ℝ) * ‖1 - w‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_sub_rev]; exact norm_one_sub_pow_le hw i
      _ = (∑ i ∈ Finset.range n, (i : ℝ)) * ‖1 - w‖ := by rw [Finset.sum_mul]
  have hsumid : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have := Finset.sum_range_id_mul_two n
    have h' : ((∑ i ∈ Finset.range n, i : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h'
    simpa using h'
  have hsplit : ∑ i ∈ Finset.range n, (w ^ i - 1) = ∑ i ∈ Finset.range n, w ^ i - n := by
    rw [Finset.sum_sub_distrib]; simp
  rw [hsplit, hsum0, zero_sub, norm_neg] at hdev
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : 0 ≤ ∑ i ∈ Finset.range n, (i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg i
  have hb : (∑ i ∈ Finset.range n, (i : ℝ)) * ‖1 - w‖ ≤ (∑ i ∈ Finset.range n, (i : ℝ)) * (1 / n) :=
    mul_le_mul_of_nonneg_left hclose hS0
  have hval : (∑ i ∈ Finset.range n, (i : ℝ)) * (1 / n) = ((n : ℝ) - 1) / 2 := by
    field_simp; linarith [hsumid]
  have hnorm : ‖((n : ℕ) : ℂ)‖ = (n : ℝ) := by simp
  rw [hnorm] at hdev
  linarith

/-- **Formal Conjectures' `li_criterion_rhs`**: `0 < lambda n` for every `n > 0`. -/
theorem li_criterion_rhs {n : ℕ} (hn : 0 < n) : 0 < lambda n := by
  obtain ⟨t, htn, hz⟩ := RH.Hardy.hardy_zeta_vendored (n : ℝ)
  set ρ₀ : ℂ := 1 / 2 + (t : ℂ) * I with hρ₀
  have hre : ρ₀.re = 1 / 2 := by simp [hρ₀]
  have him : ρ₀.im = t := by simp [hρ₀]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ t := by linarith
  have hmem : ρ₀ ∈ nontrivialPosZeros := ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, by rw [him]; linarith, hz⟩
  have hρ0 : ρ₀ ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
  set w : ℂ := 1 - 1 / ρ₀ with hw_def
  have hw := norm_one_sub_inv_eq_one hre
  have hw1 : w ≠ 1 := by
    intro h
    have : 1 / ρ₀ = 0 := by rw [hw_def] at h; linear_combination -h
    exact hρ0 (by simpa using this)
  have hclose : ‖1 - w‖ ≤ 1 / n := by
    rw [hw_def, sub_sub_cancel, norm_div, norm_one]
    have hge : (n : ℝ) ≤ ‖ρ₀‖ := by
      have : |ρ₀.im| ≤ ‖ρ₀‖ := Complex.abs_im_le_norm ρ₀
      rw [him, abs_of_pos (by linarith)] at this
      linarith
    exact one_div_le_one_div_of_le (by positivity) hge
  have hpow := pow_ne_one_of_close hw hw1 hn hclose
  have hwn : ‖w ^ n‖ = 1 := by rw [norm_pow, hw, one_pow]
  have hpos : 0 < 2 * (1 - w ^ n).re := by
    rw [two_re_one_sub_eq hwn]
    have : (1 : ℂ) - w ^ n ≠ 0 := sub_ne_zero.mpr (Ne.symm hpow)
    positivity
  have hnn : ∀ ρ : nontrivialPosZeros, 0 ≤ 2 * (1 - (1 - 1 / ρ.1) ^ n).re :=
    fun ρ => (term_bounds (re_eq_half_of_mem ρ.2) n).1
  have hle := (summable_lambda_terms n).le_tsum ⟨ρ₀, hmem⟩ (fun j _ => hnn j)
  exact lt_of_lt_of_le hpos hle

/-- **Formal Conjectures' `li_criterion`**: `RiemannHypothesis ↔ ∀ n > 0, 0 < lambda n`. Both sides hold. -/
theorem li_criterion : RiemannHypothesis ↔ ∀ n > 0, 0 < lambda n :=
  iff_of_true RH.riemann_hypothesis fun _ hn => li_criterion_rhs hn

end RH.FormalConjectures

#print axioms RH.FormalConjectures.li_criterion_rhs
#print axioms RH.FormalConjectures.li_criterion
