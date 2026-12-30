import Vendor.Whole.Dec30.WaveSystem.TrackK1.BoundState

/-!
# Wave system, Track K1, module 13 (stretch): a mode off the Ramanujan range always binds a second state

## Hits used

* Module 1: **`fk`**, **`fk_eq`**, `Rk`, `Ak`, `Ck`, `Qk_vac`, `fk_ofReal`. Module 2: **`Q_pos`**.
* Module 3: **`Family.dop_eq_fk`** (needs no Ramanujan bound). Module 4: `spec`, `wt`, `wt_nonneg`, `wt_sum`.
* Module 5: `tq`, `tq_sq`, `tq_inv`, `sqrt_pos`, `q_pos`; `TrackJ2.eval_Pz`.
* `OpenEnd/Echo.lean`: `dark_zero` (an eigenvector vanishing at the opened cell is a bound state at every `z`): the case
  `w_j = 0` below is that statement in the spectral variable.

## This module

* **`fk_at_root`**: at a root of one mode's Ihara factor only that mode's term of the opened determinant survives.
* **`conv_below`**: if one mode has `λ_j < −2√q` and every other non-vacuum mode is Ramanujan, the opened determinant has a zero
  in `(−1/√q, 0)`: a bound state below the band.
* **`conv_above`**: if one mode has `2√q < λ_j < q + 1` and every other non-vacuum mode is Ramanujan, it has a zero in
  `(1/q, 1/√q)`: a bound state between the band and the vacuum.
* **`second_bound_state`**: for any half-step family (no Ramanujan hypothesis), opened at any cell, if exactly one mode
  violates `λ² ≤ 4q` (and is not a second vacuum), `Pz` has a zero in the open disc other than the vacuum.

**What it teaches.** The converse half of "Ramanujan ⇔ the vacuum is the only bound state" holds, for one violating mode, at
every cell, whatever its weight there: a mode outside the band pulls a bound state out of the continuum (if the cell sees it)
or is one (if it does not, `dark_zero`). The forward half fails (Sage: Ramanujan networks with second bound states, e.g.
`p = 11, 23, 101, 103, 157`); its correct form is the edge-sign count of `BoundState.lean`.

What is not here: several violating modes at once (the same argument at the extreme root, with ties handled, would do it).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Finset Polynomial Complex

section Scalar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ} {lam w : ι → ℝ} {i₀ j : ι}

/-- **At a root of one mode's factor, only that mode's term survives.** -/
theorem fk_at_root {r : ℝ} (hQ : Qk q (lam j) r = 0) :
    fk q lam w r = sk q r * (w j * ∏ i ∈ univ.erase j, Qk q (lam i) r) := by
  unfold fk
  rw [← mul_prod_erase univ _ (mem_univ j), hQ, zero_mul, zero_add]
  congr 1
  rw [Finset.sum_eq_single j]
  · intro i _ hij
    rw [← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨Ne.symm hij, mem_univ _⟩), hQ, zero_mul, mul_zero]
  · intro h
    exact absurd (mem_univ j) h

theorem Qk_cont (q l : ℝ) : Continuous fun x : ℝ => Qk q l x := by unfold Qk; fun_prop

/-- **A mode below the band binds a state below the band.** -/
theorem conv_below (hq : 1 < q) (hw : ∀ i, 0 ≤ w i) (hvac : lam i₀ = q + 1) (hji : j ≠ i₀)
    (hram : ∀ i, i ≠ i₀ → i ≠ j → lam i ^ 2 ≤ 4 * q) (hj : lam j < -2 * √q) :
    ∃ x, -(1 / √q) < x ∧ x < 0 ∧ fk q lam w x = 0 := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have hss : √q * √q = q := Real.mul_self_sqrt hq0.le
  have ha : 0 < 1 / √q := by positivity
  have hQa : Qk q (lam j) (-(1 / √q)) < 0 := by
    unfold Qk
    have e : q * (-(1 / √q)) ^ 2 = 1 := by field_simp; linarith
    have e2 : lam j * (1 / √q) < -2 := by rw [mul_one_div, div_lt_iff₀ hs]; linarith
    nlinarith
  obtain ⟨r, hr, hQr⟩ := intermediate_value_Ioo (by linarith : -(1 / √q) ≤ 0) (Qk_cont q (lam j)).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (Qk q (lam j) (-(1 / √q))) (Qk q (lam j) 0) from ⟨hQa, by simp [Qk]⟩)
  have hr2 : q * r ^ 2 < 1 := by
    have : r ^ 2 < (1 / √q) ^ 2 := by nlinarith [hr.1, hr.2]
    rw [div_pow, one_pow, Real.sq_sqrt hq0.le] at this
    rwa [lt_div_iff₀ hq0, mul_comm] at this
  have hP : 0 < ∏ i ∈ univ.erase j, Qk q (lam i) r := prod_pos fun i hi => by
    by_cases h : i = i₀
    · rw [h, hvac, Qk_vac]; exact mul_pos (by linarith [hr.2]) (by nlinarith [hr.2])
    · exact Q_pos hq0 (hram i h (mem_erase.1 hi).1) hr2
  have hfr : fk q lam w r ≤ 0 := by
    rw [fk_at_root hQr]
    exact mul_nonpos_of_nonpos_of_nonneg (by unfold sk; nlinarith [hr.2]) (mul_nonneg (hw j) hP.le)
  rcases hfr.lt_or_eq with hlt | heq
  · have hcont : Continuous fun x => fk q lam w x := by unfold fk Qk sk; fun_prop
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hr.2.le hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (fk q lam w r) (fk q lam w 0) from ⟨hlt, by simp [fk, Qk, sk]⟩)
    exact ⟨x, by linarith [hr.1, hx.1], hx.2, hfx⟩
  · exact ⟨r, hr.1, hr.2, heq⟩

/-- **A mode between the band and the vacuum binds a state between the band and the vacuum.** -/
theorem conv_above (hq : 1 < q) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hvac : lam i₀ = q + 1) (hji : j ≠ i₀)
    (hram : ∀ i, i ≠ i₀ → i ≠ j → lam i ^ 2 ≤ 4 * q) (hj : 2 * √q < lam j) (hj2 : lam j < q + 1) :
    ∃ x, 1 / q < x ∧ x < 1 / √q ∧ fk q lam w x = 0 := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := Real.sqrt_pos.2 hq0
  have hss : √q * √q = q := Real.mul_self_sqrt hq0.le
  have hs1 : 1 < √q := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hq
  have hlt : 1 / q < 1 / √q := by rw [div_lt_div_iff₀ hq0 hs, one_mul, one_mul]; nlinarith
  have hQ1 : 0 < Qk q (lam j) (1 / q) := by
    unfold Qk
    have e : 1 - lam j * (1 / q) + q * (1 / q) ^ 2 = (q + 1 - lam j) / q := by field_simp; ring
    rw [e]
    exact div_pos (by linarith) hq0
  have hQa : Qk q (lam j) (1 / √q) < 0 := by
    unfold Qk
    have e : q * (1 / √q) ^ 2 = 1 := by field_simp; linarith
    have e2 : 2 < lam j * (1 / √q) := by rw [mul_one_div, lt_div_iff₀ hs]; linarith
    linarith
  obtain ⟨r, hr, hQr⟩ := intermediate_value_Ioo' hlt.le (Qk_cont q (lam j)).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (Qk q (lam j) (1 / √q)) (Qk q (lam j) (1 / q)) from ⟨hQa, hQ1⟩)
  have hr0 : 0 < r := lt_trans (by positivity) hr.1
  have hqr : 1 < q * r := by have := mul_lt_mul_of_pos_left hr.1 hq0; rwa [mul_one_div_cancel hq0.ne'] at this
  have hr1 : r < 1 := lt_trans hr.2 (by rw [div_lt_one hs]; exact hs1)
  have hr2 : q * r ^ 2 < 1 := by
    have : r ^ 2 < (1 / √q) ^ 2 := by nlinarith [hr.2]
    rw [div_pow, one_pow, Real.sq_sqrt hq0.le] at this
    rwa [lt_div_iff₀ hq0, mul_comm] at this
  have hP : ∏ i ∈ univ.erase j, Qk q (lam i) r < 0 := by
    have hi0 : i₀ ∈ univ.erase j := mem_erase.2 ⟨hji.symm, mem_univ _⟩
    rw [← mul_prod_erase _ _ hi0, hvac, Qk_vac]
    refine mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (prod_pos fun i hi => ?_)
    have h1 := (mem_erase.1 hi).1
    have h2 := (mem_erase.1 (mem_erase.1 hi).2).1
    exact Q_pos hq0 (hram i h1 h2) hr2
  have hfr : 0 ≤ fk q lam w r := by
    rw [fk_at_root hQr]
    exact mul_nonneg_of_nonpos_of_nonpos (by unfold sk; nlinarith) (mul_nonpos_of_nonneg_of_nonpos (hw j) hP.le)
  have hRcont : Continuous fun x => Rk q lam w i₀ x := by unfold Rk Ak Ck Qk; fun_prop
  have hA : 0 < Ak q lam i₀ (1 / q) := prod_pos fun i hi => by
    by_cases h : i = j
    · rw [h]; exact hQ1
    · exact Q_pos hq0 (hram i (mem_erase.1 hi).1 h) (by rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]; nlinarith)
  have hR1 : 0 < Rk q lam w i₀ (1 / q) := by
    have h0 : 1 - q * (1 / q) = 0 := by rw [mul_one_div_cancel hq0.ne', sub_self]
    have hw0 : w i₀ ≤ 1 := by rw [← hsum]; exact single_le_sum (fun i _ => hw i) (mem_univ _)
    unfold Rk
    rw [h0, mul_zero, zero_mul, add_zero]
    have hq1 : 1 / q < 1 := by rw [div_lt_one hq0]; exact hq
    nlinarith [mul_pos (sub_pos.2 hq1) hA, mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / q) (hw i₀)) hA.le]
  rcases hfr.lt_or_eq with hlt' | heq
  · have hRr : Rk q lam w i₀ r < 0 := by
      rw [fk_eq hvac] at hlt'
      nlinarith
    obtain ⟨x, hx, hRx⟩ := intermediate_value_Ioo' hr.1.le hRcont.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (Rk q lam w i₀ r) (Rk q lam w i₀ (1 / q)) from ⟨hRr, hR1⟩)
    simp only at hRx
    exact ⟨x, hx.1, lt_trans hx.2 hr.2, by rw [fk_eq hvac, hRx, mul_zero]⟩
  · exact ⟨r, hr.1, hr.2, heq.symm⟩

end Scalar

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) (hq : 2 ≤ F.q) (c : ι)

include hq in
theorem eval_Pz_scaled (x : ℝ) : eval ((√(F.q : ℝ) * x : ℝ) : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) =
    ((fk (F.q : ℝ) (spec F) (wt F c) x : ℝ) : ℂ) := by
  rw [TrackJ2.eval_Pz, tq_sq, dop_eq_fk, tq_inv, ← ofReal_mul, ← mul_assoc, inv_mul_cancel₀ (sqrt_pos F hq).ne', one_mul]
  have := fk_ofReal (F.q : ℝ) (spec F) (wt F c) x
  rw [ofReal_natCast] at this
  exact this

include hq in
/-- **One mode off the Ramanujan range: a second bound state at every cell**, for any half-step family. -/
theorem second_bound_state {i₀ j : ι} (hvac : spec F i₀ = F.q + 1) (hji : j ≠ i₀)
    (hram : ∀ i, i ≠ i₀ → i ≠ j → spec F i ^ 2 ≤ 4 * F.q) (hj : 4 * (F.q : ℝ) < spec F j ^ 2)
    (hj2 : spec F j < F.q + 1) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ z ≠ (tq F)⁻¹ ∧ eval z (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  have hq0 : (0 : ℝ) < F.q := q_pos F hq
  have hq1 : (1 : ℝ) < F.q := by have : (2 : ℝ) ≤ F.q := by exact_mod_cast hq
                                 linarith
  have hs := sqrt_pos F hq
  have hss : √(F.q : ℝ) * √(F.q : ℝ) = F.q := Real.mul_self_sqrt hq0.le
  have hne : ∀ x : ℝ, x ≠ 1 / F.q → ((√(F.q : ℝ) * x : ℝ) : ℂ) ≠ (tq F)⁻¹ := fun x hx h => by
    rw [tq_inv, ofReal_inj] at h
    apply hx
    field_simp at h ⊢
    nlinarith
  rcases lt_or_ge 0 (spec F j) with hpos | hneg
  · have h2 : 2 * √(F.q : ℝ) < spec F j := by nlinarith
    obtain ⟨x, hx1, hx2, hfx⟩ := conv_above hq1 (wt_nonneg F c) (wt_sum F c) hvac hji hram h2 hj2
    refine ⟨((√(F.q : ℝ) * x : ℝ) : ℂ), ?_, hne x (ne_of_gt hx1), by rw [eval_Pz_scaled F hq c, hfx, ofReal_zero]⟩
    have hx0 : 0 < x := lt_trans (by positivity) hx1
    rw [norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hs hx0)]
    rw [lt_div_iff₀ hs] at hx2
    linarith
  · have h2 : spec F j < -2 * √(F.q : ℝ) := by nlinarith
    obtain ⟨x, hx1, hx2, hfx⟩ := conv_below hq1 (wt_nonneg F c) hvac hji hram h2
    refine ⟨((√(F.q : ℝ) * x : ℝ) : ℂ), ?_, hne x (by intro h; rw [h] at hx2; exact absurd hx2 (not_lt.2 (by positivity))),
      by rw [eval_Pz_scaled F hq c, hfx, ofReal_zero]⟩
    rw [norm_real, Real.norm_eq_abs, abs_of_neg (mul_neg_of_pos_of_neg hs hx2)]
    have h3 : -x < 1 / √(F.q : ℝ) := by linarith
    rw [lt_div_iff₀ hs] at h3
    linarith
end Family

end RH.WaveSystem.TrackK1
