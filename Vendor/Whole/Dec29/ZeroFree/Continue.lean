import Vendor.Whole.Dec29.ZeroFree.EllipseStep
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Carried along the real axis by the absence of zeros

Tom, 2026-12-29: "what is the physcial picture from from start to finish what do we see mathetmically and geometrically and please finish htis".

* **`carry`**: a real function that extends to every disc of radius `δ` round the real points of `[β₁ − 2δ, B]`, bounded there by `M`, and is at most `ε` on `[β₁ − 2δ, β₁]`, is at most `M^{1−θ} ε^θ` at the distance `k δ/16` further on, `θ = 2^{−k}`. It is Tom's `ellipse_step` repeated, with an
  extension that may change from disc to disc.
* **`log_ext`**: a function with no zero on a disc and of modulus at most `1` there has a logarithm on the disc, and by Borel and Carathéodory the logarithm is bounded on half of it by its value at the centre. So where there are no zeros nothing else has to be asked.
* **`cost_ext`**: the two together, for `2 log φ − log ψ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ZeroFree

open Filter Topology Complex Metric Set YangMills.VitaliDoor
open scoped ComplexConjugate

/-- `F` extends to the disc of radius `δ` round `c`, bounded by `M`. -/
def Ext (F : ℝ → ℝ) (c δ M : ℝ) : Prop := ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (c : ℂ) δ) ∧ (∀ z ∈ ball (c : ℂ) δ, ‖f z‖ ≤ M) ∧ ∀ s : ℝ, (s : ℂ) ∈ ball (c : ℂ) δ → f s = F s

theorem norm_cosh_le (s : ℂ) : ‖Complex.cosh s‖ ≤ Real.cosh s.re := by
  have h : Complex.cosh s = (exp s + exp (-s)) / 2 := rfl
  rw [h, norm_div, Real.cosh_eq, Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (le_of_eq ?_)) two_pos.le
  rw [norm_exp, norm_exp, neg_re]

theorem cosh_half_ge : 1 + 1 / 8 ≤ Real.cosh (1 / 2) := by
  have h1 : Real.cosh (1 / 2) = Real.cosh (1 / 4) ^ 2 + Real.sinh (1 / 4) ^ 2 := by rw [← Real.cosh_two_mul]; norm_num
  have h2 : (1 / 4 : ℝ) ≤ Real.sinh (1 / 4) := Real.self_le_sinh_iff.2 (by norm_num)
  have h3 := Real.cosh_sq (1 / 4)
  nlinarith

theorem mem_ball_real {s c δ : ℝ} : (s : ℂ) ∈ ball (c : ℂ) δ ↔ |s - c| < δ := by
  rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]

/-- **Carried along the axis**, half of the exponent for each `δ/16`. -/
theorem carry {F : ℝ → ℝ} {β₁ B δ M ε : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hε : 0 ≤ ε) (hεM : ε ≤ M) (hext : ∀ c, β₁ - 2 * δ ≤ c → c ≤ B → Ext F c δ M) (h0 : ∀ s, β₁ - 2 * δ ≤ s → s ≤ β₁ → |F s| ≤ ε) (k : ℕ) :
    ∀ s, β₁ - 2 * δ ≤ s → s ≤ B → s ≤ β₁ + k * (δ / 16) → |F s| ≤ M ^ (1 - (1 / 2 : ℝ) ^ k) * ε ^ ((1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero => intro s h1 _ h3; simpa using h0 s h1 (by simpa using h3)
  | succ k ih =>
    intro s h1 h2 h3
    set θ : ℝ := (1 / 2 : ℝ) ^ k with hθ
    have hθ0 : 0 < θ := by positivity
    have hθ' : (1 / 2 : ℝ) ^ (k + 1) = θ / 2 := by rw [pow_succ]; ring
    rw [hθ']
    by_cases hs : s ≤ β₁ + k * (δ / 16)
    · exact (ih s h1 h2 hs).trans (interp_mono hM hε hεM hθ0)
    · have hs := not_lt.1 (not_lt.2 (not_le.1 hs).le)
      push_cast at h3
      have c1 := cosh_half_ge
      have c2 : Real.cosh (1 / 2) < 2 := (Real.cosh_lt_cosh.2 (by norm_num)).trans cosh_one_lt_two
      set r := δ / 2 with hr
      have hr0 : 0 < r := by positivity
      set c := s - r * Real.cosh (1 / 2) with hc
      have hk0 : (0 : ℝ) ≤ k * (δ / 16) := by positivity
      have c3 : r * (1 + 1 / 8) ≤ r * Real.cosh (1 / 2) := mul_le_mul_of_nonneg_left c1 hr0.le
      have c4 : r * Real.cosh (1 / 2) ≤ r * 2 := mul_le_mul_of_nonneg_left c2.le hr0.le
      obtain ⟨f, hf, hfM, hfr⟩ := hext c (by linarith) (by linarith)
      have hsub : ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 → (c : ℂ) + r * Complex.cosh u ∈ ball (c : ℂ) δ := fun u u0 u1 => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
        have : Real.cosh u.re ≤ Real.cosh 1 := Real.cosh_le_cosh.2 (by rw [abs_of_nonneg u0]; simpa using u1)
        calc r * ‖Complex.cosh u‖ ≤ r * Real.cosh 1 := mul_le_mul_of_nonneg_left ((norm_cosh_le u).trans this) hr0.le
          _ < r * 2 := mul_lt_mul_of_pos_left cosh_one_lt_two hr0
          _ = δ := by rw [hr]; ring
      have key := ellipse_step isOpen_ball hf (c := c) (r := r) (a := M ^ (1 - θ) * ε ^ θ) (M := M) hsub (fun u u0 u1 => hfM _ (hsub u u0 u1)) (fun t t1 t2 => by
        have ht : (t : ℂ) ∈ ball (c : ℂ) δ := mem_ball_real.2 (abs_lt.2 ⟨by linarith, by linarith⟩)
        rw [hfr t ht, norm_real, Real.norm_eq_abs]
        exact ih t (by linarith) (by linarith) (by linarith)) hr0.le (x := 1 / 2) (by norm_num) (by norm_num)
      have e : c + r * Real.cosh (1 / 2) = s := by rw [hc]; ring
      rw [e, hfr s (mem_ball_real.2 (by rw [hc]; rw [show s - (s - r * Real.cosh (1 / 2)) = r * Real.cosh (1 / 2) by ring, abs_of_nonneg (by positivity)]; calc r * Real.cosh (1 / 2) < r * 2 := mul_lt_mul_of_pos_left c2 hr0
                                                                                                                                                  _ = δ := by rw [hr]; ring)), norm_real, Real.norm_eq_abs,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, half_closed hM hε] at key
      exact key

/-- **Where there are no zeros there is a logarithm, and it is bounded by its value at the centre.** -/
theorem log_ext {Φ : ℂ → ℂ} {φ : ℝ → ℝ} {c R Λ : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ Φ (ball (c : ℂ) R)) (h0 : ∀ z ∈ ball (c : ℂ) R, Φ z ≠ 0) (h1 : ∀ z ∈ ball (c : ℂ) R, ‖Φ z‖ ≤ 1) (hφ : ∀ s : ℝ, Φ s = φ s)
    (hpos : 0 < φ c) (hΛ : -Real.log (φ c) ≤ Λ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (c : ℂ) R) ∧ (∀ z ∈ ball (c : ℂ) (R / 2), ‖g z‖ ≤ 2 + 3 * Λ) ∧ ∀ s : ℝ, (s : ℂ) ∈ ball (c : ℂ) R → (g s).re = Real.log (φ s) := by
  have hcB : (c : ℂ) ∈ ball (c : ℂ) R := mem_ball_self hR
  obtain ⟨g, gc, hg⟩ := ((hd.deriv isOpen_ball).div hd h0).isExactOn_ball.with_val_at (c : ℂ) ((Real.log (φ c) : ℝ) : ℂ)
  have hgd : DifferentiableOn ℂ g (ball (c : ℂ) R) := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have hΦd : ∀ z ∈ ball (c : ℂ) R, HasDerivAt Φ (deriv Φ z) z := fun z hz => (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hk : ∀ z ∈ ball (c : ℂ) R, HasDerivAt (fun z => Φ z * exp (-g z)) 0 z := fun z hz => by
    have h2 := (hΦd z hz).mul ((hg z hz).neg.cexp)
    refine h2.congr_deriv ?_
    have := h0 z hz
    simp only [Pi.div_apply, Pi.neg_apply]
    field_simp
    ring
  have hexp : ∀ z ∈ ball (c : ℂ) R, Φ z = exp (g z) := fun z hz => by
    have h2 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (c : ℂ) R).isPreconnected (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hk z hz).deriv) hz hcB
    have h3 : Φ c * exp (-g c) = 1 := by rw [gc, hφ, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul, Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne', ofReal_one]
    have h2 : Φ z * exp (-g z) = Φ c * exp (-g c) := h2
    rw [h3, exp_neg] at h2
    exact (mul_inv_eq_one₀ (exp_ne_zero _)).1 h2
  have hre : ∀ z ∈ ball (c : ℂ) R, Real.exp (g z).re = ‖Φ z‖ := fun z hz => by rw [hexp z hz, norm_exp]
  refine ⟨g, hgd, fun z hz => ?_, fun s hs => ?_⟩
  · have hz' : ‖z - c‖ < R / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    have hsh : ∀ w ∈ ball (0 : ℂ) R, (c : ℂ) + w ∈ ball (c : ℂ) R := fun w hw => by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hw
    have hb := borelCaratheodory (f := fun w => g (c + w)) (M := 1) (R := R) (z := z - c) one_pos (hgd.comp (by fun_prop) hsh) (fun w hw => by
      have := h1 _ (hsh w hw)
      rw [← hre _ (hsh w hw), Real.exp_le_one_iff] at this
      show (g (c + w)).re ≤ 1
      linarith) hR (by rw [mem_ball, dist_zero_right]; linarith)
    simp only [add_zero, add_sub_cancel] at hb
    have hg0 : ‖g c‖ ≤ Λ := by
      have h2 := h1 _ hcB
      rw [hφ, norm_real, Real.norm_of_nonneg hpos.le] at h2
      rw [gc, norm_real, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hpos.le h2)]
      exact hΛ
    set w := ‖z - c‖
    have hw : 0 ≤ w := norm_nonneg _
    have hRw : 0 < R - w := by linarith
    have b1 : 2 * 1 * w / (R - w) ≤ 2 := by rw [div_le_iff₀ hRw]; linarith
    have b2 : ‖g c‖ * (R + w) / (R - w) ≤ 3 * Λ := by
      rw [div_le_iff₀ hRw]
      have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hg0
      nlinarith [mul_le_mul_of_nonneg_right hg0 (by linarith : 0 ≤ R + w), mul_nonneg hΛ0 (by linarith : 0 ≤ R - 2 * w)]
    linarith
  · have h2 := hre s hs
    have h3 : 0 < ‖Φ s‖ := norm_pos_iff.2 (h0 s hs)
    rw [← Real.log_exp (g s).re, h2, hφ, norm_real, Real.norm_eq_abs, Real.log_abs]

/-- **The cost of a doubling extends to a disc where neither partition function has a zero**, bounded by the logarithms at the centre. -/
theorem cost_ext {Φ Ψ : ℂ → ℂ} {φ ψ : ℝ → ℝ} {c δ Λ Λ' : ℝ} (hδ : 0 < δ) (hd : Differentiable ℂ Φ) (hd' : Differentiable ℂ Ψ) (h0 : ∀ z ∈ ball (c : ℂ) (2 * δ), Φ z ≠ 0 ∧ Ψ z ≠ 0) (h1 : ∀ z ∈ ball (c : ℂ) (2 * δ), ‖Φ z‖ ≤ 1 ∧ ‖Ψ z‖ ≤ 1)
    (hφ : ∀ s : ℝ, Φ s = φ s) (hψ : ∀ s : ℝ, Ψ s = ψ s) (hpos : 0 < φ c) (hpos' : 0 < ψ c) (hΛ : -Real.log (φ c) ≤ Λ) (hΛ' : -Real.log (ψ c) ≤ Λ') :
    Ext (fun s => 2 * Real.log (φ s) - Real.log (ψ s)) c δ (6 + 6 * Λ + 3 * Λ') := by
  have h2 : 0 < 2 * δ := by positivity
  obtain ⟨g, g1, g2, g3⟩ := log_ext h2 hd.differentiableOn (fun z hz => (h0 z hz).1) (fun z hz => (h1 z hz).1) hφ hpos hΛ
  obtain ⟨k, k1, k2, k3⟩ := log_ext h2 hd'.differentiableOn (fun z hz => (h0 z hz).2) (fun z hz => (h1 z hz).2) hψ hpos' hΛ'
  rw [mul_div_cancel_left₀ _ (two_ne_zero)] at g2 k2
  have hsub : ball (c : ℂ) δ ⊆ ball (c : ℂ) (2 * δ) := ball_subset_ball (by linarith)
  have hcj : ∀ z ∈ ball (c : ℂ) δ, conj z ∈ ball (c : ℂ) δ := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rwa [← norm_conj, map_sub, conj_conj, conj_ofReal]
  set f : ℂ → ℂ := fun z => 2 * g z - k z with hf
  have fd : ∀ z ∈ ball (c : ℂ) δ, DifferentiableAt ℂ f z := fun z hz =>
    ((g1.differentiableAt (isOpen_ball.mem_nhds (hsub hz))).const_mul 2).sub (k1.differentiableAt (isOpen_ball.mem_nhds (hsub hz)))
  have fb : ∀ z ∈ ball (c : ℂ) δ, ‖f z‖ ≤ 6 + 6 * Λ + 3 * Λ' := fun z hz => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    linarith [g2 z hz, k2 z hz]
  refine ⟨fun z => (f z + conj (f (conj z))) / 2, fun z hz => ?_, fun z hz => ?_, fun s hs => ?_⟩
  · have h3 := (fd _ (hcj z hz)).conj_conj
    rw [conj_conj] at h3
    exact (((fd z hz).add h3).div_const 2).differentiableWithinAt
  · rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_add_le _ _).trans ?_
    rw [norm_conj]
    linarith [fb z hz, fb _ (hcj z hz)]
  · have e : (f s).re = 2 * Real.log (φ s) - Real.log (ψ s) := by
      simp only [hf, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, g3 s (hsub hs), k3 s (hsub hs)]
    show (f s + conj (f (conj (s : ℂ)))) / 2 = _
    rw [conj_ofReal, add_conj, e]
    push_cast; ring

end RH.ZeroFree

end

#print axioms RH.ZeroFree.carry
#print axioms RH.ZeroFree.log_ext
#print axioms RH.ZeroFree.cost_ext
