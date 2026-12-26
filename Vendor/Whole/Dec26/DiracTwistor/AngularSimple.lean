import Vendor.Whole.Dec26.DiracTwistor.SpinAlgebra

/-!
# At every spin a value of the electron's constant has one solution

Tom, 2026-12-26: "larger spins, where neighbouring bands can touch".

* `cross_zero`: for two bounded solutions `(u₁, v₁)`, `(u₂, v₂)` with the same constant, `u₁v₂ − u₂v₁ = 0` between the poles: `sin θ` times it is constant, and it is zero at a pole.
* **`one_solution`**: so the solutions are the same up to a factor, for any spin, energy and rest mass.

**What it teaches.** This is why two values cannot touch, however large the spin: at a pole only one of the two solutions of the equation is bounded, so there is no room for two directions with one value.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {a w k μ : ℝ} {l : ℂ} {Sm₁ Sp₁ Sm₂ Sp₂ : ℝ → ℂ}

/-- Two solutions with the same constant are parallel at every angle. -/
theorem cross_zero (h₁ : AngSol a w k μ l Sm₁ Sp₁) (h₂ : AngSol a w k μ l Sm₂ Sp₂) : ∀ θ ∈ Ioo 0 Real.pi, Sm₁ θ * Sp₂ θ - Sm₂ θ * Sp₁ θ = 0 := by
  have p₁ := h₁.pair
  have p₂ := h₂.pair
  let W : ℝ → ℂ := fun θ => ((Real.sin θ : ℝ) : ℂ) * (Sm₁ θ * Sp₂ θ - Sm₂ θ * Sp₁ θ)
  have hd : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt W 0 θ := fun θ hθ => by
    have hs : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_mem_Ioo hθ).ne'
    refine ((sC_deriv θ).fun_mul (((p₁.du θ hθ).fun_mul (p₂.dv θ hθ)).fun_sub ((p₂.du θ hθ).fun_mul (p₁.dv θ hθ)))).congr_deriv ?_
    simp only [spin₁, spin₂]
    push_cast at hs ⊢
    field_simp
    ring
  obtain ⟨B₁, b₁⟩ := h₁.bdd
  obtain ⟨B₂, b₂⟩ := h₂.bdd
  have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hB1 : 0 ≤ B₁ := (norm_nonneg _).trans (b₁ _ hmid).1
  have hB2 : 0 ≤ B₂ := (norm_nonneg _).trans (b₂ _ hmid).1
  have lim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun θ => |Real.sin θ| * (2 * (B₁ * B₂))) ?_ (by simpa using ((Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds).abs.mul_const (2 * (B₁ * B₂)))
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    show ‖((Real.sin θ : ℝ) : ℂ) * _‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    rw [norm_mul, norm_mul]
    have c1 := mul_le_mul (b₁ θ hθ).1 (b₂ θ hθ).2 (norm_nonneg _) hB1
    have c2 := mul_le_mul (b₂ θ hθ).1 (b₁ θ hθ).2 (norm_nonneg _) hB2
    linarith
  have const : ∀ x ∈ Ioo 0 Real.pi, ∀ y ∈ Ioo 0 Real.pi, W x = W y := fun x hx y hy =>
    (convex_Ioo 0 Real.pi).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := W) (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
      rw [fderivWithin_of_isOpen isOpen_Ioo hz]
      exact ContinuousLinearMap.ext fun t => by rw [(hd z hz).hasFDerivAt.fderiv]; simp) hx hy
  intro θ hθ
  have h0 : W θ = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) lim
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
    exact const θ hθ x hx
  exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast (Real.sin_pos_of_mem_Ioo hθ).ne')

/-- A solution that is zero at one angle is zero. -/
theorem zero_everywhere {u v g₁ g₂ : ℝ → ℂ} (h : Pair k u v g₁ g₂) {α₁ α₂ β₁ β₂ : ℝ → ℂ} (cα₁ : Continuous α₁) (cα₂ : Continuous α₂) (cβ₁ : Continuous β₁) (cβ₂ : Continuous β₂)
    (h1 : ∀ θ, g₁ θ = α₁ θ * u θ + α₂ θ * v θ) (h2 : ∀ θ, g₂ θ = β₁ θ * u θ + β₂ θ * v θ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 Real.pi) (hu : u θ₀ = 0) (hv : v θ₀ = 0) : ∀ θ ∈ Ioo 0 Real.pi, u θ = 0 ∧ v θ = 0 := by
  intro θ hθ
  -- an interval around both angles, away from the poles
  obtain ⟨x, hx0, hx1⟩ := exists_between (lt_min hθ₀.1 hθ.1)
  obtain ⟨y, hy0, hy1⟩ := exists_between (max_lt hθ₀.2 hθ.2)
  have sub : Icc x y ⊆ Ioo 0 Real.pi := fun t ht => ⟨hx0.trans_le ht.1, ht.2.trans_lt hy1⟩
  have m0 : θ₀ ∈ Ioo x y := ⟨hx1.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hy0⟩
  have m1 : θ ∈ Ioo x y := ⟨hx1.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hy0⟩
  let c₁ : ℝ → ℂ := fun θ => ((-(k / Real.sin θ) + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ)
  let c₂ : ℝ → ℂ := fun θ => ((k / Real.sin θ + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ)
  have hs : ∀ t ∈ Icc x y, Real.sin t ≠ 0 := fun t ht => (Real.sin_pos_of_mem_Ioo (sub ht)).ne'
  have d1 : ContinuousOn (fun t : ℝ => k / Real.sin t) (Icc x y) := continuousOn_const.div Real.continuous_sin.continuousOn hs
  have d2 : ContinuousOn (fun t : ℝ => Real.cos t / (2 * Real.sin t)) (Icc x y) := Real.continuous_cos.continuousOn.div (continuous_const.mul Real.continuous_sin).continuousOn fun t ht => mul_ne_zero two_ne_zero (hs t ht)
  have cc₁ : ContinuousOn c₁ (Icc x y) := Complex.continuous_ofReal.comp_continuousOn (d1.neg.add d2)
  have cc₂ : ContinuousOn c₂ (Icc x y) := Complex.continuous_ofReal.comp_continuousOn (d1.add d2)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x y) (f := fun t => ‖α₁ t‖ + ‖α₂ t‖ + ‖β₁ t‖ + ‖β₂ t‖ + ‖c₁ t‖ + ‖c₂ t‖)
    (((((cα₁.norm.continuousOn.add cα₂.norm.continuousOn).add cβ₁.norm.continuousOn).add cβ₂.norm.continuousOn).add cc₁.norm).add cc₂.norm)
  let X : ℝ → ℂ × ℂ := fun t => (u t, v t)
  let X' : ℝ → ℂ × ℂ := fun t => (-Complex.I * g₂ t - c₁ t * u t, -Complex.I * g₁ t - c₂ t * v t)
  have dX : ∀ t ∈ Icc x y, HasDerivAt X (X' t) t := fun t ht => (h.du t (sub ht)).prodMk (h.dv t (sub ht))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK θ₀ (Ioo_subset_Icc_self m0))
  have bX : ∀ t ∈ Icc x y, ‖X' t‖ ≤ K * ‖X t‖ + 0 := fun t ht => by
    have hkt := hK t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hkt
    have nu : ‖u t‖ ≤ ‖X t‖ := norm_fst_le (X t)
    have nv : ‖v t‖ ≤ ‖X t‖ := norm_snd_le (X t)
    have n0 := norm_nonneg (X t)
    have e1 : ∀ (z : ℂ) (s : ℂ), ‖s‖ ≤ ‖X t‖ → ‖z * s‖ ≤ ‖z‖ * ‖X t‖ := fun z s hs => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    have q1 := mul_le_mul_of_nonneg_right hkt n0
    have p1 := mul_nonneg (norm_nonneg (α₁ t)) n0
    have p2 := mul_nonneg (norm_nonneg (α₂ t)) n0
    have p3 := mul_nonneg (norm_nonneg (β₁ t)) n0
    have p4 := mul_nonneg (norm_nonneg (β₂ t)) n0
    have p5 := mul_nonneg (norm_nonneg (c₁ t)) n0
    have p6 := mul_nonneg (norm_nonneg (c₂ t)) n0
    have t1 : ‖-Complex.I * g₂ t - c₁ t * u t‖ ≤ K * ‖X t‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, h2]
      have r1 := (norm_add_le (β₁ t * u t) (β₂ t * v t)).trans (add_le_add (e1 _ _ nu) (e1 _ _ nv))
      have r2 := e1 (c₁ t) _ nu
      linarith
    have t2 : ‖-Complex.I * g₁ t - c₂ t * v t‖ ≤ K * ‖X t‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, h1]
      have r1 := (norm_add_le (α₁ t * u t) (α₂ t * v t)).trans (add_le_add (e1 _ _ nu) (e1 _ _ nv))
      have r2 := e1 (c₂ t) _ nv
      linarith
    rw [add_zero]
    show ‖((-Complex.I * g₂ t - c₁ t * u t, -Complex.I * g₁ t - c₂ t * v t) : ℂ × ℂ)‖ ≤ _
    rw [Prod.norm_mk]
    exact max_le t1 t2
  have X0 : X θ₀ = 0 := by show (u θ₀, v θ₀) = 0; rw [hu, hv]; rfl
  have hXθ : X θ = 0 := by
    rcases le_total θ₀ θ with hle | hle
    · have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := X) (f' := X') (δ := 0) (K := K) (ε := 0) (a := θ₀) (b := θ) (fun t ht => (dX t ⟨m0.1.le.trans ht.1, ht.2.trans m1.2.le⟩).continuousAt.continuousWithinAt)
        (fun t ht => (dX t ⟨m0.1.le.trans ht.1, ht.2.le.trans m1.2.le⟩).hasDerivWithinAt) (by rw [X0, norm_zero]) (fun t ht => bX t ⟨m0.1.le.trans ht.1, ht.2.le.trans m1.2.le⟩) θ ⟨hle, le_rfl⟩
      rw [gronwallBound_ε0_δ0] at hg
      exact norm_le_zero_iff.1 hg
    · have hr : ∀ t ∈ Icc (-θ₀) (-θ), -t ∈ Icc x y := fun t ht => ⟨by linarith [ht.2, m1.1], by linarith [ht.1, m0.2]⟩
      have dY : ∀ t ∈ Icc (-θ₀) (-θ), HasDerivAt (fun t => X (-t)) (-X' (-t)) t := fun t ht => ((dX (-t) (hr t ht)).scomp t (hasDerivAt_neg t)).congr_deriv (by rw [neg_one_smul])
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => X (-t)) (f' := fun t => -X' (-t)) (δ := 0) (K := K) (ε := 0) (a := -θ₀) (b := -θ) (fun t ht => (dY t ht).continuousAt.continuousWithinAt)
        (fun t ht => (dY t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by rw [neg_neg, X0, norm_zero]) (fun t ht => by rw [norm_neg]; exact bX _ (hr t (Ico_subset_Icc_self ht))) (-θ) ⟨by linarith, le_rfl⟩
      rw [gronwallBound_ε0_δ0, neg_neg] at hg
      exact norm_le_zero_iff.1 hg
  exact ⟨congrArg Prod.fst hXθ, congrArg Prod.snd hXθ⟩

/-- **One solution for one value**, up to a factor, at every spin. -/
theorem one_solution (h₁ : AngSol a w k μ l Sm₁ Sp₁) (h₂ : AngSol a w k μ l Sm₂ Sp₂) : ∃ c : ℂ, ∀ θ ∈ Ioo 0 Real.pi, Sm₂ θ = c * Sm₁ θ ∧ Sp₂ θ = c * Sp₁ θ := by
  obtain ⟨θ₀, hθ₀, hne⟩ := h₁.ne
  have cr := cross_zero h₁ h₂ θ₀ hθ₀
  obtain ⟨c, c1, c2⟩ : ∃ c : ℂ, Sm₂ θ₀ - c * Sm₁ θ₀ = 0 ∧ Sp₂ θ₀ - c * Sp₁ θ₀ = 0 := by
    rcases hne with h | h
    · refine ⟨Sm₂ θ₀ / Sm₁ θ₀, by field_simp; ring, ?_⟩
      field_simp
      linear_combination cr
    · refine ⟨Sp₂ θ₀ / Sp₁ θ₀, ?_, by field_simp; ring⟩
      field_simp
      linear_combination -cr
  have p := (h₂.pair).add ((h₁.pair).smul (-c))
  have z := zero_everywhere p (α₁ := fun θ => l + ((μ * a * Real.cos θ : ℝ) : ℂ)) (α₂ := fun θ => Complex.I * ((a * w * Real.sin θ : ℝ) : ℂ)) (β₁ := fun θ => -(Complex.I * ((a * w * Real.sin θ : ℝ) : ℂ)))
    (β₂ := fun θ => l - ((μ * a * Real.cos θ : ℝ) : ℂ)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun θ => by simp only [spin₁]; ring) (fun θ => by simp only [spin₂]; ring) hθ₀ (by linear_combination c1) (by linear_combination c2)
  exact ⟨c, fun θ hθ => ⟨by linear_combination (z θ hθ).1, by linear_combination (z θ hθ).2⟩⟩

end RH.DiracTwistor
