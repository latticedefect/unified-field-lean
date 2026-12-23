import Mathlib

/-!
# Second-order expansions of polynomials, and Hurwitz's theorem with a parameter

* `jet1 P x`, `jet2 P x`: the first and second derivatives of a polynomial `P` at `x`, as a linear and a bilinear form.
* `exists_jet`: `P (x + t h) = P x + t · jet1 P x h + t² ρ(x, h, t)` with `ρ` continuous in all variables and
  `ρ(x, h, 0) = ½ jet2 P x h h`.
* `jet_unique`: such an expansion along a line determines its three coefficients.
* `hurwitz_param`: if `K x z` is continuous in both variables and entire in `z`, and has no zero in the open connected set `U`
  for `x` along a filter tending to `x₀`, then `K x₀` has no zero in `U` unless it vanishes there.
* `im_logDeriv_nonpos`: a polynomial with no zero in the upper half-plane has `Im (A'/A) ≤ 0` on its closure.

Why it is here: these are the analytic tools for the zeros of the heat flow on the complex sphere, on the way to
`LeeYangRotors`.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MvPolynomial Filter Topology

variable {ι : Type*} [Fintype ι]

/-- The first derivative of `P` at `x`: `h ↦ ∑ i, h i ∂ᵢP(x)`. -/
noncomputable def jet1 (P : MvPolynomial ι ℂ) (x : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, (eval x (pderiv i P)) • LinearMap.proj i

theorem jet1_apply (P : MvPolynomial ι ℂ) (x h : ι → ℂ) : jet1 P x h = ∑ i, h i * eval x (pderiv i P) := by
  simp [jet1, mul_comm]

/-- The second derivative of `P` at `x`: `(h, k) ↦ ∑ i j, h i k j ∂ⱼ∂ᵢP(x)`. -/
noncomputable def jet2 (P : MvPolynomial ι ℂ) (x : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ).smulRight (jet1 (pderiv i P) x)

theorem jet2_apply (P : MvPolynomial ι ℂ) (x h k : ι → ℂ) :
    jet2 P x h k = ∑ i, h i * ∑ j, k j * eval x (pderiv j (pderiv i P)) := by
  simp [jet2, jet1_apply]

omit [Fintype ι] in
theorem pderiv_comm' (P : MvPolynomial ι ℂ) (i j : ι) : pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  have h : ⁅(pderiv i : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)),
      (pderiv j : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    simp [Derivation.commutator_apply, pderiv_X, Pi.single_apply, apply_ite]
  have := congrArg (fun D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) => D P) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

theorem jet2_symm (P : MvPolynomial ι ℂ) (x h k : ι → ℂ) : jet2 P x h k = jet2 P x k h := by
  simp only [jet2_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm' P i j]; ring

/-- The second-order expansion with a continuous remainder. -/
theorem exists_jet (P : MvPolynomial ι ℂ) :
    ∃ ρ : (ι → ℂ) × (ι → ℂ) × ℂ → ℂ, Continuous ρ ∧
      (∀ x h t, eval (x + t • h) P = eval x P + t * jet1 P x h + t ^ 2 * ρ (x, h, t)) ∧
      ∀ x h, ρ (x, h, 0) = 1 / 2 * jet2 P x h h := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ => 0, continuous_const, fun x h t => by simp [jet1_apply], fun x h => by simp [jet2_apply]⟩
  | add P Q hP hQ =>
    obtain ⟨ρ, hρ, h1, h2⟩ := hP
    obtain ⟨σ, hσ, k1, k2⟩ := hQ
    refine ⟨fun y => ρ y + σ y, hρ.add hσ, fun x h t => ?_, fun x h => ?_⟩
    · have : jet1 (P + Q) x h = jet1 P x h + jet1 Q x h := by
        simp only [jet1_apply, map_add, mul_add, Finset.sum_add_distrib]
      rw [this, map_add, map_add, h1, k1]; ring
    · have : jet2 (P + Q) x h h = jet2 P x h h + jet2 Q x h h := by
        simp only [jet2_apply, map_add, mul_add, Finset.sum_add_distrib]
      simp only [this, h2, k2]; ring
  | mul_X P k hP =>
    obtain ⟨ρ, hρ, h1, h2⟩ := hP
    have e1 : ∀ x h, jet1 (P * X k) x h = jet1 P x h * x k + eval x P * h k := by
      intro x h
      simp only [jet1_apply, pderiv_mul, pderiv_X, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single k]
        · simp; ring
        · intro i _ hi; simp [Pi.single_apply, hi.symm]
        · simp
    have e2 : ∀ x h, jet2 (P * X k) x h h = jet2 P x h h * x k + 2 * (h k * jet1 P x h) := by
      intro x h
      have : ∀ i, jet1 (pderiv i (P * X k)) x h
          = jet1 (pderiv i P) x h * x k + eval x (pderiv i P) * h k + (if k = i then jet1 P x h else 0) := by
        intro i
        rw [pderiv_mul, pderiv_X]
        have : jet1 (pderiv i P * X k + P * (Pi.single i 1 : ι → MvPolynomial ι ℂ) k) x h
            = jet1 (pderiv i P * X k) x h + jet1 (P * (Pi.single i 1 : ι → MvPolynomial ι ℂ) k) x h := by
          simp only [jet1_apply, map_add, mul_add, Finset.sum_add_distrib]
        rw [this]
        have e1' : jet1 (pderiv i P * X k) x h = jet1 (pderiv i P) x h * x k + eval x (pderiv i P) * h k := by
          simp only [jet1_apply, pderiv_mul, pderiv_X, map_add, map_mul, eval_X, mul_add, Finset.sum_add_distrib,
            Finset.sum_mul]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => by ring
          · rw [Finset.sum_eq_single k]
            · simp; ring
            · intro i _ hi; simp [Pi.single_apply, hi.symm]
            · simp
        rw [e1']
        by_cases hik : k = i
        · subst hik; simp
        · simp [Pi.single_apply, Ne.symm hik, hik, jet1_apply]
      simp only [jet2, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.smul_apply,
        smul_eq_mul, this, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      rw [show ∑ i, h i * (if k = i then jet1 P x h else 0) = h k * jet1 P x h by simp]
      rw [show ∑ i, h i * (eval x (pderiv i P) * h k) = h k * jet1 P x h by
        rw [jet1_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      rw [show ∑ i, h i * (jet1 (pderiv i P) x h * x k) = ∑ i, h i * jet1 (pderiv i P) x h * x k from
        Finset.sum_congr rfl fun i _ => by ring]
      ring
    refine ⟨fun y => ρ y * (y.1 k + y.2.2 * y.2.1 k) + y.2.1 k * jet1 P y.1 y.2.1, ?_, fun x h t => ?_, fun x h => ?_⟩
    · have : Continuous fun y : (ι → ℂ) × (ι → ℂ) × ℂ => jet1 P y.1 y.2.1 := by
        simp only [jet1_apply]
        refine continuous_finset_sum _ fun i _ => ?_
        exact ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).mul
          ((MvPolynomial.continuous_eval _).comp continuous_fst)
      fun_prop
    · rw [e1, map_mul, map_mul, eval_X, eval_X, h1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [e2, h2, zero_mul, add_zero]; ring

/-- Two second-order expansions of one function of `t` have the same coefficients. -/
theorem jet_unique {a b a' b' : ℂ} {r r' : ℂ → ℂ} (hr : ContinuousAt r 0) (hr' : ContinuousAt r' 0)
    (h : ∀ t, a + t * b + t ^ 2 * r t = a' + t * b' + t ^ 2 * r' t) : a = a' ∧ b = b' ∧ r 0 = r' 0 := by
  have ha : a = a' := by simpa using h 0
  subst ha
  have h1 : ∀ t ≠ 0, b + t * r t = b' + t * r' t := by
    intro t ht
    have := h t
    apply mul_left_cancel₀ ht
    linear_combination this
  have hb : b = b' := by
    have l1 : Tendsto (fun t => b + t * r t) (𝓝[≠] (0 : ℂ)) (𝓝 (b + 0 * r 0)) :=
      ((continuousAt_const.add (continuousAt_id.mul hr)).tendsto).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun t => b' + t * r' t) (𝓝[≠] (0 : ℂ)) (𝓝 (b' + 0 * r' 0)) :=
      ((continuousAt_const.add (continuousAt_id.mul hr')).tendsto).mono_left nhdsWithin_le_nhds
    have e : (fun t => b + t * r t) =ᶠ[𝓝[≠] (0 : ℂ)] fun t => b' + t * r' t :=
      eventually_nhdsWithin_of_forall fun t ht => h1 t ht
    have := tendsto_nhds_unique (l1.congr' e) l2
    simpa using this
  subst hb
  refine ⟨rfl, rfl, ?_⟩
  have h2 : ∀ t ≠ 0, r t = r' t := fun t ht => mul_left_cancel₀ ht (by linear_combination h1 t ht)
  have l1 : Tendsto r (𝓝[≠] (0 : ℂ)) (𝓝 (r 0)) := hr.tendsto.mono_left nhdsWithin_le_nhds
  have l2 : Tendsto r' (𝓝[≠] (0 : ℂ)) (𝓝 (r' 0)) := hr'.tendsto.mono_left nhdsWithin_le_nhds
  have e : r =ᶠ[𝓝[≠] (0 : ℂ)] r' := eventually_nhdsWithin_of_forall fun t ht => h2 t ht
  exact tendsto_nhds_unique (l1.congr' e) l2

/-- **Hurwitz's theorem with a parameter.** -/
theorem hurwitz_param {X : Type*} [TopologicalSpace X] {K : X → ℂ → ℂ} (hK : Continuous (Function.uncurry K))
    (hd : ∀ x, Differentiable ℂ (K x)) {l : Filter X} [l.NeBot] {x₀ : X} (hl : l ≤ 𝓝 x₀) {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hne : ∀ᶠ x in l, ∀ z ∈ U, K x z ≠ 0) {z₁ : ℂ} (hz₁ : z₁ ∈ U) (h₁ : K x₀ z₁ ≠ 0) :
    ∀ z ∈ U, K x₀ z ≠ 0 := by
  intro z₀ hz₀ h0
  have han : AnalyticOnNhd ℂ (K x₀) U := (hd x₀).differentiableOn.analyticOnNhd hU
  have hev : ∀ᶠ z in 𝓝[≠] z₀, K x₀ z ≠ 0 := by
    refine (han z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => h₁ ?_
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀ h hz₁
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, Metric.closedBall z₀ r ⊆ {z | z ∈ U ∧ (z ≠ z₀ → K x₀ z ≠ 0)} :=
    Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (hU.mem_nhds hz₀) (eventually_nhdsWithin_iff.1 hev))
  have hsne : (Metric.sphere z₀ r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn hsne (hd x₀).continuous.norm.continuousOn
  have hε : 0 < ‖K x₀ w‖ :=
    norm_pos_iff.2 ((hrU (Metric.sphere_subset_closedBall hw)).2 (Metric.ne_of_mem_sphere hw hr.ne'))
  set ε := ‖K x₀ w‖
  have hclose : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ Metric.closedBall z₀ r, ‖K x z - K x₀ z‖ < ε / 3 := by
    refine (isCompact_closedBall z₀ r).eventually_forall_of_forall_eventually fun z _ => ?_
    have hc : Continuous fun p : X × ℂ => ‖K p.1 p.2 - K x₀ p.2‖ :=
      (hK.sub ((hd x₀).continuous.comp continuous_snd)).norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
  obtain ⟨x, hx1, hx2⟩ := ((Filter.Eventually.filter_mono hl hclose).and hne).exists
  have hb : ∀ z ∈ frontier (Metric.ball z₀ r), ‖(K x z)⁻¹‖ ≤ (2 * ε / 3)⁻¹ := by
    intro z hz
    rw [frontier_ball z₀ hr.ne'] at hz
    have h2 : ε ≤ ‖K x₀ z‖ := hmin hz
    have h3 := hx1 z (Metric.sphere_subset_closedBall hz)
    have h4 : ‖K x₀ z‖ ≤ ‖K x z‖ + ‖K x z - K x₀ z‖ := by
      have := norm_sub_le (K x z) (K x z - K x₀ z); simpa using this
    rw [norm_inv]
    exact inv_anti₀ (by positivity) (by linarith)
  have hdc : DiffContOnCl ℂ (fun z => (K x z)⁻¹) (Metric.ball z₀ r) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball z₀ hr.ne'] at hz
    exact ((hd x z).inv (hx2 z (hrU hz).1)).differentiableWithinAt
  have h5 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hb
    (subset_closure (Metric.mem_ball_self hr))
  have h6 := hx1 z₀ (Metric.mem_closedBall_self hr.le)
  rw [h0, sub_zero] at h6
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.2 (hx2 z₀ hz₀)) (by positivity)] at h5
  linarith

/-- A complex polynomial with no zero in the open upper half-plane has `Im (A'/A) ≤ 0` at every point of the closed upper
half-plane where it does not vanish. -/
theorem im_logDeriv_nonpos {A : Polynomial ℂ} (hA : ∀ z : ℂ, 0 < z.im → A.eval z ≠ 0) {z : ℂ} (hz : 0 ≤ z.im)
    (hAz : A.eval z ≠ 0) : (A.derivative.eval z / A.eval z).im ≤ 0 := by
  rw [(IsAlgClosed.splits A).eval_derivative_div_eval_of_ne_zero hAz]
  refine Multiset.sum_induction (fun y : ℂ => y.im ≤ 0) _ (fun a b ha hb => ?_) (by simp) fun y hy => ?_
  · simp only [Complex.add_im]; linarith
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hy
  have hw0 : A.eval w = 0 := (Polynomial.mem_roots'.1 hw).2
  have hwim : w.im ≤ 0 := not_lt.1 fun h => hA w h hw0
  simp only [one_div, Complex.inv_im, Complex.sub_im]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)

end RH.RotorLeeYang
