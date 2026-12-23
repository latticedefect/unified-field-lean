import Vendor.Whole.Dec23.RotorLeeYang.SphereChart

/-!
# The heat flow on the sphere creates no zeros in the Lie ball

The polynomials homogeneous of degree `N` in `(X₀, X)` are given coordinates by a linear equivalence `e` from `Fin n → ℂ`. In
these, `opOf e L` is the matrix of an operator `L` that preserves them, and `ZeroFree e` is the open set of polynomials with no
zero on the closed Lie ball.

* `no_first_zero`: along `exp(t (Δ + ε K))`, `K = X₁∂₀ + X₀∂₁`, `ε > 0`, a zero-free start stays zero-free if no zero of the flow
  is degenerate;
* `generic_dense`: that holds for a dense set of starting points (the exceptional set is the image of a space of smaller real
  dimension);
* `heat_closure`: for the heat flow itself, a zero-free start stays in the closure of the zero-free set.

Why it is here: letting `t → ∞` in `heat_closure` gives the non-vanishing of the mean over the sphere, which integrates out one
spin of a rotor model.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MvPolynomial Filter Topology

variable {m : ℕ}

/-- Hurwitz's theorem at a simple zero: nearby functions have a zero nearby. -/
theorem hurwitz_simple {X : Type*} [TopologicalSpace X] {K : X → ℂ → ℂ} (hK : Continuous (Function.uncurry K))
    (hd : ∀ x, Differentiable ℂ (K x)) {l : Filter X} [l.NeBot] {x₀ : X} (hl : l ≤ 𝓝 x₀) {r : ℝ} (hr : 0 < r)
    (h0 : K x₀ 0 = 0) {a : ℂ} (ha : a ≠ 0) (hda : HasDerivAt (K x₀) a 0) :
    ¬ ∀ᶠ x in l, ∀ z ∈ Metric.ball (0 : ℂ) r, K x z ≠ 0 := by
  intro hne
  by_cases h : ∃ z₁ ∈ Metric.ball (0 : ℂ) r, K x₀ z₁ ≠ 0
  · obtain ⟨z₁, hz₁, h₁⟩ := h
    exact hurwitz_param hK hd hl Metric.isOpen_ball (convex_ball _ _).isPreconnected hne hz₁ h₁ 0 (Metric.mem_ball_self hr) h0
  · push Not at h
    have : K x₀ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz using h z hz
    exact ha (hda.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq this))

theorem exp_neg_mul_exp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) :
    NormedSpace.exp (-a) * NormedSpace.exp a = 1 := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl a)), neg_add_cancel, NormedSpace.exp_zero]

/-! ## Operators on the homogeneous polynomials -/

/-- The Euler operator as a linear map. -/
noncomputable def eulerL : MvPolynomial (Idx m) ℂ →ₗ[ℂ] MvPolynomial (Idx m) ℂ :=
  ∑ j : Fin (m + 2), (LinearMap.mulLeft ℂ (X (some j))) ∘ₗ (pderiv (some j)).toLinearMap

theorem eulerL_apply (F : MvPolynomial (Idx m) ℂ) : eulerL F = euler F := by simp [eulerL, euler]

/-- The Laplacian as a linear map. -/
noncomputable def lapL : MvPolynomial (Idx m) ℂ →ₗ[ℂ] MvPolynomial (Idx m) ℂ :=
  (LinearMap.mulLeft ℂ (X none ^ 2)) ∘ₗ (∑ j : Fin (m + 2), (pderiv (some j)).toLinearMap ∘ₗ (pderiv (some j)).toLinearMap)
    - eulerL ∘ₗ eulerL - (m : ℂ) • eulerL

theorem lapL_apply (F : MvPolynomial (Idx m) ℂ) : lapL F = lap F := by
  simp [lapL, lap, eulerL_apply, LinearMap.sum_apply, Finset.mul_sum]

/-- The operator `X₁∂₀ + X₀∂₁`; its flow contracts the Lie ball. -/
noncomputable def boostL : MvPolynomial (Idx m) ℂ →ₗ[ℂ] MvPolynomial (Idx m) ℂ :=
  (LinearMap.mulLeft ℂ (X (some 0))) ∘ₗ (pderiv none).toLinearMap + (LinearMap.mulLeft ℂ (X none)) ∘ₗ (pderiv (some 0)).toLinearMap

theorem boostL_apply (F : MvPolynomial (Idx m) ℂ) :
    boostL F = X (some 0) * pderiv none F + X none * pderiv (some 0) F := by simp [boostL]

theorem boost_hom {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N) : (boostL F).IsHomogeneous N := by
  rw [boostL_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hF
    rw [hF, pderiv_C, pderiv_C, mul_zero, mul_zero, add_zero]; exact isHomogeneous_zero _ _ _
  · have h1 := (isHomogeneous_X ℂ (some 0 : Idx m)).mul (hF.pderiv (i := none))
    have h2 := (isHomogeneous_X ℂ (none : Idx m)).mul (hF.pderiv (i := some 0))
    rw [show 1 + (N - 1) = N by omega] at h1 h2
    exact h1.add h2

/-- On the cone the contraction is the radial derivative. -/
theorem eval_boost {F : MvPolynomial (Idx m) ℂ} {N : ℕ} (hF : F.IsHomogeneous N) (q : Fin (m + 1) → ℂ) :
    eval (conePt q) (boostL F) = N * eval (conePt q) F - jet1 (pull F) q q := by
  rw [jet1_pull, ← hom_jet1_self hF, ← map_sub, boostL_apply, jet1_apply, Fintype.sum_option, Fin.sum_univ_succ]
  have h : ∀ i : Fin (m + 1), (conePt q - dcone q q) (some i.succ) = 0 := by intro i; simp [dcone]
  have hq : q ⬝ᵥ q = qq q := by simp [qq, dotProduct, sq]
  simp only [h, zero_mul, Finset.sum_const_zero, add_zero, map_add, map_mul, eval_X, Pi.sub_apply, conePt_none, conePt_zero,
    dcone, Option.elim, Fin.cons_zero, hq]
  ring

section Coord

variable {N n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] homogeneousSubmodule (Idx m) ℂ N)

/-- The matrix of an operator preserving the homogeneous polynomials. -/
noncomputable def opOf (L : MvPolynomial (Idx m) ℂ →ₗ[ℂ] MvPolynomial (Idx m) ℂ)
    (hL : ∀ F ∈ homogeneousSubmodule (Idx m) ℂ N, L F ∈ homogeneousSubmodule (Idx m) ℂ N) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (e.symm.toLinearMap ∘ₗ L.restrict hL ∘ₗ e.toLinearMap)

theorem opOf_apply (L : MvPolynomial (Idx m) ℂ →ₗ[ℂ] MvPolynomial (Idx m) ℂ)
    (hL : ∀ F ∈ homogeneousSubmodule (Idx m) ℂ N, L F ∈ homogeneousSubmodule (Idx m) ℂ N) (x : Fin n → ℂ) :
    (e (opOf e L hL x) : MvPolynomial (Idx m) ℂ) = L (e x) := by
  simp [opOf]

/-- The heat operator. -/
noncomputable def heatOp : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  opOf e lapL fun F hF => by rw [mem_homogeneousSubmodule, lapL_apply]; exact lap_hom hF

/-- The contraction. -/
noncomputable def boostOp : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  opOf e boostL fun F hF => by rw [mem_homogeneousSubmodule]; exact boost_hom hF

/-- The polynomial with the coordinates `x`. -/
noncomputable def poly (x : Fin n → ℂ) : MvPolynomial (Idx m) ℂ := (e x : MvPolynomial (Idx m) ℂ)

theorem poly_hom (x : Fin n → ℂ) : (poly e x).IsHomogeneous N := (e x).2
theorem poly_add (x y : Fin n → ℂ) : poly e (x + y) = poly e x + poly e y := by simp [poly]
theorem poly_sub (x y : Fin n → ℂ) : poly e (x - y) = poly e x - poly e y := by simp [poly]
theorem poly_smul (a : ℂ) (x : Fin n → ℂ) : poly e (a • x) = a • poly e x := by simp [poly]
theorem poly_symm {F : MvPolynomial (Idx m) ℂ} (hF : F.IsHomogeneous N) : ∃ x, poly e x = F :=
  ⟨e.symm ⟨F, hF⟩, by simp [poly]⟩
theorem poly_symm_apply {F : MvPolynomial (Idx m) ℂ} (hF : F.IsHomogeneous N) : poly e (e.symm ⟨F, hF⟩) = F := by simp [poly]
theorem poly_inj {x y : Fin n → ℂ} (h : poly e x = poly e y) : x = y := e.injective (Subtype.ext h)
theorem poly_heat (x : Fin n → ℂ) : poly e (heatOp e x) = lap (poly e x) := by
  rw [poly, heatOp, opOf_apply, lapL_apply]; rfl
theorem poly_boost (x : Fin n → ℂ) : poly e (boostOp e x) = boostL (poly e x) := opOf_apply _ _ _ _

theorem poly_expand (x : Fin n → ℂ) : poly e x = ∑ k, x k • poly e (Pi.single k 1) := by
  have hx : x = ∑ k, x k • (Pi.single k 1 : Fin n → ℂ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [poly, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]

/-- Evaluation is continuous in the coefficients and the point. -/
theorem continuous_ev {X : Type*} [TopologicalSpace X] {a : X → Fin n → ℂ} {b : X → Fin (m + 1) → ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => eval (conePt (b x)) (poly e (a x)) := by
  have h : (fun x => eval (conePt (b x)) (poly e (a x))) = fun x => ∑ k, a x k * eval (conePt (b x)) (poly e (Pi.single k 1)) := by
    funext x; rw [poly_expand, map_sum]; simp only [smul_eval]
  rw [h]
  refine continuous_finset_sum _ fun k _ => ((continuous_apply k).comp ha).mul ?_
  exact (MvPolynomial.continuous_eval _).comp (continuous_conePt.comp hb)

attribute [irreducible] poly

/-- The polynomials with no zero on the closed Lie ball. -/
def ZeroFree : Set (Fin n → ℂ) := {x | ∀ q, CBall q → eval (conePt q) (poly e x) ≠ 0}

theorem isOpen_ne_on_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Φ : X × Y → ℂ} (hΦ : Continuous Φ)
    {K : Set Y} (hK : IsCompact K) : IsOpen {x | ∀ y ∈ K, Φ (x, y) ≠ 0} := by
  rw [isOpen_iff_eventually]
  intro x hx
  exact hK.eventually_forall_of_forall_eventually fun y hy => hΦ.continuousAt.eventually_ne (hx y hy)

theorem isOpen_zeroFree : IsOpen (ZeroFree e) := by
  have h := isOpen_ne_on_compact (continuous_ev e (continuous_fst (X := Fin n → ℂ) (Y := Fin (m + 1) → ℂ)) continuous_snd)
    isCompact_cball
  exact h

/-- The flow `exp(t (Δ + ε K))`. -/
noncomputable def flow (ε : ℝ) (t : ℝ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  NormedSpace.exp ((t : ℂ) • (heatOp e + (ε : ℂ) • boostOp e))

theorem flow_zero (ε : ℝ) : flow e ε 0 = 1 := by
  have : ((0 : ℝ) : ℂ) • (heatOp e + (ε : ℂ) • boostOp e) = 0 := by ext x i; simp
  rw [flow, this, NormedSpace.exp_zero]

theorem hasDerivAt_flow (ε : ℝ) (x : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun s => flow e ε s x) ((heatOp e + (ε : ℂ) • boostOp e) (flow e ε t x)) t := by
  have h1 : HasDerivAt (fun s : ℝ => flow e ε s) ((heatOp e + (ε : ℂ) • boostOp e) * flow e ε t) t := by
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (heatOp e + (ε : ℂ) • boostOp e) (t : ℂ)).scomp t h0
    rw [one_smul] at this; exact this
  have h2 := ((ContinuousLinearMap.apply ℂ (Fin n → ℂ) x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
  exact h2

/-- No zero of the flow from `x` is degenerate. -/
def Generic (ε : ℝ) (x : Fin n → ℂ) : Prop :=
  ∀ (t : ℝ) (q : Fin (m + 1) → ℂ), eval (conePt q) (poly e (flow e ε t x)) = 0 →
    jet1 (pull (poly e (flow e ε t x))) q ≠ 0

theorem differentiable_eval_line {κ : Type*} [Fintype κ] (P : MvPolynomial κ ℂ) (a v : κ → ℂ) :
    Differentiable ℂ fun z : ℂ => eval (a + z • v) P := by
  simp only [MvPolynomial.eval_eq]; fun_prop

theorem hasDerivAt_eval_line {κ : Type*} [Fintype κ] (P : MvPolynomial κ ℂ) (a v : κ → ℂ) :
    HasDerivAt (fun z : ℂ => eval (a + z • v) P) (jet1 P a v) 0 := by
  obtain ⟨ρ, hρ, h1, -⟩ := exists_jet P
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : Tendsto (fun t : ℂ => jet1 P a v + t * ρ (a, v, t)) (𝓝[≠] (0 : ℂ)) (𝓝 (jet1 P a v + 0 * ρ (a, v, 0))) := by
    refine (Continuous.tendsto ?_ (0 : ℂ)).mono_left nhdsWithin_le_nhds
    fun_prop
  rw [zero_mul, add_zero] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [zero_add, h1, zero_smul, add_zero, smul_eq_mul]; field_simp; ring

/-- **No first zero.** -/
theorem no_first_zero {ε : ℝ} (hε : 0 < ε) {x : Fin n → ℂ} (hx : x ∈ ZeroFree e) (hgen : Generic e ε x) {t : ℝ} (ht : 0 ≤ t) :
    flow e ε t x ∈ ZeroFree e := by
  by_contra hcon
  have hcont : Continuous fun s => flow e ε s x :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_flow e ε x s).continuousAt
  set T : Set ℝ := Set.Ici 0 ∩ {s | flow e ε s x ∉ ZeroFree e} with hT
  have hTc : IsClosed T := isClosed_Ici.inter ((isOpen_zeroFree e).isClosed_compl.preimage hcont)
  have hTb : BddBelow T := ⟨0, fun s hs => hs.1⟩
  set t₀ := sInf T
  have ht₀ : t₀ ∈ T := hTc.csInf_mem ⟨t, ht, hcon⟩ hTb
  have ht₀pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀.1 fun h => ht₀.2 ?_
    rw [← h, flow_zero]; exact hx
  have hbefore : ∀ s, 0 ≤ s → s < t₀ → flow e ε s x ∈ ZeroFree e := fun s h0 hs => by
    by_contra h; exact absurd (csInf_le hTb ⟨h0, h⟩) (not_le.2 hs)
  set F : MvPolynomial (Idx m) ℂ := (poly e (flow e ε t₀ x)) with hFdef
  have hF : F.IsHomogeneous N := poly_hom e _
  -- no zero in the open ball at time `t₀`
  have hopen : ∀ q, Ball q → eval (conePt q) F ≠ 0 := by
    intro q hq h0
    have hd := hgen t₀ q h0
    obtain ⟨v, hv⟩ : ∃ v, jet1 (pull F) q v ≠ 0 := DFunLike.ne_iff.1 hd
    have hc : Continuous fun z : ℂ => q + z • v := by fun_prop
    obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hc) 0 (by simpa using hq)
    let K : ℝ → ℂ → ℂ := fun s z => eval (conePt (q + z • v)) (poly e (flow e ε s x))
    have hK : Continuous (Function.uncurry K) := 
      continuous_ev e (hcont.comp continuous_fst) (hc.comp continuous_snd)
    refine hurwitz_simple (l := 𝓝[<] t₀) hK (fun s => ?_) nhdsWithin_le_nhds hr (by simpa [K] using h0) hv ?_ ?_
    · simp only [K, ← eval_pull]; exact differentiable_eval_line _ _ _
    · simp only [K, ← eval_pull]; exact hasDerivAt_eval_line _ _ _
    · filter_upwards [Ioo_mem_nhdsLT ht₀pos] with s hs z hz
      exact hbefore s hs.1.le hs.2 _ (hrB hz).cball
  -- a zero in the closed ball at time `t₀`
  obtain ⟨q, hq, h0⟩ : ∃ q, CBall q ∧ eval (conePt q) F = 0 := by
    have := ht₀.2; simp only [Set.mem_ofPred_eq, ZeroFree, not_forall, not_not] at this
    obtain ⟨q, hq, h⟩ := this; exact ⟨q, hq, h⟩
  have hd := hgen t₀ q h0
  obtain ⟨v, hv⟩ : ∃ v, jet1 (pull F) q v ≠ 0 := DFunLike.ne_iff.1 hd
  obtain ⟨c, w, hc0, hcd, hcB, hcw⟩ := static_curve hF hopen hq h0 hd
  obtain ⟨ρ, hρ, h1, -⟩ := exists_jet (pull F)
  -- the rescaled functions
  let K : ((Fin (m + 1) → ℂ) × (Fin n → ℂ) × ℝ) → ℂ → ℂ := fun p β =>
    jet1 (pull F) q (p.1 + β • v) + p.2.2 * ρ (q, p.1 + β • v, p.2.2)
      - eval (conePt (q + (p.2.2 : ℂ) • (p.1 + β • v))) (poly e p.2.1)
  have hj : Continuous fun u : Fin (m + 1) → ℂ => jet1 (pull F) q u := LinearMap.continuous_of_finiteDimensional _
  have hK : Continuous (Function.uncurry K) := by
    have c1 : Continuous fun p : ((Fin (m + 1) → ℂ) × (Fin n → ℂ) × ℝ) × ℂ => p.1.1 + p.2 • v := by fun_prop
    refine ((hj.comp c1).add ?_).sub (continuous_ev e (by fun_prop) (by fun_prop))
    fun_prop
  have hKd : ∀ p, Differentiable ℂ (K p) := by
    intro p
    have d1 : Differentiable ℂ fun β : ℂ => eval (conePt (q + (p.2.2 : ℂ) • (p.1 + β • v))) (poly e p.2.1) := by
      simp only [← eval_pull]; simp only [MvPolynomial.eval_eq]; fun_prop
    refine Differentiable.sub ?_ d1
    by_cases hp : p.2.2 = 0
    · simp only [hp, Complex.ofReal_zero, zero_mul, add_zero, map_add, map_smul]; fun_prop
    · have hp' : (p.2.2 : ℂ) ≠ 0 := by exact_mod_cast hp
      have : (fun β : ℂ => jet1 (pull F) q (p.1 + β • v) + p.2.2 * ρ (q, p.1 + β • v, p.2.2))
          = fun β : ℂ => (p.2.2 : ℂ)⁻¹ * eval (q + (p.2.2 : ℂ) • (p.1 + β • v)) (pull F) := by
        funext β; rw [h1, eval_pull, h0]; field_simp; ring
      rw [this]
      refine Differentiable.const_mul ?_ _
      simp only [MvPolynomial.eval_eq]; fun_prop
  -- the parameters along the curve
  let a : ℝ → Fin (m + 1) → ℂ := fun τ => (τ : ℂ)⁻¹ • (((1 - ε * τ : ℝ) : ℂ) • c τ - q)
  let s : ℝ → Fin n → ℂ := fun τ => (τ : ℂ)⁻¹ • (flow e ε t₀ x - flow e ε (t₀ - τ) x)
  let B := heatOp e + (ε : ℂ) • boostOp e
  let p₀ : (Fin (m + 1) → ℂ) × (Fin n → ℂ) × ℝ := (w - (ε : ℂ) • q, B (flow e ε t₀ x), 0)
  have ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 (w - (ε : ℂ) • q)) := by
    have hl : HasDerivAt (fun τ : ℝ => ((1 - ε * τ : ℝ) : ℂ)) (-(ε : ℂ)) 0 := by
      have : HasDerivAt (fun τ : ℝ => 1 - ε * τ) (-ε) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ε).const_sub 1
      simpa using this.ofReal_comp
    have hprod := hl.fun_smul hcd
    have h2 := hprod.tendsto_slope_zero_right
    simp only [zero_add, hc0, mul_zero, sub_zero, Complex.ofReal_one, one_smul] at h2
    refine (h2.congr fun τ => ?_).trans (le_of_eq ?_)
    · simp only [a, ← Complex.ofReal_inv]; exact (Complex.coe_smul _ _).symm
    · congr 1; rw [neg_smul]; abel
  have hs : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 (B (flow e ε t₀ x))) := by
    have h2 : HasDerivAt (fun τ : ℝ => flow e ε (t₀ - τ) x) (-(B (flow e ε t₀ x))) 0 := by
      have h3 : HasDerivAt (fun τ : ℝ => t₀ - τ) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub t₀
      have h4 := hasDerivAt_flow e ε x (t₀ - 0)
      have h5 := h4.scomp (0 : ℝ) h3
      rw [sub_zero, neg_one_smul] at h5; exact h5
    have h3 := h2.neg.tendsto_slope_zero_right
    simp only [zero_add, neg_neg] at h3
    refine h3.congr fun τ => ?_
    simp only [s, Pi.neg_apply, sub_zero]
    rw [← Complex.ofReal_inv, Complex.coe_smul]
    congr 1; abel
  have hτ : Tendsto (fun τ : ℝ => τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun τ : ℝ => (a τ, s τ, τ)) (𝓝[>] (0 : ℝ)) (𝓝 p₀) := ha.prodMk_nhds (hs.prodMk_nhds hτ)
  -- the limit is `β ↦ β · d(pull F)(q)[v]`
  have hK0 : ∀ β, K p₀ β = β * jet1 (pull F) q v := by
    intro β
    simp only [K, p₀, B, Complex.ofReal_zero, zero_mul, add_zero, zero_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, map_add, map_smul, map_sub, poly_add, poly_smul, poly_heat, poly_boost,
      smul_eval, smul_eq_mul]
    rw [← hFdef, eval_boost hF, h0, hcw]; ring
  set r : ℝ := ε / (3 * (eunorm v + 1)) with hr
  have hvn := eunorm_nonneg v
  have hrpos : 0 < r := by positivity
  refine hurwitz_simple (l := Filter.map (fun τ : ℝ => (a τ, s τ, τ)) (𝓝[>] (0 : ℝ))) hK hKd hlim hrpos (by rw [hK0, zero_mul]) hv ?_ ?_
  · have : K p₀ = fun β => β * jet1 (pull F) q v := funext hK0
    rw [this]; simpa using (hasDerivAt_id (0 : ℂ)).mul_const (jet1 (pull F) q v)
  · rw [eventually_map]
    have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ε * τ ≤ 1 ∧ τ < t₀ := by
      have h2 : Tendsto (fun τ : ℝ => ε * τ) (𝓝[>] (0 : ℝ)) (𝓝 (ε * 0)) := hτ.const_mul ε
      rw [mul_zero] at h2
      exact ((h2.eventually_lt_const one_pos).mono fun _ h => h.le).and (hτ.eventually_lt_const ht₀pos)
    filter_upwards [hcB, hsmall, self_mem_nhdsWithin] with τ hcτ hsm hτpos β hβ hzero
    have hτpos : 0 < τ := hτpos
    have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτpos.ne'
    have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hpt : q + (τ : ℂ) • (a τ + β • v) = ((1 - ε * τ : ℝ) : ℂ) • c τ + ((ε * τ : ℝ) : ℂ) • ((β / ε) • v) := by
      funext i
      simp only [a, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast; field_simp; ring
    have hball : Ball (q + (τ : ℂ) • (a τ + β • v)) := by
      rw [hpt]
      refine ball_mix hcτ ?_ (mul_pos hε hτpos) hsm.1
      have h2 : eunorm ((β / ε) • v) = ‖β‖ / ε * eunorm v := by
        have : (WithLp.toLp 2 ((β / ε) • v) : EuclideanSpace ℂ (Fin (m + 1))) = (β / ε) • WithLp.toLp 2 v := by ext i; simp
        rw [eunorm, this, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]; rfl
      have h3 : ‖β‖ < r := by simpa using hβ
      rw [h2]
      have h4 : ‖β‖ / ε < 1 / (3 * (eunorm v + 1)) := by
        rw [div_lt_iff₀ hε]; calc ‖β‖ < r := h3
          _ = _ := by rw [hr]; ring
      calc ‖β‖ / ε * eunorm v ≤ ‖β‖ / ε * (eunorm v + 1) := by gcongr; linarith
        _ < 1 / (3 * (eunorm v + 1)) * (eunorm v + 1) := by gcongr
        _ = 1 / 3 := by field_simp
    refine hbefore (t₀ - τ) (by linarith [hsm.2]) (by linarith) _ hball.cball ?_
    -- `τ K = ` the value of the flow at time `t₀ - τ`
    have h5 : flow e ε (t₀ - τ) x = flow e ε t₀ x - (τ : ℂ) • s τ := by
      simp only [s, smul_smul, mul_inv_cancel₀ hτc, one_smul]; abel
    have h6 : (τ : ℂ) * K (a τ, s τ, τ) β = eval (conePt (q + (τ : ℂ) • (a τ + β • v))) (poly e (flow e ε (t₀ - τ) x)) := by
      rw [h5, poly_sub, poly_smul, map_sub, smul_eval, ← hFdef]
      rw [← eval_pull F, h1, eval_pull, h0]
      simp only [K]; ring
    rw [← h6, hzero, mul_zero]

/-! ## Generic starting points -/

theorem contDiff_eval {κ : Type*} [Fintype κ] (P : MvPolynomial κ ℂ) : ContDiff ℝ 1 fun q : κ → ℂ => eval q P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P k hP =>
    simp only [map_mul, eval_X]
    exact hP.mul (contDiff_apply ℝ ℂ k)

/-- The affine polynomial `α + ∑ β_j q_j`, as a homogeneous polynomial of degree `N ≥ 1` on the cone. -/
noncomputable def affP (N : ℕ) (z : ℂ × (Fin (m + 1) → ℂ)) : MvPolynomial (Idx m) ℂ :=
  z.1 • (C (1 / 2) * (X none + X (some 0))) ^ N
    + ∑ j, z.2 j • ((C (1 / 2) * (X none + X (some 0))) ^ (N - 1) * (C (1 / 2) * X (some j.succ)))

theorem affP_hom {N : ℕ} (hN : 1 ≤ N) (z : ℂ × (Fin (m + 1) → ℂ)) : (affP N z).IsHomogeneous N := by
  have hA : (C (1 / 2) * (X none + X (some 0)) : MvPolynomial (Idx m) ℂ).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Idx m) (1 / 2 : ℂ)).mul ((isHomogeneous_X ℂ (none : Idx m)).add (isHomogeneous_X ℂ (some 0)))
  have hB : ∀ j : Fin (m + 1), (C (1 / 2) * X (some j.succ) : MvPolynomial (Idx m) ℂ).IsHomogeneous 1 := fun j => by
    simpa using (isHomogeneous_C (Idx m) (1 / 2 : ℂ)).mul (isHomogeneous_X ℂ (some j.succ : Idx m))
  have hs : ∀ (a : ℂ) {P : MvPolynomial (Idx m) ℂ}, P.IsHomogeneous N → (a • P).IsHomogeneous N := fun a P hP => by
    have := (isHomogeneous_C (Idx m) a).mul hP
    rwa [zero_add, ← smul_eq_C_mul] at this
  refine IsHomogeneous.add (hs _ ?_) (IsHomogeneous.sum _ _ _ fun j _ => hs _ ?_)
  · simpa using hA.pow N
  · have := (hA.pow (N - 1)).mul (hB j)
    rwa [show 1 * (N - 1) + 1 = N by omega] at this

theorem pull_affP (N : ℕ) (z : ℂ × (Fin (m + 1) → ℂ)) : pull (affP N z) = C z.1 + ∑ j, C (z.2 j) * X j := by
  have h1 : pull (C (1 / 2) * (X none + X (some 0)) : MvPolynomial (Idx m) ℂ) = 1 := by
    have : (C (1 / 2) : MvPolynomial (Fin (m + 1)) ℂ) * 2 = 1 := by
      rw [show (2 : MvPolynomial (Fin (m + 1)) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    simp only [pull, map_mul, map_add, aeval_C, algebraMap_eq, aeval_X, Option.elim, Fin.cons_zero]
    linear_combination this
  have h2 : ∀ j : Fin (m + 1), pull (C (1 / 2) * X (some j.succ) : MvPolynomial (Idx m) ℂ) = X j := by
    intro j
    have : (C (1 / 2) : MvPolynomial (Fin (m + 1)) ℂ) * 2 = 1 := by
      rw [show (2 : MvPolynomial (Fin (m + 1)) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    simp only [pull, map_mul, aeval_C, algebraMap_eq, aeval_X, Option.elim, Fin.cons_succ]
    linear_combination X j * this
  rw [affP, map_add, map_smul, map_pow, h1, map_sum]
  have h3 : ∀ j : Fin (m + 1), pull (z.2 j • ((C (1 / 2) * (X none + X (some 0))) ^ (N - 1) * (C (1 / 2) * X (some j.succ))) :
      MvPolynomial (Idx m) ℂ) = C (z.2 j) * X j := fun j => by
    rw [map_smul, map_mul, map_pow, h1, h2, one_pow, one_mul, smul_eq_C_mul]
  rw [Finset.sum_congr rfl fun j _ => h3 j, one_pow, smul_eq_C_mul, mul_one]

/-- The value and the gradient at `q` of the pulled back polynomial. -/
noncomputable def jetAt (x : Fin n → ℂ) (q : Fin (m + 1) → ℂ) : ℂ × (Fin (m + 1) → ℂ) :=
  (eval q (pull (poly e x)), fun j => eval q (pderiv j (pull (poly e x))))

/-- `jetAt` at `0`, as a linear map. -/
noncomputable def jetZero : (Fin n → ℂ) →ₗ[ℂ] ℂ × (Fin (m + 1) → ℂ) where
  toFun x := jetAt e x 0
  map_add' x y := by
    simp only [jetAt, poly_add, map_add]; rfl
  map_smul' a x := by
    simp only [jetAt, poly_smul, map_smul, (pderiv _).map_smul, smul_eval, RingHom.id_apply]; rfl

theorem jet_affine (z : ℂ × (Fin (m + 1) → ℂ)) (q : Fin (m + 1) → ℂ) :
    eval q (C z.1 + ∑ j, C (z.2 j) * X j) = z.1 + ∑ j, z.2 j * q j ∧
      ∀ i, eval q (pderiv i (C z.1 + ∑ j, C (z.2 j) * X j)) = z.2 i := by
  classical
  refine ⟨by simp, fun i => ?_⟩
  rw [map_add, pderiv_C, zero_add, map_sum, map_sum, Finset.sum_eq_single i]
  · simp [pderiv_C_mul]
  · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
  · simp

/-- **Non-degenerate zeros along the flow are generic.** -/
theorem generic_dense (hN : 1 ≤ N) (ε : ℝ) : Dense {x : Fin n → ℂ | Generic e ε x} := by
  classical
  -- the affine part, in coordinates
  have haff : ∃ A : ℂ × (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ), ∀ z, poly e (A z) = affP N z := by
    refine ⟨{ toFun := fun z => e.symm ⟨affP N z, affP_hom hN z⟩, map_add' := fun z w => ?_, map_smul' := fun a z => ?_ }, fun z => ?_⟩
    · rw [← map_add]; congr 1
      refine Subtype.ext ?_
      simp only [affP, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add]; abel
    · rw [← map_smul]; congr 1
      refine Subtype.ext ?_
      simp only [affP, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Submodule.coe_smul,
        RingHom.id_apply, smul_add]
    · exact poly_symm_apply e (affP_hom hN z)
  obtain ⟨A, hA⟩ := haff
  have hjA : ∀ z q, jetAt e (A z) q = (z.1 + ∑ j, z.2 j * q j, z.2) := by
    intro z q
    simp only [jetAt, hA, pull_affP]
    exact Prod.ext (jet_affine z q).1 (funext (jet_affine z q).2)
  have hsurj : Function.Surjective (jetZero (m := m) e) := fun z => ⟨A z, by
    change jetAt e (A z) 0 = z
    rw [hjA]; simp⟩
  -- coordinates on the polynomials with zero value and gradient at `0`
  set Ker := LinearMap.ker (jetZero (m := m) e) with hKer
  set k := Module.finrank ℂ Ker with hk
  let b : (Fin k → ℂ) ≃ₗ[ℂ] Ker := (Module.finBasis ℂ Ker).equivFun.symm
  let ι : (Fin k → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap (Ker.subtype ∘ₗ b.toLinearMap)
  have hdim : k + (m + 2) = n := by
    have h1 := (jetZero (m := m) e).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h1
    have h2 : Module.finrank ℂ (LinearMap.ker (jetZero (m := m) e)) = k := rfl
    rw [h2] at h1; omega
  -- the correction making the value and the gradient at `q` vanish
  let T : (Fin (m + 1) → ℂ) × (Fin k → ℂ) → ℂ × (Fin (m + 1) → ℂ) := fun p =>
    ((jetAt e (ι p.2) p.1).1 - ∑ j, (jetAt e (ι p.2) p.1).2 j * p.1 j, (jetAt e (ι p.2) p.1).2)
  let Ac : ℂ × (Fin (m + 1) → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap A
  let Φ : ℝ × (Fin (m + 1) → ℂ) × (Fin k → ℂ) → (Fin n → ℂ) := fun p => flow e ε (-p.1) (ι p.2.2 - Ac (T p.2))
  have hflowadd : ∀ s x, flow e ε (-s) (flow e ε s x) = x := by
    intro s x
    have h2 : ((-s : ℝ) : ℂ) • (heatOp e + (ε : ℂ) • boostOp e) = -((s : ℂ) • (heatOp e + (ε : ℂ) • boostOp e)) := by
      ext x i; simp; ring
    have h1 : flow e ε (-s) * flow e ε s = 1 := by
      unfold flow; rw [h2]; exact exp_neg_mul_exp _
    exact congrArg (fun L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) => L x) h1
  -- smoothness
  have hev : ∀ P : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ,
      ContDiff ℝ 1 fun p : (Fin (m + 1) → ℂ) × (Fin k → ℂ) => eval p.1 (P (ι p.2)) := by
    intro P
    have h : (fun p : (Fin (m + 1) → ℂ) × (Fin k → ℂ) => eval p.1 (P (ι p.2)))
        = fun p => ∑ i, ι p.2 i * eval p.1 (P (Pi.single i 1)) := by
      funext p
      have hx : ι p.2 = ∑ i, ι p.2 i • (Pi.single i 1 : Fin n → ℂ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, smul_eval]
    rw [h]
    refine ContDiff.sum fun i _ => ContDiff.mul ?_ ((contDiff_eval _).comp contDiff_fst)
    exact (contDiff_apply ℝ ℂ i).comp (((ι.restrictScalars ℝ).contDiff).comp contDiff_snd)
  let Pl : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
    { toFun := fun x => pull (poly e x), map_add' := fun x y => by rw [poly_add, map_add],
      map_smul' := fun a x => by rw [poly_smul, map_smul]; rfl }
  have hT1 : ContDiff ℝ 1 fun p : (Fin (m + 1) → ℂ) × (Fin k → ℂ) => (jetAt e (ι p.2) p.1).1 := hev Pl
  have hT2 : ∀ j, ContDiff ℝ 1 fun p : (Fin (m + 1) → ℂ) × (Fin k → ℂ) => (jetAt e (ι p.2) p.1).2 j := fun j =>
    hev ((pderiv j).toLinearMap ∘ₗ Pl)
  have hT : ContDiff ℝ 1 T := by
    refine ContDiff.prodMk (hT1.sub (ContDiff.sum fun j _ => (hT2 j).mul ?_)) (contDiff_pi.2 hT2)
    exact (contDiff_apply ℝ ℂ j).comp contDiff_fst
  have hflow : ContDiff ℝ 1 fun s : ℝ => flow e ε (-s) := by
    have h1 : ContDiff ℂ 1 (NormedSpace.exp : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) → _) :=
      AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic (𝕂 := ℂ) x
    refine (h1.restrict_scalars ℝ).comp ?_
    exact (Complex.ofRealCLM.contDiff.comp contDiff_neg).smul contDiff_const
  have hΦ : ContDiff ℝ 1 Φ := by
    have h2 : ContDiff ℝ 1 fun p : ℝ × (Fin (m + 1) → ℂ) × (Fin k → ℂ) => ι p.2.2 - Ac (T p.2) :=
      ((ι.restrictScalars ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)).sub
        ((Ac.restrictScalars ℝ).contDiff.comp (hT.comp contDiff_snd))
    have hb : IsBoundedBilinearMap ℝ fun p : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) × (Fin n → ℂ) => p.1 p.2 :=
      have hc := isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Fin n → ℂ) (F := Fin n → ℂ)
      { add_left := hc.add_left, smul_left := fun _ _ _ => rfl, add_right := hc.add_right,
        smul_right := fun c x y => x.map_smul_of_tower c y, bound := hc.bound }
    exact hb.contDiff.comp ((hflow.comp contDiff_fst).prodMk h2)
  have hrank : Module.finrank ℝ (ℝ × (Fin (m + 1) → ℂ) × (Fin k → ℂ)) < Module.finrank ℝ (Fin n → ℂ) := by
    have h1 : ∀ j : ℕ, Module.finrank ℝ (Fin j → ℂ) = 2 * j := fun j => by
      rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm]
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, h1, h1, h1]; omega
  have hdense : Dense (Set.range Φ)ᶜ := hΦ.dense_compl_range_of_finrank_lt_finrank hrank
  refine hdense.mono ?_
  intro x hx t q h0 hd
  apply hx
  -- a degenerate zero puts `x` in the range
  set X' := flow e ε t x with hX'
  have hval : (jetAt e X' q).1 = 0 := by simp only [jetAt]; rw [eval_pull]; exact h0
  have hgr : (jetAt e X' q).2 = 0 := by
    funext j
    have := congrArg (fun L : (Fin (m + 1) → ℂ) →ₗ[ℂ] ℂ => L (Pi.single j 1)) hd
    simpa [jet1_apply, jetAt, Pi.single_apply] using this
  set z := jetZero (m := m) e X' with hz
  have hker : X' - A z ∈ Ker := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    change z = jetAt e (A z) 0
    rw [hjA]; simp
  set κ := b.symm ⟨X' - A z, hker⟩ with hκ
  have hικ : ι κ = X' - A z := by
    change ((b κ : Ker) : Fin n → ℂ) = _
    rw [hκ, LinearEquiv.apply_symm_apply]
  have hjsub : ∀ x y q, jetAt e (x - y) q = jetAt e x q - jetAt e y q := by
    intro x y q
    simp only [jetAt, poly_sub, map_sub]; rfl
  have hTκ : T (q, κ) = -z := by
    have h1 : jetAt e (ι κ) q = (-(z.1 + ∑ j, z.2 j * q j), -z.2) := by
      rw [hικ, hjsub, hjA]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sub, hval, zero_sub]
      · rw [Prod.snd_sub, hgr, zero_sub]
    simp only [T, h1]
    refine Prod.ext ?_ rfl
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Prod.fst_neg]; ring
  refine ⟨(t, q, κ), ?_⟩
  change flow e ε (-t) (ι κ - A (T (q, κ))) = x
  rw [hTκ, hικ, map_neg, sub_neg_eq_add, sub_add_cancel, hX', hflowadd]

/-- **The heat flow keeps the closure of the zero-free set.** -/
theorem heat_closure (hN : 1 ≤ N) {x : Fin n → ℂ} (hx : x ∈ ZeroFree e) {t : ℝ} (ht : 0 ≤ t) :
    flow e 0 t x ∈ closure (ZeroFree e) := by
  have hcont : Continuous fun p : ℝ × (Fin n → ℂ) => flow e p.1 t p.2 := by
    have h1 : Continuous fun ε : ℝ => flow e ε t := by
      letI : NormedAlgebra ℚ ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
      refine NormedSpace.exp_continuous.comp ?_
      fun_prop
    exact (h1.comp continuous_fst).clm_apply continuous_snd
  rw [mem_closure_iff]
  intro W hW hxW
  have hW' : IsOpen ((fun p : ℝ × (Fin n → ℂ) => flow e p.1 t p.2) ⁻¹' W ∩ Set.univ ×ˢ ZeroFree e) :=
    (hW.preimage hcont).inter (isOpen_univ.prod (isOpen_zeroFree e))
  obtain ⟨U, V, hU, hV, h0U, hxV, hUV⟩ := isOpen_prod_iff.1 hW' 0 x ⟨hxW, trivial, hx⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hmem : δ / 2 ∈ U := hδU (by rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]; linarith)
  obtain ⟨y, hyV, hyg⟩ := (generic_dense (m := m) e hN (δ / 2)).inter_open_nonempty V hV ⟨x, hxV⟩
  have h1 := hUV (Set.mk_mem_prod hmem hyV)
  exact ⟨_, h1.1, no_first_zero e (by positivity) h1.2.2 hyg ht⟩

end Coord

end RH.RotorLeeYang
