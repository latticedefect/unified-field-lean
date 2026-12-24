import Mathlib

/-!
# The self-adjoint operator of a closed form

`Q` is a Hilbert space (the domain of a closed form with the norm `‖u‖² = ‖j u‖² + q₀(u)`), `j : Q → H` its injective,
dense, norm-decreasing embedding in the state space, and `M ≥ 1` a bounded operator on `Q`: the form is
`q(u) = ⟨u, M u⟩ − ‖j u‖²`.

* `res j M = j M⁻¹ j†`: a bounded, symmetric, injective operator on `H`.
* `op j M`: the operator with `op + 1 = (res j M)⁻¹`; `op_isSelfAdjoint`; `mem_op_iff`: it is the operator of the form,
  `op (j u) = f` exactly when `q(v, u) = ⟨j v, f⟩` for every `v` in the form domain.
* `continuousAt_res`: `res j M` is norm-continuous in `M`.
* `form_closed`: the form is closed.

On the proof path: applied to the sum of the hyperbolic Laplacians of `N` points of space plus the lattice coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Filter Topology Complex

open scoped InnerProductSpace

/-- An injective, dense, norm-decreasing embedding of a form domain in the state space. -/
structure FormEmb (Q H : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  /-- the embedding -/
  emb : Q →L[ℂ] H
  inj : Function.Injective emb
  dense : DenseRange emb
  contr : ∀ u, ‖emb u‖ ≤ ‖u‖

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## 1. Operators above the identity -/

section above

variable {M : Q →L[ℂ] Q} (hM : 1 ≤ M)
include hM

theorem isUnit_of_one_le : IsUnit M := CStarAlgebra.isUnit_of_le 1 hM

theorem norm_sq_le_inner (u : Q) : ‖u‖ ^ 2 ≤ (⟪u, M u⟫_ℂ).re := by
  have h := ((ContinuousLinearMap.le_def _ _).1 hM).re_inner_nonneg_right u
  rw [sub_apply, inner_sub_right, map_sub] at h
  have h2 : RCLike.re ⟪u, (1 : Q →L[ℂ] Q) u⟫_ℂ = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [h2] at h
  exact sub_nonneg.1 h

theorem symm_of_one_le (u v : Q) : ⟪M u, v⟫_ℂ = ⟪u, M v⟫_ℂ := by
  have h := ((ContinuousLinearMap.le_def _ _).1 hM).inner_left_eq_inner_right u v
  simp only [sub_apply, inner_sub_right, inner_sub_left, one_apply_eq_self] at h
  exact sub_left_injective h

theorem mul_inverse_apply (u : Q) : M (Ring.inverse M u) = u := by
  have := Ring.mul_inverse_cancel M (isUnit_of_one_le hM)
  exact congrArg (fun T : Q →L[ℂ] Q => T u) this

theorem inverse_mul_apply (u : Q) : Ring.inverse M (M u) = u := by
  have := Ring.inverse_mul_cancel M (isUnit_of_one_le hM)
  exact congrArg (fun T : Q →L[ℂ] Q => T u) this

theorem inverse_symm (u v : Q) : ⟪Ring.inverse M u, v⟫_ℂ = ⟪u, Ring.inverse M v⟫_ℂ := by
  conv_lhs => rw [← mul_inverse_apply hM v]
  rw [← symm_of_one_le hM, mul_inverse_apply hM]

end above

/-! ## 2. The resolvent at `−1` -/

/-- `j M⁻¹ j†`. -/
def res (j : FormEmb Q H) (M : Q →L[ℂ] Q) : H →L[ℂ] H :=
  j.emb ∘L Ring.inverse M ∘L ContinuousLinearMap.adjoint j.emb

theorem res_apply (j : FormEmb Q H) (M : Q →L[ℂ] Q) (f : H) :
    res j M f = j.emb (Ring.inverse M (ContinuousLinearMap.adjoint j.emb f)) := rfl

/-- `res j M f` is the vector `j u` with `⟨v, M u⟩ = ⟨j v, f⟩` for every `v`. -/
theorem res_eq_iff (j : FormEmb Q H) {M : Q →L[ℂ] Q} (hM : 1 ≤ M) (u : Q) (f : H) :
    res j M f = j.emb u ↔ ∀ v, ⟪v, M u⟫_ℂ = ⟪j.emb v, f⟫_ℂ := by
  rw [res_apply, j.inj.eq_iff]
  constructor
  · rintro rfl v
    rw [mul_inverse_apply hM, ContinuousLinearMap.adjoint_inner_right]
  · intro h
    have : M u = ContinuousLinearMap.adjoint j.emb f := ext_inner_left ℂ fun v => by
      rw [h, ContinuousLinearMap.adjoint_inner_right]
    rw [← this, inverse_mul_apply hM]

section res

variable (j : FormEmb Q H) {M : Q →L[ℂ] Q} (hM : 1 ≤ M)
include hM

theorem res_symm (f g : H) : ⟪res j M f, g⟫_ℂ = ⟪f, res j M g⟫_ℂ := by
  rw [res_apply, res_apply, ← ContinuousLinearMap.adjoint_inner_right, inverse_symm hM,
    ContinuousLinearMap.adjoint_inner_left]

theorem res_isSymmetric : (res j M : H →ₗ[ℂ] H).IsSymmetric := fun f g => res_symm j hM f g

/-- `‖j u‖² ≤ ⟨f, res f⟩` for `j u = res f`. -/
theorem res_pos (f : H) : ‖res j M f‖ ^ 2 ≤ (⟪f, res j M f⟫_ℂ).re := by
  set u := Ring.inverse M (ContinuousLinearMap.adjoint j.emb f) with hu
  have h1 : res j M f = j.emb u := rfl
  have h2 := (res_eq_iff j hM u f).1 h1 u
  have h3 := norm_sq_le_inner hM u
  rw [h2] at h3
  have h4 : (⟪f, res j M f⟫_ℂ).re = (⟪j.emb u, f⟫_ℂ).re := by
    rw [h1, ← inner_conj_symm, conj_re]
  rw [h4, h1]
  exact (pow_le_pow_left₀ (norm_nonneg _) (j.contr u) 2).trans h3

theorem res_injective : Function.Injective (res j M) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h0 : ∀ v, ⟪j.emb v, f⟫_ℂ = 0 := fun v => by
    rw [← (res_eq_iff j hM 0 f).1 (by rw [hf, map_zero]) v, map_zero, inner_zero_right]
  have h1 : ∀ x : H, ⟪x, f⟫_ℂ = 0 := fun x => by
    refine j.dense.induction_on (p := fun x => ⟪x, f⟫_ℂ = 0) x ?_ h0
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact inner_self_eq_zero.1 (h1 f)

theorem norm_res_le (f : H) : ‖res j M f‖ ≤ ‖f‖ := by
  have h := (res_pos j hM f).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm f _))
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg f, norm_nonneg (res j M f)]

theorem dense_range_res : Dense (LinearMap.range (res j M : H →ₗ[ℂ] H) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  have h : ∀ y, ⟪y, res j M x⟫_ℂ = 0 := fun y => by
    rw [← res_symm j hM]; exact hx _ ⟨y, rfl⟩
  exact (injective_iff_map_eq_zero (res j M)).1 (res_injective j hM) x (inner_self_eq_zero.1 (h _))

end res

/-! ## 3. The operator -/

/-- The operator of the form `q(v, u) = ⟨v, M u⟩ − ⟨j v, j u⟩`: its domain is the range of `res j M`, and
`op (res f) = f − res f`. -/
def op (j : FormEmb Q H) {M : Q →L[ℂ] Q} (hM : 1 ≤ M) : H →ₗ.[ℂ] H where
  domain := LinearMap.range (res j M : H →ₗ[ℂ] H)
  toFun := ((LinearEquiv.ofInjective (res j M : H →ₗ[ℂ] H) (res_injective j hM)).symm : _ →ₗ[ℂ] H) -
    (LinearMap.range (res j M : H →ₗ[ℂ] H)).subtype

section op

variable (j : FormEmb Q H) {M : Q →L[ℂ] Q} (hM : 1 ≤ M)

theorem op_res (f : H) (h : res j M f ∈ (op j hM).domain) : op j hM ⟨res j M f, h⟩ = f - res j M f := by
  show (LinearEquiv.ofInjective (res j M : H →ₗ[ℂ] H) (res_injective j hM)).symm ⟨res j M f, h⟩ - res j M f = _
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  rfl

/-- **The operator is the operator of the form**: `x` is in its domain with value `f` exactly when `x = j u` and
`⟨v, M u⟩ − ⟨j v, j u⟩ = ⟨j v, f⟩` for every `v` in the form domain. -/
theorem mem_op_iff (x f : H) : (∃ h : x ∈ (op j hM).domain, op j hM ⟨x, h⟩ = f) ↔
    ∃ u, j.emb u = x ∧ ∀ v, ⟪v, M u⟫_ℂ - ⟪j.emb v, j.emb u⟫_ℂ = ⟪j.emb v, f⟫_ℂ := by
  constructor
  · rintro ⟨⟨g, rfl⟩, rfl⟩
    refine ⟨Ring.inverse M (ContinuousLinearMap.adjoint j.emb g), rfl, fun v => ?_⟩
    have h := (res_eq_iff j hM _ g).1 (res_apply j M g) v
    rw [h]
    have e := op_res j hM g ⟨g, rfl⟩
    refine Eq.trans ?_ (congrArg (fun y => ⟪j.emb v, y⟫_ℂ) e.symm)
    rw [inner_sub_right]
    rfl
  · rintro ⟨u, rfl, h⟩
    have h1 : res j M (f + j.emb u) = j.emb u := (res_eq_iff j hM _ _).2 fun v => by
      rw [inner_add_right, ← h v, sub_add_cancel]
    have hd : j.emb u ∈ (op j hM).domain := ⟨f + j.emb u, h1⟩
    refine ⟨hd, ?_⟩
    have h2 := op_res j hM (f + j.emb u) ⟨_, rfl⟩
    simp only [h1] at h2
    rw [h2, add_sub_cancel_right]

theorem op_formalAdjoint : (op j hM).IsFormalAdjoint (op j hM) := by
  rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
  have e1 := op_res j hM f ⟨f, rfl⟩
  have e2 := op_res j hM g ⟨g, rfl⟩
  refine (congrArg (fun y => ⟪y, res j M g⟫_ℂ) e1).trans (Eq.trans ?_
    (congrArg (fun y => ⟪res j M f, y⟫_ℂ) e2.symm))
  rw [inner_sub_left, inner_sub_right, res_symm j hM f g]

/-- **The operator of the form is self-adjoint.** -/
theorem op_isSelfAdjoint : IsSelfAdjoint (op j hM) := by
  have hd : Dense ((op j hM).domain : Set H) := dense_range_res j hM
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ ((op_formalAdjoint j hM).le_adjoint hd)
  have key : ∀ y : (op j hM).adjoint.domain, res j M ((op j hM).adjoint y + y) = y := by
    intro y
    refine ext_inner_right ℂ fun f => ?_
    have h := LinearPMap.adjoint_isFormalAdjoint hd y ⟨res j M f, ⟨f, rfl⟩⟩
    have e := op_res j hM f ⟨f, rfl⟩
    have h' := h.trans (congrArg (fun z => ⟪(y : H), z⟫_ℂ) e)
    rw [inner_sub_right] at h'
    rw [res_symm j hM, inner_add_left]
    exact (eq_sub_iff_add_eq.1 h')
  refine ⟨fun y hy => ⟨_, key ⟨y, hy⟩⟩, fun y x hyx => ?_⟩
  have k := key y
  have hx : (x : H) = res j M ((op j hM).adjoint y + y) := by rw [k]; exact hyx.symm
  have e := op_res j hM ((op j hM).adjoint y + y) ⟨_, rfl⟩
  have hx' : x = ⟨res j M ((op j hM).adjoint y + y), ⟨_, rfl⟩⟩ := Subtype.ext hx
  rw [hx', e, k, add_sub_cancel_right]

/-- The operator is nonnegative when the form is: `⟨x, op x⟩ ≥ c ‖x‖²` if `⟨u, M u⟩ ≥ (1 + c) ‖j u‖²`. -/
theorem op_lower_bound {c : ℝ} (hc : ∀ u, (1 + c) * ‖j.emb u‖ ^ 2 ≤ (⟪u, M u⟫_ℂ).re) (x : (op j hM).domain) :
    c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), op j hM x⟫_ℂ).re := by
  obtain ⟨u, hu, h⟩ := (mem_op_iff j hM x (op j hM x)).1 ⟨x.2, rfl⟩
  have h1 := congrArg Complex.re (h u)
  rw [sub_re, hu] at h1
  have h2 : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h2] at h1
  have := hc u
  rw [hu] at this
  linarith

/-- An eigenvector of `res j M` is an eigenvector of the operator. -/
theorem op_eigen {x : H} {lam : ℝ} (hl : (1 + lam : ℂ) ≠ 0) (h : res j M x = (1 + lam : ℂ)⁻¹ • x) :
    ∃ hx : x ∈ (op j hM).domain, op j hM ⟨x, hx⟩ = (lam : ℂ) • x := by
  have h1 : res j M ((1 + lam : ℂ) • x) = x := by rw [map_smul, h, smul_smul, mul_inv_cancel₀ hl, one_smul]
  have h2 := op_res j hM ((1 + lam : ℂ) • x) ⟨_, rfl⟩
  simp only [h1] at h2
  exact ⟨⟨_, h1⟩, by rw [h2, add_smul, one_smul, add_sub_cancel_left]⟩

end op

/-! ## 4. Dependence on the form -/

/-- **The resolvent depends continuously in norm on the form.** -/
theorem continuousAt_res (j : FormEmb Q H) {M : Q →L[ℂ] Q} (hM : 1 ≤ M) : ContinuousAt (res j) M := by
  have h : ContinuousAt (Ring.inverse : (Q →L[ℂ] Q) → Q →L[ℂ] Q) M := by
    have := NormedRing.inverse_continuousAt (isUnit_of_one_le hM).unit
    exact this
  exact (continuousAt_const).clm_comp (h.clm_comp continuousAt_const)

/-- **The form is closed**: a sequence of the form domain that converges in `H` and is Cauchy for the form converges in
the form domain, to a vector with the same image. -/
theorem form_closed (j : FormEmb Q H) {M : Q →L[ℂ] Q} (hM : 1 ≤ M) (u : ℕ → Q) (x : H)
    (hx : Tendsto (fun n => j.emb (u n)) atTop (𝓝 x))
    (hq : ∀ δ > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (⟪u m - u n, M (u m - u n)⟫_ℂ).re - ‖j.emb (u m - u n)‖ ^ 2 < δ) :
    ∃ v, j.emb v = x ∧ Tendsto u atTop (𝓝 v) ∧
      Tendsto (fun n => (⟪u n - v, M (u n - v)⟫_ℂ).re - ‖j.emb (u n - v)‖ ^ 2) atTop (𝓝 0) := by
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N1, h1⟩ := Metric.cauchySeq_iff.1 hx.cauchySeq (δ / 2) (by positivity)
    obtain ⟨N2, h2⟩ := hq (δ ^ 2 / 2) (by positivity)
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have a := h1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have b := h2 m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    have c := norm_sq_le_inner hM (u m - u n)
    rw [dist_eq_norm, ← map_sub] at a
    rw [dist_eq_norm]
    have a2 : ‖j.emb (u m - u n)‖ ^ 2 < (δ / 2) ^ 2 := pow_lt_pow_left₀ a (norm_nonneg _) two_ne_zero
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by nlinarith)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, tendsto_nhds_unique ((j.emb.continuous.tendsto v).comp hv) hx, hv, ?_⟩
  have hcont : Continuous fun w : Q => (⟪w - v, M (w - v)⟫_ℂ).re - ‖j.emb (w - v)‖ ^ 2 := by fun_prop
  have := (hcont.tendsto v).comp hv
  simpa [Function.comp_def] using this

end RH.GravityLaw.ManyPoints
