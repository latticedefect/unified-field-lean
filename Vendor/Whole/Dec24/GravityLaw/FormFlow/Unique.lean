import Vendor.Whole.Dec24.GravityLaw.FormFlow.Basic
import Vendor.Whole.Dec24.GravityLaw.Root.LatticeFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniqueness of the evolution in the energy class

`FSys.unique`: for the data `Y : FSys Q H` a solution in the energy class of `i d/dt = r(t) (h(t) + 1)` that vanishes at one time vanishes at all
times. No basis of eigenvectors, no sign of the coupling and no sign of the rate is asked.

A solution is only bounded in the form domain, so it cannot be put in its own equation there. Its primitive in the time can:

* `Uniq.weak_cont`: a solution is weakly continuous in the form domain, because the range of the adjoint of `j` is dense (`dense_adjoint` of `Basic.lean`).
* `Uniq.exists_prim`: a weakly continuous, locally bounded `p : ℝ → Q` has a weak primitive `w` with `w s = 0`; it is Lipschitz on bounded intervals
  (`Uniq.prim_lip`), and its image in `H` is differentiable in norm (`Uniq.hasDerivAt_emb`).
* `Uniq.hasDerivAt_form`: the product rule for `⟪v t, M(t) v t⟫`, `v` Lipschitz and only weakly differentiable, `M` differentiable in norm.
* `Uniq.hasDerivAt_energy`: for `w` the primitive of `r q` and `v t = w T − w t`, the derivative of `Re ⟪v, M v⟫ − 2 Im ⟪j v, j q⟫` is
  `ε'(t) Re ⟪v, B v⟫`: the terms with `q` cancel.
* `Uniq.prim_zero`: so `w` vanishes near a zero of `q`; `Uniq.sol_zero_near`: so does `q`. The zeros of `q` are then open and closed.

What is not here: the existence of a solution, and the unitary operators; those are the statements `FSys.Exists` and `FSys.HasFlow` of `FormFlow/Basic.lean`.

On the proof path: uniqueness is what makes the evolution of the lattice with points in the half-plane, which has no lowest state at coupling `0`, a
two-parameter family with `V τ σ V σ ρ = V τ ρ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FormFlow

open Set Filter RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Uniq

/-! ## 1. Weak continuity in the form domain -/

/-- **A solution in the energy class is weakly continuous in the form domain.** -/
theorem weak_cont {Y : FSys Q H} {q : ℝ → Q} (hq : Y.IsSol q) (φ : Q) : Continuous fun t => ⟪φ, q t⟫_ℂ := by
  rw [continuous_iff_continuousAt]
  intro t
  set T := |t| + 1 with hT
  obtain ⟨C, hC⟩ := hq.bdd T
  have hmem : Icc (-T) T ∈ 𝓝 t :=
    Icc_mem_nhds (by have := neg_abs_le t; linarith) (by have := le_abs_self t; linarith)
  refine ContinuousOn.continuousAt ?_ hmem
  refine continuousOn_of_uniform_approx_of_continuousOn fun U hU => ?_
  obtain ⟨e, he, heU⟩ := Metric.mem_uniformity_dist.1 hU
  have hC0 : 0 < |C| + 1 := by positivity
  obtain ⟨y, hy⟩ := (dense_adjoint Y.j).exists_dist_lt φ (div_pos he hC0)
  refine ⟨fun t => ⟪ContinuousLinearMap.adjoint Y.j.emb y, q t⟫_ℂ, ?_, fun x hx => heU ?_⟩
  · simp only [ContinuousLinearMap.adjoint_inner_left]
    exact (continuous_const.inner hq.cont).continuousOn
  · rw [dist_eq_norm, ← inner_sub_left]
    rw [dist_eq_norm, lt_div_iff₀ hC0] at hy
    refine lt_of_le_of_lt ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) hy
    have := hC x hx
    have := le_abs_self C
    linarith

/-! ## 2. The weak primitive -/

/-- **A weakly continuous, locally bounded function has a weak primitive.** -/
theorem exists_prim {p : ℝ → Q} (hb : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ‖p t‖ ≤ C)
    (hc : ∀ φ, Continuous fun t => ⟪φ, p t⟫_ℂ) (s : ℝ) :
    ∃ w : ℝ → Q, w s = 0 ∧ ∀ φ τ, HasDerivAt (fun t => ⟪φ, w t⟫_ℂ) ⟪φ, p τ⟫_ℂ τ := by
  have hc' : ∀ φ, Continuous fun t => ⟪p t, φ⟫_ℂ := fun φ => by
    have h := Complex.continuous_conj.comp (hc φ)
    refine h.congr fun t => ?_
    exact inner_conj_symm _ _
  have key : ∀ τ, ∃ w : Q, ∀ φ, ⟪w, φ⟫_ℂ = ∫ σ in s..τ, ⟪p σ, φ⟫_ℂ := fun τ => by
    obtain ⟨C, hC⟩ := hb (|s| + |τ|)
    let L : Q →ₗ[ℂ] ℂ :=
      { toFun := fun φ => ∫ σ in s..τ, ⟪p σ, φ⟫_ℂ
        map_add' := fun x y => by
          simp only [inner_add_right]
          exact intervalIntegral.integral_add ((hc' x).intervalIntegrable _ _) ((hc' y).intervalIntegrable _ _)
        map_smul' := fun c x => by
          simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul]
          exact intervalIntegral.integral_const_mul _ _ }
    have hL : ∀ φ, ‖L φ‖ ≤ (C * |τ - s|) * ‖φ‖ := fun φ => by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := τ) (f := fun σ => ⟪p σ, φ⟫_ℂ)
        (C := C * ‖φ‖) fun σ hσ => by
          refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC σ ?_) (norm_nonneg _))
          have h3 := uIoc_subset_uIcc hσ
          have h1 := neg_abs_le s
          have h2 := neg_abs_le τ
          have h4 := le_abs_self s
          have h5 := le_abs_self τ
          have h6 := abs_nonneg s
          have h7 := abs_nonneg τ
          rcases mem_uIcc.1 h3 with h | h <;> constructor <;> linarith [h.1, h.2]
      refine h.trans (le_of_eq (by ring))
    refine ⟨(InnerProductSpace.toDual ℂ Q).symm (L.mkContinuous _ hL), fun φ => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  choose w hw using key
  refine ⟨w, ext_inner_right ℂ fun φ => by rw [hw, intervalIntegral.integral_same, inner_zero_left], fun φ τ => ?_⟩
  have h1 : HasDerivAt (fun t => ⟪w t, φ⟫_ℂ) ⟪p τ, φ⟫_ℂ τ := by
    simp only [hw]
    exact ((hc' φ).integral_hasStrictDerivAt s τ).hasDerivAt
  have h2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt τ h1
  have e : ∀ x : Q, Complex.conjCLE.toContinuousLinearMap ⟪x, φ⟫_ℂ = ⟪φ, x⟫_ℂ := fun x => inner_conj_symm _ _
  rw [e] at h2
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (e (w t)).symm)

/-- A weak primitive of a locally bounded function is Lipschitz on bounded intervals. -/
theorem prim_lip {p w : ℝ → Q} (hb : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ‖p t‖ ≤ C)
    (hw : ∀ φ τ, HasDerivAt (fun t => ⟪φ, w t⟫_ℂ) ⟪φ, p τ⟫_ℂ τ) (T : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Icc (-T) T, ∀ y ∈ Icc (-T) T, ‖w y - w x‖ ≤ C * |y - x| := by
  obtain ⟨C, hC⟩ := hb T
  refine ⟨C, fun x hx y hy => ?_⟩
  set d := w y - w x with hd
  have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => ⟪d, w t⟫_ℂ) (C := ‖d‖ * C)
    (fun t _ => (hw d t).hasDerivWithinAt)
    (fun t ht => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _))) hx hy
  rw [← inner_sub_right, ← hd, inner_self_eq_norm_sq_to_K, Real.norm_eq_abs] at h
  have h' : ‖d‖ ^ 2 ≤ ‖d‖ * C * |y - x| := by simpa using h
  rcases (norm_nonneg d).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ((norm_nonneg _).trans (hC x hx)) (abs_nonneg _)
  · refine le_of_mul_le_mul_left ?_ h0
    linarith [sq ‖d‖]

/-- A weak primitive is Lipschitz at every point. -/
theorem prim_lip_at {p w : ℝ → Q} (hb : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ‖p t‖ ≤ C)
    (hw : ∀ φ τ, HasDerivAt (fun t => ⟪φ, w t⟫_ℂ) ⟪φ, p τ⟫_ℂ τ) (τ : ℝ) : (fun t => w t - w τ) =O[𝓝 τ] fun t => t - τ := by
  obtain ⟨C, hC⟩ := prim_lip hb hw (|τ| + 1)
  have h1 := neg_abs_le τ
  have h2 := le_abs_self τ
  have hmem : Icc (-(|τ| + 1)) (|τ| + 1) ∈ 𝓝 τ := Icc_mem_nhds (by linarith) (by linarith)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hmem] with t ht
  exact hC τ (mem_of_mem_nhds hmem) t ht

theorem continuousAt_of_lip {v : ℝ → Q} {τ : ℝ} (h : (fun t => v t - v τ) =O[𝓝 τ] fun t => t - τ) : ContinuousAt v τ := by
  have h1 : Tendsto (fun t : ℝ => t - τ) (𝓝 τ) (𝓝 0) := by
    have : ContinuousAt (fun t : ℝ => t - τ) τ := by fun_prop
    simpa [ContinuousAt] using this
  exact tendsto_sub_nhds_zero_iff.1 (h.trans_tendsto h1)

/-- The image in `H` of a weak primitive is differentiable in norm where the image of the function is continuous. -/
theorem hasDerivAt_emb (j : FormEmb Q H) {p w : ℝ → Q} (hp : Continuous fun t => j.emb (p t))
    (hw : ∀ φ τ, HasDerivAt (fun t => ⟪φ, w t⟫_ℂ) ⟪φ, p τ⟫_ℂ τ) (τ : ℝ) :
    HasDerivAt (fun t => j.emb (w t)) (j.emb (p τ)) τ := by
  have h1 : ∀ x, HasDerivAt (fun t => ∫ σ in τ..t, j.emb (p σ)) (j.emb (p x)) x := fun x =>
    (hp.integral_hasStrictDerivAt τ x).hasDerivAt
  have h2 : ∀ t, j.emb (w t) = (∫ σ in τ..t, j.emb (p σ)) + j.emb (w τ) := fun t => by
    refine ext_inner_left ℂ fun y => ?_
    have h3 : ∀ x, HasDerivAt (fun t => ⟪y, j.emb (w t)⟫_ℂ - ⟪y, ∫ σ in τ..t, j.emb (p σ)⟫_ℂ) 0 x := fun x => by
      have a := hw (ContinuousLinearMap.adjoint j.emb y) x
      simp only [ContinuousLinearMap.adjoint_inner_left] at a
      have b := (hasDerivAt_const x y).inner ℂ (h1 x)
      rw [inner_zero_left, add_zero] at b
      have c := a.sub b
      rw [sub_self] at c
      exact c
    have h4 := is_const_of_deriv_eq_zero (fun x => (h3 x).differentiableAt) (fun x => (h3 x).deriv) t τ
    simp only [intervalIntegral.integral_same, inner_zero_right, sub_zero] at h4
    rw [inner_add_right, ← h4]
    ring
  exact ((h1 τ).add_const _).congr_of_eventuallyEq (Eventually.of_forall h2)

/-! ## 3. The product rule -/

/-- The product rule for a factor that is Lipschitz and only weakly differentiable, against a continuous one. -/
theorem hasDerivAt_inner_lip {a b : ℝ → Q} {a' : Q} {d : ℂ} {τ : ℝ} (ha : (fun t => a t - a τ) =O[𝓝 τ] fun t => t - τ)
    (ha' : HasDerivAt (fun t => ⟪a t, b τ⟫_ℂ) ⟪a', b τ⟫_ℂ τ) (hb : ContinuousAt b τ)
    (hd : HasDerivAt (fun t => ⟪a τ, b t⟫_ℂ) d τ) : HasDerivAt (fun t => ⟪a t, b t⟫_ℂ) (⟪a', b τ⟫_ℂ + d) τ := by
  have h1 : HasDerivAt (fun t => ⟪a t - a τ, b t - b τ⟫_ℂ) 0 τ := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [sub_self, inner_zero_left, sub_zero, smul_zero]
    have hb0 : (fun t => b t - b τ) =o[𝓝 τ] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hb)
    have h2 : (fun t => ⟪a t - a τ, b t - b τ⟫_ℂ) =O[𝓝 τ] fun t => ‖a t - a τ‖ * ‖b t - b τ‖ :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => by
        rw [one_mul, Real.norm_of_nonneg (by positivity)]
        exact norm_inner_le_norm _ _)
    simpa using h2.trans_isLittleO (ha.norm_left.mul_isLittleO hb0.norm_left)
  have h3 := ((ha'.add hd).sub_const ⟪a τ, b τ⟫_ℂ).add h1
  rw [add_zero] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply, inner_sub_left, inner_sub_right]
  ring

/-- **The product rule for the form** `⟪v t, M(t) v t⟫`, `v` Lipschitz and weakly differentiable. -/
theorem hasDerivAt_form (Y : FSys Q H) {v : ℝ → Q} {v' : Q} {τ : ℝ} (hv : (fun t => v t - v τ) =O[𝓝 τ] fun t => t - τ)
    (hv' : ∀ φ, HasDerivAt (fun t => ⟪φ, v t⟫_ℂ) ⟪φ, v'⟫_ℂ τ) :
    HasDerivAt (fun t => (⟪v t, Y.M t (v t)⟫_ℂ).re)
      (2 * (⟪v τ, Y.M τ v'⟫_ℂ).re + Y.ε' τ * (⟪v τ, Y.B (v τ)⟫_ℂ).re) τ := by
  have cv := continuousAt_of_lip hv
  have h1 : HasDerivAt (fun t => ⟪v τ, Y.M t (v t)⟫_ℂ)
      (⟪((Y.ε' τ : ℂ) • Y.B) (v τ), v τ⟫_ℂ + ⟪Y.M τ (v τ), v'⟫_ℂ) τ := by
    have h0 : HasDerivAt (fun t => Y.M t (v τ)) (((Y.ε' τ : ℂ) • Y.B) (v τ)) τ :=
      ((ContinuousLinearMap.apply ℂ Q (v τ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ (Y.hasDerivAt_M τ)
    have h := Root.hasDerivAt_inner_weak h0 cv (hv' (Y.M τ (v τ)))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => (Y.M_symm t _ _).symm)
  have h2 : HasDerivAt (fun t => ⟪v t, Y.M τ (v τ)⟫_ℂ) ⟪v', Y.M τ (v τ)⟫_ℂ τ := by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt τ (hv' (Y.M τ (v τ)))
    have e : ∀ x : Q, Complex.conjCLE.toContinuousLinearMap ⟪Y.M τ (v τ), x⟫_ℂ = ⟪x, Y.M τ (v τ)⟫_ℂ := fun x => inner_conj_symm _ _
    rw [e] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => (e (v t)).symm)
  have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_inner_lip hv h2 (Y.cM.continuousAt.clm_apply cv) h1)
  refine h3.congr_deriv ?_
  have e1 : (⟪v', Y.M τ (v τ)⟫_ℂ).re = (⟪v τ, Y.M τ v'⟫_ℂ).re := by
    rw [← Y.M_symm, ← inner_conj_symm, Complex.conj_re]
  have e2 : ⟪((Y.ε' τ : ℂ) • Y.B) (v τ), v τ⟫_ℂ = Y.ε' τ * ⟪v τ, Y.B (v τ)⟫_ℂ := by
    rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Y.symB]
  rw [Complex.reCLM_apply, Complex.add_re, Complex.add_re, e1, e2, Y.M_symm, Complex.re_ofReal_mul]
  ring

/-! ## 4. The energy of the primitive -/

section energy

variable {Y : FSys Q H} {q : ℝ → Q} (hq : Y.IsSol q)
include hq

theorem bdd_rate (T : ℝ) : ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ‖(Y.r t : ℂ) • q t‖ ≤ C := by
  obtain ⟨C, hC⟩ := hq.bdd T
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (Y.cr.continuousOn (s := Icc (-T) T))
  refine ⟨R * C, fun t ht => ?_⟩
  rw [norm_smul, Complex.norm_real]
  exact mul_le_mul (hR t ht) (hC t ht) (norm_nonneg _) ((norm_nonneg _).trans (hR t ht))

theorem cont_rate (φ : Q) : Continuous fun t => ⟪φ, (Y.r t : ℂ) • q t⟫_ℂ := by
  simp only [inner_smul_right]
  exact (Complex.continuous_ofReal.comp Y.cr).mul (weak_cont hq φ)

variable {w : ℝ → Q} (hw : ∀ φ τ, HasDerivAt (fun t => ⟪φ, w t⟫_ℂ) ⟪φ, (Y.r τ : ℂ) • q τ⟫_ℂ τ)
include hw

/-- **The energy identity**: the terms with the solution cancel. -/
theorem hasDerivAt_energy (T τ : ℝ) :
    HasDerivAt (fun t => (⟪w T - w t, Y.M t (w T - w t)⟫_ℂ).re - 2 * (⟪Y.j.emb (w T - w t), Y.j.emb (q t)⟫_ℂ).im)
      (Y.ε' τ * (⟪w T - w τ, Y.B (w T - w τ)⟫_ℂ).re) τ := by
  set p : ℝ → Q := fun t => (Y.r t : ℂ) • q t with hp
  have hl : (fun t => (w T - w t) - (w T - w τ)) =O[𝓝 τ] fun t => t - τ := by
    refine (prim_lip_at (bdd_rate hq) hw τ).neg_left.congr_left fun t => ?_
    abel
  have hv' : ∀ φ, HasDerivAt (fun t => ⟪φ, w T - w t⟫_ℂ) ⟪φ, -p τ⟫_ℂ τ := fun φ => by
    simp only [inner_sub_right, inner_neg_right]
    exact (hw φ τ).const_sub _
  have h1 := hasDerivAt_form Y (v := fun t => w T - w t) hl hv'
  have cp : Continuous fun t => Y.j.emb (p t) := by
    simp only [hp, map_smul]
    exact (Complex.continuous_ofReal.comp Y.cr).smul hq.cont
  have h2 : HasDerivAt (fun t => Y.j.emb (w T - w t)) (-Y.j.emb (p τ)) τ := by
    simp only [map_sub]
    exact (hasDerivAt_emb Y.j cp hw τ).const_sub _
  have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ
    (Root.hasDerivAt_inner_weak h2 hq.cont.continuousAt (hq.weak (w T - w τ) τ))
  refine (h1.sub (h3.const_mul 2)).congr_deriv ?_
  have e1 : (⟪-Y.j.emb (p τ), Y.j.emb (q τ)⟫_ℂ).im = 0 := by
    have e : (⟪Y.j.emb (q τ), Y.j.emb (q τ)⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) _
    simp only [hp, map_smul]
    rw [inner_neg_left, inner_smul_left, Complex.conj_ofReal, Complex.neg_im, Complex.im_ofReal_mul, e, mul_zero, neg_zero]
  have e2 : (-Complex.I * (Y.r τ : ℂ) * ⟪w T - w τ, Y.M τ (q τ)⟫_ℂ).im = -(Y.r τ * (⟪w T - w τ, Y.M τ (q τ)⟫_ℂ).re) := by
    simp [Complex.mul_im, Complex.mul_re]
  have e3 : (⟪w T - w τ, Y.M τ (-p τ)⟫_ℂ).re = -(Y.r τ * (⟪w T - w τ, Y.M τ (q τ)⟫_ℂ).re) := by
    simp only [hp]
    rw [map_neg, map_smul, inner_neg_right, inner_smul_right, Complex.neg_re, Complex.re_ofReal_mul]
  rw [Complex.imCLM_apply, Complex.add_im, e1, e2, e3]
  ring

/-- **The primitive from a zero of the solution vanishes near it.** -/
theorem prim_zero {s : ℝ} (hs : q s = 0) (hw0 : w s = 0) : ∃ δ > 0, ∀ t ∈ Icc (s - δ) (s + δ), w t = 0 := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (Y.cε'.continuousOn (s := Icc (s - 1) (s + 1)))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨by linarith, by linarith⟩)
  have hμ := Y.pμ s
  have hK : 0 ≤ D * ‖Y.B‖ := by positivity
  set K := D * ‖Y.B‖ with hKd
  set δ := min 1 (Y.μ s / (4 * (K + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (4 * (K + 1)) ≤ Y.μ s := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hsI : s ∈ Icc (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have cw : Continuous w := continuous_iff_continuousAt.2 fun τ => continuousAt_of_lip (prim_lip_at (bdd_rate hq) hw τ)
  obtain ⟨T, hT, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hsI⟩ (cw.norm.continuousOn (s := Icc (s - δ) (s + δ)))
  have hm : ∀ t ∈ Icc (s - δ) (s + δ), ‖w t‖ ≤ ‖w T‖ := fun t ht => hmax ht
  have h1 := (convex_Icc (s - δ) (s + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K * (2 * ‖w T‖) ^ 2)
    (fun t _ => (hasDerivAt_energy hq hw T t).hasDerivWithinAt) (fun t ht => ?_) hT hsI
  · simp only [sub_self, map_zero, inner_zero_left, Complex.zero_re, Complex.zero_im, mul_zero, sub_zero, hs, hw0,
      inner_zero_right] at h1
    have h2 := (Y.coer' s (w T)).trans ((le_abs_self _).trans h1)
    have h3 : ‖s - T‖ ≤ δ := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hT.1, hT.2]
    have h4 : Y.μ s * ‖w T‖ ^ 2 ≤ K * (2 * ‖w T‖) ^ 2 * δ := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have h5 : δ * (4 * (K + 1)) * ‖w T‖ ^ 2 ≤ Y.μ s * ‖w T‖ ^ 2 := mul_le_mul_of_nonneg_right hδ2 (by positivity)
    have h6 : δ * ‖w T‖ ^ 2 ≤ 0 := by nlinarith
    have h7 : ‖w T‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h6 hδ0
    have h8 : ‖w T‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (by positivity))
    exact ⟨δ, hδ0, fun t ht => norm_le_zero_iff.1 ((hm t ht).trans h8.le)⟩
  · have a1 : ‖w T - w t‖ ≤ 2 * ‖w T‖ := (norm_sub_le _ _).trans (by linarith [hm t ht])
    have a2 : |(⟪w T - w t, Y.B (w T - w t)⟫_ℂ).re| ≤ ‖Y.B‖ * (2 * ‖w T‖) ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      calc ‖w T - w t‖ * ‖Y.B (w T - w t)‖ ≤ ‖w T - w t‖ * (‖Y.B‖ * ‖w T - w t‖) :=
            mul_le_mul_of_nonneg_left (Y.B.le_opNorm _) (norm_nonneg _)
        _ = ‖Y.B‖ * ‖w T - w t‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a1 2) (norm_nonneg _)
    rw [norm_mul, hKd, mul_assoc]
    exact mul_le_mul (hD t ⟨by linarith [ht.1], by linarith [ht.2]⟩) a2 (abs_nonneg _) hD0

end energy

/-! ## 5. The solution -/

/-- **A solution that vanishes at one time vanishes near it.** -/
theorem sol_zero_near {Y : FSys Q H} {q : ℝ → Q} (hq : Y.IsSol q) {s : ℝ} (hs : q s = 0) : ∀ᶠ t in 𝓝 s, q t = 0 := by
  obtain ⟨w, hw0, hw⟩ := exists_prim (bdd_rate hq) (cont_rate hq) s
  obtain ⟨δ, hδ, h0⟩ := prim_zero hq hw hs hw0
  have hsI : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
  have h1 : ∀ t ∈ Ioo (s - δ) (s + δ), ∀ φ, ⟪φ, (Y.r t : ℂ) • q t⟫_ℂ = 0 := fun t ht φ => by
    refine (hw φ t).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [h0 x (Ioo_subset_Icc_self hx), inner_zero_right]
  filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with t ht
  have h2 : ∀ φ, ⟪Y.j.emb φ, Y.j.emb (q t)⟫_ℂ = 0 := fun φ => by
    have h := (convex_Ioo (s - δ) (s + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun x _ => (hq.weak φ x).hasDerivWithinAt) (fun x hx => ?_) hsI ht
    · rw [zero_mul, hs, map_zero, inner_zero_right, sub_zero] at h
      exact norm_le_zero_iff.1 h
    · have h3 := h1 x hx (Y.M x φ)
      rw [inner_smul_right, Y.M_symm] at h3
      rw [mul_assoc, h3, mul_zero, norm_zero]
  have h4 : (fun y => ⟪y, Y.j.emb (q t)⟫_ℂ) = fun _ => 0 :=
    Y.j.dense.equalizer (by fun_prop) continuous_const (funext h2)
  refine Y.j.inj ?_
  rw [map_zero]
  exact inner_self_eq_zero.1 (congrFun h4 (Y.j.emb (q t)))

end Uniq

/-- **Uniqueness in the energy class**: a solution that vanishes at one time vanishes at all times. -/
theorem FSys.unique (Y : FSys Q H) : Y.Unique := by
  intro q hq s hs t
  have hc : IsClosed {t | q t = 0} := by
    have e : {t | q t = 0} = (fun t => Y.j.emb (q t)) ⁻¹' {0} := by
      ext t
      exact (map_eq_zero_iff Y.j.emb Y.j.inj).symm
    rw [e]
    exact isClosed_singleton.preimage hq.cont
  have ho : IsOpen {t | q t = 0} := isOpen_iff_mem_nhds.2 fun x hx => Uniq.sol_zero_near hq hx
  exact (IsClopen.eq_univ ⟨hc, ho⟩ ⟨s, hs⟩).ge (mem_univ t)

end RH.GravityLaw.FormFlow
