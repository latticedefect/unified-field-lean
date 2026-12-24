import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Perturbation
import Vendor.Whole.Dec24.GravityLaw.Root.SkewOde

/-!
# Finite approximations of a time-dependent evolution

`Sys Q H`: a form domain `j : Q → H` with a Hilbert basis `e_k = j φ_k` of eigenvectors of the form `‖u‖² − ‖j u‖²`, eigenvalues tending
to infinity, a second form `⟪u, B u⟫ ≥ 0` bounded on `Q`, a coupling `ε(t) ≥ 0` of class `C¹`, a rate `r(t)` and an energy shift `l(t)`,
both continuous. The Hamiltonian at the time `t` is `r(t) (h(t) − l(t))`, `h(t)` the operator of the form `⟪u, (1 + ε(t) B) u⟫ − ‖j u‖²`.

* `Sys.J N`: the first `N` components, `H → Q`. `J_emb_tendsto`: `J N (j q) → q` in `Q`. `P N = j J N`.
* `Sys.A N t`: the bounded skew-adjoint operator `−i r (J† (1 + ε B) J − (1 + l))`.
* `Sys.energy`: for a solution `u` of `u' = A N t u` the energy `⟪J u, (1 + ε B) J u⟫` changes only through `ε'`, so
  `‖J N u(t)‖ ≤ C ‖q‖` on `[−T, T]` when `u(s) = j q`, with `C` independent of `N` and `s`.
* `Sys.tail`: the part of `u` outside the first `N` components has constant norm.
* `Sys.holder`: `‖u(t) − u(t')‖² ≤ C |t − t'|` for `u(s) = j q`, with `C` independent of `N`.

On the proof path: these bounds let the approximations converge to the evolution of the lattice theory with the couplings of the Gowdy
metric.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.Root

open Set Filter RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The data of a Hamiltonian that depends on the time through a coupling, a rate and a shift. -/
structure Sys (Q : Type*) (H : Type w) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  j : FormEmb Q H
  S : Spectral j (1 : Q →L[ℂ] Q)
  B : Q →L[ℂ] Q
  posB : B.IsPositive
  ε : ℝ → ℝ
  ε' : ℝ → ℝ
  r : ℝ → ℝ
  l : ℝ → ℝ
  dε : ∀ t, HasDerivAt ε (ε' t) t
  cε' : Continuous ε'
  nε : ∀ t, 0 ≤ ε t
  cr : Continuous r
  cl : Continuous l

/-- A continuous function is bounded on `[−T, T]`. -/
theorem exists_bound_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM t ht).trans (le_max_left _ _)⟩

namespace Sys

variable (Y : Sys Q H)

theorem cε : Continuous Y.ε := continuous_iff_continuousAt.2 fun t => (Y.dε t).continuousAt

/-- The operator `1 + ε(t) B` of the form at the time `t`. -/
abbrev M (t : ℝ) : Q →L[ℂ] Q := pert Y.B (Y.ε t)

theorem oneM (t : ℝ) : 1 ≤ Y.M t := one_le_pert Y.posB (Y.nε t)

theorem cM : Continuous Y.M := (continuous_pert Y.B).comp Y.cε

theorem eig (n : ℕ) (v : Q) : ⟪v, Y.S.φ n⟫_ℂ = (1 + Y.S.lam n : ℂ) * ⟪Y.j.emb v, Y.S.e n⟫_ℂ := by
  have := Y.S.eig n v
  rwa [one_apply_eq_self] at this

/-! ## 1. The first `N` components -/

/-- The first `N` components of a vector, in the form domain. -/
def J (N : ℕ) : H →L[ℂ] Q := ∑ k ∈ Finset.range N, (innerSL ℂ (Y.S.e k)).smulRight (Y.S.φ k)

theorem J_apply (N : ℕ) (x : H) : Y.J N x = ∑ k ∈ Finset.range N, ⟪Y.S.e k, x⟫_ℂ • Y.S.φ k := by
  rw [J, sum_apply]; rfl

/-- The projection onto the first `N` components. -/
def P (N : ℕ) : H →L[ℂ] H := Y.j.emb ∘L Y.J N

theorem P_apply (N : ℕ) (x : H) : Y.P N x = ∑ k ∈ Finset.range N, ⟪Y.S.e k, x⟫_ℂ • Y.S.e k := by
  show Y.j.emb (Y.J N x) = _
  rw [J_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Y.S.emb_φ]

theorem inner_e_P (N k : ℕ) (hk : k < N) (x : H) : ⟪Y.S.e k, Y.P N x⟫_ℂ = ⟪Y.S.e k, x⟫_ℂ := by
  rw [P_apply, inner_sum, Finset.sum_eq_single k]
  · rw [inner_smul_right, orthonormal_iff_ite.1 Y.S.e.orthonormal, if_pos rfl, mul_one]
  · intro m _ hm
    rw [inner_smul_right, orthonormal_iff_ite.1 Y.S.e.orthonormal, if_neg (Ne.symm hm), mul_zero]
  · exact fun h => absurd (Finset.mem_range.2 hk) h

theorem J_P (N : ℕ) (x : H) : Y.J N (Y.P N x) = Y.J N x := by
  rw [J_apply, J_apply]
  exact Finset.sum_congr rfl fun k hk => by rw [Y.inner_e_P N k (Finset.mem_range.1 hk)]

theorem P_symm (N : ℕ) (x y : H) : ⟪Y.P N x, y⟫_ℂ = ⟪x, Y.P N y⟫_ℂ := by
  rw [P_apply, P_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem P_tendsto (x : H) : Tendsto (fun N => Y.P N x) atTop (𝓝 x) := by
  have h := (Y.S.e.hasSum_repr x).tendsto_sum_nat
  refine h.congr fun N => ?_
  rw [P_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [HilbertBasis.repr_apply_apply]

theorem inner_J (N : ℕ) (v : Q) (x : H) : ⟪v, Y.J N x⟫_ℂ =
    ∑ k ∈ Finset.range N, (1 + Y.S.lam k : ℂ) * (⟪Y.S.e k, x⟫_ℂ * ⟪Y.j.emb v, Y.S.e k⟫_ℂ) := by
  rw [J_apply, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, eig]; ring

theorem norm_J_emb (N : ℕ) (q : Q) : ‖Y.J N (Y.j.emb q)‖ ≤ ‖q‖ := by
  have h1 : ⟪q, Y.J N (Y.j.emb q)⟫_ℂ = ⟪Y.J N (Y.j.emb q), Y.J N (Y.j.emb q)⟫_ℂ := by
    rw [inner_J, inner_J]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h2 := Y.inner_e_P N k (Finset.mem_range.1 hk) (Y.j.emb q)
    have h3 : ⟪Y.j.emb (Y.J N (Y.j.emb q)), Y.S.e k⟫_ℂ = ⟪Y.j.emb q, Y.S.e k⟫_ℂ := by
      rw [← inner_conj_symm, ← inner_conj_symm (Y.j.emb q)]
      exact congrArg _ h2
    rw [h3]
  have h4 : ‖Y.J N (Y.j.emb q)‖ ^ 2 ≤ ‖q‖ * ‖Y.J N (Y.j.emb q)‖ := by
    have e : (⟪Y.J N (Y.j.emb q), Y.J N (Y.j.emb q)⟫_ℂ).re = ‖Y.J N (Y.j.emb q)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← e, ← h1]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg q, norm_nonneg (Y.J N (Y.j.emb q))]

theorem dense_φ : Dense (Submodule.span ℂ (range Y.S.φ) : Set Q) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro q hq
  rw [Submodule.mem_orthogonal'] at hq
  have h1 : ∀ k, ⟪Y.j.emb q, Y.S.e k⟫_ℂ = 0 := fun k => by
    have h2 := hq _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [eig] at h2
    refine (mul_eq_zero.1 h2).resolve_left ?_
    have := Y.S.nonneg le_rfl k
    exact_mod_cast (by linarith : (1 + Y.S.lam k : ℝ) ≠ 0)
  have h3 : Y.j.emb q = 0 := by
    refine Y.S.e.repr.injective (lp.ext (funext fun k => ?_))
    rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm, h1, map_zero, map_zero]
    rfl
  exact Y.j.inj (h3.trans (map_zero _).symm)

/-- **The first `N` components of a vector of the form domain converge to it in the form norm.** -/
theorem J_emb_tendsto (q : Q) : Tendsto (fun N => Y.J N (Y.j.emb q)) atTop (𝓝 q) := by
  have hφ : ∀ q ∈ Submodule.span ℂ (range Y.S.φ), Tendsto (fun N => Y.J N (Y.j.emb q)) atTop (𝓝 q) := fun q hq => by
    induction hq using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with N hN
      rw [Y.S.emb_φ, J_apply, Finset.sum_eq_single k]
      · rw [orthonormal_iff_ite.1 Y.S.e.orthonormal, if_pos rfl, one_smul]
      · intro m _ hm
        rw [orthonormal_iff_ite.1 Y.S.e.orthonormal, if_neg hm, zero_smul]
      · exact fun h => absurd (Finset.mem_range.2 hN) h
    | zero => simp
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul c x _ hx => simpa using hx.const_smul c
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨p, hp, hd⟩ := Metric.dense_iff.1 Y.dense_φ q (δ / 3) (by positivity)
  obtain ⟨N₀, h0⟩ := Metric.tendsto_atTop.1 (hφ p hd) (δ / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := h0 N hN
  have h2 := Y.norm_J_emb N (q - p)
  rw [Metric.mem_ball, dist_eq_norm] at hp
  rw [dist_eq_norm] at h1 ⊢
  rw [map_sub, map_sub] at h2
  rw [norm_sub_rev] at hp
  calc ‖Y.J N (Y.j.emb q) - q‖
      = ‖(Y.J N (Y.j.emb q) - Y.J N (Y.j.emb p)) + (Y.J N (Y.j.emb p) - p) - (q - p)‖ := by congr 1; abel
    _ ≤ ‖Y.J N (Y.j.emb q) - Y.J N (Y.j.emb p)‖ + ‖Y.J N (Y.j.emb p) - p‖ + ‖q - p‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < δ := by linarith

/-! ## 2. The finite equations -/

/-- The bounded operator `J† (1 + ε(t) B) J` of the first `N` components. -/
def G (N : ℕ) (t : ℝ) : H →L[ℂ] H := ContinuousLinearMap.adjoint (Y.J N) ∘L Y.M t ∘L Y.J N

theorem inner_G (N : ℕ) (t : ℝ) (x y : H) : ⟪x, Y.G N t y⟫_ℂ = ⟪Y.J N x, Y.M t (Y.J N y)⟫_ℂ := by
  rw [G, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]

theorem im_form (t : ℝ) (q : Q) : (⟪q, Y.M t q⟫_ℂ).im = 0 := by
  have h := symm_of_one_le (Y.oneM t) q q
  rw [← inner_conj_symm] at h
  exact Complex.conj_eq_iff_im.1 h

/-- The generator `−i r(t) (J† (1 + ε(t) B) J − (1 + l(t)))` of the finite equation. -/
def A (N : ℕ) (t : ℝ) : H →L[ℂ] H := (-Complex.I * (Y.r t : ℂ)) • (Y.G N t - ((1 + Y.l t : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H)

theorem A_apply (N : ℕ) (t : ℝ) (x : H) :
    Y.A N t x = (-Complex.I * (Y.r t : ℂ)) • (Y.G N t x - ((1 + Y.l t : ℝ) : ℂ) • x) := rfl

theorem cA (N : ℕ) : Continuous (Y.A N) := by
  have h1 : Continuous (Y.G N) := continuous_const.clm_comp (Y.cM.clm_comp continuous_const)
  have h2 : Continuous fun t => ((1 + Y.l t : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_const.add Y.cl)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp Y.cr)).smul (h1.sub (h2.smul continuous_const))

theorem skew (N : ℕ) (t : ℝ) (x : H) : (⟪x, Y.A N t x⟫_ℂ).re = 0 := by
  have h1 : (⟪x, x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) x
  rw [A_apply, inner_smul_right, inner_sub_right, inner_smul_right, inner_G]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Y.im_form t, h1]
  ring

section solution

variable {Y} {N : ℕ} {T : ℝ} {u : ℝ → H} (hu : Solves (Y.A N) T u)
include hu

/-- The part outside the first `N` components has constant norm. -/
theorem tail {s t : ℝ} (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) : ‖u t - Y.P N (u t)‖ = ‖u s - Y.P N (u s)‖ := by
  have hG : ∀ t x, Y.P N (Y.G N t x) = Y.G N t x := fun t x => by
    refine ext_inner_left ℂ fun y => ?_
    rw [← P_symm, inner_G, inner_G, J_P]
  refine norm_eq_of_skew (u := fun t => u t - Y.P N (u t))
    (u' := fun t => (Complex.I * (Y.r t : ℂ) * ((1 + Y.l t : ℝ) : ℂ)) • (u t - Y.P N (u t))) (fun t ht => ?_) (fun t _ => ?_) hs ht
  · have h1 := hu t ht
    have h2 : HasDerivWithinAt (fun t => Y.P N (u t)) (Y.P N (Y.A N t (u t))) (Icc (-T) T) t :=
      ((Y.P N).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h1
    refine (h1.sub h2).congr_deriv ?_
    rw [A_apply, map_smul, map_sub, map_smul, hG, ← smul_sub, sub_sub_sub_cancel_left, ← smul_sub, smul_smul,
      show Y.P N (u t) - u t = -(u t - Y.P N (u t)) by abel, smul_neg, ← neg_smul]
    congr 1
    ring
  · have h1 : (⟪u t - Y.P N (u t), u t - Y.P N (u t)⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) _
    rw [inner_smul_right]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, h1]
    ring

/-- The energy changes only through the coupling. -/
theorem energy_deriv {t : ℝ} (ht : t ∈ Icc (-T) T) : HasDerivWithinAt (fun t => (⟪Y.J N (u t), Y.M t (Y.J N (u t))⟫_ℂ).re)
    (Y.ε' t * (⟪Y.J N (u t), Y.B (Y.J N (u t))⟫_ℂ).re) (Icc (-T) T) t := by
  have hw : HasDerivWithinAt (fun t => Y.J N (u t)) (Y.J N (Y.A N t (u t))) (Icc (-T) T) t :=
    ((Y.J N).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
  have hBw : HasDerivWithinAt (fun t => Y.B (Y.J N (u t))) (Y.B (Y.J N (Y.A N t (u t)))) (Icc (-T) T) t :=
    (Y.B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hw
  have e : (fun t => (⟪Y.J N (u t), Y.M t (Y.J N (u t))⟫_ℂ).re) = fun t =>
      (⟪Y.J N (u t), Y.J N (u t)⟫_ℂ).re + Y.ε t * (⟪Y.J N (u t), Y.B (Y.J N (u t))⟫_ℂ).re := funext fun t => by
    rw [inner_pert, Complex.add_re, Complex.re_ofReal_mul]
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hw.inner ℂ hw)
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hw.inner ℂ hBw)
  have h3 := h1.add ((Y.dε t).hasDerivWithinAt.mul h2)
  rw [e]
  refine h3.congr_deriv ?_
  set q := Y.J N (u t)
  set q' := Y.J N (Y.A N t (u t)) with hq'
  -- `Re ⟪q', M q⟫ = 0`
  have k1 : (⟪q', Y.M t q⟫_ℂ).re = 0 := by
    have h4 : ⟪q', Y.M t q⟫_ℂ = ⟪Y.A N t (u t), Y.G N t (u t)⟫_ℂ := (Y.inner_G N t _ _).symm
    have h5 : (⟪Y.G N t (u t), Y.G N t (u t)⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) _
    have h6 : (⟪u t, Y.G N t (u t)⟫_ℂ).im = 0 := by rw [inner_G]; exact Y.im_form t _
    rw [h4, A_apply, inner_smul_left, inner_sub_left, inner_smul_left]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, h5, h6]
    ring
  have k2 : (⟪q, q'⟫_ℂ).re = (⟪q', q⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  have k3 : (⟪q, Y.B q'⟫_ℂ).re = (⟪q', Y.B q⟫_ℂ).re := by
    rw [← Y.posB.inner_left_eq_inner_right, ← inner_conj_symm, Complex.conj_re]
  rw [inner_pert, Complex.add_re, Complex.re_ofReal_mul] at k1
  show (⟪q, q'⟫_ℂ + ⟪q', q⟫_ℂ).re + (Y.ε' t * (⟪q, Y.B q⟫_ℂ).re + Y.ε t * (⟪q, Y.B q'⟫_ℂ + ⟪q', Y.B q⟫_ℂ).re) = _
  rw [Complex.add_re, Complex.add_re, k2, k3]
  linear_combination 2 * k1

end solution

/-- **The bound of the energy**, uniform in the number of components. -/
theorem energy (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T' : ℝ) (u : ℝ → H) (s : ℝ) (q : Q), T ≤ T' → Solves (Y.A N) T' u → s ∈ Icc (-T) T →
    u s = Y.j.emb q → ∀ t ∈ Icc (-T) T, ‖Y.J N (u t)‖ ≤ C * ‖q‖ := by
  obtain ⟨c, hc0, hc⟩ := exists_bound_Icc Y.cε' T
  obtain ⟨m, hm0, hm⟩ := exists_bound_Icc Y.cM T
  set K := c * ‖Y.B‖ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨√(Real.exp (K * (2 * T)) * m), Real.sqrt_nonneg _, fun N T' u s q hT hu hs h0 t ht => ?_⟩
  have hsub : Icc (-T) T ⊆ Icc (-T') T' := Icc_subset_Icc (neg_le_neg hT) hT
  set E : ℝ → ℝ := fun t => (⟪Y.J N (u t), Y.M t (Y.J N (u t))⟫_ℂ).re with hE
  have hEw : ∀ t, ‖Y.J N (u t)‖ ^ 2 ≤ E t := fun t => norm_sq_le_inner (Y.oneM t) _
  have hdE : ∀ t ∈ Icc (-T) T, HasDerivWithinAt E (Y.ε' t * (⟪Y.J N (u t), Y.B (Y.J N (u t))⟫_ℂ).re) (Icc (-T) T) t := fun t ht =>
    (energy_deriv hu (hsub ht)).mono hsub
  have hbd : ∀ t ∈ Icc (-T) T, |Y.ε' t * (⟪Y.J N (u t), Y.B (Y.J N (u t))⟫_ℂ).re| ≤ K * E t := fun t ht => by
    rw [abs_mul, hK, mul_assoc]
    refine mul_le_mul (hc t ht) ?_ (abs_nonneg _) hc0
    calc _ ≤ ‖⟪Y.J N (u t), Y.B (Y.J N (u t))⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖Y.J N (u t)‖ * (‖Y.B‖ * ‖Y.J N (u t)‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Y.B.le_opNorm _) (norm_nonneg _))
      _ = ‖Y.B‖ * ‖Y.J N (u t)‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hEw t) (norm_nonneg _)
  -- `E(t) ≤ e^(2KT) E(s)`
  have hexp : ∀ κ t : ℝ, HasDerivAt (fun t => Real.exp (κ * t)) (Real.exp (κ * t) * κ) t := fun κ t =>
    (((hasDerivAt_id t).const_mul κ).exp).congr_deriv (by simp)
  have key : E t ≤ Real.exp (K * (2 * T)) * E s := by
    have hEs : 0 ≤ E s := (sq_nonneg _).trans (hEw s)
    have hint : interior (Icc (-T) T) ⊆ Icc (-T) T := interior_subset
    have hD : ∀ κ, ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun t => Real.exp (κ * t) * E t)
        (Real.exp (κ * t) * κ * E t + Real.exp (κ * t) * (Y.ε' t * (⟪Y.J N (u t), Y.B (Y.J N (u t))⟫_ℂ).re)) (Icc (-T) T) t :=
      fun κ t ht => (hexp κ t).hasDerivWithinAt.mul (hdE t ht)
    rcases le_total s t with hst | hst
    · have h1 : AntitoneOn (fun t => Real.exp (-K * t) * E t) (Icc (-T) T) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun t ht => (hD _ t ht).continuousWithinAt)
          (fun t ht => (hD _ t (hint ht)).mono hint) fun t ht => by
            have := (abs_le.1 (hbd t (hint ht))).2
            have h2 := Real.exp_pos (-K * t)
            nlinarith
      have h2 := h1 hs ht hst
      beta_reduce at h2
      calc E t = Real.exp (K * t) * (Real.exp (-K * t) * E t) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (K * t) * (Real.exp (-K * s) * E s) := by gcongr
        _ = Real.exp (K * (t - s)) * E s := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by gcongr; linarith [ht.2, hs.1]
    · have h1 : MonotoneOn (fun t => Real.exp (K * t) * E t) (Icc (-T) T) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun t ht => (hD _ t ht).continuousWithinAt)
          (fun t ht => (hD _ t (hint ht)).mono hint) fun t ht => by
            have := (abs_le.1 (hbd t (hint ht))).1
            have h2 := Real.exp_pos (K * t)
            nlinarith
      have h2 := h1 ht hs hst
      beta_reduce at h2
      calc E t = Real.exp (-K * t) * (Real.exp (K * t) * E t) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-K * t) * (Real.exp (K * s) * E s) := by gcongr
        _ = Real.exp (K * (s - t)) * E s := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by gcongr; linarith [hs.2, ht.1]
  have hEs : E s ≤ m * ‖q‖ ^ 2 := by
    have h1 := Y.norm_J_emb N q
    calc E s ≤ ‖⟪Y.J N (u s), Y.M s (Y.J N (u s))⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖Y.J N (u s)‖ * (m * ‖Y.J N (u s)‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (((Y.M s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hm s hs) (norm_nonneg _))) (norm_nonneg _))
      _ = m * ‖Y.J N (u s)‖ ^ 2 := by ring
      _ ≤ _ := by rw [h0]; gcongr
  rw [← Real.sqrt_sq (norm_nonneg q), ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ((hEw t).trans (key.trans ?_))
  calc Real.exp (K * (2 * T)) * E s ≤ Real.exp (K * (2 * T)) * (m * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left hEs (Real.exp_pos _).le
    _ = _ := by ring

/-- **The modulus of continuity**, uniform in the number of components. -/
theorem holder (T : ℝ) (q : Q) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (N : ℕ) (T' : ℝ) (u : ℝ → H) (s : ℝ), T ≤ T' → Solves (Y.A N) T' u → s ∈ Icc (-T) T →
    u s = Y.j.emb q → ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T, ‖u t - u t'‖ ^ 2 ≤ L * |t - t'| := by
  obtain ⟨C, hC0, hC⟩ := Y.energy T
  obtain ⟨m, hm0, hm⟩ := exists_bound_Icc Y.cM T
  obtain ⟨ρ, hρ0, hρ⟩ := exists_bound_Icc Y.cr T
  obtain ⟨c, hc0, hc⟩ := exists_bound_Icc (continuous_const.add Y.cl : Continuous fun t => 1 + Y.l t) T
  set L := ρ * (C * ‖q‖ * (m * (C * ‖q‖)) + c * (‖Y.j.emb q‖ * ‖Y.j.emb q‖)) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨2 * L, by positivity, fun N T' u s hT hu hs h0 t ht t' ht' => ?_⟩
  have hsub : Icc (-T) T ⊆ Icc (-T') T' := Icc_subset_Icc (neg_le_neg hT) hT
  have hw := hC N T' u s q hT hu hs h0
  have hn : ∀ x ∈ Icc (-T) T, ‖u x‖ = ‖Y.j.emb q‖ := fun x hx => by
    rw [hu.norm_eq (Y.skew N) (hsub hs) (hsub hx), h0]
  have hd : ∀ x ∈ Icc (-T) T, HasDerivWithinAt (fun x => ⟪u t', u x⟫_ℂ) (⟪u t', Y.A N x (u x)⟫_ℂ) (Icc (-T) T) x := fun x hx => by
    have := (hasDerivWithinAt_const x (Icc (-T') T') (u t')).inner ℂ (hu x (hsub hx))
    rw [inner_zero_left, add_zero] at this
    exact this.mono hsub
  have hb : ∀ x ∈ Icc (-T) T, ‖⟪u t', Y.A N x (u x)⟫_ℂ‖ ≤ L := fun x hx => by
    rw [A_apply, inner_smul_right, inner_sub_right, inner_smul_right, inner_G, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real]
    refine mul_le_mul (hρ x hx) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hρ0
    · refine (norm_inner_le_norm _ _).trans (mul_le_mul (hw t' ht') ?_ (norm_nonneg _) (by positivity))
      exact ((Y.M x).le_opNorm _).trans (mul_le_mul (hm x hx) (hw x hx) (norm_nonneg _) hm0)
    · rw [norm_mul, Complex.norm_real]
      refine mul_le_mul (hc x hx) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) hc0
      rw [hn t' ht', hn x hx]
  have h1 := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb ht' ht
  have h2 : ‖u t - u t'‖ ^ 2 = -2 * (⟪u t', u t⟫_ℂ - ⟪u t', u t'⟫_ℂ).re := by
    have e : (⟪u t', u t'⟫_ℂ).re = ‖u t'‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have e2 : ‖u t - u t'‖ ^ 2 = ‖u t‖ ^ 2 - 2 * (⟪u t, u t'⟫_ℂ).re + ‖u t'‖ ^ 2 := @norm_sub_sq ℂ _ _ _ _ _ _
    rw [e2, Complex.sub_re, e, hn t ht, hn t' ht', ← inner_conj_symm (u t), Complex.conj_re]
    ring
  rw [h2]
  have h3 := (Complex.abs_re_le_norm _).trans h1
  rw [Real.norm_eq_abs] at h3
  have h4 := (abs_le.1 h3).1
  linarith

end Sys

end RH.GravityLaw.Root
