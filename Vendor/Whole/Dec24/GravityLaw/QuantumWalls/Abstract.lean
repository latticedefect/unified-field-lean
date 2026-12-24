import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Projections on moving subspaces

The solution of a quadratic form equation is a projection on the form domain. If the domains `S i` move, their projections of a fixed
vector converge as soon as the limit is known on a total set of vectors that can be approximated from the `S i`
(`starProjection_tendsto`), and that can be read off weak limits (`inner_tendsto_of_weak`, `exists_weak_limit`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open Filter Topology Submodule

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*}

/-- A bounded family has a weak limit along every ultrafilter. -/
theorem exists_weak_limit (U : Ultrafilter ι) {u : ι → V} {C : ℝ} (hC : ∀ i, ‖u i‖ ≤ C) :
    ∃ w : V, ∀ v : V, Tendsto (fun i => ⟪v, u i⟫) U (𝓝 ⟪v, w⟫) := by
  have h1 : ∀ v : V, ∃ z : ℂ, Tendsto (fun i => ⟪u i, v⟫) U (𝓝 z) := fun v => by
    have hb : ∀ i, ⟪u i, v⟫ ∈ Metric.closedBall (0 : ℂ) (C * ‖v‖) := fun i => by
      rw [mem_closedBall_zero_iff]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg v))
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) (C * ‖v‖)).ultrafilter_le_nhds (U.map fun i => ⟪u i, v⟫)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hb)))
    exact ⟨z, hz⟩
  choose L hL using h1
  let f : V →ₗ[ℂ] ℂ :=
    { toFun := L
      map_add' := fun v w => tendsto_nhds_unique (hL (v + w)) (by simpa only [inner_add_right] using (hL v).add (hL w))
      map_smul' := fun c v => tendsto_nhds_unique (hL (c • v)) (by
        simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using (hL v).const_mul c) }
  have hf : ∀ v, ‖f v‖ ≤ C * ‖v‖ := fun v => le_of_tendsto (hL v).norm (Eventually.of_forall fun i =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg v)))
  let F : V →L[ℂ] ℂ := f.mkContinuous C hf
  refine ⟨(InnerProductSpace.toDual ℂ V).symm F, fun v => ?_⟩
  have h2 : ⟪(InnerProductSpace.toDual ℂ V).symm F, v⟫ = L v := InnerProductSpace.toDual_symm_apply
  have h3 := (Complex.continuous_conj.tendsto _).comp (hL v)
  rw [← h2] at h3
  simpa only [Function.comp_def, inner_conj_symm] using h3

/-- A weak limit of vectors of a closed subspace is in it. -/
theorem mem_of_weak {l : Filter ι} [l.NeBot] {K : Submodule ℂ V} (hK : IsClosed (K : Set V)) {u : ι → V} {w : V}
    (hu : ∀ᶠ i in l, u i ∈ K) (hw : ∀ v : V, Tendsto (fun i => ⟪v, u i⟫) l (𝓝 ⟪v, w⟫)) : w ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  rw [← K.orthogonal_orthogonal, mem_orthogonal]
  intro v hv
  refine tendsto_nhds_unique (hw v) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hu] with i hi
  exact ((mem_orthogonal' K v).1 hv _ hi).symm

/-- A strong limit against a bounded weak one. -/
theorem inner_tendsto_strong_weak {l : Filter ι} {u v : ι → V} {w x : V} {C : ℝ} (hC : ∀ i, ‖u i‖ ≤ C)
    (hw : ∀ v : V, Tendsto (fun i => ⟪v, u i⟫) l (𝓝 ⟪v, w⟫)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => ⟪v i, u i⟫) l (𝓝 ⟪x, w⟫) := by
  have h1 : Tendsto (fun i => ⟪v i - x, u i⟫) l (𝓝 0) := by
    have h2 : Tendsto (fun i => ‖v i - x‖ * C) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hv).mul_const C
    exact squeeze_zero_norm (fun i => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))) h2
  have h3 := h1.add (hw x)
  rw [zero_add] at h3
  exact h3.congr fun i => by rw [inner_sub_left]; ring

/-- A limit read off along every ultrafilter. -/
theorem inner_tendsto_of_weak {l : Filter ι} {u : ι → V} {C : ℝ} (hC : ∀ i, ‖u i‖ ≤ C) {F : V} {a : ℂ}
    (h : ∀ (U : Ultrafilter ι) (w : V), (U : Filter ι) ≤ l → (∀ v : V, Tendsto (fun i => ⟪v, u i⟫) U (𝓝 ⟪v, w⟫)) → ⟪F, w⟫ = a) :
    Tendsto (fun i => ⟪F, u i⟫) l (𝓝 a) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨w, hw⟩ := exists_weak_limit U hC
  rw [← h U w hU hw]
  exact hw F

variable (S : ι → Submodule ℂ V) [∀ i, (S i).HasOrthogonalProjection]

theorem inner_starProjection_of_mem (i : ι) (F : V) {v : V} (hv : v ∈ S i) :
    ⟪v, (S i).starProjection F⟫ = ⟪v, F⟫ := by
  have h := starProjection_inner_eq_zero (K := S i) F v hv
  rw [inner_sub_left, sub_eq_zero] at h
  rw [← inner_conj_symm, ← h, inner_conj_symm]

/-- **Convergence of the projections.** `T` is a set of vectors that are limits of vectors of the `S i`; `w` is in the closed span of
`T` and pairs with `T` as `F` does; and `⟪F, P_i F⟫ → ⟪F, w⟫`. Then `P_i F → w`. -/
theorem starProjection_tendsto {l : Filter ι} {F w : V} {T : Set V}
    (hrec : ∀ v ∈ T, ∃ v' : ι → V, (∀ᶠ i in l, v' i ∈ S i) ∧ Tendsto v' l (𝓝 v))
    (hw : w ∈ (span ℂ T).topologicalClosure) (hT : ∀ v ∈ T, ⟪v, w⟫ = ⟪v, F⟫)
    (hlim : Tendsto (fun i => ⟪F, (S i).starProjection F⟫) l (𝓝 ⟪F, w⟫)) :
    Tendsto (fun i => (S i).starProjection F) l (𝓝 w) := by
  -- the span has recovery sequences and pairs in the same way
  have hspan : ∀ v ∈ span ℂ T, (∃ v' : ι → V, (∀ᶠ i in l, v' i ∈ S i) ∧ Tendsto v' l (𝓝 v)) ∧ ⟪v, w⟫ = ⟪v, F⟫ := by
    intro v hv
    induction hv using span_induction with
    | mem x hx => exact ⟨hrec x hx, hT x hx⟩
    | zero => exact ⟨⟨fun _ => 0, Eventually.of_forall fun i => (S i).zero_mem, tendsto_const_nhds⟩, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨x', h1, h2⟩, h3⟩ := hx
      obtain ⟨⟨y', h4, h5⟩, h6⟩ := hy
      exact ⟨⟨fun i => x' i + y' i, (h1.and h4).mono fun i hi => (S i).add_mem hi.1 hi.2, h2.add h5⟩, by
        rw [inner_add_left, inner_add_left, h3, h6]⟩
    | smul c x _ hx =>
      obtain ⟨⟨x', h1, h2⟩, h3⟩ := hx
      exact ⟨⟨fun i => c • x' i, h1.mono fun i hi => (S i).smul_mem c hi, h2.const_smul c⟩, by
        rw [inner_smul_left, inner_smul_left, h3]⟩
  have hww : ⟪w, w⟫ = ⟪w, F⟫ := by
    have hcl : IsClosed {v : V | ⟪v, w⟫ = ⟪v, F⟫} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    exact closure_minimal (fun v hv => (hspan v hv).2) hcl hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp, hpw⟩ := Metric.mem_closure_iff.1 (show w ∈ closure (span ℂ T : Set V) from hw) (ε / 4) (by positivity)
  obtain ⟨⟨p', h1, h2⟩, h3⟩ := hspan p hp
  -- `‖P_i F − p' i‖² → ‖w − p‖²`
  have hsq : Tendsto (fun i => (⟪F, (S i).starProjection F⟫).re - 2 * (⟪p' i, F⟫).re + ‖p' i‖ ^ 2) l (𝓝 (‖w - p‖ ^ 2)) := by
    have e : ‖w - p‖ ^ 2 = (⟪F, w⟫).re - 2 * (⟪p, F⟫).re + ‖p‖ ^ 2 := by
      have e1 : (⟪F, w⟫).re = ‖w‖ ^ 2 := by
        rw [← inner_conj_symm, Complex.conj_re, ← hww, inner_self_eq_norm_sq_to_K]
        norm_cast
      have e2 : (⟪w, p⟫).re = (⟪p, F⟫).re := by rw [← h3, ← inner_conj_symm, Complex.conj_re]
      have e3 := norm_sub_sq (𝕜 := ℂ) w p
      simp only [RCLike.re_to_complex] at e3
      rw [e3, e1, e2]
    rw [e]
    exact ((Complex.continuous_re.tendsto _).comp hlim |>.sub
      (((Complex.continuous_re.tendsto _).comp (h2.inner tendsto_const_nhds)).const_mul 2)).add (h2.norm.pow 2)
  have hid : ∀ᶠ i in l, ‖(S i).starProjection F - p' i‖ ^ 2 =
      (⟪F, (S i).starProjection F⟫).re - 2 * (⟪p' i, F⟫).re + ‖p' i‖ ^ 2 := by
    filter_upwards [h1] with i hi
    have hm : (S i).starProjection F ∈ S i := starProjection_apply_mem _ _
    have e1 : (⟪F, (S i).starProjection F⟫).re = ‖(S i).starProjection F‖ ^ 2 := by
      rw [← inner_conj_symm, Complex.conj_re, ← inner_starProjection_of_mem S i F hm, inner_self_eq_norm_sq_to_K]
      norm_cast
    have e2 : (⟪(S i).starProjection F, p' i⟫).re = (⟪p' i, F⟫).re := by
      rw [← inner_starProjection_of_mem S i F hi, ← inner_conj_symm, Complex.conj_re]
    have e3 := norm_sub_sq (𝕜 := ℂ) ((S i).starProjection F) (p' i)
    simp only [RCLike.re_to_complex] at e3
    rw [e3, e1, e2]
  have hlt : ‖w - p‖ ^ 2 < (ε / 4) ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_lt_pow_left₀ hpw dist_nonneg two_ne_zero
  filter_upwards [hsq.eventually (gt_mem_nhds hlt), hid, h2.eventually (Metric.ball_mem_nhds p (by positivity : 0 < ε / 4))]
    with i h4 h5 h6
  rw [← h5] at h4
  have h7 : ‖(S i).starProjection F - p' i‖ < ε / 4 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h4
  have h8 : dist (p' i) p < ε / 4 := h6
  calc dist ((S i).starProjection F) w ≤ dist ((S i).starProjection F) (p' i) + dist (p' i) p + dist p w :=
        dist_triangle4 _ _ _ _
    _ < ε / 4 + ε / 4 + ε / 4 := by
        rw [dist_eq_norm, dist_comm p w]
        exact add_lt_add (add_lt_add h7 h8) hpw
    _ < ε := by linarith

end RH.GravityLaw.QuantumWalls
