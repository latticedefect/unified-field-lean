import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# What only pushes out, and weighs nothing in the limit, does not change the limit

`S i` are the spaces of finite energy of a system, `D i` those of a larger one that contains it as `B`; the larger has more energy
(`B† D i ⊆ S i`), and every vector of a total set of the limit is a limit of vectors of the `D i`.

* **`tendsto_with_weight`**: if the solutions `P_{S i} F` tend to `w`, the solutions `P_{D i} (B F)` tend to `B w`.

On the proof path: `S` is gravity at one point, `D` is gravity with the `SU(2)` field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourRoot

open Filter Topology Submodule

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*}

/-- Pythagoras for a projection. -/
theorem proj_pyth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : Submodule ℂ H) [K.HasOrthogonalProjection] (F : H) {x : H} (hx : x ∈ K) :
    ‖F - x‖ ^ 2 = ‖F - K.starProjection F‖ ^ 2 + ‖K.starProjection F - x‖ ^ 2 := by
  have h := starProjection_inner_eq_zero (K := K) F (K.starProjection F - x) (K.sub_mem (starProjection_apply_mem _ _) hx)
  have e : F - x = (F - K.starProjection F) + (K.starProjection F - x) := by abel
  rw [e, @norm_add_sq ℂ, h]; simp

/-- **More energy, the same limit.** -/
theorem tendsto_with_weight {l : Filter ι} (S : ι → Submodule ℂ V) [∀ i, (S i).HasOrthogonalProjection] (D : ι → Submodule ℂ E)
    [∀ i, (D i).HasOrthogonalProjection] (B : V →ₗᵢ[ℂ] E) {F w : V} {T : Set V}
    (hS : Tendsto (fun i => (S i).starProjection F) l (𝓝 w))
    (hsub : ∀ i, ∀ x ∈ D i, ContinuousLinearMap.adjoint B.toContinuousLinearMap x ∈ S i)
    (hrec : ∀ t ∈ T, ∃ x' : ι → E, (∀ᶠ i in l, x' i ∈ D i) ∧ Tendsto x' l (𝓝 (B t)))
    (hw : w ∈ (span ℂ T).topologicalClosure) : Tendsto (fun i => (D i).starProjection (B F)) l (𝓝 (B w)) := by
  have hspan : ∀ v ∈ span ℂ T, ∃ x' : ι → E, (∀ᶠ i in l, x' i ∈ D i) ∧ Tendsto x' l (𝓝 (B v)) := by
    intro v hv
    induction hv using span_induction with
    | mem x hx => exact hrec x hx
    | zero => exact ⟨fun _ => 0, .of_forall fun i => (D i).zero_mem, by rw [map_zero]; exact tendsto_const_nhds⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', h1, h2⟩ := hx
      obtain ⟨y', h4, h5⟩ := hy
      exact ⟨fun i => x' i + y' i, (h1.and h4).mono fun i hi => (D i).add_mem hi.1 hi.2, by rw [map_add]; exact h2.add h5⟩
    | smul c x _ hx =>
      obtain ⟨x', h1, h2⟩ := hx
      exact ⟨fun i => c • x' i, h1.mono fun i hi => (D i).smul_mem c hi, by rw [map_smul]; exact h2.const_smul c⟩
  -- the larger system is at least as far from the source
  have hfar : ∀ i, ‖F - (S i).starProjection F‖ ≤ ‖B F - (D i).starProjection (B F)‖ := fun i => by
    set x := (D i).starProjection (B F)
    set A := ContinuousLinearMap.adjoint B.toContinuousLinearMap
    have hx : A x ∈ S i := hsub i x (starProjection_apply_mem _ _)
    have h1 : A (B F) = F := by
      refine ext_inner_left ℂ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]; exact B.inner_map_map v F
    have h2 : ‖A‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact B.norm_toContinuousLinearMap_le
    have h3 : ‖F - A x‖ ≤ ‖B F - x‖ := by
      have := A.le_of_opNorm_le h2 (B F - x)
      rwa [map_sub, h1, one_mul] at this
    have h4 := proj_pyth (S i) F hx
    have h5 : ‖F - (S i).starProjection F‖ ≤ ‖F - A x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h4]; linarith [sq_nonneg ‖(S i).starProjection F - A x‖])
    exact h5.trans h3
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R := ‖F - w‖ with hR
  have R0 : 0 ≤ R := norm_nonneg _
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 4 ∧ δ * (2 * R + δ) < (ε / 4) ^ 2 := by
    have ht : Tendsto (fun δ : ℝ => δ * (2 * R + δ)) (𝓝[>] 0) (𝓝 (0 * (2 * R + 0))) :=
      ((by fun_prop : Continuous fun δ : ℝ => δ * (2 * R + δ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h0 : (0 : ℝ) * (2 * R + 0) < (ε / 4) ^ 2 := by rw [zero_mul]; positivity
    obtain ⟨δ, ⟨a, b⟩, c⟩ := ((ht.eventually (gt_mem_nhds h0)).and (Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < ε / 4))).and self_mem_nhdsWithin |>.exists
    exact ⟨δ, c, b.2, a⟩
  obtain ⟨p, hp, hpw⟩ := Metric.mem_closure_iff.1 (show w ∈ closure (span ℂ T : Set V) from hw) δ hδ
  rw [dist_eq_norm] at hpw
  obtain ⟨p', h1, h2⟩ := hspan p hp
  have h3 : Tendsto (fun i => ‖B F - p' i‖ ^ 2 - ‖F - (S i).starProjection F‖ ^ 2) l (𝓝 (‖F - p‖ ^ 2 - R ^ 2)) := by
    have a : ‖B F - B p‖ = ‖F - p‖ := by rw [← map_sub, B.norm_map]
    have b := ((tendsto_const_nhds (x := B F)).sub h2).norm.pow 2
    rw [a] at b
    exact b.sub (((tendsto_const_nhds (x := F)).sub hS).norm.pow 2)
  have h4 : ‖F - p‖ ^ 2 - R ^ 2 < (ε / 4) ^ 2 := by
    have a : ‖F - p‖ ≤ R + δ := by
      have : F - p = (F - w) + (w - p) := by abel
      rw [this]; exact (norm_add_le _ _).trans (add_le_add le_rfl hpw.le)
    have b : ‖F - p‖ ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a 2
    nlinarith
  filter_upwards [h3.eventually (gt_mem_nhds h4), h1, h2.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))] with i a b c
  have d := proj_pyth (D i) (B F) b
  have e : ‖F - (S i).starProjection F‖ ^ 2 ≤ ‖B F - (D i).starProjection (B F)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hfar i) 2
  have f : ‖(D i).starProjection (B F) - p' i‖ < ε / 4 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
  have g : ‖B p - B w‖ ≤ ε / 4 := by rw [← map_sub, B.norm_map, norm_sub_rev]; exact hpw.le.trans hδ1
  rw [dist_eq_norm] at c
  calc dist ((D i).starProjection (B F)) (B w) = ‖((D i).starProjection (B F) - p' i) + (p' i - B p) + (B p - B w)‖ := by rw [dist_eq_norm]; congr 1; abel
    _ ≤ ‖(D i).starProjection (B F) - p' i‖ + ‖p' i - B p‖ + ‖B p - B w‖ := norm_add₃_le
    _ < ε := by linarith

end RH.ColourRoot

end

#print axioms RH.ColourRoot.tendsto_with_weight
