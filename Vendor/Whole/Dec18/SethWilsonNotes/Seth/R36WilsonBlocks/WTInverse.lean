import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCEnergy

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace NNReal

namespace R35.Block

/-- On the orthogonal complement of the kernel the signed estimate bounds
the generator below. Its restricted range is closed and contains every image. -/
theorem gen_preimage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} [Fintype ι] (K : ι → Submodule ℝ E)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : SignedBound K ρ) (f : E)
    (hf : f ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ) :
    ∃ x, generator K x = f := by
  let N := LinearMap.ker (generator K).toLinearMap
  let G := (generator K).domRestrict Nᗮ
  have ha : AntilipschitzWith (⟨ρ⁻¹, (inv_pos.mpr hρ).le⟩ : ℝ≥0) G := by
    apply G.antilipschitz_of_bound
    intro x
    change ‖(x : E)‖ ≤ ρ⁻¹ * ‖generator K x‖
    rw [le_inv_mul_iff₀ hρ, ← sq_le_sq₀ (mul_nonneg hρ.le (norm_nonneg _)) (norm_nonneg _),
      mul_pow, sq ρ, mul_assoc, square]
    exact (mul_le_mul_of_nonneg_left (energy_floor K hρ hs x.property) hρ.le).trans (hs x)
  have hr : (LinearMap.range (generator K).toLinearMap : Set E) ⊆ Set.range G := by
    rintro _ ⟨x, rfl⟩
    let : CompleteSpace N := (generator K).isClosed_ker.completeSpace_coe
    refine ⟨⟨x - N.starProjection x, Submodule.sub_starProjection_mem_orthogonal x⟩, ?_⟩
    have hz : generator K (N.starProjection x) = 0 := N.starProjection_apply_mem x
    change generator K (x - N.starProjection x) = generator K x
    rw [map_sub, hz, sub_zero]
  rw [← (gen_symmetric K).orthogonal_range, Submodule.orthogonal_orthogonal_eq_closure] at hf
  obtain ⟨x, hx⟩ := closure_minimal hr (ha.isClosed_range G.uniformContinuous) hf
  exact ⟨(x : E), hx⟩

end R35.Block
