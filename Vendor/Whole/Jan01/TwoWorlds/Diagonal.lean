import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Eigenvalues
import Vendor.Whole.Jan01.TwoWorlds.Clocks

/-!
# Every state on the levels is a list of weights, on the right basis

**In plain words.** A state may hold fixed relations between its levels. Choose the basis well and there are none: the state is a list of weights and nothing else.

* `density`: the operator `ρ` of a state `φ`, `⟪ρ v, w⟫ = φ(|w⟩⟨v|)`. `density_symm`: it is symmetric. `density_compact`: it is compact, because a state on the levels has a small tail.
* **`exists_diagonal`**: a basis on which the state has no entry between two different vectors.

Used by name: `exists_eigenbasis` (`Dec24/GravityLaw/ManyPoints/Eigenvalues.lean`), `NState.cs`, `NState.tail`, `NState.sq_le`, `NState.norm_le`, `slab`.

**Triviality.** This is the spectral theorem for density matrices (von Neumann). It is here because `NState` is given by its means and not by an operator.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoWorlds

open Complex Set Filter RH.ThermalFlow RH.LeadJoins RH.CascadeScout RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace ComplexOrder

universe u

variable {ι : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : HilbertBasis ι ℂ H} {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

theorem NState.conj (hφ : NState e φ) (a : H →L[ℂ] H) : (starRingEnd ℂ) (φ a) = φ (star a) := by
  have hp : ∀ a : (H →L[ℂ] H), 0 ≤ (φ (star a * a)).re ∧ (φ (star a * a)).im = 0 := fun a => by
    have := Complex.nonneg_iff.1 (hφ.pos a); exact ⟨this.1, this.2.symm⟩
  have h1 := (hp (a + 1)).2
  have h2 := (hp (a + I • 1)).2
  have e1 : star (a + 1) * (a + 1) = star a * a + 1 + (star a + a) := by rw [star_add, star_one]; noncomm_ring
  have e2 : star (a + I • 1) * (a + I • (1 : H →L[ℂ] H)) = star a * a + 1 + (I • star a - I • a) := by
    rw [star_add, star_smul, star_one, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, conj_I, neg_mul, I_mul_I, neg_neg, one_smul, neg_smul,
      mul_one, mul_one, one_mul]; abel
  rw [e1] at h1
  rw [e2] at h2
  simp only [map_add, map_sub, map_smul, smul_eq_mul, add_im, sub_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, (hp a).2, hφ.one, one_im] at h1 h2
  apply Complex.ext
  · rw [conj_re]; linarith
  · rw [conj_im]; linarith

/-- A state as a bounded functional. -/
def meanL (hφ : NState e φ) : (H →L[ℂ] H) →L[ℂ] ℂ := φ.mkContinuous 1 fun x => by simpa using hφ.norm_le x

/-- **The density operator of a state.** -/
def density (hφ : NState e φ) : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (((ContinuousLinearMap.compL ℂ H (H →L[ℂ] H) ℂ) (meanL hφ)).comp ((InnerProductSpace.rankOne ℂ : H →L[ℂ] H →L⋆[ℂ] H →L[ℂ] H).flip))

theorem density_inner (hφ : NState e φ) (v w : H) : ⟪density hφ v, w⟫_ℂ = φ (InnerProductSpace.rankOne ℂ w v) := by
  rw [density, InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl

theorem density_symm (hφ : NState e φ) : (density hφ : H →ₗ[ℂ] H).IsSymmetric := fun v w => by
  show ⟪density hφ v, w⟫_ℂ = ⟪v, density hφ w⟫_ℂ
  rw [← inner_conj_symm v, density_inner, density_inner, NState.conj hφ, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]

theorem slab_compact (s : Finset ι) : IsCompactOperator (slab e s) := by
  have h1 : ∀ i, IsCompactOperator (jump e i i) := fun i => by
    have h2 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ (e i)) := isCompactOperator_of_locallyCompactSpace_rng _
    exact h2.comp_clm (innerSL ℂ (e i))
  exact Submodule.sum_mem (compactOperator (RingHom.id ℂ) H H) fun i _ => h1 i

theorem density_tail (hφ : NState e φ) (s : Finset ι) : ‖density hφ - slab e s * density hφ‖ ≤ √(1 * (φ (1 - slab e s)).re) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - slab e s := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = P (density hφ v) := ⟨_, rfl⟩
  have e1 : (density hφ - slab e s * density hφ) v = u := by rw [hu, hP, sub_apply, sub_apply, mul_apply_eq_comp, one_apply_eq_self]
  have hs : star P = P := by rw [hP]; exact slab_star s
  have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = φ (star P * InnerProductSpace.rankOne ℂ u v) := by
    have h2 : star P * InnerProductSpace.rankOne ℂ u v = InnerProductSpace.rankOne ℂ (P u) v := by
      rw [hs]; ext x; simp [mul_apply_eq_comp]
    rw [h2, ← density_inner hφ, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hs, ← hu, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have h3 := hφ.cs P (InnerProductSpace.rankOne ℂ u v)
  have h4 := hφ.sq_le (star (InnerProductSpace.rankOne ℂ u v))
  rw [star_star, norm_star, InnerProductSpace.norm_rankOne] at h4
  have h5 : (φ (star P * P)).re = (φ P).re := by rw [hs, hP, slab_sq]
  have h6 : 0 ≤ (φ P).re := by rw [← h5]; exact (Complex.nonneg_iff.1 (hφ.pos P)).1
  rw [← h1, norm_real, Real.norm_of_nonneg (sq_nonneg _), h5] at h3
  have h7 : (‖u‖ ^ 2) ^ 2 ≤ (√(φ P).re * (‖u‖ * ‖v‖)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h6]; exact h3.trans (mul_le_mul_of_nonneg_left h4 h6)
  have h8 := le_of_sq_le_sq h7 (by positivity)
  rw [e1, one_mul, ← hP]
  by_cases h0 : ‖u‖ = 0
  · rw [h0]; positivity
  · have h9 : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem density_compact (hφ : NState e φ) : IsCompactOperator (density hφ) := by
  refine isCompactOperator_of_tendsto (F := fun s : Finset ι => slab e s * density hφ) (l := atTop) ?_ (Eventually.of_forall fun s => (slab_compact s).comp_clm (density hφ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => by rw [norm_sub_rev]; exact density_tail hφ s) (hφ.tail 1)

/-- **A state on the levels is a list of weights, on some basis.** -/
theorem exists_diagonal (hφ : NState e φ) : ∃ (ι' : Type u) (v : HilbertBasis ι' ℂ H), ∀ j k, j ≠ k → φ (jump v j k) = 0 := by
  obtain ⟨ι', v, lam, h⟩ := exists_eigenbasis (density_compact hφ) (density_symm hφ)
  refine ⟨ι', v, fun j k hjk => ?_⟩
  rw [jump, ← density_inner hφ, h, inner_smul_left, v.orthonormal.2 hjk.symm, mul_zero]

end RH.TwoWorlds
