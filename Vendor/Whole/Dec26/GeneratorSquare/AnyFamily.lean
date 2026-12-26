import Vendor.Whole.Dec26.GeneratorSquare.WheelerDeWitt

/-!
# Every complete family: the operator identity and the Wheeler–DeWitt equation with no normalisation

Tom, 2026-12-26: "Push, keep chasing".

`Square.lean` and `WheelerDeWitt.lean` assumed that the waves of the family have norm one, because the tree had no lemma that a nonzero multiple of a Hecke wave is one.

* **`heckeWave_const_mul`**: a nonzero multiple of a Hecke wave is a Hecke wave, with the same parameter and the same Hecke eigenvalues (every clause of `HeckeWave` is linear,
  and the energy density scales by `|c|²`).
* **`generator_sq_all`**: `lapOp.closure = energy² + ¼`, with the natural domain of the square, for every family of waves whose closed span is all of `L²`; the normalised waves
  `ψ_j/‖ψ_j‖` are a basis of Hecke waves, so `closure_lapOp` applies to them.
* **`wheelerDeWitt_all`**: so the evolution of every state in the domain of `Δ` solves `(∂_τ² + Δ − ¼) Φ = 0`, in every complete family, in particular in the one of
  `evolution_complete`, which the earlier files reached only through `exists_complete_normalised`.

**Triviality check.** `heckeWave_const_mul` is linearity, written once for each of the seven clauses; the other two are the earlier proofs with the normalised waves in place
of the waves.

What is not here: the open half of row B3, that a solution of the whole equation in `s` with the walls' potential follows this evolution at late times.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open Complex Set Filter MeasureTheory RH.BilliardBound RH.GravityLaw.Evolution RH.GravityLaw.WaveBasis
open scoped Topology ComplexConjugate

/-- **A nonzero multiple of a Hecke wave is a Hecke wave**, with the same parameter and eigenvalues. -/
theorem heckeWave_const_mul {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {c : ℂ} (hc : c ≠ 0) :
    HeckeWave (fun z => c * ψ z) s lam where
  smooth n := contDiffOn_const.mul (h.smooth n)
  finite_energy := by
    have e : energy (fun z => c * ψ z) = fun p => ‖c‖ ^ 2 * energy ψ p := by
      funext p
      unfold energy px py
      simp only [deriv_const_mul_field', norm_mul]
      ring
    rw [e]
    exact h.finite_energy.const_mul _
  ne := by
    obtain ⟨p, hp, h0⟩ := h.ne
    exact ⟨p, hp, mul_ne_zero hc h0⟩
  inv γ z := by simp only [h.inv γ z]
  odd z := by simp only [h.odd z]; ring
  lap z := by
    have e : RH.Paths.Scattering.hypLap (fun w => c * ψ w) z = c * RH.Paths.Scattering.hypLap ψ z := by
      simp only [RH.Paths.Scattering.hypLap, deriv_const_mul_field]
      ring
    rw [e, h.lap z]
    ring
  hecke p hp z := by
    rw [← Finset.mul_sum, ← mul_add, h.hecke p hp z]
    ring

/-- **The operator identity for every complete family**, normalised or not: the normalised waves `ψ_j/‖ψ_j‖` are Hecke waves too. -/
theorem generator_sq_all {F : WaveFamily} (hF : F.space = ⊤) (x y : F.space) :
    ((x : H), (y : H)) ∈ lapOp.closure.graph ↔
      ∃ (h1 : x ∈ F.energy.domain) (h2 : F.energy ⟨x, h1⟩ ∈ F.energy.domain), F.energy ⟨_, h2⟩ + (1 / 4 : ℂ) • x = y := by
  have hv : ∀ j, ((F.basis j : F.space) : H) = (‖F.vec j‖ : ℂ)⁻¹ • F.vec j := fun j => by
    rw [F.basis_apply, WaveFamily.unitVec, Submodule.coe_smul]
    rfl
  have hon : Orthonormal ℂ fun j => ((F.basis j : F.space) : H) := F.basis.orthonormal.comp_linearIsometry F.space.subtypeₗᵢ
  have e0 : Submodule.span ℂ (Set.range fun j => ((F.basis j : F.space) : H)) = Submodule.span ℂ (Set.range F.vec) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show ((F.basis j : F.space) : H) ∈ _
      rw [hv j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have k : F.vec j = (‖F.vec j‖ : ℂ) • ((F.basis j : F.space) : H) := by
        rw [hv, smul_smul, mul_inv_cancel₀ (F.norm_ne j), one_smul]
      rw [k]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range fun j => ((F.basis j : F.space) : H))).topologicalClosure := by
    rw [e0]
    show ⊤ ≤ F.space
    rw [hF]
  let B : HilbertBasis ℕ ℂ H := HilbertBasis.mk hon hsp
  have hB : ∀ j, B j = ((F.basis j : F.space) : H) := fun j => by
    show (HilbertBasis.mk hon hsp : ℕ → H) j = _
    rw [HilbertBasis.coe_mk]
  have hwb : IsWaveBasis B (fun j z => (‖F.vec j‖ : ℂ)⁻¹ * F.ψ j z) (fun j => 1 / 2 + (F.γ j : ℂ) * I) F.lam := fun j =>
    ⟨heckeWave_const_mul (F.wave j) (inv_ne_zero (F.norm_ne j)), by
      rw [hB, hv]
      filter_upwards [Lp.coeFn_smul ((‖F.vec j‖ : ℂ)⁻¹) (F.vec j), F.vec_ae j] with z h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]⟩
  obtain ⟨-, hcl⟩ := closure_lapOp hwb
  have e : (fun j => 1 / 4 + ((1 / 2 + (F.γ j : ℂ) * I).im) ^ 2) = fun j => (1 / 4 : ℝ) + F.γ j ^ 2 := by
    funext j
    simp
  have hr : ∀ (z : F.space) (j : ℕ), B.repr (z : H) j = F.basis.repr z j := fun z j => by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hB, Submodule.coe_inner]
  have key := gen_sq_graph F.basis F.γ (fun j => one_le_gap.trans (F.gap_le j)) (1 / 4) x y
  rw [mem_graph_diagOp] at key
  have c4 : (((1 / 4 : ℝ)) : ℂ) = 1 / 4 := by push_cast; ring
  rw [c4] at key
  rw [hcl, e, mem_graph_diagOp]
  simp only [hr]
  exact key

/-- **The Wheeler–DeWitt equation for every state, in every complete family**: `(∂_τ² + Δ − ¼) U(τ) f = 0` for every `f` in the domain of `Δ`. -/
theorem wheelerDeWitt_all {F : WaveFamily} (hF : F.space = ⊤) (f : F.space)
    (hf : (f : H) ∈ lapOp.closure.domain) (τ : ℝ) :
    ∃ (h1 : f ∈ F.energy.domain) (h2 : F.energy ⟨f, h1⟩ ∈ F.energy.domain),
      HasDerivAt (fun t => F.U t f) (-I • F.U τ (F.energy ⟨f, h1⟩)) τ ∧
      HasDerivAt (fun t => -I • F.U t (F.energy ⟨f, h1⟩)) (-(F.U τ (F.energy ⟨_, h2⟩))) τ ∧
      (((F.U τ f : F.space) : H), ((F.U τ (F.energy ⟨_, h2⟩) + (1 / 4 : ℂ) • F.U τ f : F.space) : H)) ∈ lapOp.closure.graph := by
  obtain ⟨h1, h2, -⟩ := (generator_sq_all hF f ⟨lapOp.closure ⟨f, hf⟩, mem_top hF _⟩).1 (lapOp.closure.mem_graph ⟨f, hf⟩)
  refine ⟨h1, h2, hasDerivAt_flow F.basis F.γ ⟨f, h1⟩ τ, ?_, ?_⟩
  · have h := (hasDerivAt_flow F.basis F.γ ⟨_, h2⟩ τ).const_smul (-I)
    refine h.congr_deriv ?_
    show -I • -I • flow F.basis F.γ τ (gen F.basis F.γ ⟨_, h2⟩) = -flow F.basis F.γ τ (gen F.basis F.γ ⟨_, h2⟩)
    rw [smul_smul, neg_mul_neg, I_mul_I, neg_one_smul]
  · obtain ⟨k1, e1⟩ := flow_mem_domain F.basis F.γ h1 τ
    obtain ⟨k2, e2⟩ := flow_mem_domain F.basis F.γ h2 τ
    have k3 : gen F.basis F.γ ⟨flow F.basis F.γ τ f, k1⟩ ∈ (gen F.basis F.γ).domain := by
      rw [e1]
      exact k2
    have e3 : gen F.basis F.γ ⟨_, k3⟩ = flow F.basis F.γ τ (gen F.basis F.γ ⟨_, h2⟩) := by
      have q : (⟨gen F.basis F.γ ⟨flow F.basis F.γ τ f, k1⟩, k3⟩ : (gen F.basis F.γ).domain) =
          ⟨flow F.basis F.γ τ (gen F.basis F.γ ⟨f, h1⟩), k2⟩ := Subtype.ext e1
      rw [q]
      exact e2
    refine (generator_sq_all hF (F.U τ f) _).2 ⟨k1, k3, ?_⟩
    show gen F.basis F.γ ⟨_, k3⟩ + (1 / 4 : ℂ) • flow F.basis F.γ τ f = flow F.basis F.γ τ (gen F.basis F.γ ⟨_, h2⟩) + (1 / 4 : ℂ) • flow F.basis F.γ τ f
    rw [e3]

end RH.GravityLaw.Root

#print axioms RH.GravityLaw.Root.heckeWave_const_mul
#print axioms RH.GravityLaw.Root.generator_sq_all
#print axioms RH.GravityLaw.Root.wheelerDeWitt_all
