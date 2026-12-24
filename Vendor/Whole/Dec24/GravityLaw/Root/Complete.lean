import Vendor.Whole.Dec24.GravityLaw.Evolution
import Vendor.Whole.Dec24.GravityLaw.WaveBasis

/-!
# The Wheeler–DeWitt evolution on all of `L²` of the table

`RH.GravityLaw.Evolution` evolves the closed span of a sequence of orthogonal Hecke waves; `RH.GravityLaw.WaveBasis` gives a
Hilbert basis of Hecke waves of `L²` of the tile. `exists_complete_family` puts the second into the first: there is a family of
waves whose closed span is the whole space, so `evolution_complete` is one unitary evolution of every state, with every property that
`RH.GravityLaw.Evolution.wheelerDeWitt_evolution` states of its family.

On the proof path: the states of the quantum theory are all of `L²` of Hartnoll–Yang's table, not a subspace chosen with the waves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open Complex Set MeasureTheory RH.BilliardBound RH.GravityLaw.Evolution

open UpperHalfPlane hiding I

open scoped InnerProductSpace ComplexConjugate

/-- **There is a family of waves whose closed span is all of `L²` of the tile.** -/
theorem exists_complete_family : ∃ F : WaveFamily, F.space = ⊤ := by
  obtain ⟨b, ψ, s, lam, hb, -⟩ := WaveBasis.exists_waveBasis
  have ho : ∀ i j, i ≠ j → ∫ z in tile, conj (ψ i z) * ψ j z = 0 := fun i j hij => by
    have h := inner_eq (b i) (b j) (hb i).rep (hb j).rep
    rw [b.orthonormal.2 hij] at h
    rw [h]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  let F := WaveFamily.ofSeq (fun j => (hb j).wave) ho
  have hv : F.vec = b := funext fun j => Lp.ext ((F.vec_ae j).trans (hb j).rep.symm)
  refine ⟨F, ?_⟩
  rw [WaveFamily.space, hv]
  exact b.dense_span

/-- **One unitary evolution of every state on the table, with all its properties.** There is a family of Hecke waves `ψ_j` with
frequencies `γ_j ≥ √(4π² − ¼)`, whose closed span is all of `L²` of the tile, such that `U(τ) ψ_j = e^{−iγ_j τ} ψ_j` is a strongly
continuous one-parameter unitary group with self-adjoint generator, whose spectrum is real and starts at or above `√(4π² − ¼)`; the
evolution of a finite combination, times `s^{−½}` at `τ = log s`, solves the Wheeler–DeWitt equation with the wall condition; the
Klein–Gordon product of two solutions does not depend on `s` and is positive on the positive-frequency ones; and `|U(τ) f|²` is a
probability measure on the tile for every `f` of norm `1`. -/
theorem evolution_complete : ∃ F : WaveFamily, F.space = ⊤ ∧
    (∀ j, √(4 * Real.pi ^ 2 - 1 / 4) ≤ F.γ j) ∧
    (∀ (τ : ℝ) (j : ℕ), F.U τ (F.vecK j) = exp (-I * F.γ j * τ) • F.vecK j) ∧
    (∀ σ τ : ℝ, F.U (σ + τ) = F.U σ * F.U τ) ∧ F.U 0 = 1 ∧ (∀ f : F.space, Continuous fun τ : ℝ => F.U τ f) ∧
    IsSelfAdjoint F.energy ∧
    (∀ f g : F.space, ∀ τ : ℝ, HasDerivAt (fun t : ℝ => F.U t f) g τ ↔
      ∃ h : F.U τ f ∈ F.energy.domain, I • g = F.energy ⟨F.U τ f, h⟩) ∧
    (∀ z ∈ pmapSpectrum F.energy, z.im = 0 ∧ √(4 * Real.pi ^ 2 - 1 / 4) ≤ z.re) ∧
    (∀ a : ℕ →₀ ℂ, (∀ τ : ℝ, ((F.U τ (F.fin a) : H) : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => F.waveFn a τ z) ∧
      IsWheelerDeWitt (restore (F.waveFn a))) ∧
    (∀ Ψ ∈ F.solSpan, ∀ Ξ ∈ F.solSpan, ∀ s t : ℝ, 0 < s → 0 < t → kg Ψ Ξ s = kg Ψ Ξ t) ∧
    (∀ Ψ ∈ F.posSpan, Ψ ≠ 0 → ∀ s : ℝ, 0 < s → (kg Ψ Ψ s).im = 0 ∧ 0 < (kg Ψ Ψ s).re) ∧
    ∀ f : F.space, ‖f‖ = 1 → ∀ τ : ℝ, IsProbabilityMeasure (born (F.U τ f : H)) := by
  obtain ⟨F, hF⟩ := exists_complete_family
  exact ⟨F, hF, F.gap_le, F.U_wave, F.U_group.1, F.U_group.2.1, F.U_group.2.2.2.2, F.energy_isSelfAdjoint, F.schrodinger_iff,
    F.energy_spectrum.2, fun a => ⟨(F.restore_waveFn a).1, (F.restore_waveFn a).2.2.1⟩,
    fun _ h _ h' _ _ hs ht => F.kg_const h h' hs ht, fun _ h h0 _ hs => F.kg_pos h h0 hs,
    fun _ hf τ => F.born_probability hf τ⟩

end RH.GravityLaw.Root
