import AlpogeZeros.P.M13623
import Vendor.Whole.Dec24.AlpogePortTargets.ArtinDedekind
import Vendor.Whole.Dec24.CyclotomicStitch.ArtinDirichlet

/-!
# GRH for Artin L-functions, from project-zeros

project-zeros proves, on the way to Artin holomorphy, the extended Riemann hypothesis for every Artin `L`-function
(`w920300.v556251.w640480`, statement `w934547`, in the port `Ports/AlpogeZeros`). Let `L/K` be a Galois extension of
number fields, `ρ` a finite-dimensional complex representation of `Gal(L/K)`, `m` the dimension of its invariants, and
`P` a choice of its Euler factors. Then `(s − 1)^m L(ρ, s)` continues to an entire function whose zeros with `Re s > 0`
all have `Re s = ½`. Its Euler factor is the tree's `Alpoge.ArtinHolomorphy.ArtinLSeries.IsEulerFactor`.

- `artinERH`: that statement, in the tree's `IsEulerFactor`.
- `invariants_eq_bot`: a nontrivial irreducible representation has no nonzero invariant vector, so `m = 0`.
- `artinGRH`: for `ρ` nontrivial and irreducible, `L(ρ, s)` is entire and `L(ρ, s) ≠ 0` for `Re s > ½`.
- `artinERH_openai`, `artinGRH_openai`: the same for OpenAI's Artin Euler denominators (`HasArtinEulerFactors`), through
  `RH.CyclotomicStitch.Artin.isEulerFactor_of_hasArtinEulerFactors`.
- `artinL_entire_zeros_on_line`: the record's Artin door `RH.CyclotomicStitch.Artin.artinL_entire_zeros_on_line`, with
  its hypothesis supplied by `artinHolomorphy`.
-/

set_option autoImplicit false

namespace RH.AlpogePortTargets

open NumberField IsDedekindDomain Alpoge.ArtinHolomorphy.ArtinLSeries

/-- **ERH for Artin `L`-functions.** For a Galois extension `L/K` of number fields, a finite-dimensional complex
representation `ρ` of `Gal(L/K)` and Euler factors `P` of `ρ`, there is an entire `f` whose every zero with `Re s > 0`
has `Re s = ½` and with `∏_v P_v(Nv^{−s})⁻¹ = f(s)/(s − 1)^m` on `Re s > 1`, `m` the dimension of the invariants of `ρ`,
by project-zeros' proof. On the proof path: the Artin analogue of `Alpoge.ExtendedRiemannHypothesis.Statement`, the
input of `artinGRH`. -/
theorem artinERH (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsEulerFactor ρ v (P v)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants) :=
  w920300.v556251.w640480 K L V ρ P hP

/-- A representation with no stable subspace but `⊥` and `⊤`, and some `ρ g ≠ 1`, has no nonzero invariant vector. On
the proof path: it makes the power of `s − 1` in `artinERH` vanish for the representations of Artin holomorphy. -/
theorem invariants_eq_bot {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) (hne : ∃ g, ρ g ≠ 1) :
    ρ.invariants = ⊥ := by
  have hstab : ∀ g, ∀ x ∈ ρ.invariants, ρ g x ∈ ρ.invariants := fun g x hx => by
    rw [Representation.mem_invariants] at hx ⊢
    intro h
    rw [hx g, hx h]
  rcases hirr _ hstab with h | h
  · exact h
  · obtain ⟨g, hg⟩ := hne
    refine absurd (LinearMap.ext fun x => ?_) hg
    have hx : x ∈ ρ.invariants := by rw [h]; exact Submodule.mem_top
    exact (Representation.mem_invariants ρ x).1 hx g

/-- **GRH for Artin `L`-functions.** For a Galois extension `L/K` of number fields, a nontrivial irreducible
finite-dimensional complex representation `ρ` of `Gal(L/K)` and Euler factors `P` of `ρ`, the Artin `L`-function
`∏_v P_v(Nv^{−s})⁻¹` of `Re s > 1` continues to an entire `f` with `f s ≠ 0` for every `s` with `Re s > ½`. On the proof
path: the Artin form of the GRH root `RH.generalized_riemann_hypothesis`. -/
theorem artinGRH (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) (hne : ∃ g, ρ g ≠ 1)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsEulerFactor ρ v (P v)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)) ∧
      ∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0 := by
  obtain ⟨f, hf, hz, hprod⟩ := artinERH K L V ρ P hP
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rw [invariants_eq_bot ρ hirr hne]
    exact finrank_bot ℂ V
  refine ⟨f, hf, fun s hs => by simpa [h0] using hprod s hs, fun s hs h => ?_⟩
  have := hz s (by linarith) h
  linarith

/-- **ERH for Artin `L`-functions, with OpenAI's Euler denominators.** For OpenAI's Artin Euler denominators `D` of `ρ`
there is an entire `f` whose every zero with `Re s > 0` has `Re s = ½` and with `∏_v (D_v s)⁻¹ = f(s)/(s − 1)^m` on
`Re s > 1`. On the proof path: `artinERH` on OpenAI's Artin `L`-functions, the objects of their `ArtinCriticalStrip`. -/
theorem artinERH_openai (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(F/K) V)
    {D : RH.OpenAIERH.FinitePrime K → ℂ → ℂ} (hD : RH.OpenAIERH.HasArtinEulerFactors ρ D) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun v => (D v s)⁻¹) (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants) := by
  choose P hP hDP using RH.CyclotomicStitch.Artin.isEulerFactor_of_hasArtinEulerFactors ρ hD
  obtain ⟨f, hf, hz, hprod⟩ := artinERH K F V ρ P hP
  refine ⟨f, hf, hz, fun s hs => ?_⟩
  have hfun : (fun v => (D v s)⁻¹) = fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ :=
    funext fun v => by rw [hDP v s]
  rw [hfun]
  exact hprod s hs

/-- **GRH for Artin `L`-functions, with OpenAI's Euler denominators.** For `ρ` nontrivial and irreducible and OpenAI's
Artin Euler denominators `D` of `ρ`, `∏_v (D_v s)⁻¹` of `Re s > 1` continues to an entire `f` with `f s ≠ 0` for
`Re s > ½`. On the proof path: OpenAI's `ArtinCriticalStrip` asks no zero in the strip off the line; this has none on
the whole of `Re s > ½`, and no pole. -/
theorem artinGRH_openai (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(F/K) V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) (hne : ∃ g, ρ g ≠ 1)
    {D : RH.OpenAIERH.FinitePrime K → ℂ → ℂ} (hD : RH.OpenAIERH.HasArtinEulerFactors ρ D) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 1 < s.re → HasProd (fun v => (D v s)⁻¹) (f s)) ∧
      ∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0 := by
  obtain ⟨f, hf, hz, hprod⟩ := artinERH_openai K F V ρ hD
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rw [invariants_eq_bot ρ hirr hne]
    exact finrank_bot ℂ V
  refine ⟨f, hf, fun s hs => by simpa [h0] using hprod s hs, fun s hs h => ?_⟩
  have := hz s (by linarith) h
  linarith

/-- The record's Artin door with its hypothesis supplied: for a nontrivial irreducible `ρ`, OpenAI's Artin Euler
denominators `D` of `ρ` have an entire `f` equal to `∏_v (D_v s)⁻¹` on `Re s > 1` with every zero in `0 < Re s < 1` on
`Re s = ½`. On the proof path: `RH.CyclotomicStitch.Artin.artinL_entire_zeros_on_line` read off `artinHolomorphy`. -/
theorem artinL_entire_zeros_on_line :
    type_of% (RH.CyclotomicStitch.Artin.artinL_entire_zeros_on_line artinHolomorphy) :=
  RH.CyclotomicStitch.Artin.artinL_entire_zeros_on_line artinHolomorphy

end RH.AlpogePortTargets
