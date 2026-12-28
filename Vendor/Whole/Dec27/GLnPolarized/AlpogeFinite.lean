import Vendor.Whole.Dec27.GLnPolarized.AlpogeLLC
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.AutomorphicFormsFiniteGL

/-!
# `AutomorphicFormsFiniteGL` discharged: Alpöge's proof of it, compiled here

Tom, 2026-12-27: "Port the 1,336 files", "Download his proof's cone at ＠54f24d40, build it, discharge that input".

`AlpogeLLC.lean` took three published statements from Alpöge's files: `LocalLanglandsGL`, `DepthZeroTypeInertia` and
`AutomorphicFormsFiniteGL` (local components of cuspidal automorphic representations exist: Harish-Chandra's finiteness for
`GL_n`). His tree proves the last outright, `GlobalTheory.automorphicFormsFiniteGL`
(`Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormsFiniteGL.lean`), from
`GlobalTheory.T.harishChandra_finiteness_automorphic_GL_of_eigen` and `harishChandraFinitenessTotallyComplexGL_proof`. Its cone
is 1,336 more of his files, now in `Ports/AlpogeRow0b` (4,986 files), unchanged.

* `locCompC_holds`: his `LocCompC` with no hypothesis.
* `frobEig_of_localLanglands`, `isPure_of_localLanglands`, `row0b_isPure_localLanglands`: `AlpogeLLC`'s theorems with
  `AutomorphicFormsFiniteGL` supplied. The inputs left are `LocalLanglandsGL` and `DepthZeroTypeInertia`, which his tree
  takes as hypotheses too, and the roots (purity, integrality, one number field) and the trace field.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace RH.GLnPolarized.AlpogeLLC

attribute [local instance high] instDecidableEqFin

/-- **Local components exist, with no hypothesis**: Alpöge's `LocCompC` from his proof of `AutomorphicFormsFiniteGL`. -/
theorem locCompC_holds : LocCompC := locCompC GlobalTheory.automorphicFormsFiniteGL

section Join

open NumberField IsDedekindDomain Filter Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL
open RH.GLnPolarized.Alpoge

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

variable {K Ω : Type} [Field K] [NumberField K] [IsCMField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {l : ℕ} [Fact l.Prime] {n : ℕ} {ι : Qbar l ≃+* ℂ} {R : G K Ω →* GL (Fin n) (Qbar l)} {π : CuspSub K n}
  {wt : ℤ} {HT : (K →+* Qbar l) → Multiset ℤ}

/-- **`FrobEig` from the local Langlands correspondence alone.** For `r` with `PropsB` and `π` with Satake parameters `B` at
a place `w` prime to `l`, the published correspondence and `DepthZeroTypeInertia` give `FrobEig ι r w (algSat B)`. -/
theorem frobEig_of_localLanglands (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hD : GlobalTheory.Published.DepthZeroTypeInertia) (H : UpperTheory.GalStar.PropsB recT π ι R wt HT)
    (w : HeightOneSpectrum (𝓞 K)) (hw : ((l : ℕ) : 𝓞 K) ∉ w.asIdeal) (B : Multiset ℂˣ) (hB : (CG.mk π).HasSat w B) :
    UpperTheory.V.Af.FrobEig ι R w (UpperTheory.V.Af.algSat n (normV w) B) :=
  frobEig_of_published hL hD GlobalTheory.automorphicFormsFiniteGL H w hw B hB

end Join

section Pure

open NumberField IsDedekindDomain Filter Polynomial Neutral.B1 Formalism.L2.Host Formalism.BasicNotions
  Formalism.BasicNotions.Loc Formalism.MainNotions.N
open Formalism.ConjugateSelfDual (G Qbar normV)
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands
  GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open RH.GLnPolarized.Alpoge

variable {K : Type} [Field K] [NumberField K] [IsCMField K] [Places K] {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {n : ℕ}

/-- **The bridge on the local Langlands correspondence alone.** An `r` with `PropsB` for `π` has contragredient pure of
weight `w` in OpenAI's sense once the normalized Satake roots of `π` are pure, integral and in `E'` at almost every place and
the traces of `r` lie in a finite extension of `ℚ_ℓ`, given the published correspondence and `DepthZeroTypeInertia`. -/
theorem isPure_of_localLanglands (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hD : GlobalTheory.Published.DepthZeroTypeInertia)
    {π : CuspSub K n} {wt : ℤ} {HT : (K →+* Qbar ℓ) → Multiset ℤ} (ι : Qbar ℓ ≃+* ℂ)
    (r : G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin n) (Qbar ℓ))
    (H : UpperTheory.GalStar.PropsB recT π ι r wt HT)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hLtr : ∀ g, (r g : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace ∈ L)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hsat : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂˣ, (CG.mk π).HasSat p B ∧
      RootsPure (normV p) w (UpperTheory.V.Af.algSat n (normV p) B) ∧
      RootsIntegral (UpperTheory.V.Af.algSat n (normV p) B) ∧ RootsIn E' (UpperTheory.V.Af.algSat n (normV p) B)) :
    IsPure (standard K) ℓ E' w (realization ι r) :=
  isPure_of_published hL hD GlobalTheory.automorphicFormsFiniteGL ι r H hι L hLtr E' w hsat

/-- **`Row0b` in OpenAI's terms, on the local Langlands correspondence alone.** -/
theorem row0b_isPure_localLanglands (hRow : row0bStatement) (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hD : GlobalTheory.Published.DepthZeroTypeInertia)
    (a : ℕ) (ha : 1 ≤ a) (π : CuspSub K a) (χ : HChar (maximalRealSubfield K)) (hreg : (CG.mk π).IsRegAlg)
    (hpol : GlobalTheory.ContraPair.PolarizedPair π χ) (ι : Qbar ℓ ≃+* ℂ)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x)) :
    ∃ (r : G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin a) (Qbar ℓ)) (wt : ℤ)
      (HT : (K →+* Qbar ℓ) → Multiset ℤ), UpperTheory.GalStar.PropsB recT π ι r wt HT ∧
      ∀ (L : Submodule ℚ_[ℓ] (Qbar ℓ)), FiniteDimensional ℚ_[ℓ] L →
        (∀ g, (r g : Matrix (Fin a) (Fin a) (Qbar ℓ)).trace ∈ L) →
      ∀ (E' : IntermediateField ℚ ℂ), FiniteDimensional ℚ E' → ∀ w : ℕ,
        (∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂˣ, (CG.mk π).HasSat p B ∧
          RootsPure (normV p) w (UpperTheory.V.Af.algSat a (normV p) B) ∧
          RootsIntegral (UpperTheory.V.Af.algSat a (normV p) B) ∧
          RootsIn E' (UpperTheory.V.Af.algSat a (normV p) B)) →
        IsPure (standard K) ℓ E' w (realization ι r) :=
  row0b_isPure_published hRow hL hD GlobalTheory.automorphicFormsFiniteGL a ha π χ hreg hpol ι hι

end Pure

end RH.GLnPolarized.AlpogeLLC
