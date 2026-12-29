import Vendor.Whole.Dec28.WeilDischarge.WeilDischarge
import Vendor.Whole.Dec28.WeilRoots.WeilRoots
import Vendor.Whole.Dec28.HurwitzWeil.HurwitzWeil
import Vendor.Whole.Dec28.PotentialJoin.WeilPotentials

/-!
# The other consumers of the Weil conjectures, with `hW` discharged

`WeilDischarge.lean` proves the tree's `WeilConjecturesStatement` from AxiomMath/Weil. The remaining consumers that take
`hW` as a hypothesis are discharged here: `WeilRoots` (the root conditions and purity of Galois representations),
`HurwitzWeil` (Deligne's bound for the level-2 eigenforms and Sato–Tate for the Hurwitz angles), the two `hW` theorems of
`PotentialJoin` (moved to `PotentialJoin/WeilPotentials.lean`) (`WireWeil`'s two Eichler doors are in
`WeilDischarge.lean`). Those two moves keep the import closures here clear of the tree's two names that the port
declares too (the Prove2me `GeometricallyIrreducible.geometricallyConnected`, grh-compact's root `reprMap`). The remaining
hypotheses (`InCohomology`, `EqCohomology`, `FormsInCohomology`, the point counts) are the occurrence of the roots in the
cohomology of a variety; they are untouched.
-/

open CategoryTheory AlgebraicGeometry
open NumberField IsDedekindDomain Filter
open Formalism.ConjugateSelfDual (G Qbar normV)
open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian (Galois)
open RH.GLnPolarized.Alpoge (RootsPure RootsIntegral RootsIn realization)
open RH.GLnPolarized.WeilRoots (WeilBody InCohomology EqCohomology)

namespace RH.WeilDischarge

/-! ## `WeilRoots` -/

/-- **The three root conditions, unconditional.** For every smooth proper geometrically irreducible `X` of dimension `d`
over a field with `q` elements there are Weil multisets `A i`, each pure of weight `i`, integral, with rational power
sums, `i ≤ 2d`. -/
theorem weil_roots (F : Type) [Finite F] [Field F] (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom]
    [IsProper X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ∃ A : ℕ → Multiset ℂ, WeilBody F X d A ∧
      ∀ i ≤ 2 * d, RootsPure (Nat.card F) i (A i) ∧ RootsIntegral (A i) ∧ RootsIn ⊥ (A i) :=
  RH.GLnPolarized.WeilRoots.weil_roots weilConjectures F X d

/-- Roots in the cohomology of a variety are pure and integral, unconditionally. -/
theorem roots_of_inCohomology {q w : ℕ} {B : Multiset ℂ} (h : InCohomology q w B) :
    RootsPure q w B ∧ RootsIntegral B :=
  RH.GLnPolarized.WeilRoots.roots_of_inCohomology weilConjectures h

/-- Roots that are the whole weight-`w` cohomology are pure, integral, with rational power sums, unconditionally. -/
theorem roots_of_eqCohomology {q w : ℕ} {B : Multiset ℂ} (h : EqCohomology q w B) :
    RootsPure q w B ∧ RootsIntegral B ∧ RootsIn ⊥ B :=
  RH.GLnPolarized.WeilRoots.roots_of_eqCohomology weilConjectures h

section Purity

/- As in `WeilRoots.lean`: Alpöge's `FrobEig` was elaborated with `instDecidableEqFin`. -/
attribute [local instance high] instDecidableEqFin

variable {K : Type} [Field K] [NumberField K] {ℓ : Nat.Primes} {n : ℕ} [Places K] [Algebra ℚ_[ℓ] ℂ]
variable (ι : Qbar ℓ ≃+* ℂ) (r : G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin n) (Qbar ℓ))

/-- **Purity from cohomology, unconditional**: `WeilRoots.isPure_of_inCohomology` with the Weil conjectures discharged. -/
theorem isPure_of_inCohomology
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (hr : Continuous r) (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ g, (r g : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace ∈ L)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hgeom : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂ,
      UpperTheory.V.Af.FrobEig ι r p B ∧ InCohomology (normV p) w B ∧ RootsIn E' B) :
    IsPure (standard K) ℓ E' w (realization ι r) :=
  RH.GLnPolarized.WeilRoots.isPure_of_inCohomology ι r weilConjectures hι hr L hL E' w hgeom

/-- **Purity over `ℚ` from the whole cohomology, unconditional**: `WeilRoots.isPure_of_eqCohomology` with the Weil
conjectures discharged. -/
theorem isPure_of_eqCohomology
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (hr : Continuous r) (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ g, (r g : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace ∈ L) (w : ℕ)
    (hgeom : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂ,
      UpperTheory.V.Af.FrobEig ι r p B ∧ EqCohomology (normV p) w B) :
    IsPure (standard K) ℓ ⊥ w (realization ι r) :=
  RH.GLnPolarized.WeilRoots.isPure_of_eqCohomology ι r weilConjectures hι hr L hL w hgeom

end Purity

/-! ## `HurwitzWeil` -/

/-- **Deligne's bound for the level-2 eigenforms from their occurrence in cohomology**, the Weil conjectures discharged. -/
theorem formsRamanujan (hC : RH.HurwitzWeil.FormsInCohomology) : RH.SpinCharacters.FormsRamanujan :=
  RH.HurwitzWeil.formsRamanujan_of_weil weilConjectures hC

/-- **Square-root cancellation for the Hurwitz traces** from the occurrence, the Weil conjectures discharged. -/
theorem hurwitzRamanujan (hC : RH.HurwitzWeil.FormsInCohomology) : RH.SpinCharacters.HurwitzRamanujan :=
  RH.HurwitzWeil.hurwitzRamanujan_of_weil weilConjectures hC

/-- **Sato–Tate for the Hurwitz quaternion angles** from the occurrence, the Weil conjectures discharged. -/
theorem hurwitz_satoTate (hC : RH.HurwitzWeil.FormsInCohomology) {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P ≤ p →
      |RH.SpinCharacters.hurwitzMean p f - ∫ θ in (0 : ℝ)..Real.pi, f θ * RH.HeckeAngleLaw.haar θ| < ε :=
  RH.HurwitzWeil.hurwitz_satoTate_of_weil weilConjectures hC hf

/-! ## `PotentialJoin` -/

/-- **The Weil multisets have imaginary potentials, unconditional**: every root of every `A i` of every smooth proper
geometrically irreducible `X` over a field with `q` elements is `q^{i/2} e^{iθ}`. -/
theorem weil_potentials (F : Type) [Finite F] [Field F] (X : Over (Spec (.of F)))
    [GeometricallyIrreducible X.hom] [IsProper X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ∃ A : ℕ → Multiset ℂ, WeilBody F X d A ∧ ∀ i ≤ 2 * d, ∀ x ∈ A i,
      ∃ θ : ℝ, x = (((Nat.card F : ℝ) ^ ((i : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) :=
  RH.PotentialJoin.weil_potentials weilConjectures F X d

open RH.EichlerHurwitz RH.EichlerLink CongruenceSubgroup UpperHalfPlane ModularFormClass in
/-- **The level-2 forms' Satake roots are imaginary potentials** from their occurrence in cohomology, the Weil
conjectures discharged: at every odd prime `p`, `p^{(n+1)/2} e^{iθ}` and `p^{(n+1)/2} e^{iφ}`. -/
theorem forms_roots_potential (hC : RH.HurwitzWeil.FormsInCohomology) (n : ℕ) (hn : 1 ≤ n)
    (g : CuspForm (Gamma0 2) ((n : ℤ) + 2)) (hg : IsNormalizedEigenformWt (n + 2) 2 g)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ α β : ℂ, α + β = (qExpansion 1 g).coeff p ∧ α * β = (p : ℂ) ^ (n + 1) ∧
      ∃ θ φ : ℝ, α = (((p : ℝ) ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ∧
        β = (((p : ℝ) ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * Complex.exp (φ * Complex.I) :=
  RH.PotentialJoin.forms_roots_potential weilConjectures hC n hn g hg p hp hp2


end RH.WeilDischarge
