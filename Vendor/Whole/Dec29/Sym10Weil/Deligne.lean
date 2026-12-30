import Vendor.Whole.Dec29.Sym10Weil.TwistPoly
import Vendor.Whole.Dec29.Sym10Weil.Places
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DeligneConjectureConclusions

/-!
# Weil II's hypothesis for the twisted `Sym¹⁰`: `HasDeligneConclusions`

Tom, 2026-12-29: "Go after Sym¹⁰".

`Stacks.EtaleCohomology.LAdicSheaf.weightBound` (Tag 03VH, Weil II, unconditional in the port) asks of
`ρ : π₁(X, x̄) → GL_r(K)` the three conclusions of Deligne's conjecture (`HasDeligneConclusions`). For a representation whose
Frobenius characteristic polynomials are those of the weight-0 twist of `Sym¹⁰` of `2 × 2` matrices with integer traces
`a_x` and determinants `q_x`, i.e. `sym10TwistPoly a_x q_x` (`TwistPoly.lean`), all three hold:

1. **rationality**: the coefficients lie in `E = ⊥ ≅ ℚ`;
2. **unit eigenvalues**: under Hasse `a_x² ≤ 4q_x` every complex root of `sym10TwistPoly a_x q_x` has absolute value `1`
   (`norm_eq_one_of_isRoot`);
3. **companions**: given continuous `ℓ'`-adic representations with the same Frobenius characteristic polynomials at every
   prime `ℓ' ≠ p`, each finite place `v ∤ p` of `⊥` gets one with coefficients in `v.adicCompletion ⊥`, through the
   continuous `toAdic v : ℚ_[ℓ'] → v.adicCompletion ⊥` of `Places.lean` (`ℓ' = placePrime v ≠ p`).

* `continuous_map_GL`: `GL_n(f)` is continuous for a continuous ring map `f`;
* **`hasDeligneConclusions_of_sym10TwistPoly`**: the three conclusions, for any group `G`, any family of Frobenius elements
  `Fr : P → G`, any characteristic-zero coefficient field `K` and any `ι : K → ℂ`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial IsDedekindDomain NumberField Stacks.EtaleCohomology

namespace RH.Sym10Weil

/-- **`GL_n(f)` is continuous** for a continuous ring map `f`. -/
theorem continuous_map_GL {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [TopologicalSpace R] [TopologicalSpace S] (f : R →+* S) (hf : Continuous f) :
    Continuous (Matrix.GeneralLinearGroup.map (n := n) f) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Units.continuous_val (M := Matrix n n R)).matrix_map hf
  · exact (Units.continuous_coe_inv (M := Matrix n n R)).matrix_map hf

/-- The characteristic polynomial of `GL_n(f) g` is that of `g` mapped along `f`. -/
theorem charpoly_map_GL {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] (f : R →+* S)
    (g : GL n R) :
    ((Matrix.GeneralLinearGroup.map f g : GL n S) : Matrix n n S).charpoly =
      ((g : Matrix n n R)).charpoly.map f :=
  Matrix.charpoly_map _ f

/-- **The conclusions of Deligne's conjecture for the twisted `Sym¹⁰`.** Let `ρ : G →* GL₁₁(K)` have, at every Frobenius
`Fr x`, characteristic polynomial `sym10TwistPoly (a x) (q x)` with `q x ≠ 0` and `a x² ≤ 4 q x` (Hasse), and let there be,
at every prime `ℓ' ≠ p`, a continuous `ρ' : G →* GL₁₁(ℚ_ℓ')` with the same Frobenius characteristic polynomials. Then
`HasDeligneConclusions Fr p ι ρ` for every `ι : K →+* ℂ`. -/
theorem hasDeligneConclusions_of_sym10TwistPoly {G : Type*} [Group G] [TopologicalSpace G] {P : Type*}
    (Fr : P → G) (p : ℕ) {K : Type*} [Field K] [CharZero K] (ι : K →+* ℂ) (a : P → ℤ) (q : P → ℕ)
    (hq : ∀ x, q x ≠ 0) (hasse : ∀ x, a x ^ 2 ≤ 4 * (q x : ℤ)) (ρ : G →* GL (Fin 11) K)
    (hρ : ∀ x, ((ρ (Fr x) : GL (Fin 11) K) : Matrix (Fin 11) (Fin 11) K).charpoly =
      (sym10TwistPoly (a x) (q x)).map (algebraMap ℚ K))
    (hcomp : ∀ (ℓ' : ℕ) [Fact ℓ'.Prime], ℓ' ≠ p → ∃ ρ' : G →* GL (Fin 11) ℚ_[ℓ'], Continuous ρ' ∧
      ∀ x, ((ρ' (Fr x) : GL (Fin 11) ℚ_[ℓ']) : Matrix (Fin 11) (Fin 11) ℚ_[ℓ']).charpoly =
        (sym10TwistPoly (a x) (q x)).map (algebraMap ℚ ℚ_[ℓ'])) :
    HasDeligneConclusions Fr p ι ρ where
  exists_numberField := by
    refine ⟨⊥, inferInstance, fun x n => ?_⟩
    rw [hρ x, coeff_map]
    exact IntermediateField.algebraMap_mem _ _
  norm_eq_one := by
    intro x z hz
    rw [hρ x, Polynomial.map_map] at hz
    exact norm_eq_one_of_isRoot (a x) (q x) (hq x) (hasse x) _ z hz
  exists_companions := by
    refine ⟨⊥, inferInstance, fun x => (sym10TwistPoly (a x) (q x)).map (algebraMap ℚ (⊥ : IntermediateField ℚ K)),
      fun x => ?_, fun v hv => ?_⟩
    · rw [hρ x, Polynomial.map_map]
      congr 1
    · obtain ⟨ρ', hρ'c, hρ'⟩ := hcomp (placePrime v : ℕ) (placePrime_ne v p hv)
      refine ⟨(Matrix.GeneralLinearGroup.map (toAdic v)).comp ρ',
        (continuous_map_GL _ (continuous_toAdic v)).comp hρ'c, fun x => ?_⟩
      rw [MonoidHom.comp_apply, charpoly_map_GL, hρ' x, Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _

end RH.Sym10Weil
