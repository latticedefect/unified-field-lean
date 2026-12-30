import Vendor.Whole.Dec30.MeasurementFrobenius.Readout
import Vendor.Whole.Dec14.OggShtuka.OggShtuka
import Vendor.Whole.Dec24.OggTheorem.OggJoins
import Vendor.FLT.Theorems.Thm_ModularCurve_arithFrobC_smul_arithFrobC_smul_eq_self_of_mem_ssPlaces
import Vendor.FLT.Theorems.Thm_ModularCurve_arithFrobC_smul_eq_frobOnPlacesGeomLevel
import Vendor.FLT.Theorems.Thm_ModularCurve_arithFrobC_smul_mem_ssPlaces_univ

/-!
# The measurement is Frobenius: the collapse of chapter 11 is trivial exactly at the Monster primes

Tom, 2026-12-30: "Measurement = Frobenius. Write the link: collapse is the uniformiser shift, trivial exactly at the Monster
primes."

thesis_final chapter 11 §11.5.2 takes for its measurement the level involution `W` of the Brandt module (the Brandt `U_p`, with
its `13/2` split at 167): projectors `P± = (1 ± W)/2`, a pointer that records the sector, and after the pointer is forgotten the
readout `ρ ↦ ½(ρ + WρW)` (`RH.MeasurementFrobenius.readout`, `Readout.lean`). In the tree:

* the supersingular genus's operator at its own prime, `RH.OggShtuka.Tp`, is Frobenius `j ↦ j^p` on the supersingular places by
  construction of the genus (its Hecke family at `ℓ = p` is the Frobenius matrix, `heckeAt_ssGenus_self`, `Tp_apply`);
* **Frobenius is an involution of the supersingular places at every level `N` prime to `p`**, from the Fermat tree's
  `ModularCurve.arithFrobC_smul_arithFrobC_smul_eq_self_of_mem_ssPlaces` and `arithFrobC_smul_mem_ssPlaces_univ`, with no
  hypothesis (`frobPerm`, `frobPlace_frobPlace`); so `Tp² = 1` (**`Tp_sq_eq_one`**) and the readout of `Tp` is a projection
  that keeps each outcome's block and erases exactly the cross block (`readout_Tp_readout`, `Tp_readout_cross`);
* under the Čerednik–Drinfeld data, Frobenius is the shift of the class set by a uniformiser `π` of the definite algebra at `p`,
  `π·π = p·u` (`RH.OggShtuka.frob_involution_of_cerednikDrinfeld`, `Vendor/Whole/Dec14/OggShtuka/OggFrobCD.lean`);
* Ogg's theorem, proved in the tree with no hypothesis (`RH.OggTheorem.ogg`): at level 1, Frobenius fixes every supersingular
  place exactly when `p` is one of the 15 primes dividing the Monster's order.

Joined here:

* `Tp_diag`: the diagonal entries of `Tp` are `0` or `1`.
* **`readout_trivial_iff_flipTrivial`**: at every level, the readout with `W = Tp` changes no state exactly when Frobenius fixes
  every supersingular place.
* **`measurement_level_one`**: at level 1, `Tp² = 1`, and the readout changes no state exactly when `p ∈ monsterPrimes`
  (`readout_trivial_iff_monster`, `readout_trivial_iff_dvd_monsterOrder`); **`decoheres_iff_not_monster`**: some state loses its
  coherence exactly when `p` is not a Monster prime; `decoheres_167`.

What the link says, in the chapter's terms: the collapse of §11.5.2 is Frobenius on the supersingular curves, an involution at
every level prime to `p`, and under Čerednik–Drinfeld the shift by the uniformiser at the ramified prime. Its `+1` outcome is
spanned by the curves defined over `𝔽_p` (the fixed places) and the sums over conjugate pairs; its `−1` outcome, by the
differences over conjugate pairs, the odd sector of `RH.OggShtuka` (`exists_flipOdd_iff`). Measuring erases the coherence between
the two outcomes and nothing else, and by Ogg the `−1` outcome is empty exactly at the Monster primes.

**Triviality check.** The Monster statements are `readout_trivial_iff` (linear algebra) composed with `Tp_eq_one_iff` and Ogg's
theorem; the content is Ogg's. With `Tp` replaced by the identity the left side always holds, and at 167 it fails
(`decoheres_167`). Not here: that the tree's 15-cell literal `frob167` is `Tp` at 167 (`Vendor/Nov01/Bridge167.lean` lists the
bridge as not proved; on the literal the golden pair is the `−1` space, `RH.Connect.BrandtGolden.frob_minus_space`); and that
the classical Fricke involution on cusp forms is `−Tp` (`CuspidalFrobAL` in `Definitions/Def_RH_Lattice_BrandtGolden.lean`
stays a hypothesis; the chapter's `W` is the Brandt `U_p`, `Tp` itself, so its outcome labels are the ones used here).
-/

set_option autoImplicit false

namespace RH.MeasurementFrobenius

open RH.OggShtuka RH.GluedGenus ModularCurve CerednikDrinfeld Matrix

section Level

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [DecidableEq K] (N : ℕ) [NeZero N]
  (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data) [Fintype ↥(ssPlaces p N K)]
  [DecidableEq ↥(ssPlaces p N K)]
  (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
    (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral)
  (hw : ∀ x : ↥(ssPlaces p N K), 0 < placeWidthChar p N x.1)

omit [DecidableEq ↥(ssPlaces p N K)] in
/-- The diagonal entries of the Frobenius operator are `0` or `1`. -/
theorem Tp_diag (i : ↥(ssPlaces p N K)) :
    Tp p K N data hKr hlegs hw i i = 0 ∨ Tp p K N data hKr hlegs hw i i = 1 := by
  rw [Tp_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **The readout of the Frobenius measurement changes no state exactly when Frobenius fixes every supersingular place.** -/
theorem readout_trivial_iff_flipTrivial :
    (∀ ρ, readout (Tp p K N data hKr hlegs hw) ρ = ρ) ↔ FlipTrivial p K N data hKr := by
  rw [readout_trivial_iff (Tp_diag p K N data hKr hlegs hw), Tp_eq_one_iff]

/-- **Frobenius as an involution gives `Tp² = 1`.** -/
theorem Tp_mul_self (σ : Equiv.Perm ↥(ssPlaces p N K))
    (hσ : ∀ x, frobOnPlacesGeomLevel K N data hKr x.1 = (σ x).1) (hinv : ∀ x, σ (σ x) = x) :
    Tp p K N data hKr hlegs hw * Tp p K N data hKr hlegs hw = 1 := by
  have key : ∀ v : ↥(ssPlaces p N K) → ℚ,
      (Tp p K N data hKr hlegs hw * Tp p K N data hKr hlegs hw) *ᵥ v = v := fun v => by
    rw [← Matrix.mulVec_mulVec]
    funext i
    rw [Tp_mulVec p K N data hKr hlegs hw σ hσ, Tp_mulVec p K N data hKr hlegs hw σ hσ, hinv]
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using key v)

/-- **Reading the Frobenius measurement out twice is reading it out once**, given Frobenius as an involution `σ`. -/
theorem readout_Tp_readout (σ : Equiv.Perm ↥(ssPlaces p N K))
    (hσ : ∀ x, frobOnPlacesGeomLevel K N data hKr x.1 = (σ x).1) (hinv : ∀ x, σ (σ x) = x)
    (ρ : Matrix ↥(ssPlaces p N K) ↥(ssPlaces p N K) ℚ) :
    readout (Tp p K N data hKr hlegs hw) (readout (Tp p K N data hKr hlegs hw) ρ) =
      readout (Tp p K N data hKr hlegs hw) ρ :=
  readout_readout (Tp_mul_self p K N data hKr hlegs hw σ hσ hinv) ρ

/-- **The Frobenius measurement erases exactly the coherence between its two outcomes**: the cross block is set to zero and
each outcome's block is kept, given Frobenius as an involution `σ`. -/
theorem Tp_readout_cross (σ : Equiv.Perm ↥(ssPlaces p N K))
    (hσ : ∀ x, frobOnPlacesGeomLevel K N data hKr x.1 = (σ x).1) (hinv : ∀ x, σ (σ x) = x)
    (ρ : Matrix ↥(ssPlaces p N K) ↥(ssPlaces p N K) ℚ) :
    pPlus (Tp p K N data hKr hlegs hw) * readout (Tp p K N data hKr hlegs hw) ρ *
        pMinus (Tp p K N data hKr hlegs hw) = 0 ∧
      pPlus (Tp p K N data hKr hlegs hw) * readout (Tp p K N data hKr hlegs hw) ρ *
          pPlus (Tp p K N data hKr hlegs hw) =
        pPlus (Tp p K N data hKr hlegs hw) * ρ * pPlus (Tp p K N data hKr hlegs hw) ∧
      pMinus (Tp p K N data hKr hlegs hw) * readout (Tp p K N data hKr hlegs hw) ρ *
          pMinus (Tp p K N data hKr hlegs hw) =
        pMinus (Tp p K N data hKr hlegs hw) * ρ * pMinus (Tp p K N data hKr hlegs hw) := by
  have hW := Tp_mul_self p K N data hKr hlegs hw σ hσ hinv
  exact ⟨pPlus_readout_pMinus hW ρ, pPlus_readout_pPlus hW ρ, pMinus_readout_pMinus hW ρ⟩

end Level

/-! ## Frobenius is an involution of the supersingular places, with no hypothesis -/

section Involution

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K] (N : ℕ) [NeZero N]
  (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)

/-- Frobenius on the supersingular places, as a map of that set (the Fermat tree's `arithFrobC_smul_mem_ssPlaces_univ`). -/
noncomputable def frobPlace (x : ↥(ssPlaces p N K)) : ↥(ssPlaces p N K) :=
  ⟨frobOnPlacesGeomLevel K N data hKr x.1, by
    rw [← ModularCurve.arithFrobC_smul_eq_frobOnPlacesGeomLevel p K N data hKr x.1]
    exact ModularCurve.arithFrobC_smul_mem_ssPlaces_univ p N K x.1 x.2⟩

/-- **Frobenius twice is the identity on the supersingular places** at every level prime to `p` (the Fermat tree's
`arithFrobC_smul_arithFrobC_smul_eq_self_of_mem_ssPlaces`). -/
theorem frobPlace_frobPlace (hpN : ¬ p ∣ N) (x : ↥(ssPlaces p N K)) :
    frobPlace p K N data hKr (frobPlace p K N data hKr x) = x := by
  apply Subtype.ext
  show frobOnPlacesGeomLevel K N data hKr (frobOnPlacesGeomLevel K N data hKr x.1) = x.1
  have h := ModularCurve.arithFrobC_smul_arithFrobC_smul_eq_self_of_mem_ssPlaces p N hpN K x.1 x.2
  rwa [ModularCurve.arithFrobC_smul_eq_frobOnPlacesGeomLevel p K N data hKr x.1,
    ModularCurve.arithFrobC_smul_eq_frobOnPlacesGeomLevel p K N data hKr] at h

/-- Frobenius as an involutive permutation of the supersingular places. -/
noncomputable def frobPerm (hpN : ¬ p ∣ N) : Equiv.Perm ↥(ssPlaces p N K) :=
  Function.Involutive.toPerm (frobPlace p K N data hKr) (frobPlace_frobPlace p K N data hKr hpN)

/-- **`Tp² = 1` at every level prime to `p`, with no hypothesis**: the Frobenius measurement is an involution. -/
theorem Tp_sq_eq_one (hpN : ¬ p ∣ N) [Fintype ↥(ssPlaces p N K)] [DecidableEq ↥(ssPlaces p N K)]
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces p N K), 0 < placeWidthChar p N x.1) :
    Tp p K N data hKr hlegs hw * Tp p K N data hKr hlegs hw = 1 :=
  Tp_mul_self p K N data hKr hlegs hw (frobPerm p K N data hKr hpN) (fun _ => rfl)
    (frobPlace_frobPlace p K N data hKr hpN)

end Involution

section Monster

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K]
  [Fintype ↥(ssPlaces p 1 K)] [DecidableEq ↥(ssPlaces p 1 K)]
  (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
  (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
    (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K 1 ℓ).toRingHom.IsIntegral)
  (hw : ∀ x : ↥(ssPlaces p 1 K), 0 < placeWidthChar p 1 x.1)

/-- **The collapse is trivial exactly at the Monster primes.** At level 1, over an algebraically closed field of
characteristic `p`, the readout of the Frobenius measurement changes no state exactly when `p` divides the Monster's order
(Ogg's theorem, `RH.OggTheorem.ogg`). -/
theorem readout_trivial_iff_monster :
    (∀ ρ, readout (Tp p K 1 data hKr hlegs hw) ρ = ρ) ↔ p ∈ RH.Thesis.PackingMass.monsterPrimes := by
  rw [readout_trivial_iff_flipTrivial p K 1 data hKr hlegs hw, RH.OggTheorem.ogg p K data hKr]

/-- **The measurement destroys coherence exactly off the Monster primes.** -/
theorem decoheres_iff_not_monster :
    (∃ ρ, readout (Tp p K 1 data hKr hlegs hw) ρ ≠ ρ) ↔ p ∉ RH.Thesis.PackingMass.monsterPrimes := by
  rw [← readout_trivial_iff_monster data hKr hlegs hw]
  push Not
  rfl

/-- The same condition read on the Monster's order: `p` divides `|M|` (`RH.OggShtuka.primeFactors_monsterOrder`). -/
theorem readout_trivial_iff_dvd_monsterOrder :
    (∀ ρ, readout (Tp p K 1 data hKr hlegs hw) ρ = ρ) ↔ p ∈ RH.OggShtuka.monsterOrder.primeFactors := by
  rw [RH.OggShtuka.primeFactors_monsterOrder, readout_trivial_iff_monster data hKr hlegs hw]

/-- **The measurement at level 1.** The Frobenius operator is an involution, its readout is a projection that erases exactly
the coherence between the two outcomes, and it changes nothing exactly at the Monster primes. -/
theorem measurement_level_one :
    Tp p K 1 data hKr hlegs hw * Tp p K 1 data hKr hlegs hw = 1 ∧
      (∀ ρ, readout (Tp p K 1 data hKr hlegs hw) (readout (Tp p K 1 data hKr hlegs hw) ρ) =
        readout (Tp p K 1 data hKr hlegs hw) ρ) ∧
      (∀ ρ, pPlus (Tp p K 1 data hKr hlegs hw) * readout (Tp p K 1 data hKr hlegs hw) ρ *
        pMinus (Tp p K 1 data hKr hlegs hw) = 0) ∧
      ((∀ ρ, readout (Tp p K 1 data hKr hlegs hw) ρ = ρ) ↔ p ∈ RH.Thesis.PackingMass.monsterPrimes) := by
  have hW := Tp_sq_eq_one p K 1 data hKr (Fact.out : p.Prime).not_dvd_one hlegs hw
  exact ⟨hW, fun ρ => readout_readout hW ρ, fun ρ => pPlus_readout_pMinus hW ρ,
    readout_trivial_iff_monster data hKr hlegs hw⟩

end Monster

/-- **At 167 the measurement decoheres**: 167 does not divide the Monster's order, so some state loses its coherence under
the readout of the Frobenius measurement on the supersingular curves in characteristic 167. -/
theorem decoheres_167 {K : Type} [Field K] [IsAlgClosed K] [CharP K 167] [DecidableEq K] [Fact (Nat.Prime 167)]
    [Fintype ↥(ssPlaces 167 1 K)] [DecidableEq ↥(ssPlaces 167 1 K)]
    (data : ModularPolynomialData 167) (hKr : KroneckerCongruence 167 data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces 167 1 K), 0 < placeWidthChar 167 1 x.1) :
    ∃ ρ, readout (Tp 167 K 1 data hKr hlegs hw) ρ ≠ ρ :=
  (decoheres_iff_not_monster data hKr hlegs hw).2 (by decide)

end RH.MeasurementFrobenius
