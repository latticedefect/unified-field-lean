import Vendor.Whole.Dec24.HeckeMatchLevelOne.LevelOnePlaces
import Vendor.Whole.Dec23.DeuringBridge.PizerRamified
import Vendor.FLT.Theorems.Thm_ModularCurve_frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius
import Vendor.Whole.Dec18.TurokCmHartnollMp.KroneckerDoors
import Vendor.FLT.Theorems.Thm_ModularCurve_nonempty_modularPolynomialData

/-!
# Ogg on the shtuka's places is Ogg on the curves, and Ogg in the rings with Deuring supplied

The record reads Ogg's theorem three ways: on the shtuka (`RH.OggShtuka.Ogg`, through `FlipTrivial`: Frobenius on the
Fermat tree's level-one supersingular places fixes every place), on the curves (`RH.OggShtuka.OggCurves`: every
supersingular curve has `j^p = j`) and in the rings (`RH.OggShtuka.OggRings`: every maximal order of the definite
algebra ramified at `p` contains `√−p`).

* `flipTrivial_one_iff_j_frob`: Frobenius fixes every level-one supersingular place exactly when every supersingular
  curve has `j^p = j`. Frobenius sends the place of a curve to the place of its twist (the Fermat tree's
  `frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius`), and the twist has `j^p`.
* `oggAlg_iff_oggCurves`, `oggCurves_of_ogg`: Ogg on the shtuka, over fields algebraic over `𝔽_p`, is `OggCurves`.
* `forall_j_frob_iff_forall_containsSqrtNeg`: every supersingular curve has `j^p = j` exactly when every maximal order
  contains `√−p`, from Deuring's criterion at every prime (`deuringFrobenius_every_prime`) and Deuring both ways.
* `oggRings_of_curves`, `oggCurves_of_oggRings`, `oggRings_iff_oggCurves`: `OggRings` and `OggCurves` are one statement
  given the Fermat tree's statements; neither door takes Deuring's Frobenius criterion (`DeuringFrobenius`) as a
  hypothesis.
* `flipTrivial_iff_rings_of_flt`: the shtuka's flip is trivial exactly when every maximal order contains `√−p`, with no
  Ogg node; `flipTrivial_iff_rings_of_curves`: `flipTrivial_iff_rings` with `OggRings` from `Ogg` and the Fermat
  tree's statements.
-/

set_option autoImplicit false

noncomputable section

open ModularCurve AlgebraicCurve QuaternionAlgebra RH.OggShtuka
open scoped Quaternion

namespace RH.HeckeMatchLevelOne

section Flip

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K]

/-- **The shtuka's flip at level one is Ogg on the curves.** Over an algebraically closed `K` of characteristic `p`,
Frobenius on the Fermat tree's places fixes every level-one supersingular place exactly when every supersingular curve
over `K` has `j^p = j`. On the proof path: it joins the shtuka's Frobenius on places (`FlipTrivial`, the Ogg node on the
shtuka) with the curve reading (`OggCurves`), through the Fermat tree's
`frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius`. -/
theorem flipTrivial_one_iff_j_frob (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data) :
    FlipTrivial p K 1 data hKr ↔
      ∀ (X : WeierstrassCurve K) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) → X.j ^ p = X.j := by
  have hp1 : ¬ p ∣ 1 := (Fact.out : p.Prime).not_dvd_one
  have hmap : ∀ (W : WeierstrassCurve K), Nat.card ((⊥ : AddSubgroup W.toAffine.Point).map
      (WeierstrassCurve.ratPointHom (frobenius K p) (W₀ := W))) = 1 := fun W => by
    rw [AddSubgroup.map_bot, AddSubgroup.card_bot]
  constructor
  · intro hF X _ hss
    have hj : X.j ∈ ssJSet p K := mem_ssJSet_of_supersingular p X hss
    obtain ⟨V, hV, hVval, hVj⟩ := RH.CdData.exists_ssPlace_of_moduliPlace_one p X hj ⊥ AddSubgroup.card_bot
    have hfr := frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius p 1 hp1 data hKr X ⊥
      inferInstance AddSubgroup.card_bot V hVval
    have hfj := evalAt_jGeomGen_of_eq_comap_moduliPlace_one (X.map (frobenius K p)) _ (hmap X) _ hfr
    have hfix : frobOnPlacesGeomLevel K 1 data hKr V = V := hF ⟨V, hV⟩
    rw [hfix, hVj, j_frobeniusTwist] at hfj
    exact hfj.symm
  · intro h x
    obtain ⟨W, hWell, hWj⟩ : ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic), W.j = x.1.evalAt (jGeomGen K 1) :=
      ⟨WeierstrassCurve.ofJ _, inferInstance, WeierstrassCurve.ofJ_j _⟩
    have := hWell
    have hss : ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := (mem_ssJSet_iff.mp x.2.2.2) W hWj
    have hx := eq_comap_moduliPlace_one_of_j_eq p x.2 W hWj ⊥ AddSubgroup.card_bot
    have hfr := frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius p 1 hp1 data hKr W ⊥
      inferInstance AddSubgroup.card_bot x.1 hx
    have hj' : (W.map (frobenius K p)).j = W.j := by
      rw [j_frobeniusTwist]
      exact h W hss
    have hssj : (W.map (frobenius K p)).j ∈ ssJSet p K := by
      rw [hj', hWj]
      exact x.2.2.2
    obtain ⟨V', hV', hV'val, hV'j⟩ :=
      RH.CdData.exists_ssPlace_of_moduliPlace_one p (W.map (frobenius K p)) hssj _ (hmap W)
    have hV'eq : V' = frobOnPlacesGeomLevel K 1 data hKr x.1 := Place.ext (hV'val.trans hfr.symm)
    rw [← hV'eq]
    exact ssPlace_eq_of_evalAt_jGeomGen_eq p hV' x.2 (by rw [hV'j, hj', hWj])

end Flip

/-- **Ogg on the shtuka over fields algebraic over `𝔽_p` is Ogg on the curves.** The node `Ogg`, read at every
algebraically closed `K` algebraic over `𝔽_p`, is the node `OggCurves`. On the proof path: `Ogg` read over fields algebraic over
`𝔽_p` and `OggCurves` are one statement (`flipTrivial_one_iff_j_frob`, with the Fermat tree's
`nonempty_modularPolynomialData` and Kronecker's congruence `RH.KroneckerVanishing.kroneckerCongruence` in the
direction from the shtuka to the curves). -/
theorem oggAlg_iff_oggCurves :
    (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K]
      [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K] (data : ModularPolynomialData p)
      (hKr : KroneckerCongruence p data), FlipTrivial p K 1 data hKr ↔ p ∈ RH.Thesis.PackingMass.monsterPrimes) ↔
    OggCurves := by
  constructor
  · intro H p _ κ _ _ _ _ _ _
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨data⟩ := nonempty_modularPolynomialData p
    rw [← H p κ data (RH.KroneckerVanishing.kroneckerCongruence data), flipTrivial_one_iff_j_frob]
  · intro hC p _ K _ _ _ _ _ _ data hKr
    rw [flipTrivial_one_iff_j_frob]
    exact hC p K

/-- **Ogg on the shtuka gives Ogg on the curves.** On the proof path: `OggCurves` follows from `Ogg` alone. -/
theorem oggCurves_of_ogg (hO : Ogg) : OggCurves :=
  oggAlg_iff_oggCurves.1 fun p _ K _ _ _ _ _ _ data hKr => hO p K data hKr

section Rings

variable {a b : ℚ}

/-- **Supersingular `j` in `𝔽_p` for every curve exactly when every maximal order contains `√−p`.** Over `κ`
algebraically closed and algebraic over `𝔽_p`, with the Fermat tree's statements (`DeuringEvery`, the level-one
Čerednik–Drinfeld matching, finiteness of supersingular places) and a definite algebra ramified exactly at `p`: every
maximal order is the ring of a supersingular curve (`DeuringEvery`), every supersingular curve's ring is a maximal
order (`deuringEnd_of_flt`), and `j^p = j` is `√−p` in the ring (`deuringFrobenius_every_prime`). On the proof path:
Deuring's Frobenius criterion enters the Ogg doors from the three Fermat statements, with no `DeuringFrobenius`
hypothesis. -/
theorem forall_j_frob_iff_forall_containsSqrtNeg (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0}) (p : ℕ) [Fact p.Prime]
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (hdef : IsDefiniteRamifiedExactlyAt a b p) :
    (∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) → X.j ^ p = X.j) ↔
      ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ → ContainsSqrtNeg Λ p := by
  constructor
  · intro h Λ hΛ
    obtain ⟨X, hX, hss, θ, hθ, hθΛ⟩ := hD (κ := κ) p a b hdef Λ hΛ
    have := hX
    exact ((deuringFrobenius_every_prime hD hCD hfin p κ X hss).trans
      (endHasSqrtNeg_iff_containsSqrtNeg κ X p Λ θ hθ hθΛ)).1 (h X hss)
  · intro h X _ hss
    obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ := deuringEnd_of_flt hD hCD hfin p κ a b hdef X hss
    exact ((deuringFrobenius_every_prime hD hCD hfin p κ X hss).trans
      (endHasSqrtNeg_iff_containsSqrtNeg κ X p Λ θ hθ hθΛ)).2 (h Λ hΛ)

/-- **Ogg in the rings from Ogg on the curves and the Fermat tree's statements.** `oggRings_of_flt` with Deuring's
Frobenius criterion supplied by `deuringFrobenius_every_prime` at `AlgebraicClosure (ZMod p)`. On the proof path: the
rings' reading of the shtuka's flip is the curves' reading, with no `DeuringFrobenius` node. -/
theorem oggRings_of_curves (hC : OggCurves) (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0}) : OggRings := by
  intro p _ a b hdef
  classical
  rw [← forall_j_frob_iff_forall_containsSqrtNeg hD hCD hfin p (AlgebraicClosure (ZMod p)) hdef]
  exact hC p (AlgebraicClosure (ZMod p))

/-- **Ogg on the curves from Ogg in the rings and the Fermat tree's statements**, through a definite algebra ramified
exactly at `p` (`exists_isDefiniteRamifiedExactlyAt`). -/
theorem oggCurves_of_oggRings (hR : OggRings) (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0}) : OggCurves := by
  intro p _ κ _ _ _ _ _ _
  obtain ⟨a, b, hdef⟩ := exists_isDefiniteRamifiedExactlyAt p
  rw [forall_j_frob_iff_forall_containsSqrtNeg hD hCD hfin p κ hdef]
  exact hR p a b hdef

/-- **Ogg in the rings and Ogg on the curves are one statement**, given the Fermat tree's statements. On the proof path:
with `oggAlg_iff_oggCurves`, `Ogg` read over fields algebraic over `𝔽_p`, `OggCurves` and `OggRings` are one statement
given the three Fermat statements, and `Ogg` implies them. -/
theorem oggRings_iff_oggCurves (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0}) : OggRings ↔ OggCurves :=
  ⟨fun hR => oggCurves_of_oggRings hR hD hCD hfin, fun hC => oggRings_of_curves hC hD hCD hfin⟩

/-- **The shtuka's flip and the rings, with no Ogg node.** Over `K` algebraically closed and algebraic over `𝔽_p`, with
the Fermat tree's statements: Frobenius fixes every level-one supersingular place exactly when every maximal order of
the definite algebra ramified at `p` contains `√−p`. On the proof path: `flipTrivial_iff_rings` without its nodes `Ogg`
and `OggRings`; the genus and ring readings of the shtuka at its own prime are one condition. -/
theorem flipTrivial_iff_rings_of_flt (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0}) {p : ℕ} [Fact p.Prime] (K : Type) [Field K]
    [IsAlgClosed K] [CharP K p] [DecidableEq K] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]
    (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data) (hdef : IsDefiniteRamifiedExactlyAt a b p) :
    FlipTrivial p K 1 data hKr ↔ ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ → ContainsSqrtNeg Λ p :=
  (flipTrivial_one_iff_j_frob data hKr).trans (forall_j_frob_iff_forall_containsSqrtNeg hD hCD hfin p K hdef)

/-- **The shtuka's flip and the rings from `Ogg` and the Fermat tree's statements.** `flipTrivial_iff_rings` with its
input `OggRings` from `oggRings_of_curves`, and `OggCurves` from `oggCurves_of_ogg`. On the proof path: the door
`flipTrivial_iff_rings` with its `OggRings` node discharged. -/
theorem flipTrivial_iff_rings_of_curves (hO : Ogg) (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0}) {p : ℕ} [Fact p.Prime] (K : Type) [Field K]
    [IsAlgClosed K] [CharP K p] [DecidableEq K] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hdef : IsDefiniteRamifiedExactlyAt a b p) :
    FlipTrivial p K 1 data hKr ↔ ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ → ContainsSqrtNeg Λ p :=
  flipTrivial_iff_rings hO (oggRings_of_curves (oggCurves_of_ogg hO) hD hCD hfin) K data hKr hdef

end Rings

end RH.HeckeMatchLevelOne
