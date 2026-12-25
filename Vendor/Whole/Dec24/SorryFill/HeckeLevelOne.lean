import Vendor.Whole.Dec24.HeckeMatchLevelOne.GeomFibreCount
import Vendor.FLT.Theorems.Thm_ModularCurve_ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair

/-!
# The level-one Hecke fibre count, with no hypothesis

`RH.HeckeMatchLevelOne` (Vendor/Whole/Dec24/HeckeMatchLevelOne/GeomFibreCount.lean) reduced HeckeMatch's geometric
fibre count (G) at level one, the column sums `ℓ + 1` and the level-one matrix match to one statement,
`RH.HeckeMatchLevelOne.DualPairCount`. The Fermat tree proves that statement:
`ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair`
(Vendor/FLT/Theorems/Thm_ModularCurve_ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair.lean), for `κ`
algebraically closed of characteristic `q'` and algebraic over `𝔽_{q'}`, which is the setting of HeckeMatch's
`geomFibreCount` and of its `ℓ ≠ q'` matrix match. This module is the join.

* `DualPairCount`: `RH.HeckeMatchLevelOne.DualPairCount q' κ ℓ hα hβ`, from the Fermat tree's count.
* `geomFibreCount_one`: HeckeMatch's (G), `GeomFibreCount q' κ 1 ℓ hα hβ`, i.e. `HeckeMatch.geomFibreCount` at `N = 1`.
* `sum_ssHeckeMatrixC_one_col`: every column of the level-one supersingular `ℓ`-Hecke matrix sums to `ℓ + 1`.
* `ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_one`: HeckeMatch's `ℓ ≠ q'` matrix match
  `HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet` at `N = 1`, with no (G) hypothesis.
* `ssHeckeMatrixC_matching_eq_classSetHeckeMatrix`: the `ℓ`-part of the level-one Čerednik–Drinfeld matching, for every
  matching `Φ` with its curve clause.
* `geomFibreCount_one_of_dualPairCount`, `sum_ssHeckeMatrixC_one_col_of_dualPairCount`,
  `ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_dualPairCount`,
  `ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount`: the conditional statements of
  `RH.HeckeMatchLevelOne` under their own names, with the hypothesis discharged.

Used by name: `ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair`,
`RH.HeckeMatchLevelOne.geomFibreCount_one_of_dualPairCount`,
`RH.HeckeMatchLevelOne.sum_ssHeckeMatrixC_one_col_of_geomFibreCount`,
`RH.HeckeMatchLevelOne.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount`,
`RH.HeckeMatchLevelOne.ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_geomFibreCount`.
None of this uses the Riemann hypothesis.
-/

set_option autoImplicit false

noncomputable section

open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve HeckeMatch

namespace RH.SorryFill

section LevelOne

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- **The Fermat tree's level-one column count holds.** For `κ` algebraically closed of characteristic `q'` and algebraic
over `𝔽_{q'}`, and a prime `ℓ ≠ q'`, the entry `(y, x)` of `ssHeckeMatrixC q' κ 1 ℓ` is the number of order-`ℓ`
subgroups of `E_x` that are the kernel of a rational dual pair `E_x → E_y` of degree `ℓ`: the statement
`RH.HeckeMatchLevelOne.DualPairCount`, from `ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair`. -/
theorem DualPairCount (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q')
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral) :
    RH.HeckeMatchLevelOne.DualPairCount q' κ ℓ hα hβ := by
  intro x y E_x E_y _ _ hx hy
  exact ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair q' ℓ Fact.out hℓq' hα hβ x y E_x E_y hx hy

/-- **HeckeMatch's geometric fibre count (G) at level one.** In HeckeMatch's setting (`κ` algebraically closed of
characteristic `q'`, algebraic over `𝔽_{q'}`; `ℓ ≠ q'` prime), the `ℓ`-column of `ssHeckeMatrixC q' κ 1 ℓ` at the
place of `E` counts the order-`ℓ` subgroups `D` of `E` by the place of `E/D`. This is `HeckeMatch.geomFibreCount` at
`N = 1`: `RH.HeckeMatchLevelOne.geomFibreCount_one_of_dualPairCount` with `DualPairCount`. -/
theorem geomFibreCount_one (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q')
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral) :
    GeomFibreCount q' κ 1 ℓ hα hβ :=
  RH.HeckeMatchLevelOne.geomFibreCount_one_of_dualPairCount q' ℓ hℓq' hα hβ (DualPairCount q' ℓ hℓq' hα hβ)

/-- **HeckeMatch's `geomFibreCount`, the statement with its level binders, at `N = 1`.** -/
theorem geomFibreCount_levelOne (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ] (_hq'N : ¬ q' ∣ 1) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q')
    (_hℓN : ¬ ℓ ∣ 1) (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral) :
    GeomFibreCount q' κ 1 ℓ hα hβ :=
  geomFibreCount_one q' ℓ hℓq' hα hβ

/-- `RH.HeckeMatchLevelOne.geomFibreCount_one_of_dualPairCount` with its hypothesis discharged. -/
theorem geomFibreCount_one_of_dualPairCount (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q')
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral) :
    GeomFibreCount q' κ 1 ℓ hα hβ :=
  geomFibreCount_one q' ℓ hℓq' hα hβ

/-- **Every column of the level-one supersingular `ℓ`-Hecke matrix sums to `ℓ + 1`.** For `κ` algebraically closed of
characteristic `q'`, algebraic over `𝔽_{q'}`, a prime `ℓ ≠ q'` and any supersingular place `x`,
`∑ y, ssHeckeMatrixC q' κ 1 ℓ y x = ℓ + 1`. From `RH.HeckeMatchLevelOne.sum_ssHeckeMatrixC_one_col_of_geomFibreCount`
and `geomFibreCount_one`. -/
theorem sum_ssHeckeMatrixC_one_col (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ] [Fintype ↥(ssPlaces q' 1 κ)] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ]
    (hℓq' : ℓ ≠ q') (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (x : ↥(ssPlaces q' 1 κ)) :
    ∑ y, ssHeckeMatrixC q' κ 1 ℓ hα hβ y x = (ℓ : ℤ) + 1 :=
  RH.HeckeMatchLevelOne.sum_ssHeckeMatrixC_one_col_of_geomFibreCount q' ℓ hℓq' hα hβ
    (geomFibreCount_one q' ℓ hℓq' hα hβ) x

/-- `RH.HeckeMatchLevelOne.sum_ssHeckeMatrixC_one_col_of_dualPairCount` with its hypothesis discharged. -/
theorem sum_ssHeckeMatrixC_one_col_of_dualPairCount (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ] [Fintype ↥(ssPlaces q' 1 κ)] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ]
    (hℓq' : ℓ ≠ q') (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (x : ↥(ssPlaces q' 1 κ)) :
    ∑ y, ssHeckeMatrixC q' κ 1 ℓ hα hβ y x = (ℓ : ℤ) + 1 :=
  sum_ssHeckeMatrixC_one_col q' ℓ hℓq' hα hβ x

end LevelOne

section Match

/-- **HeckeMatch's `ℓ ≠ q'` matrix match at level one, with no hypothesis beyond its binders.** The statement
`HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet` at `N = 1`: the supersingular `ℓ`-Hecke matrix,
re-indexed by `e`, is the class-set Hecke matrix of `primeHeckeSet R ℓ`. From
`RH.HeckeMatchLevelOne.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount` (which supplies the
coset input (L4)) with (G) from `geomFibreCount_one`. -/
theorem ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_one
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (hq'N : ¬ q' ∣ 1)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((1 : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = 1)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' 1 κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ)
        [W.IsElliptic] (χ : X₁.toAffine.Point →+ W.toAffine.Point),
        χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (1 : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (1 : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = 1 →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ 1 W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1)).toRingHom))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ 1)
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    ssHeckeMatrixC q' κ 1 ℓ hα hβ (e i) (e j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R ℓ) i j :=
  RH.HeckeMatchLevelOne.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount q' X₁ hss a b
    hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ 1 hq'N m hm₁ hmN hm R hR hRN e he ℓ hℓq' hℓN hα hβ
    (geomFibreCount_one q' ℓ hℓq' hα hβ) i j

/-- **The `ℓ`-part of the level-one Čerednik–Drinfeld matching, from its curve clause alone.** For a matching
`Φ : ClassSet ≃ ssPlaces q' 1 κ` with the curve clause of the Fermat tree's statement
`CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`, the supersingular
`ℓ`-Hecke matrix re-indexed by `Φ` is the class-set Hecke matrix of `primeHeckeSet Λ₁ ℓ`. From
`RH.HeckeMatchLevelOne.ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_geomFibreCount` and `geomFibreCount_one`. -/
theorem ssHeckeMatrixC_matching_eq_classSetHeckeMatrix
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (Φ : ClassSet (Submodule.finiteIdeleStabilizer Λ₁) ≃ ↥(ssPlaces q' 1 κ))
    (hΦ : ∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ)
        [W.IsElliptic], W.j = ((Φ (ClassSet.mk _ x)).1).evalAt (jGeomGen κ 1) →
        ∃ χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W, χ ≠ 0 ∧
          ∃ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' (WeierstrassCurve.kernelIdealSet κ X₁ W χ) =
            star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q')
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer Λ₁)) :
    ssHeckeMatrixC q' κ 1 ℓ hα hβ (Φ i) (Φ j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ₁) (primeHeckeSet Λ₁ ℓ) i j :=
  RH.HeckeMatchLevelOne.ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_geomFibreCount q' X₁ hss a b hdef Λ₁ hΛ₁
    θ₁ hθ₁ hθ₁Λ Φ hΦ ℓ hℓq' hα hβ (geomFibreCount_one q' ℓ hℓq' hα hβ) i j

/-- `RH.HeckeMatchLevelOne.ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_dualPairCount` with its hypothesis
discharged. -/
theorem ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_dualPairCount
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (Φ : ClassSet (Submodule.finiteIdeleStabilizer Λ₁) ≃ ↥(ssPlaces q' 1 κ))
    (hΦ : ∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ)
        [W.IsElliptic], W.j = ((Φ (ClassSet.mk _ x)).1).evalAt (jGeomGen κ 1) →
        ∃ χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W, χ ≠ 0 ∧
          ∃ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' (WeierstrassCurve.kernelIdealSet κ X₁ W χ) =
            star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q')
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer Λ₁)) :
    ssHeckeMatrixC q' κ 1 ℓ hα hβ (Φ i) (Φ j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ₁) (primeHeckeSet Λ₁ ℓ) i j :=
  ssHeckeMatrixC_matching_eq_classSetHeckeMatrix q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ Φ hΦ ℓ hℓq' hα hβ i j

end Match

end RH.SorryFill

#print axioms RH.SorryFill.DualPairCount
#print axioms RH.SorryFill.geomFibreCount_one
#print axioms RH.SorryFill.sum_ssHeckeMatrixC_one_col
#print axioms RH.SorryFill.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_one
#print axioms RH.SorryFill.ssHeckeMatrixC_matching_eq_classSetHeckeMatrix
