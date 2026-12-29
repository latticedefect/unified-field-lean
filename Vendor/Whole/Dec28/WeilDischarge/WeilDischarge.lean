import Weil.LeanEval.WeilConjectures
import Vendor.Whole.Nov07.ESWeilFromWeil
import Vendor.Whole.Nov07.WeilDeligne.RamanujanFromPointCount
import Vendor.Whole.Nov07.WeilDeligne.ESWeilFromWeilKummer
import Vendor.Whole.Nov07.WeilPositivity.WeilStatement
import Vendor.Whole.Nov10.WireWeil.WireWeilDoors

/-!
# The Weil conjectures, every dimension: the tree's statement discharged

The tree's statement `WeilConjecturesStatement` (the LeanEval problem `weil_conjectures`, verbatim copies in
`Vendor/Whole/Nov07`, universe-fixed to `Type`) is taken as a hypothesis `hW` by `test_ramanujan_of_weil`,
`test_ramanujan_of_pointCount`, `test_ramanujan_of_weil_kummer` and the `WireWeil` doors
`eichlerCorrespondence_of_weil_pointCount`, `eichlerCorrespondence_of_tate_lefschetz`.

AxiomMath/Weil @ 27cdb20 proves it: `LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures`, for a smooth proper
geometrically irreducible `X` of any dimension `d` over a finite field (Grothendieck's trace formula, Poincaré duality,
`ℓ`-independence and integrality, and Deligne's estimate through Stacks' `LAdicSheaf.weightBound`, Weil II with
coefficients by Laumon's Fourier transform). Ported to our pin in `Ports/AxiomWeil` (AxiomMath/Stacks @ 012108f with it).

Here:
* `weilConjectures`, `weilConjectures_pointCount`, `weilConjectures_kummer`, `weilConjectures_positivity`: the four
  statement copies, each AxiomMath's theorem at universe `0`;
* the three Ramanujan consumers and `WireWeil`'s two Eichler doors with `hW` discharged.

`Vendor/Whole/Dec27/WeilCurves` proved the consumers for projective curves from the tree's own
`RH.P2M.WeilConjectures.weil_conjectures_curves`; here they hold for every proper curve (no `IsProjectiveOver`), and
`weilConjectures` holds in every dimension.

The port's copy of `PositiveExponentialSums` (Deligne's Lemme 1.5.2) re-exports the tree's
`Vendor.Whole.Nov07.AxiommathStacks.PositiveExponentialSums` (the same body), so both import closures meet without the
names twice.
-/

open CategoryTheory AlgebraicGeometry

namespace RH.WeilDischarge

/-- **The Weil conjectures** (AxiomMath/Weil, Deligne) for every smooth proper geometrically irreducible variety over a
finite field, in every dimension: the tree's statement, as `RHIntake.WeilDeligne` states it. -/
theorem weilConjectures : RHIntake.WeilDeligne.WeilConjecturesStatement :=
  fun F _ _ X _ _ d _ => LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures F X d

/-- The same, as `RHIntake.PointCount` states it. -/
theorem weilConjectures_pointCount : RHIntake.PointCount.WeilConjecturesStatement :=
  fun F _ _ X _ _ d _ => LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures F X d

/-- The same, as `RHIntake.WeilKummer` states it. -/
theorem weilConjectures_kummer : RHIntake.WeilKummer.WeilConjecturesStatement :=
  fun F _ _ X _ _ d _ => LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures F X d

/-- The same, as `Nov07/WeilPositivity/WeilStatement.lean` states it (the fourth copy, root namespace). -/
theorem weilConjectures_positivity : _root_.WeilConjecturesStatement :=
  fun F _ _ X _ _ d _ => LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures F X d

/-- **Ramanujan from the Weil conjectures, unconditional.** For a smooth proper geometrically irreducible curve `X` over a
field with `ℓ` elements there is the Frobenius multiset `A 1`: any `Fr, Ver` on a finite-dimensional `V` with
`Fr Ver = Ver Fr = ℓ` and the eigenvalues of `Fr` in `A 1` give `T = Fr + Ver` real eigenvalues of absolute value at
most `2 √ℓ`. -/
theorem ramanujan_of_weil {ℓ : ℕ} (hℓ : 0 < ℓ)
    (F : Type) [Finite F] [Field F] (hF : Nat.card F = ℓ)
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] :
    ∃ A : ℕ → Multiset ℂ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (Fr Ver : Module.End ℂ V), Fr * Ver = (ℓ : Module.End ℂ V) → Ver * Fr = (ℓ : Module.End ℂ V) →
      (∀ α : ℂ, Module.End.HasEigenvalue Fr α → α ∈ A 1) →
      ∀ a : ℂ, Module.End.HasEigenvalue (Fr + Ver) a → a.im = 0 ∧ |a.re| ≤ 2 * Real.sqrt ℓ :=
  RHIntake.WeilDeligne.test_ramanujan_of_weil weilConjectures hℓ F hF X

/-- **Ramanujan from a point count, unconditional.** For a smooth proper geometrically irreducible curve `X` over a field
with `ℓ` elements and complex `α k, β k` with `#X(E) = 1 + ℓ^m − ∑_k (α k^m + β k^m)` over some extension `E` of each
degree `m ≥ 1`: `‖α k‖, ‖β k‖ ≤ √ℓ` and `‖α k + β k‖ ≤ 2√ℓ`. -/
theorem ramanujan_of_pointCount {ℓ : ℕ}
    (F : Type) [Finite F] [Field F] (hF : Nat.card F = ℓ)
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {κ : Type} [Fintype κ] (α β : κ → ℂ)
    (hLef : ∀ m : ℕ, 0 < m → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      Module.finrank F E = m ∧
      (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        1 + (ℓ : ℂ) ^ m - ∑ k, (α k ^ m + β k ^ m)) (k : κ) :
    ‖α k‖ ≤ Real.sqrt ℓ ∧ ‖β k‖ ≤ Real.sqrt ℓ ∧ ‖α k + β k‖ ≤ 2 * Real.sqrt ℓ :=
  RHIntake.PointCount.test_ramanujan_of_pointCount weilConjectures_pointCount F hF X α β hLef k

/-- **Ramanujan from the Lefschetz count and the Weil pairing, unconditional.** For a smooth proper geometrically
irreducible curve `X` over a field with `ℓ` elements, `Fr, Ver` on `V` with `Fr Ver = Ver Fr = ℓ`, the count
`#X(E) = 1 + ℓ^m − ∑ λ^m` over the roots `λ` of the characteristic polynomial of `Fr`, and those roots stable under
`λ ↦ ℓ/λ`: every eigenvalue of `Fr + Ver` is real of absolute value at most `2 √ℓ`. -/
theorem ramanujan_of_weil_kummer {ℓ : ℕ} (hℓ : 0 < ℓ)
    (F : Type) [Finite F] [Field F] (hF : Nat.card F = ℓ)
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Fr Ver : Module.End ℂ V) (hFV : Fr * Ver = (ℓ : Module.End ℂ V)) (hVF : Ver * Fr = (ℓ : Module.End ℂ V))
    (hLef : ∀ m : ℕ, 0 < m → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      Module.finrank F E = m ∧
      (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        1 + (ℓ : ℂ) ^ m - (((LinearMap.charpoly Fr).roots).map (· ^ m)).sum)
    (hdual : ((LinearMap.charpoly Fr).roots).map (fun z => (ℓ : ℂ) / z) = (LinearMap.charpoly Fr).roots) :
    ∀ a : ℂ, Module.End.HasEigenvalue (Fr + Ver) a → a.im = 0 ∧ |a.re| ≤ 2 * Real.sqrt ℓ :=
  RHIntake.WeilKummer.test_ramanujan_of_weil_kummer weilConjectures_kummer hℓ F hF X V Fr Ver hFV hVF hLef hdual

/-! ## `WireWeil`'s Eichler doors -/

section Eichler

open Matrix RH.EsTower AlgebraicCurve ModularCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Eichler's correspondence from point counts, unconditional**: `WireWeil`'s door with the Weil conjectures
discharged, for proper curves. -/
theorem eichlerCorrespondence_of_pointCount
    {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (hPC : ∀ ℓ ∈ primes, ∃ (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = ℓ)
      (X : Over (Spec (.of F))) (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom)
      (_ : SmoothOfRelativeDimension 1 X.hom) (κ : Type) (_ : Fintype κ) (α β : κ → ℂ),
      (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
        Module.finrank F E = n ∧
        (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
          1 + (ℓ : ℂ) ^ n - ∑ j, (α j ^ n + β j ^ n)) ∧
      ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v → ∃ j, (lam : ℂ) = α j + β j) :
    RH.EsTower.EichlerCorrespondence m B primes :=
  RH.EsTower.Wire.eichlerCorrespondence_of_weil_pointCount weilConjectures_pointCount hPC

/-- **Eichler's correspondence from the Tate module and the Lefschetz count, unconditional**: `WireWeil`'s door with the
Weil conjectures discharged, for proper curves. -/
theorem eichlerCorrespondence_of_tate_lefschetz
    {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : ∀ ℓ ∈ primes,
      ∃ (K : Type) (_ : Field K) (N : ℕ) (_ : NeZero N) (_ : IsAlgClosed K)
        (_ : IsCurveOver K (modularFunctionFieldC K N)) (_ : Fact ℓ.Prime) (_ : CharP K ℓ)
        (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)
        (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V)
        (φ : (ι → ℂ) →ₗ[ℂ] V) (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = ℓ)
        (X : Over (Spec (.of F))) (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom)
        (_ : SmoothOfRelativeDimension 1 X.hom),
        (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
          Module.finrank F E = n ∧
          (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
            1 + (ℓ : ℂ) ^ n -
              (((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (· ^ n)).sum) ∧
        ((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (fun z => (ℓ : ℂ) / z) =
          (LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots ∧
        (∀ v : ι → ℝ, m ⬝ᵥ v = 0 → φ (fun i => (v i : ℂ)) = 0 → v = 0) ∧
        (∀ w : ι → ℂ, φ ((B ℓ).map (Complex.ofRealHom) *ᵥ w) = ρ (RHIntake.FLTLink.TE K N data hKr) (φ w))) :
    RH.EsTower.EichlerCorrespondence m B primes :=
  RH.EsTower.Wire.eichlerCorrespondence_of_tate_lefschetz weilConjectures_pointCount h

end Eichler

/-! The two doors are taken from `WireWeil/WireWeilDoors.lean`: `WireWeil.lean` itself imports the tree's Prove2me
`AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected`, which the port declares too
(`StacksFrontier/AlgebraicGeometry/Variety/GeometricIrreducibleComponents/ConnectedComponents.lean`). `WeilRoots`,
`HurwitzWeil` and `PotentialJoin`'s two `hW` theorems are discharged in `WeilDischargeConsumers.lean`. This file is not
imported in `Vendor.lean`, whose closure holds both copies of that name and grh-compact's root `reprMap` (also in the port). -/


end RH.WeilDischarge
