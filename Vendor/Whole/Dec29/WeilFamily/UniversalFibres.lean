import Vendor.Whole.Dec29.WeilFamily.UniversalScheme
import Vendor.Whole.Dec29.WeilFamily.FibreH1

/-!
# The fibres of `E → U` as the fibre models of the tower

Tom, 2026-12-29: "build the universal curve for tau too". `UniversalScheme.lean` builds `E = Proj (R[X, Y, Z]/(F))` and
proves `E → U` proper. `FibreH1.lean` turns models of the fibres (`FibreModels`) into
`towerSum p n = Σ_φ Tr(Frob | Sym¹⁰ H¹(V_φ))`. Here the fibres of `E` are those models, given three named inputs:

* `UnivSmooth k`: `E → U` is smooth of relative dimension 1;
* `UnivFibreCount k`: over a point `φ : R → F` of `U` (`F` a finite field) the `F`-points of `E` lying over `φ` are as
  many as the points of `y² = x³ + φ(A) x + φ(B)`, the point at infinity included;
* `UnivFibreGeomIrred k`: the fibre `E ×_U Spec F` is geometrically irreducible over `F`.

Proved here:
* `fibrePointsEquiv`: the `F'`-points of the fibre `E_φ = E ×_U Spec F` over `Spec F` are the `F'`-points of `E` over the
  composite point `R → F → F'` (the pullback's universal property);
* `fibre_baseChange`: the base change of the fibre curve to `F'` is the fibre curve at the composite point;
* `isProper_fibre`: every fibre `E_φ → Spec F` is proper (base change of `isProper_toU`), with no input;
* **`fibreModels_of_univ`**: the three inputs give `FibreModels p n` with `V φ = E_φ`;
* **`towerSum_eq_sum_sym10_H1_univ`**: hence `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}` with `{π_φ, π̄_φ}` the port's
  `H¹` Frobenius multiset of the fibre `E_φ` of the universal curve.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Finset ComplexConjugate
open RH.TowerCancellation RH.WeilDischarge RH.WeilHodge

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

section General

variable (k : Type u) [Field k]

/-- The `F`-points of `E` lying over the point `φ` of `U`. -/
def EPoints (F : Type u) [Field F] [Algebra k F] (φ : Coord k →ₐ[k] F) : Type u :=
  {g : Spec (.of F) ⟶ E k // g ≫ toU k = Spec.map (CommRingCat.ofHom φ.toRingHom)}

/-- **Smoothness of the universal curve** (named input): `E → U` is smooth of relative dimension 1. -/
def UnivSmooth : Prop := SmoothOfRelativeDimension 1 (toU k)

/-- **The fibre comparison** (named input): over every point `φ : R → F` of `U`, `F` a finite field, `E` has as many
`F`-points over `φ` as `y² = x³ + φ(A) x + φ(B)` has points. -/
def UnivFibreCount : Prop :=
  ∀ (F : Type u) [Field F] [Finite F] [Algebra k F] (φ : Coord k →ₐ[k] F),
    Nat.card (EPoints k F φ) = Nat.card (fibre k F φ).toAffine.Point

/-- The fibre `E_φ = E ×_U Spec F` of the universal curve over the point `φ`, as a scheme over `Spec F`. -/
def EFibre (F : Type u) [Field F] [Algebra k F] (φ : Coord k →ₐ[k] F) : Over (Spec (.of F)) :=
  Over.mk (pullback.snd (toU k) (Spec.map (CommRingCat.ofHom φ.toRingHom)))

/-- **Geometric irreducibility of the fibres** (named input). -/
def UnivFibreGeomIrred : Prop :=
  ∀ (F : Type u) [Field F] [Finite F] [Algebra k F] (φ : Coord k →ₐ[k] F),
    GeometricallyIrreducible (EFibre k F φ).hom

/-- Every fibre `E_φ → Spec F` is proper (base change of `E → U`). -/
theorem isProper_fibre (F : Type u) [Field F] [Algebra k F] (φ : Coord k →ₐ[k] F) :
    IsProper (EFibre k F φ).hom := by
  haveI := isProper_toU k
  exact (inferInstance : IsProper (pullback.snd (toU k) (Spec.map (CommRingCat.ofHom φ.toRingHom))))

/-- Every fibre is smooth of relative dimension 1 if `E → U` is. -/
theorem smooth_fibre (hS : UnivSmooth k) (F : Type u) [Field F] [Algebra k F] (φ : Coord k →ₐ[k] F) :
    SmoothOfRelativeDimension 1 (EFibre k F φ).hom := by
  exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
    (IsPullback.of_hasPullback (toU k) (Spec.map (CommRingCat.ofHom φ.toRingHom))) hS

variable (F : Type u) [Field F] [Algebra k F] (F' : Type u) [Field F'] [Algebra F F'] [Algebra k F']
  [IsScalarTower k F F']

/-- The composite point `R → F → F'`. -/
def compPoint (φ : Coord k →ₐ[k] F) : Coord k →ₐ[k] F' := (IsScalarTower.toAlgHom k F F').comp φ

/-- The underlying morphism `Spec F' ⟶ E ×_U Spec F` of an `F'`-point of the fibre. -/
def fibreLeft (φ : Coord k →ₐ[k] F) (h : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F F'))) ⟶ EFibre k F φ) :
    Spec (.of F') ⟶ pullback (toU k) (Spec.map (CommRingCat.ofHom φ.toRingHom)) := h.left

/-- **The `F'`-points of the fibre `E_φ` over `Spec F` are the `F'`-points of `E` over the composite point.** -/
def fibrePointsEquiv (φ : Coord k →ₐ[k] F) :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F F'))) ⟶ EFibre k F φ) ≃ EPoints k F' (compPoint k F F' φ) where
  toFun h := ⟨fibreLeft k F F' φ h ≫ pullback.fst _ _, by
    have hw : fibreLeft k F F' φ h ≫ pullback.snd (toU k) (Spec.map (CommRingCat.ofHom φ.toRingHom)) =
        Spec.map (CommRingCat.ofHom (algebraMap F F')) := Over.w h
    rw [Category.assoc, pullback.condition, ← Category.assoc, hw, ← Spec.map_comp]
    rfl⟩
  invFun g := Over.homMk (pullback.lift g.1 (Spec.map (CommRingCat.ofHom (algebraMap F F'))) (by
      rw [g.2, ← Spec.map_comp]
      rfl)) (pullback.lift_snd _ _ _)
  left_inv h := by
    ext1
    change pullback.lift (fibreLeft k F F' φ h ≫ pullback.fst _ _) _ _ = fibreLeft k F F' φ h
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
    · rw [pullback.lift_snd]
      exact (Over.w h).symm
  right_inv g := Subtype.ext (pullback.lift_fst _ _ _)

/-- The base change of the fibre curve at `φ` to `F'` is the fibre curve at the composite point. -/
theorem fibre_baseChange (φ : Coord k →ₐ[k] F) :
    (fibre k F φ).baseChange F' = fibre k F' (compPoint k F F' φ) := by
  simp only [fibre, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  rfl

end General

section Tower

variable {p n : ℕ} [Fact p.Prime]

/-- **The three named inputs make the fibres of `E` the fibre models of the tower.** -/
def fibreModels_of_univ (hS : UnivSmooth (ZMod p)) (hC : UnivFibreCount (ZMod p))
    (hI : UnivFibreGeomIrred (ZMod p)) : FibreModels p n where
  V φ := EFibre (ZMod p) (GaloisField p n) φ
  geomIrred φ := hI _ φ
  proper φ := isProper_fibre (ZMod p) (GaloisField p n) φ
  smooth φ := smooth_fibre (ZMod p) hS (GaloisField p n) φ
  model φ := fun m _ => by
    rw [Nat.card_congr (fibrePointsEquiv (ZMod p) (GaloisField p n) (FiniteField.Extension (GaloisField p n) p m) φ),
      hC, fibre_baseChange]

/-- **The tower sum is the sum over the points of `U` of `Tr(Frob | Sym¹⁰ H¹)` of the fibres of the universal curve `E`**,
given the three named inputs: for every choice of Weil multisets `A_φ` of the fibres `E_φ`, `A_φ 1 = {π_φ, π̄_φ}`,
`‖π_φ‖ = √(pⁿ)`, and `towerSum p n = Σ_φ Σ_{s ≤ 10} π_φ^s π̄_φ^{10−s}`. -/
theorem towerSum_eq_sum_sym10_H1_univ (hp : 5 ≤ p) (hn : n ≠ 0) (hS : UnivSmooth (ZMod p))
    (hC : UnivFibreCount (ZMod p)) (hI : UnivFibreGeomIrred (ZMod p)) :
    (∃ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
        ∀ φ, WeilMultisets (GaloisField p n) (EFibre (ZMod p) (GaloisField p n) φ) 1 (A φ)) ∧
    ∀ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
      (∀ φ, WeilMultisets (GaloisField p n) (EFibre (ZMod p) (GaloisField p n) φ) 1 (A φ)) →
      ∃ π : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℂ,
        (∀ φ, A φ 1 = {π φ, conj (π φ)} ∧ ‖π φ‖ = √((p : ℝ) ^ n)) ∧
        (towerSum p n : ℂ) = ∑ᶠ φ, ∑ s ∈ range 11, π φ ^ s * conj (π φ) ^ (10 - s) :=
  towerSum_eq_sum_sym10_H1 hp hn (fibreModels_of_univ hS hC hI)

end Tower

end RH.WeilFamily
