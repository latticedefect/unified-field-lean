import Vendor.Whole.Jan02.KummerSheaf.Cover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Frobenius

/-!
# Frobenius on the fibres of the quadratic Kummer cover

Tom, 2027-01-02: "Finish (II) first".

At a closed point `y` with finite residue field `κ(y)` (of odd order, `2` being a unit), the arithmetic Frobenius sends a square root
`t` of `c(y)` to `t^{#κ(y)} = c(y)^{(#κ(y) − 1)/2} t`, which is `t` when `c(y)` is a square in `κ(y)` and `−t` otherwise (Euler's
criterion). So the character of the Kummer cover at the Frobenius element of `y` is the quadratic character of `c(y)`, as an element of
`ℤ/2` (`kummerValue`). Template: the port's `Stacks.ArtinSchreier.smul_eq_of_arithmeticFrobenius`, `character_localElement`.

## Main results

* `RH.KummerSheaf.smul_eq_of_arithmeticFrobenius`, `RH.KummerSheaf.character_localElement`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.Frobenius Stacks.EtaleCohomology

universe u

namespace RH.KummerSheaf

variable {A : Type u} [CommRing A] {c : A} {hc : IsUnit c} {h2 : IsUnit (2 : A)}

/-- The ring homomorphism of a point of the fibre at the geometric point at `y`, on `A`, is the evaluation at `y` followed by
`κ(y) ⊆ κ(y)^alg`. -/
theorem fiberRingHom_algebraMap_geometricPointAt (y : Spec (.of A))
    (p : (finiteEtaleFiberFunctor (geometricPointAt _ y)).obj (cover hc h2)) (x : A) :
    (fiberRingHom p).hom (algebraMap A (Ring c) x) =
      algebraMap ((Spec (.of A)).residueField y) (AlgebraicClosure ((Spec (.of A)).residueField y))
        (Stacks.ArtinSchreier.residueRingHom A y x) := by
  have h : CommRingCat.ofHom (algebraMap A (Ring c)) ≫ fiberRingHom p =
      Spec.preimage ((Spec (.of A)).fromSpecResidueField y) ≫
        CommRingCat.ofHom (algebraMap ((Spec (.of A)).residueField y)
          (AlgebraicClosure ((Spec (.of A)).residueField y))) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
    rw [spec_map_fiberRingHom, Spec.map_preimage]
    exact p.2
  exact congrArg (fun f => f.hom x) h

variable (c) in
/-- **The quadratic character of `c(y)`**, as an element of `ℤ/2`: `0` when `c(y)` is a square in `κ(y)`, `1` otherwise. -/
def kummerValue (y : Spec (.of A)) : ZMod 2 := by
  classical
  exact if IsSquare (Stacks.ArtinSchreier.residueRingHom A y c) then 0 else 1

/-- **Euler's criterion**: `c(y)^{#κ(y)/2} = (−1)^{kummerValue y}` in `κ(y)`. -/
theorem pow_half_eq_sign (hc : IsUnit c) (h2 : IsUnit (2 : A)) (y : Spec (.of A)) [Fintype ((Spec (.of A)).residueField y)] :
    (Stacks.ArtinSchreier.residueRingHom A y c) ^ (Fintype.card ((Spec (.of A)).residueField y) / 2) =
      (-1) ^ (kummerValue c y).val := by
  classical
  have hc0 : Stacks.ArtinSchreier.residueRingHom A y c ≠ 0 := (hc.map _).ne_zero
  have h20 : (2 : (Spec (.of A)).residueField y) ≠ 0 := by
    have := (h2.map (Stacks.ArtinSchreier.residueRingHom A y)).ne_zero
    rwa [map_ofNat] at this
  have hF : ringChar ((Spec (.of A)).residueField y) ≠ 2 := fun h => h20 (by
    have := ringChar.Nat.cast_ringChar (R := (Spec (.of A)).residueField y)
    rwa [h, Nat.cast_ofNat] at this)
  unfold kummerValue
  split_ifs with hsq
  · rw [show (0 : ZMod 2).val = 0 from rfl, pow_zero]
    exact (FiniteField.isSquare_iff hF hc0).1 hsq
  · rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
    rcases FiniteField.pow_dichotomy hF hc0 with h | h
    · exact absurd ((FiniteField.isSquare_iff hF hc0).2 h) hsq
    · exact h

/-- **An element of `π₁` acting on geometric fibres at `y` as the arithmetic Frobenius moves the fibre of the Kummer cover by the
quadratic character of `c(y)`**: a square root `t` of `c(y)` goes to `t^{#κ(y)} = c(y)^{(#κ(y)−1)/2} t = ±t`. -/
theorem smul_eq_of_arithmeticFrobenius [ConnectedSpace (Spec (.of A))] (y : Spec (.of A))
    [Finite ((Spec (.of A)).residueField y)]
    (σ : EtaleFundamentalGroup (Spec (.of A)) (geometricPointAt _ y))
    (hσ : ∀ (V : FiniteEtaleOver (Spec (.of A))) (q : finiteEtaleFiber (geometricPointAt _ y) V),
      ((σ.app V).hom q).1 =
        Spec.map (CommRingCat.ofHom (residueGeometricFrobenius _ y).symm.toAlgHom.toRingHom) ≫ q.1)
    (p : (finiteEtaleFiberFunctor (geometricPointAt _ y)).obj (cover hc h2)) :
    σ • p = (finiteEtaleFiberFunctor _).map (coverNegate hc h2 (kummerValue c y)) p := by
  classical
  let : Fintype ((Spec (.of A)).residueField y) := Fintype.ofFinite _
  have hσp : fiberRingHom (σ • p) = fiberRingHom p ≫
      CommRingCat.ofHom (residueGeometricFrobenius _ y).symm.toAlgHom.toRingHom := by
    apply Spec.map_injective
    refine (spec_map_fiberRingHom _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
    refine (hσ (cover hc h2) p).trans ?_
    rw [spec_map_fiberRingHom]
    rfl
  have h20 : (2 : (Spec (.of A)).residueField y) ≠ 0 := by
    have := (h2.map (Stacks.ArtinSchreier.residueRingHom A y)).ne_zero
    rwa [map_ofNat] at this
  have hF : ringChar ((Spec (.of A)).residueField y) ≠ 2 := fun h => h20 (by
    have := ringChar.Nat.cast_ringChar (R := (Spec (.of A)).residueField y)
    rwa [h, Nat.cast_ofNat] at this)
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have hm : Fintype.card ((Spec (.of A)).residueField y) =
      2 * (Fintype.card ((Spec (.of A)).residueField y) / 2) + 1 := by omega
  apply fiber_ext_root
  rw [fiberRoot_map_coverNegate]
  show (fiberRingHom (σ • p)).hom (AdjoinRoot.root (poly c)) = _
  rw [hσp]
  show (residueGeometricFrobenius _ y).symm (fiberRoot p) = _
  rw [residueGeometricFrobenius_symm_apply, Nat.card_eq_fintype_card, hm, pow_succ, pow_mul, fiberRoot_sq,
    fiberRingHom_algebraMap_geometricPointAt, ← map_pow, pow_half_eq_sign hc h2 y, map_pow, map_neg, map_one]

/-- **The Kummer character of the arithmetic Frobenius element at a closed point `y` is the quadratic character of `c(y)`**, at the
geometric point over `y`. -/
theorem character_localElement [ConnectedSpace (Spec (.of A))] (y : closedPoints (Spec (.of A)))
    [Finite ((Spec (.of A)).residueField y.1)] (base : GeometricPoint (Spec (.of A)))
    (t : finiteEtaleFiberFunctor (geometricPointAt _ y.1) ≅ finiteEtaleFiberFunctor base)
    (p₀ : (finiteEtaleFiberFunctor (geometricPointAt _ y.1)).obj (cover hc h2)) :
    Multiplicative.toAdd ((torsorCover hc h2).character (geometricPointAt _ y.1) p₀
      (frobeniusDataOfPath base y t).localElement) = kummerValue c y.1 :=
  (torsorCover hc h2).character_eq_of_smul _ p₀ _ p₀
    (smul_eq_of_arithmeticFrobenius y.1 _ (localElement_app_coe base y t) p₀)

end RH.KummerSheaf

end
