import Vendor.Whole.Jan02.KummerSheaf.Algebra
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCharacter
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# The quadratic Kummer cover is a `ℤ/2`-torsor

Tom, 2027-01-02: "Finish (II) first".

For `2` and `c` units of `A`, `Spec A[T]/(T² − c) → Spec A` is a finite étale cover on which `ℤ/2` acts by `T ↦ ±T`, simply
transitively on every geometric fibre: the two square roots of `c(s̄) ≠ 0` differ by a sign, and `1 ≠ −1` as `2` is invertible. The
template is the port's Artin–Schreier cover (`Stacks.ArtinSchreier.torsorCover`).

## Main definitions

* `RH.KummerSheaf.cover`, `RH.KummerSheaf.coverNegate`, `RH.KummerSheaf.torsorCover`.

## Main results

* `RH.KummerSheaf.existsUnique_map_coverNegate`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

universe u

namespace RH.KummerSheaf

variable {A : Type u} [CommRing A] {c : A} (hc : IsUnit c) (h2 : IsUnit (2 : A))

variable (c) in
/-- The structure morphism `Spec A[T]/(T² − c) → Spec A`. -/
abbrev coverHom : Spec (.of (Ring c)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Ring c)))

instance isFinite_coverHom : IsFinite (coverHom c) := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 inferInstance

include hc h2 in
theorem etale_coverHom : Etale (coverHom c) := by
  have := etale_ring hc h2
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.2 inferInstance

/-- **The quadratic Kummer cover** `y² = c` of `Spec A`, a finite étale cover. -/
def cover : FiniteEtaleOver (Spec (.of A)) :=
  haveI := etale_coverHom hc h2
  MorphismProperty.Over.mk ⊤ (coverHom c) ⟨inferInstance, inferInstance⟩

/-- `T ↦ (−1)^a T` as an automorphism of the cover over `Spec A`. -/
def coverNegate (a : ZMod 2) : cover hc h2 ⟶ cover hc h2 :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (negate c a).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact (negate c a).commutes x)

theorem coverNegate_zero : coverNegate hc h2 0 = 𝟙 _ := by
  ext : 1
  show Spec.map _ = 𝟙 _
  rw [negate_zero]
  exact Spec.map_id _

theorem coverNegate_add (a b : ZMod 2) :
    coverNegate hc h2 (a + b) = coverNegate hc h2 a ≫ coverNegate hc h2 b := by
  ext : 1
  show Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, negate_add]
  rfl

/-! ### The cover is a `ℤ/2`-torsor -/

variable {hc h2}

/-- The ring homomorphism `A[T]/(T² − c) → Ω` of a point of a geometric fibre. -/
def fiberRingHom {s : GeometricPoint (Spec (.of A))} (p : (finiteEtaleFiberFunctor s).obj (cover hc h2)) :
    CommRingCat.of (Ring c) ⟶ .of s.residueField :=
  Spec.preimage p.1

theorem spec_map_fiberRingHom {s : GeometricPoint (Spec (.of A))} (p : (finiteEtaleFiberFunctor s).obj (cover hc h2)) :
    Spec.map (fiberRingHom p) = p.1 :=
  Spec.map_preimage _

/-- Points of a geometric fibre are determined by their ring homomorphisms. -/
theorem fiber_ext {s : GeometricPoint (Spec (.of A))} {p q : (finiteEtaleFiberFunctor s).obj (cover hc h2)}
    (h : fiberRingHom p = fiberRingHom q) : p = q := by
  apply Subtype.ext
  rw [← spec_map_fiberRingHom p, ← spec_map_fiberRingHom q, h]

/-- All points of a geometric fibre induce the same homomorphism on `A`. -/
theorem fiberRingHom_algebraMap {s : GeometricPoint (Spec (.of A))} (p q : (finiteEtaleFiberFunctor s).obj (cover hc h2))
    (x : A) :
    (fiberRingHom p).hom (algebraMap A (Ring c) x) = (fiberRingHom q).hom (algebraMap A (Ring c) x) := by
  have h : CommRingCat.ofHom (algebraMap A (Ring c)) ≫ fiberRingHom p =
      CommRingCat.ofHom (algebraMap A (Ring c)) ≫ fiberRingHom q := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, spec_map_fiberRingHom, spec_map_fiberRingHom]
    exact p.2.trans q.2.symm
  exact congrArg (fun f => f.hom x) h

theorem fiberRingHom_map_coverNegate {s : GeometricPoint (Spec (.of A))} (a : ZMod 2)
    (p : (finiteEtaleFiberFunctor s).obj (cover hc h2)) :
    fiberRingHom ((finiteEtaleFiberFunctor s).map (coverNegate hc h2 a) p) =
      CommRingCat.ofHom (negate c a).toRingHom ≫ fiberRingHom p := by
  apply Spec.map_injective
  rw [spec_map_fiberRingHom, Spec.map_comp, spec_map_fiberRingHom]
  rfl

/-- The value of the fibre point at the root `T`. -/
abbrev fiberRoot {s : GeometricPoint (Spec (.of A))} (p : (finiteEtaleFiberFunctor s).obj (cover hc h2)) :
    s.residueField :=
  (fiberRingHom p).hom (AdjoinRoot.root (poly c))

theorem fiberRoot_sq {s : GeometricPoint (Spec (.of A))} (p : (finiteEtaleFiberFunctor s).obj (cover hc h2)) :
    fiberRoot p ^ 2 = (fiberRingHom p).hom (algebraMap A (Ring c) c) := by
  rw [fiberRoot, ← map_pow, root_sq]

theorem fiberRingHom_sign {s : GeometricPoint (Spec (.of A))} (p : (finiteEtaleFiberFunctor s).obj (cover hc h2))
    (a : ZMod 2) : (fiberRingHom p).hom (algebraMap A (Ring c) (sign a)) = (-1) ^ a.val := by
  rw [sign, map_pow, map_pow, map_neg, map_neg, map_one, map_one]

theorem fiberRoot_map_coverNegate {s : GeometricPoint (Spec (.of A))} (a : ZMod 2)
    (p : (finiteEtaleFiberFunctor s).obj (cover hc h2)) :
    fiberRoot ((finiteEtaleFiberFunctor s).map (coverNegate hc h2 a) p) = (-1) ^ a.val * fiberRoot p := by
  rw [fiberRoot, fiberRingHom_map_coverNegate]
  show (fiberRingHom p).hom (negate c a (AdjoinRoot.root (poly c))) = _
  rw [negate_root, map_mul, fiberRingHom_sign]

/-- A fibre point is determined by its root. -/
theorem fiber_ext_root {s : GeometricPoint (Spec (.of A))} {p q : (finiteEtaleFiberFunctor s).obj (cover hc h2)}
    (h : fiberRoot p = fiberRoot q) : p = q := by
  apply fiber_ext
  apply CommRingCat.hom_ext
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · ext x
    exact fiberRingHom_algebraMap p q x
  · exact h

include hc in
theorem fiberRoot_ne_zero {s : GeometricPoint (Spec (.of A))} (p : (finiteEtaleFiberFunctor s).obj (cover hc h2)) :
    fiberRoot p ≠ 0 := by
  intro h0
  have hu : IsUnit ((fiberRingHom p).hom (algebraMap A (Ring c) c)) := (hc.map _).map _
  rw [← fiberRoot_sq, h0, zero_pow two_ne_zero] at hu
  exact not_isUnit_zero hu

include h2 in
theorem two_ne_zero_fiber {s : GeometricPoint (Spec (.of A))} (p : (finiteEtaleFiberFunctor s).obj (cover hc h2)) :
    (2 : s.residueField) ≠ 0 := by
  have hu : IsUnit ((fiberRingHom p).hom (algebraMap A (Ring c) 2)) := (h2.map _).map _
  rw [map_ofNat, map_ofNat] at hu
  exact hu.ne_zero

/-- **The quadratic Kummer cover is a `ℤ/2`-torsor**: the two square roots of `c(s̄)` differ by a sign, and the signs are distinct. -/
theorem existsUnique_map_coverNegate (s : GeometricPoint (Spec (.of A)))
    (p q : (finiteEtaleFiberFunctor s).obj (cover hc h2)) :
    ∃! a : ZMod 2, (finiteEtaleFiberFunctor s).map (coverNegate hc h2 a) p = q := by
  have hp0 := fiberRoot_ne_zero (h2 := h2) p
  have h20 := two_ne_zero_fiber (hc := hc) p
  have hsq : fiberRoot q ^ 2 = fiberRoot p ^ 2 := by
    rw [fiberRoot_sq, fiberRoot_sq, fiberRingHom_algebraMap q p]
  have hpm : fiberRoot q = fiberRoot p ∨ fiberRoot q = -fiberRoot p := sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hne : (1 : s.residueField) ≠ -1 := by
    intro h
    apply h20
    linear_combination h
  rcases hpm with h | h
  · refine ⟨0, fiber_ext_root ?_, fun b hb => ?_⟩
    · rw [fiberRoot_map_coverNegate, hval0, pow_zero, one_mul, h]
    · have e := congrArg fiberRoot hb
      rw [fiberRoot_map_coverNegate, h] at e
      have e' : ((-1 : s.residueField) ^ b.val) = 1 := by
        have := mul_right_cancel₀ hp0 (e.trans (one_mul _).symm)
        exact this
      fin_cases b
      · rfl
      · change (-1 : s.residueField) ^ 1 = 1 at e'
        rw [pow_one] at e'
        exact absurd e'.symm hne
  · refine ⟨1, fiber_ext_root ?_, fun b hb => ?_⟩
    · rw [fiberRoot_map_coverNegate, hval1, pow_one, h, neg_one_mul]
    · have e := congrArg fiberRoot hb
      rw [fiberRoot_map_coverNegate, h] at e
      have e' : ((-1 : s.residueField) ^ b.val) = -1 := by
        have := mul_right_cancel₀ hp0 (e.trans (neg_one_mul _).symm)
        exact this
      fin_cases b
      · change (-1 : s.residueField) ^ 0 = -1 at e'
        rw [pow_zero] at e'
        exact absurd e' hne
      · rfl

variable (hc h2) in
/-- **The quadratic Kummer cover as a torsor cover** with group `ℤ/2`. -/
def torsorCover [ConnectedSpace (Spec (.of A))] : TorsorCover (Spec (.of A)) (ZMod 2) where
  cover := cover hc h2
  τ := coverNegate hc h2
  τ_zero := coverNegate_zero hc h2
  τ_add := coverNegate_add hc h2
  existsUnique := existsUnique_map_coverNegate

end RH.KummerSheaf

end
