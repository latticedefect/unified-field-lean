import Vendor.Whole.Jan02.KummerSheaf.Frobenius
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Sheaf

/-!
# The quadratic Kummer sheaf `ℒ_c` and its Frobenius traces

Tom, 2027-01-02: "Finish (II) first".

For `2` and `c` units of `A`, with `Spec A` connected: the character `χ : π₁(Spec A, x̄) → ℤ/2` of the Kummer cover `y² = c`, composed
with the sign `ℤ/2 → GL₁(ℚ₂)`, is a continuous representation `ρ_c` (it factors through the discrete `ℤ/2`). Its sheaf
`ℒ_c = LAdicSheaf.representationSheaf ρ_c` is the quadratic Kummer sheaf, the sheaf to which the port's trace formula
(`LAdicSheaf.traceFormula`, 03V2) and Weil II (`LAdicSheaf.weightBound`, 03VH) apply. **The geometric Frobenius at a closed point `y`
has trace `±1` on the stalk, the quadratic character of `c(y)` in `κ(y)`** (`trace_stalkFrobenius_kummerSheaf`): the port's
`trace_rationalStalkFrobenius_representationSheaf_pow` and `character_localElement`.

## Main definitions

* `RH.KummerSheaf.signGL`, `RH.KummerSheaf.kummerRep`, `RH.KummerSheaf.kummerSheaf`.

## Main results

* `RH.KummerSheaf.continuous_kummerRep`, `RH.KummerSheaf.trace_stalkFrobenius_kummerSheaf`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius

universe u

namespace RH.KummerSheaf

/-- The sign `ℤ/2 → GL₁(ℚ₂)`, `a ↦ (−1)^a`. -/
def signGL : Multiplicative (ZMod 2) →* GL (Fin 1) ℚ_[2] where
  toFun a := (-1) ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    have key : ∀ n : ℕ, ((-1 : GL (Fin 1) ℚ_[2])) ^ (n % 2) = (-1) ^ n := fun n => by
      conv_rhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    simp only [toAdd_mul]
    rw [ZMod.val_add, key, pow_add]

theorem trace_signGL (a : Multiplicative (ZMod 2)) :
    ((signGL a : GL (Fin 1) ℚ_[2]) : Matrix (Fin 1) (Fin 1) ℚ_[2]).trace = (-1) ^ (Multiplicative.toAdd a).val := by
  show (((-1 : GL (Fin 1) ℚ_[2]) ^ (Multiplicative.toAdd a).val : GL (Fin 1) ℚ_[2]) :
    Matrix (Fin 1) (Fin 1) ℚ_[2]).trace = _
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Matrix.trace_fin_one]
  generalize (Multiplicative.toAdd a).val = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]; simp

variable {A : Type u} [CommRing A] {c : A} (hc : IsUnit c) (h2 : IsUnit (2 : A)) [ConnectedSpace (Spec (.of A))]

/-- **The Kummer representation** `ρ_c = sign ∘ χ : π₁(Spec A, x̄) → GL₁(ℚ₂)`, `χ` the character of the cover `y² = c` read at `p₀`. -/
def kummerRep (x : GeometricPoint (Spec (.of A))) (p₀ : (finiteEtaleFiberFunctor x).obj (cover hc h2)) :
    EtaleFundamentalGroup (Spec (.of A)) x →* GL (Fin 1) ℚ_[2] :=
  signGL.comp ((torsorCover hc h2).character x p₀)

/-- `ρ_c` is continuous: it factors through the character of the cover, continuous for the discrete topology on `ℤ/2`. -/
theorem continuous_kummerRep (x : GeometricPoint (Spec (.of A))) (p₀ : (finiteEtaleFiberFunctor x).obj (cover hc h2)) :
    Continuous (kummerRep hc h2 x p₀) := by
  let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun m : Multiplicative (ZMod 2) => signGL m)).comp
    ((torsorCover hc h2).continuous_character x p₀)

/-- The character of the Kummer cover at the geometric Frobenius element at `y` is the quadratic character of `c(y)`. -/
theorem toAdd_character_geometricFrobenius {k : Type u} [Field k] [Finite k] (f : Spec (.of A) ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : GeometricPoint (Spec (.of A))) (p₀ : (finiteEtaleFiberFunctor x).obj (cover hc h2))
    (y : closedPoints (Spec (.of A))) :
    Multiplicative.toAdd ((torsorCover hc h2).character x p₀ (geometricFrobeniusFamily f x y)) = kummerValue c y.1 := by
  have := finite_residueField f y.1 y.2
  set t := (nonempty_finiteEtaleFiberFunctorIso (Spec (.of A)) (geometricPointAt _ y.1) x).some
  set q₀ : (finiteEtaleFiberFunctor (geometricPointAt _ y.1)).obj (cover hc h2) := (t.inv.app (cover hc h2)).hom p₀
  have h1 := (torsorCover hc h2).character_etaleFundamentalGroupMulEquiv t q₀ p₀ (frobeniusDataOfPath x y t).localElement
  have h2' := character_localElement (hc := hc) (h2 := h2) y x t q₀
  show Multiplicative.toAdd ((torsorCover hc h2).character x p₀ (frobeniusDataOfPath x y t).element⁻¹) = _
  rw [map_inv, toAdd_inv, ZMod.neg_eq_self_mod_two]
  show Multiplicative.toAdd ((torsorCover hc h2).character x p₀
    (etaleFundamentalGroupMulEquiv t (frobeniusDataOfPath x y t).localElement)) = _
  rw [h1, h2']

variable (B : BigEtaleSite.{u}) (hX : schemeSizeBelow B.cutoff (Spec (.of A)))
  [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (2 ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (2 ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B (Stacks.ArtinSchreier.specObject A B hX).1
    (Stacks.ArtinSchreier.specObject A B hX).2) (ModuleCat.{u + 1} (ZMod (2 ^ (n + 1))))]
  [IsNoetherian (Spec (.of A))]

/-- **The quadratic Kummer sheaf** `ℒ_c` on `Spec A`, the `ℚ₂`-sheaf of `ρ_c`. -/
def kummerSheaf (x : GeometricPoint (Spec (.of A))) (p₀ : (finiteEtaleFiberFunctor x).obj (cover hc h2)) :
    AlgebraicGeometry.SmallEtale.LAdicSheaf.{u, u + 1} B (Stacks.ArtinSchreier.specObject A B hX) 2 :=
  LAdicSheaf.representationSheaf B (Stacks.ArtinSchreier.specObject A B hX) x (kummerRep hc h2 x p₀)
    (continuous_kummerRep hc h2 x p₀)

/-- **The geometric Frobenius at a closed point `y` acts on the stalk of `ℒ_c` with trace the quadratic character of `c(y)`**:
`Tr(π_y^* | (ℒ_c)_ȳ) = (−1)^{kummerValue c y}`, `+1` when `c(y)` is a square in `κ(y)`, `−1` otherwise. -/
theorem trace_stalkFrobenius_kummerSheaf {k : Type u} [Field k] [Finite k] (f : Spec (.of A) ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (x : GeometricPoint (Spec (.of A))) (p₀ : (finiteEtaleFiberFunctor x).obj (cover hc h2))
    (y : closedPoints (Spec (.of A))) :
    LinearMap.trace ℚ_[2] _
        (LAdicSheaf.rationalStalkFrobenius B (Stacks.ArtinSchreier.specObject A B hX) 2 (kummerSheaf hc h2 B hX x p₀) y.1
          (finite_residueField f y.1 y.2)) =
      (-1) ^ (kummerValue c y.1).val := by
  have h := trace_rationalStalkFrobenius_representationSheaf_pow B (Stacks.ArtinSchreier.specObject A B hX) x
    (k := k) f (kummerRep hc h2 x p₀) (continuous_kummerRep hc h2 x p₀) y 1
  rw [pow_one, pow_one] at h
  rw [kummerSheaf, h, kummerRep, MonoidHom.comp_apply, trace_signGL, toAdd_character_geometricFrobenius hc h2 f x p₀ y]

end RH.KummerSheaf

end

#print axioms RH.KummerSheaf.trace_stalkFrobenius_kummerSheaf
