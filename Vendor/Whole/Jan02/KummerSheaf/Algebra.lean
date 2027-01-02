import Mathlib

/-!
# The quadratic Kummer algebra

Tom, 2027-01-02: "Finish (II) first".

For a commutative ring `A` with `2` and `c` units, the Kummer algebra `A[T]/(T² − c)` is finite (the polynomial is monic) and étale
(`2T · T/(2c) − (T² − c)/c = 1`), and `ℤ/2` acts on it by `T ↦ ±T`. This is the algebra of the quadratic Kummer cover, the double cover
`y² = c` whose character is the quadratic character of `c`; the template is the port's Artin–Schreier algebra
(`Stacks.ArtinSchreier.Ring`, `Stacks.ArtinSchreier.translate`).

## Main definitions

* `RH.KummerSheaf.Ring`, `RH.KummerSheaf.sign`, `RH.KummerSheaf.negate`.

## Main results

* `RH.KummerSheaf.etale_ring`, `RH.KummerSheaf.finite_ring`.
* `RH.KummerSheaf.negate_zero`, `RH.KummerSheaf.negate_add`: `ℤ/2` acts.
-/

set_option autoImplicit false

noncomputable section

open Polynomial

namespace RH.KummerSheaf

variable {A : Type*} [CommRing A] (c : A)

/-- The Kummer polynomial `T² − c`. -/
def poly : A[X] := X ^ 2 - C c

theorem monic_poly : (poly c).Monic := monic_X_pow_sub_C c (by norm_num)

theorem derivative_poly : derivative (poly c) = C 2 * X := by
  rw [poly, derivative_sub, derivative_X_pow, derivative_C, sub_zero]
  norm_num

/-- The Kummer algebra `A[T]/(T² − c)`. -/
abbrev Ring := AdjoinRoot (poly c)

variable {c}

/-- `T² − c` with the unit `1` is a standard étale pair when `2` and `c` are units. -/
def standardEtalePair (hc : IsUnit c) (h2 : IsUnit (2 : A)) : StandardEtalePair A where
  f := poly c
  monic_f := monic_poly c
  g := 1
  cond := by
    refine ⟨C (↑h2.unit⁻¹ : A) * C (↑hc.unit⁻¹ : A) * X, -C (↑hc.unit⁻¹ : A), 0, ?_⟩
    have e1 : C (2 : A) * C (↑h2.unit⁻¹ : A) = 1 := by rw [← map_mul, h2.mul_val_inv, map_one]
    have e2 : C c * C (↑hc.unit⁻¹ : A) = 1 := by rw [← map_mul, hc.mul_val_inv, map_one]
    rw [derivative_poly, poly, pow_zero]
    linear_combination (C (↑hc.unit⁻¹ : A) * X ^ 2) * e1 + e2

/-- The Kummer algebra is the standard étale algebra of `standardEtalePair`. -/
def ringEquiv (hc : IsUnit c) (h2 : IsUnit (2 : A)) : (standardEtalePair hc h2).Ring ≃ₐ[A] Ring c :=
  (standardEtalePair hc h2).equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnits (Ring c) (Submonoid.powers (AdjoinRoot.mk (poly c) (1 : A[X])))
      (S := Localization.Away (AdjoinRoot.mk (poly c) (1 : A[X]))) (by
        rintro _ ⟨n, rfl⟩
        change IsUnit ((AdjoinRoot.mk (poly c) (1 : A[X])) ^ n)
        rw [map_one, one_pow]
        exact isUnit_one)).symm.restrictScalars A)

/-- **The Kummer algebra is étale** when `2` and `c` are units. -/
theorem etale_ring (hc : IsUnit c) (h2 : IsUnit (2 : A)) : Algebra.Etale A (Ring c) :=
  haveI := Algebra.IsStandardEtale.of_equiv (ringEquiv hc h2)
  inferInstance

variable (c) in
/-- **The Kummer algebra is finite**, `T² − c` being monic. -/
instance finite_ring : Module.Finite A (Ring c) :=
  (AdjoinRoot.powerBasis' (monic_poly c)).finite

/-! ### The action of `ℤ/2` by `T ↦ ±T` -/

/-- The sign `(−1)^a` of `a ∈ ℤ/2`. -/
def sign (a : ZMod 2) : A := (-1) ^ a.val

theorem sign_zero : sign (0 : ZMod 2) = (1 : A) := by simp [sign]

theorem sign_add (a b : ZMod 2) : sign (a + b) = (sign a * sign b : A) := by
  rw [sign, sign, sign, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem sign_sq (a : ZMod 2) : (sign a : A) ^ 2 = 1 := by
  rw [sign, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

variable (c) in
/-- The root `T` of `T² − c` satisfies `T² = c`. -/
theorem root_sq : (AdjoinRoot.root (poly c)) ^ 2 = algebraMap A (Ring c) c := by
  have h := AdjoinRoot.eval₂_root (poly c)
  rw [poly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

variable (c) in
/-- **`T ↦ (−1)^a T`**, an `A`-algebra automorphism of the Kummer algebra. -/
def negate (a : ZMod 2) : Ring c →ₐ[A] Ring c :=
  AdjoinRoot.liftAlgHom (poly c) (Algebra.ofId A (Ring c))
    (algebraMap A (Ring c) (sign a) * AdjoinRoot.root (poly c)) (by
      change eval₂ _ _ (X ^ 2 - C c) = 0
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, ← map_pow, sign_sq, map_one, one_mul, root_sq]
      exact sub_self _)

variable (c) in
@[simp]
theorem negate_root (a : ZMod 2) :
    negate c a (AdjoinRoot.root (poly c)) = algebraMap A (Ring c) (sign a) * AdjoinRoot.root (poly c) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

variable (c) in
theorem negate_zero : negate c 0 = AlgHom.id A (Ring c) := by
  apply AdjoinRoot.algHom_ext
  rw [negate_root, sign_zero, map_one, one_mul, AlgHom.id_apply]

variable (c) in
theorem negate_add (a b : ZMod 2) : negate c (a + b) = (negate c a).comp (negate c b) := by
  apply AdjoinRoot.algHom_ext
  rw [negate_root, AlgHom.comp_apply, negate_root, map_mul, AlgHom.commutes, negate_root, sign_add, map_mul]
  ring

end RH.KummerSheaf

end
