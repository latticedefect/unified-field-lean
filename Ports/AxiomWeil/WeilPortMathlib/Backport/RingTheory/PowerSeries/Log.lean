-- PORT: declarations of Mathlib 16edf57 `Mathlib.RingTheory.PowerSeries.Log` that our pin (0df444a) lacks, copied with their proofs.
module

public import Mathlib.RingTheory.PowerSeries.Log
public import WeilPortMathlib.Backport.RingTheory.PowerSeries.WellKnown
public import WeilPortMathlib.Backport.RingTheory.PowerSeries.Substitution
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.RingTheory.Valuation.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility

@[expose] public section

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

-- PORT: 16edf57 (copied); our pin's `deriv_log` states the coefficients as `algebraMap ℚ A ((-1) ^ n)`. 16edf57's
-- deprecated alias `deriv_log` of this is left out: our pin's theorem holds that name.
/-- The derivative of `log(1+X)` is the geometric series `1 - X + X² - X³ + ⋯ = 1/(1+X)`. -/
theorem derivative_log : d⁄dX A (log A) = mk fun n ↦ (-1 : A) ^ n := by
  ext n
  have : (n + 1) = algebraMap ℚ A (n + 1) := by simp
  rw [coeff_derivative, coeff_log, coeff_mk]
  grind

-- PORT: 16edf57 (copied)
/-- The derivative of `log(1+X)` is the inverse of `1 + X`. -/
theorem derivative_log_mul_one_add_X : d⁄dX A (log A) * (1 + X) = 1 := by
  rw [derivative_log, mk_neg_one_pow_mul_one_add_eq_one]

/-! ## Log and exp as inverses -/

-- PORT: 16edf57 (copied)
omit [Algebra ℚ A] in
theorem eq_of_derivative_mul_one_add_X_eq_self [IsAddTorsionFree A]
    {g : A⟦X⟧} (hderiv : d⁄dX A g * (1 + X) = g) :
    g = constantCoeff g • (1 + X) := by
  have : Invertible (1 + X : A⟦X⟧) := (isUnit_iff_constantCoeff.mpr (by simp)).invertible
  have hcu : constantCoeff (⅟(1 + X) : A⟦X⟧) = 1 := by
    have h := congrArg (constantCoeff (R := A)) (mul_invOf_self (1 + X : A⟦X⟧))
    rw [map_mul] at h
    simpa using h
  have hg : g * ⅟(1 + X) = d⁄dX A g := by
    conv_lhs => rw [← hderiv]
    rw [mul_assoc, mul_invOf_self, mul_one]
  have key : g * ⅟(1 + X) = C (constantCoeff g) := by
    refine derivative.ext ?_ ?_
    · simp only [Derivation.leibniz, derivative_invOf, map_add, derivative_one, derivative_X,
        zero_add, derivative_C, mul_one, smul_eq_mul, ← hg]
      ring
    · simp [hcu]
  rw [smul_eq_C_mul, ← key, mul_assoc, invOf_mul_self, mul_one]

-- PORT: 16edf57 (copied)
variable (A) in
theorem subst_exp_log : (exp A).subst (log A) = 1 + X := by
  have : IsAddTorsionFree A := IsAddTorsionFree.of_module_rat A
  have hderiv : d⁄dX A ((exp A).subst (log A)) * (1 + X) = (exp A).subst (log A) := by
    rw [derivative_subst (hg := HasSubst.log), derivative_exp, mul_assoc,
      derivative_log_mul_one_add_X, mul_one]
  have hconst : constantCoeff ((exp A).subst (log A)) = 1 := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero constantCoeff_log,
      constantCoeff_exp, map_one]
  have h := eq_of_derivative_mul_one_add_X_eq_self hderiv
  rwa [hconst, one_smul] at h

-- PORT: 16edf57 (copied)
variable (A) in
theorem subst_log_exp_sub_one : (log A).subst (exp A - 1) = X := by
  apply subst_eq_X_of_subst_eq_X (P := exp A - 1)
  · simp [constantCoeff_exp]
  · simp [coeff_exp]
  · exact HasSubst.log
  · rw [subst_sub HasSubst.log, subst_exp_log A, ← coe_substAlgHom HasSubst.log (R := A), map_one]
    ring

-- PORT: 16edf57 (copied)
variable (A) in
@[simp]
theorem logOf_exp : logOf (exp A) = X :=
  subst_log_exp_sub_one A

end PowerSeries
