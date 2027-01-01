import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.UFCount

/-!
# The generating polynomials of the main term

Lichtman, p. 2: `A_h(z) = (1 − z) H_h(z)`. In coefficients, over the primes of degree `≤ N` and in degrees `≤ N`:
* `aPoly N h = Π_{deg P ≤ N} (1 − [P ∤ h] X^{deg P}/(|P| − 1))` has coefficients `a_j(h)` (**`coeff_aPoly`**);
* `ePoly N = Π_{deg P ≤ N} Σ_{m ≤ N} X^{m deg P}/|P|^m` has coefficients `1` (**`coeff_ePoly`**: unique factorisation,
  `card_expVecs`), so it is `1/(1 − X)` in degrees `≤ N`;
* so `aPoly · ePoly` has coefficients `b_i(h) = Σ_{j ≤ i} a_j(h)` (**`coeff_aPoly_mul_ePoly`**), the coefficients of `H_h`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- `|P| = q^{deg P}` in `ℝ`. -/
abbrev Qr {F : Type} [Field F] [Fintype F] (P : F[X]) : ℝ := (Fintype.card F : ℝ) ^ P.natDegree

open Classical in
/-- The coefficient of `X^{deg P}` in the local factor of `A_h`: `1/(|P| − 1)` if `P ∤ h`, `0` if `P ∣ h`. -/
def aCoef {F : Type} [Field F] [Fintype F] (h P : F[X]) : ℝ := if P ∣ h then 0 else 1 / (Qr P - 1)

/-- `Π_{deg P ≤ N} (1 − [P ∤ h] X^{deg P}/(|P| − 1))`. -/
def aPoly (N : ℕ) (h : F[X]) : ℝ[X] := ∏ P ∈ primesUpTo F N, (1 - C (aCoef h P) * X ^ P.natDegree)

/-- `Π_{deg P ≤ N} Σ_{m ≤ N} X^{m deg P}/|P|^m`. -/
def ePoly (N : ℕ) : ℝ[X] := ∏ P ∈ primesUpTo F N, ∑ m ∈ range (N + 1), C ((Qr P)⁻¹ ^ m) * X ^ (P.natDegree * m)

variable {F}

theorem prod_C_mul_X_pow (T : Finset F[X]) (c : F[X] → ℝ) (d : F[X] → ℕ) :
    ∏ P ∈ T, (C (c P) * X ^ d P : ℝ[X]) = C (∏ P ∈ T, c P) * X ^ (∑ P ∈ T, d P) := by
  rw [prod_mul_distrib, map_prod, prod_pow_eq_pow_sum]

open Classical in
/-- **The coefficients of `aPoly` are the `a_j(h)`** in degrees `≤ N`. -/
theorem coeff_aPoly {j N : ℕ} (hjN : j ≤ N) (h : F[X]) : (aPoly F N h).coeff j = aSum F j h := by
  rw [aSum_eq_sum_subsets hjN h, aPoly]
  have hexp : (∏ P ∈ primesUpTo F N, (1 - C (aCoef h P) * X ^ P.natDegree : ℝ[X])) =
      ∑ T ∈ (primesUpTo F N).powerset, C (∏ P ∈ T, -aCoef h P) * X ^ (∑ P ∈ T, P.natDegree) := by
    have e : ∀ P : F[X], (1 - C (aCoef h P) * X ^ P.natDegree : ℝ[X]) =
        C (-aCoef h P) * X ^ P.natDegree + 1 := by
      intro P; rw [map_neg]; ring
    rw [prod_congr rfl fun P _ => e P, prod_add]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_const_one, mul_one, prod_C_mul_X_pow]
  rw [hexp, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases hdeg : ∑ P ∈ T, P.natDegree = j
  · rw [if_pos hdeg.symm, mul_one]
    by_cases hdvd : ∀ P ∈ T, ¬ P ∣ h
    · rw [if_pos ⟨hdeg, hdvd⟩]
      refine prod_congr rfl fun P hP => ?_
      rw [aCoef, if_neg (hdvd P hP)]; ring
    · rw [if_neg (fun hh => hdvd hh.2)]
      push Not at hdvd
      obtain ⟨P, hP, hPh⟩ := hdvd
      exact prod_eq_zero hP (by rw [aCoef, if_pos hPh, neg_zero])
  · rw [if_neg (fun e => hdeg e.symm), mul_zero, if_neg (fun hh => hdeg hh.1)]

/-- **The coefficients of `ePoly` are `1`** in degrees `≤ N`: `ePoly N = 1/(1 − X)` there (unique factorisation). -/
theorem coeff_ePoly {k N : ℕ} (hkN : k ≤ N) : (ePoly F N).coeff k = 1 := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [ePoly, ← Finset.prod_coe_sort (primesUpTo F N), Finset.prod_univ_sum]
  have hterm : ∀ m : PrimesUpTo F N → ℕ,
      (∏ P : PrimesUpTo F N, (C ((Qr P.1)⁻¹ ^ m P) * X ^ (P.1.natDegree * m P) : ℝ[X])) =
        C (((Fintype.card F : ℝ)⁻¹) ^ (∑ P : PrimesUpTo F N, m P * P.1.natDegree)) *
          X ^ (∑ P : PrimesUpTo F N, m P * P.1.natDegree) := by
    intro m
    rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
    have e1 : ∀ P : PrimesUpTo F N, (Qr P.1)⁻¹ ^ m P = ((Fintype.card F : ℝ)⁻¹) ^ (m P * P.1.natDegree) := by
      intro P; rw [Qr, ← inv_pow, ← pow_mul, mul_comm]
    rw [prod_congr rfl fun P _ => e1 P, prod_pow_eq_pow_sum,
      show (∑ P : PrimesUpTo F N, P.1.natDegree * m P) = ∑ P : PrimesUpTo F N, m P * P.1.natDegree from
        sum_congr rfl fun P _ => mul_comm _ _]
  rw [sum_congr rfl fun m _ => hterm m, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  have hval : ∀ m : PrimesUpTo F N → ℕ,
      ((Fintype.card F : ℝ)⁻¹ ^ (∑ P : PrimesUpTo F N, m P * P.1.natDegree)) *
        (if k = ∑ P : PrimesUpTo F N, m P * P.1.natDegree then 1 else 0) =
      if ∑ P : PrimesUpTo F N, m P * P.1.natDegree = k then ((Fintype.card F : ℝ)⁻¹) ^ k else 0 := by
    intro m
    by_cases hs : ∑ P : PrimesUpTo F N, m P * P.1.natDegree = k
    · rw [if_pos hs.symm, if_pos hs, hs, mul_one]
    · rw [if_neg (Ne.symm hs), if_neg hs, mul_zero]
  rw [sum_congr rfl fun m _ => hval m, ← sum_filter, sum_const]
  have hE : ((Fintype.piFinset fun _ : PrimesUpTo F N => range (N + 1)).filter
      fun m => ∑ P : PrimesUpTo F N, m P * P.1.natDegree = k) = expVecs F N k := rfl
  rw [hE, card_expVecs hkN, nsmul_eq_mul]
  push_cast
  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hq.ne')]

/-- **The coefficients of `aPoly · ePoly` are `b_i(h) = Σ_{j ≤ i} a_j(h)`** in degrees `≤ N`. -/
theorem coeff_aPoly_mul_ePoly {i N : ℕ} (hiN : i ≤ N) (h : F[X]) :
    (aPoly F N h * ePoly F N).coeff i = ∑ j ∈ range (i + 1), aSum F j h := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [coeff_aPoly (by omega) h, coeff_ePoly (by omega), mul_one]

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.coeff_aPoly
#print axioms RH.TwinEveryDegree.coeff_ePoly
#print axioms RH.TwinEveryDegree.coeff_aPoly_mul_ePoly
