import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.GenPoly
import Vendor.Whole.Jan01.TwinEveryDegree.Majorant

/-!
# The local factors of `H_h` and their majorants

Lichtman, p. 2: "On `|z| ≤ √q`, each factor at `P ∤ h` is `1 + O_q(|P|^{−3/2})`." In coefficients, with `Q = |P|`, `d = deg P`,
`a = [P ∤ h]/(Q − 1)` and `E_P = Σ_{m ≤ N} Q^{−m} X^{dm}`, the local factor `L_P = (1 − aX^d) E_P` telescopes
(**`locPoly_expand`**) to `1 + Σ_{m < N} (Q^{−(m+1)} − aQ^{−m}) X^{d(m+1)} − aQ^{−N} X^{d(N+1)}`, whose coefficients are small; so
`locMaj` majorises it (**`maj_locPoly`**), and `aPoly · ePoly = Π_P L_P` (**`aPoly_mul_ePoly_eq`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `E_P = Σ_{m ≤ N} Q^{−m} X^{dm}`. -/
def ePart (N : ℕ) (P : F[X]) : ℝ[X] := ∑ m ∈ range (N + 1), C ((Qr P)⁻¹ ^ m) * X ^ (P.natDegree * m)

/-- The local factor `L_P = (1 − aX^d) E_P` of the truncated `H_h`. -/
def locPoly (N : ℕ) (h P : F[X]) : ℝ[X] := (1 - C (aCoef h P) * X ^ P.natDegree) * ePart N P

theorem aPoly_mul_ePoly_eq (N : ℕ) (h : F[X]) :
    aPoly F N h * ePoly F N = ∏ P ∈ primesUpTo F N, locPoly N h P := by
  rw [aPoly, ePoly, ← prod_mul_distrib]; rfl

/-- **The local factor telescopes**: `(1 − aX^d) E_P = 1 + Σ_{m < N} (Q^{−(m+1)} − aQ^{−m}) X^{d(m+1)} − aQ^{−N} X^{d(N+1)}`. -/
theorem locPoly_expand (N : ℕ) (h P : F[X]) :
    locPoly N h P = 1 + ∑ m ∈ range N, C ((Qr P)⁻¹ ^ (m + 1) - aCoef h P * (Qr P)⁻¹ ^ m) *
      X ^ (P.natDegree * (m + 1)) - C (aCoef h P * (Qr P)⁻¹ ^ N) * X ^ (P.natDegree * (N + 1)) := by
  have h1 : (∑ m ∈ range (N + 1), C ((Qr P)⁻¹ ^ m) * X ^ (P.natDegree * m) : ℝ[X]) =
      ∑ m ∈ range N, C ((Qr P)⁻¹ ^ (m + 1)) * X ^ (P.natDegree * (m + 1)) + 1 := by
    rw [sum_range_succ']
    simp
  have h2 : (C (aCoef h P) * X ^ P.natDegree * ∑ m ∈ range (N + 1), C ((Qr P)⁻¹ ^ m) * X ^ (P.natDegree * m) : ℝ[X]) =
      ∑ m ∈ range N, C (aCoef h P * (Qr P)⁻¹ ^ m) * X ^ (P.natDegree * (m + 1)) +
        C (aCoef h P * (Qr P)⁻¹ ^ N) * X ^ (P.natDegree * (N + 1)) := by
    rw [mul_sum, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun m _ => ?_
      rw [map_mul]; ring
    · rw [map_mul]; ring
  have h3 : (∑ m ∈ range N, C ((Qr P)⁻¹ ^ (m + 1) - aCoef h P * (Qr P)⁻¹ ^ m) * X ^ (P.natDegree * (m + 1)) : ℝ[X]) =
      ∑ m ∈ range N, C ((Qr P)⁻¹ ^ (m + 1)) * X ^ (P.natDegree * (m + 1)) -
        ∑ m ∈ range N, C (aCoef h P * (Qr P)⁻¹ ^ m) * X ^ (P.natDegree * (m + 1)) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun m _ => ?_; rw [map_sub, sub_mul]
  rw [locPoly, ePart, h3, sub_mul, one_mul, h2, h1]
  ring

open Classical in
/-- The majorant of the local factor. -/
def locMaj (N : ℕ) (h P : F[X]) : ℝ[X] :=
  if P ∣ h then ePart N P else
    1 + ∑ m ∈ range N, C |(Qr P)⁻¹ ^ (m + 1) - aCoef h P * (Qr P)⁻¹ ^ m| * X ^ (P.natDegree * (m + 1)) +
      C |aCoef h P * (Qr P)⁻¹ ^ N| * X ^ (P.natDegree * (N + 1))

theorem maj_ePart (N : ℕ) (P : F[X]) : Maj (ePart N P) (ePart N P) := by
  have := maj_sum (range (N + 1)) (fun m => C ((Qr P)⁻¹ ^ m) * X ^ (P.natDegree * m))
    (fun m => C |(Qr P)⁻¹ ^ m| * X ^ (P.natDegree * m)) (fun m _ => maj_C_mul_X_pow _ _)
  have habs : ∀ m : ℕ, |(Qr P)⁻¹ ^ m| = (Qr P)⁻¹ ^ m := fun m => abs_of_nonneg (by positivity)
  simpa only [ePart, habs] using this

/-- **`locMaj` majorises the local factor.** -/
theorem maj_locPoly (N : ℕ) (h P : F[X]) : Maj (locPoly N h P) (locMaj N h P) := by
  classical
  unfold locMaj
  split_ifs with hd
  · have e : locPoly N h P = ePart N P := by
      rw [locPoly, aCoef, if_pos hd]; simp
    rw [e]; exact maj_ePart N P
  · rw [locPoly_expand]
    exact maj_sub (maj_add maj_one (maj_sum _ _ _ fun m _ => maj_C_mul_X_pow _ _)) (maj_C_mul_X_pow _ _)

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.locPoly_expand
#print axioms RH.TwinEveryDegree.maj_locPoly
