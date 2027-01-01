import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.FiniteDet
import Vendor.Whole.Dec31.ThesisCh4.Cascade
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.3.8, §5.5.5: prime flip-orbits and the dynamical zeta of the isogeny network

Work list items 139, 226 (the 167 and 197 parts).

**What the chapter says.** `B₂(p)` is a nonnegative integer matrix, so its closed walks are the periodic points of a
subshift of finite type, and the Bowen–Lanford (Artin–Mazur) zeta `1/det(I − uB) = Π_d (1 − u^d)^{−π_d}` counts the prime
directed flip-orbits `π_d` of length `d`; equivalently `σ_k = tr B^k = Σ_{d|k} d π_d`.

**What is proved here, and why it is the same statement.** Define `N_d = Σ_{e|d} μ(d/e) σ_e` (Möbius inversion of the traces).
Then `σ_n = Σ_{d|n} N_d` for every `n` (`walks_are_orbit_sums`, Mathlib's Möbius inversion), and at 167 `N_d = d π_d` with
`π_d = 4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881` for `d ≤ 12` (`prime_orbits_167`): nonnegative integers,
as a count of prime orbits must be; at 197, `π_d = 1, 26, 4, 55, 30` (`prime_orbits_197`). With the tree's
`RH.GravityLaw.ClassicalLimit.det_one_sub_eq_exp` (`det(1 − zM) = exp(−Σ zⁿ tr Mⁿ/n)`), the determinant is the exponential of
the orbit sums (`det_as_orbits`): `det(1 − zB) = exp(−Σ_n zⁿ (Σ_{d|n} N_d)/n)`, which is the logarithm of the Euler product
`Π_d (1 − z^d)^{π_d}` term by term. That the `π_d` count prime orbits, for every `d`, is the combinatorial half of Bowen–Lanford,
not proved here.

**In the tree before this file.** `det_one_sub_eq_exp` (`Dec24/GravityLaw/ClassicalLimit/FiniteDet`); the traces
`RH.Thesis.Framework.Brandt.b167_*_trace`. No dynamical zeta or prime-orbit count of the isogeny network (searched the vocabulary
for zeta, dynamical, periodic, necklace; the index for Artin–Mazur, Bowen, necklace, primitive orbits).
-/

namespace RH.ThesisCh5.FlipOrbits

open ArithmeticFunction
open RH.Thesis.Framework.Brandt (B167)

/-- Closed walks of length `n`: `σ_n = tr B^n`. -/
def walks {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (n : ℕ) : ℤ := (B ^ n).trace

/-- The Möbius inversion of the walks: `N_d = Σ_{e|d} μ(d/e) σ_e`, which is `d π_d`. -/
def orbitWeight {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (d : ℕ) : ℤ :=
  ∑ x ∈ d.divisorsAntidiagonal, (moebius x.1 : ℤ) * walks B x.2

/-- **`σ_n = Σ_{d|n} N_d`** for every `n > 0` and every integer matrix. -/
theorem walks_are_orbit_sums {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) :
    ∀ n > 0, ∑ d ∈ n.divisors, orbitWeight B d = walks B n := by
  rw [sum_eq_iff_sum_smul_moebius_eq]
  intro n _
  simp [orbitWeight, smul_eq_mul]

/-- **The prime flip-orbits at 167** for `d ≤ 12`: `N_d = d π_d` with the chapter's `π_d`. -/
theorem prime_orbits_167 :
    orbitWeight B167 1 = 1 * 4 ∧ orbitWeight B167 2 = 2 * 23 ∧ orbitWeight B167 3 = 3 * 10 ∧
    orbitWeight B167 4 = 4 * 57 ∧ orbitWeight B167 5 = 5 * 56 ∧ orbitWeight B167 6 = 6 * 294 ∧
    orbitWeight B167 7 = 7 * 348 ∧ orbitWeight B167 8 = 8 * 1633 ∧ orbitWeight B167 9 = 9 * 2380 ∧
    orbitWeight B167 10 = 10 * 10138 ∧ orbitWeight B167 11 = 11 * 17319 ∧ orbitWeight B167 12 = 12 * 66881 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

open RH.FillM8 in
/-- **The prime flip-orbits at 197** for `d ≤ 5`: `π_d = 1, 26, 4, 55, 30`. -/
theorem prime_orbits_197 :
    orbitWeight (RH.ThesisCh4.Cascade.Bm c197) 1 = 1 ∧ orbitWeight (RH.ThesisCh4.Cascade.Bm c197) 2 = 2 * 26 ∧
    orbitWeight (RH.ThesisCh4.Cascade.Bm c197) 3 = 3 * 4 ∧ orbitWeight (RH.ThesisCh4.Cascade.Bm c197) 4 = 4 * 55 ∧
    orbitWeight (RH.ThesisCh4.Cascade.Bm c197) 5 = 5 * 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **The determinant as a sum over orbits**: with the tree's `det_one_sub_eq_exp`,
`det(1 − zB₂(167)) = exp(−Σ_n z^{n+1} (Σ_{d|n+1} N_d)/(n+1))` for `‖z‖‖B‖ < 1`. -/
theorem det_as_orbits {z : ℂ} (hz : ‖z‖ * ‖B167.map (Int.cast : ℤ → ℂ)‖ < 1) :
    (1 - z • B167.map (Int.cast : ℤ → ℂ)).det =
      Complex.exp (-∑' n : ℕ, z ^ (n + 1) * (∑ d ∈ (n + 1).divisors, (orbitWeight B167 d : ℂ)) / (n + 1)) := by
  rw [RH.GravityLaw.ClassicalLimit.det_one_sub_eq_exp _ hz]
  congr 2
  refine tsum_congr fun n => ?_
  have h := walks_are_orbit_sums B167 (n + 1) (Nat.succ_pos n)
  have ht : ((B167.map (Int.cast : ℤ → ℂ)) ^ (n + 1)).trace = (walks B167 (n + 1) : ℂ) := by
    have e : B167.map (Int.cast : ℤ → ℂ) = B167.map (Int.castRingHom ℂ) := rfl
    rw [e, ← Matrix.map_pow]
    simp [walks, Matrix.trace]
  rw [ht, ← h]; push_cast; ring

end RH.ThesisCh5.FlipOrbits
