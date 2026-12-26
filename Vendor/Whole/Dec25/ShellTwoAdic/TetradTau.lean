import Mathlib
import Vendor.Whole.Dec25.ShellTwoAdic.Tower

/-!
# `τ(m)` is a count of tetrad vectors: `τ(m) = coeff_{4m}[E⁴ O′⁴ (E⁴ − 16 O′⁴)⁴]`

Tom, 2026-12-25: "prove the shell counts 2-adic route too" (the pair of codes, step 1 of the plan). Two Type II codes of
length 24 have theta series `Θ_Λ + r(1) Δ` (`RH.PlaneJoins.rA_twentyfour`), so the difference of their shells is
`(r(1) − r′(1)) τ(m)`. For `E8³` (`RH.CodeLadder.hamPow 3`, 720 roots, weights `1, 42, 591, 2828, 591, 42, 1` at
`0, 4, …, 24`, `RH.CodeLadder.ham3_wcount`) and the Golay code (`golayLeech`, 48 roots, `RH.LeechLattice.golayLeech_wcount`)
the weight enumerators differ by `42 x⁴y⁴(x⁴ − y⁴)⁴` (`wEnum_ham3_sub_golay`), the Gleason form of `Δ`. With
`O = 2O′` (`RH.ShellTwoAdic.fullSq_one`):

* **`tau_tetrad`**: `τ(m) = coeff_{4m}[E⁴ O′⁴ (E⁴ − 16 O′⁴)⁴]` for every `m`, with `E = Σ_{j even} X^{j²}`,
  `O′ = Σ_{j odd > 0} X^{j²}`;
* **`tau_tetrad_mod64`**: `τ(m) ≡ coeff_{4m}(E²⁰ O′⁴) (mod 2⁶)`: mod 64, `τ(m)` is the number of vectors of `ℤ²⁴` of norm
  `4m` that are odd exactly on four fixed coordinates and positive there (`τ(1) = 1`: `(1,1,1,1,0,…)`; `τ(2) ≡ 40`: one
  more coordinate `±2`).

What it is and is not: an identity of `Δ` with the coordinate thetas (it is `η²⁴ = θ₂⁴θ₃⁴θ₄¹⁶/2⁸` at `2τ`, here with
every term a lattice count). It carries no `σ₁₁`: a pair of codes sees `Δ` alone, so this route gives `τ` as a count, never
a congruence with a divisor sum. That needs the Leech lattice's `E₁₂` (`RH.ShellTwoAdic.Tower`).
-/

set_option autoImplicit false

namespace RH.ShellTwoAdic

open RH.CodeLadder RH.LeechLattice RH.PlaneJoins
open RH.RamanujanBlock (tauZ)

theorem wEnum_ham3 (x y : PowerSeries ℤ) : wEnum (hamPow 3) x y =
    x ^ 24 + 42 * (x ^ 20 * y ^ 4) + 591 * (x ^ 16 * y ^ 8) + 2828 * (x ^ 12 * y ^ 12) + 591 * (x ^ 8 * y ^ 16) +
      42 * (x ^ 4 * y ^ 20) + y ^ 24 := by
  rw [wEnum_eq_sum]
  simp only [ham3_wcount, Finset.sum_range_succ, Finset.sum_range_zero, ham3A]
  norm_num

/-- **The Gleason form of `Δ`**: the weight enumerators of `E8³` and Golay differ by `42 x⁴y⁴(x⁴ − y⁴)⁴`. -/
theorem wEnum_ham3_sub_golay (x y : PowerSeries ℤ) :
    wEnum (hamPow 3) x y - wEnum golayLeech x y = 42 * (x ^ 4 * y ^ 4 * (x ^ 4 - y ^ 4) ^ 4) := by
  rw [wEnum_ham3, wEnum_golay]
  ring

/-- `r_{E8³}(m) − r_{N(A₁²⁴)}(m) = 672 τ(m)`. -/
theorem rA_ham3_sub_golay (m : ℕ) : (rA (hamPow 3) m : ℤ) - rA golayLeech m = 672 * tauZ m := by
  have h1 := rA_twentyfour (typeII_hamPow 3) m
  have h2 := rA_twentyfour typeII_golay m
  rw [roots_twentyfour.1] at h2
  rw [roots_twentyfour.2] at h1
  have ht : RH.LeechLock.tau m = (tauZ m : ℂ) := RH.RamanujanBlock.tau_eq_tauZ m
  rw [ht] at h1 h2
  have h : (((rA (hamPow 3) m : ℤ) - rA golayLeech m : ℤ) : ℂ) = ((672 * tauZ m : ℤ) : ℂ) := by
    push_cast
    rw [h1, h2]
    ring
  exact_mod_cast h

/-- **`τ(m)` is a count of tetrad vectors**: `τ(m) = coeff_{4m}[E⁴ O′⁴ (E⁴ − 16 O′⁴)⁴]`. -/
theorem tau_tetrad (m : ℕ) :
    tauZ m = PowerSeries.coeff (4 * m) (fullSq 0 ^ 4 * posSq 1 ^ 4 * (fullSq 0 ^ 4 - 16 * posSq 1 ^ 4) ^ 4) := by
  have h := rA_ham3_sub_golay m
  rw [rA_eq_coeff (hamPow 3) (typeII_hamPow 3).inj, rA_eq_coeff golayLeech typeII_golay.inj, ← map_sub,
    wEnum_ham3_sub_golay] at h
  have e : (42 : PowerSeries ℤ) * (clsPS 0 ^ 4 * clsPS 1 ^ 4 * (clsPS 0 ^ 4 - clsPS 1 ^ 4) ^ 4) =
      672 * (fullSq 0 ^ 4 * posSq 1 ^ 4 * (fullSq 0 ^ 4 - 16 * posSq 1 ^ 4) ^ 4) := by
    rw [clsPS_eq, clsPS_eq, fullSq_one]
    ring
  rw [e, coeff_ofNat_mul] at h
  linarith

/-- **Mod `2⁶`, `τ(m)` counts the vectors odd exactly on four coordinates**: `τ(m) ≡ coeff_{4m}(E²⁰ O′⁴) (mod 64)`. -/
theorem tau_tetrad_mod64 (m : ℕ) : (64 : ℤ) ∣ tauZ m - PowerSeries.coeff (4 * m) (fullSq 0 ^ 20 * posSq 1 ^ 4) := by
  rw [tau_tetrad]
  set E := fullSq 0
  set B := posSq 1
  have e : E ^ 4 * B ^ 4 * (E ^ 4 - 16 * B ^ 4) ^ 4 - E ^ 20 * B ^ 4 =
      -64 * (E ^ 4 * B ^ 4 * (E ^ 12 * B ^ 4 - 24 * (E ^ 8 * B ^ 8) + 256 * (E ^ 4 * B ^ 12) - 1024 * B ^ 16)) := by
    ring
  rw [← map_sub, e, show (-64 : PowerSeries ℤ) = PowerSeries.C (-64) by simp, PowerSeries.coeff_C_mul]
  exact Dvd.dvd.mul_right (by norm_num : (64 : ℤ) ∣ -64) _

end RH.ShellTwoAdic

#print axioms RH.ShellTwoAdic.wEnum_ham3
#print axioms RH.ShellTwoAdic.wEnum_ham3_sub_golay
#print axioms RH.ShellTwoAdic.rA_ham3_sub_golay
#print axioms RH.ShellTwoAdic.tau_tetrad
#print axioms RH.ShellTwoAdic.tau_tetrad_mod64
