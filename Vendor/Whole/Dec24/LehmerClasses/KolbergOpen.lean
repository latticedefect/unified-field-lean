import Vendor.Whole.Dec24.LehmerClasses.TauTwoEleven

/-!
# Kolberg's congruence on `n ≡ 7 (mod 8)`, named, and what it gives

`TauTwoEleven` proves `τ(n) ≡ F(n) (mod 2¹¹)` at every odd `n`, so `τ(p) = 0` forces `p ≡ −1 (mod 2¹¹)`. Kolberg's
congruence on the class `n ≡ 7 (mod 8)` is three powers of 2 stronger:

`τ(n) ≡ 705 σ₁₁(n) (mod 2¹⁴)` for `n ≡ 7 (mod 8)` (`Kolberg705`).

It was checked numerically for `n ≤ 3000` (Sage) and is not proved in Lean: its weight-12 form needs a class multiplier
(`(θ − 1)²(θ − 3)(θ − 5)` against the classes `1, 3, 5 (mod 8)`, and `θ(θ − 2)⋯(θ − 14)` against the even `n`), which
the certificate of `TauTwoEleven` does not carry. It is named as an open statement. **Under `Kolberg705`, `τ(p) = 0`
forces `p ≡ −1 (mod 2¹⁴)`** (`tau_zero_mod16384_of_kolberg`): `p ≡ −1 (mod 2¹¹)` puts `p` in the class `7 (mod 8)`, so
`2¹⁴ ∣ 705 (1 + p¹¹)`, and `x¹¹ = −1` has the one root `−1` among the eight lifts of `−1 (mod 2¹¹)`.
-/

set_option autoImplicit false

namespace RH.LehmerClasses

open RH.RamanujanBlock (tauZ)
open scoped ArithmeticFunction.sigma

attribute [local instance 2000] ZMod.decidableEq

/-- **Kolberg's congruence on `n ≡ 7 (mod 8)`** (open here): `τ(n) ≡ 705 σ₁₁(n) (mod 2¹⁴)`. -/
def Kolberg705 : Prop := ∀ n : ℕ, n % 8 = 7 → (16384 : ℤ) ∣ tauZ n - 705 * σ 11 n

/-- **Under `Kolberg705`, `τ(p) = 0` forces `p ≡ −1 (mod 2¹⁴)`.** -/
theorem tau_zero_mod16384_of_kolberg (hK : Kolberg705) {p : ℕ} (hp : p.Prime)
    (h0 : RH.Rank16Holonomy.tau p = 0) : p % 16384 = 16383 := by
  have h2048 := tau_zero_mod2048 hp h0
  have h8 : p % 8 = 7 := by omega
  have h := hK p h8
  rw [← tau_eq_tauZ hp.pos, h0, zero_sub, dvd_neg, RH.Rank24Ladder.sigma_prime hp] at h
  have hz : ((705 * ((1 + p ^ 11 : ℕ) : ℤ) : ℤ) : ZMod 16384) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16384).2 (by exact_mod_cast h)
  push_cast at hz
  have hcase : p % 16384 = 2047 ∨ p % 16384 = 4095 ∨ p % 16384 = 6143 ∨ p % 16384 = 8191 ∨
      p % 16384 = 10239 ∨ p % 16384 = 12287 ∨ p % 16384 = 14335 ∨ p % 16384 = 16383 := by
    omega
  have hp' : (p : ZMod 16384) = ((p % 16384 : ℕ) : ZMod 16384) := (ZMod.natCast_mod p 16384).symm
  rw [hp'] at hz
  rcases hcase with hc | hc | hc | hc | hc | hc | hc | hc <;> rw [hc] at hz
  all_goals first | exact hc | (exfalso; revert hz; decide)

end RH.LehmerClasses
