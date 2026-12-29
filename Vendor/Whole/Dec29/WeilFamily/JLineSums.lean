import Vendor.Whole.Dec29.WeilFamily.JLine

/-!
# The three `j`-line sums of the tower, as numbers

Tom, 2026-12-29: "build the universal curve for tau too". `RH.WeilFamily.towerSum_decomp` (`JLine.lean`) splits
`towerSum p n` over the `j`-line for any `Fintype`/`DecidableEq` structure on `𝔽_{pⁿ}`. Here the three pieces are named
with the instances `towerSum` itself uses, so that statements about them need no instance arguments:

* `jGeneric p n = Σ_{c ≠ 0, 4c + 27 ≠ 0} h₁₀(a(c, c), pⁿ)` (the generic `j`-line, one curve `(c, c)` per `j ≠ 0, 1728`),
* `jZero p n = Σ_{b ≠ 0} h₁₀(a(0, b), pⁿ)`, `j1728 p n = Σ_{a ≠ 0} h₁₀(a(a, 0), pⁿ)`;
* **`towerSum_eq_jLine`**: `towerSum p n = (pⁿ − 1) jGeneric + jZero + j1728` (`p ≥ 5`, `n ≠ 0`);
* `jZero_eq_of_mod_three`, `j1728_eq_of_mod_four`: `(pⁿ − 1)(−p^{5n})` when `pⁿ ≡ 2 mod 3`, resp. `pⁿ ≡ 3 mod 4`;
* `towerSum_eq_jGeneric_of_mod_twelve`: `towerSum p n = (pⁿ − 1)(jGeneric − 2p^{5n})` when `pⁿ ≡ 11 mod 12`.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.TowerCancellation

namespace RH.WeilFamily

variable (p n : ℕ) [Fact p.Prime]

/-- The generic `j`-line sum `Σ_{c ≠ 0, 4c + 27 ≠ 0} h₁₀(a(c, c), pⁿ)` over `𝔽_{pⁿ}`. -/
def jGeneric : ℤ :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  ∑ c ∈ univ.filter (fun c : GaloisField p n => c ≠ 0 ∧ 4 * c + 27 ≠ 0), hTen ((p : ℤ) ^ n) c c

/-- The `j = 0` sum `Σ_{b ≠ 0} h₁₀(a(0, b), pⁿ)` over `𝔽_{pⁿ}`. -/
def jZero : ℤ :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  ∑ b ∈ univ.filter (fun b : GaloisField p n => b ≠ 0), hTen ((p : ℤ) ^ n) 0 b

/-- The `j = 1728` sum `Σ_{a ≠ 0} h₁₀(a(a, 0), pⁿ)` over `𝔽_{pⁿ}`. -/
def j1728 : ℤ :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  ∑ a ∈ univ.filter (fun a : GaloisField p n => a ≠ 0), hTen ((p : ℤ) ^ n) a 0

/-- **`towerSum p n = (pⁿ − 1) jGeneric + jZero + j1728`.** -/
theorem towerSum_eq_jLine (hp : 5 ≤ p) (hn : n ≠ 0) :
    towerSum p n = ((p : ℤ) ^ n - 1) * jGeneric p n + jZero p n + j1728 p n := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  exact towerSum_decomp p n hp hn

/-- `jZero p n = (pⁿ − 1)(−p^{5n})` when `pⁿ ≡ 2 mod 3`. -/
theorem jZero_eq_of_mod_three (hp : 5 ≤ p) (hn : n ≠ 0) (hq : p ^ n % 3 = 2) :
    jZero p n = ((p : ℤ) ^ n - 1) * (-((p : ℤ) ^ n) ^ 5) := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  exact towerSum_jZero p n hp hn hq

/-- `j1728 p n = (pⁿ − 1)(−p^{5n})` when `pⁿ ≡ 3 mod 4`. -/
theorem j1728_eq_of_mod_four (hp : 5 ≤ p) (hn : n ≠ 0) (hq : p ^ n % 4 = 3) :
    j1728 p n = ((p : ℤ) ^ n - 1) * (-((p : ℤ) ^ n) ^ 5) := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  exact towerSum_j1728 p n hp hn hq

/-- **When `pⁿ ≡ 11 mod 12`, `towerSum p n = (pⁿ − 1)(jGeneric − 2p^{5n})`.** -/
theorem towerSum_eq_jGeneric_of_mod_twelve (hp : 5 ≤ p) (hn : n ≠ 0) (h3 : p ^ n % 3 = 2) (h4 : p ^ n % 4 = 3) :
    towerSum p n = ((p : ℤ) ^ n - 1) * (jGeneric p n - 2 * ((p : ℤ) ^ n) ^ 5) := by
  rw [towerSum_eq_jLine p n hp hn, jZero_eq_of_mod_three p n hp hn h3, j1728_eq_of_mod_four p n hp hn h4]
  ring

end RH.WeilFamily
