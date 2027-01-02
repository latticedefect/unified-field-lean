import Definitions.Def_RH_Lattice_ThermoPacking
import Vendor.Whole.Dec30.FibSquares.FibSquares
import Vendor.Whole.Dec24.PackingJoins.KissingEight
import Vendor.Whole.Dec24.PackingJoins.KissingTwentyFour

/-!
# Twelve is the only count of neighbours whose square is a Fibonacci number

**In plain words.** `12² = 144` is a Fibonacci number, the twelfth. Only three numbers have a Fibonacci square: 0, 1 and 12. So among the crystals where the neighbours are the roots of `A_d`, which have `d(d + 1)` of them, only the one in three dimensions has it, and the best packings in eight and twenty-four dimensions, with 240 and 196,560 neighbours, do not.

* **`square_iff`**: `n²` is a Fibonacci number exactly for `n = 0, 1, 12`. **`own_index`**: `F(n) = n²` exactly for the same three.
* **`a_series`**: `(d(d + 1))²`, `d ≥ 1`: only `d = 3`. **`d_series`**: `(2d(d − 1))²`, `d ≥ 2`: only `d = 3`, the same crystal.
* **`contacts`**: the twelve contacts of the close packing: `F(12) = 12²`. **`eight_not`**, **`twentyfour_not`**: the kissing numbers 240 and 196,560.

**What it teaches.** That three dimensions are singled out here is Cohn's theorem on the squares among the Fibonacci numbers, read at the counts of neighbours.

**What it is not.** That the square of the count should be a Fibonacci number is put in, not derived. That 12 is the most neighbours any packing in three dimensions can have is not proved in the tree, so the statement is on the crystal's contacts.

**Triviality check.** All rest on `RH.FibSquares.fib_isSquare_iff` (Cohn 1964), which is the work.
-/

set_option autoImplicit false

namespace RH.NightSpace.SquareTwelve

/-- **Only 0, 1 and 12 have a Fibonacci square.** -/
theorem square_iff (n : ℕ) : (∃ k, Nat.fib k = n ^ 2) ↔ n = 0 ∨ n = 1 ∨ n = 12 := by
  constructor
  · rintro ⟨k, hk⟩
    have hs : IsSquare (Nat.fib k) := ⟨n, by rw [hk, sq]⟩
    have f12 : Nat.fib 12 = 12 ^ 2 := by decide
    rcases (RH.FibSquares.fib_isSquare_iff k).1 hs with rfl | rfl | rfl | rfl
    · left; simpa using hk.symm
    · right; left; simpa using hk.symm
    · right; left; simpa using hk.symm
    · right; right
      rw [f12] at hk
      exact (Nat.pow_left_injective (n := 2) (by norm_num) hk).symm
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨12, by decide⟩

/-- **The index is the number itself.** -/
theorem own_index (n : ℕ) : Nat.fib n = n ^ 2 ↔ n = 0 ∨ n = 1 ∨ n = 12 := by
  constructor
  · intro h; exact (square_iff n).1 ⟨n, h⟩
  · rintro (rfl | rfl | rfl) <;> decide

/-- **Among the lattices `A_d` only the one in three dimensions.** -/
theorem a_series {d : ℕ} (hd : 1 ≤ d) : (∃ k, Nat.fib k = (d * (d + 1)) ^ 2) ↔ d = 3 := by
  rw [square_iff]
  constructor
  · rintro (h | h | h)
    · nlinarith
    · nlinarith
    · have : d ≤ 3 := by nlinarith
      interval_cases d <;> omega
  · rintro rfl; norm_num

/-- **Among the lattices `D_d`, the same crystal.** -/
theorem d_series {d : ℕ} (hd : 2 ≤ d) : (∃ k, Nat.fib k = (2 * d * (d - 1)) ^ 2) ↔ d = 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [square_iff, show m + 2 - 1 = m + 1 from rfl]
  constructor
  · rintro (h | h | h)
    · nlinarith
    · nlinarith
    · have : m ≤ 1 := by nlinarith
      interval_cases m <;> omega
  · intro h
    obtain rfl : m = 1 := by omega
    norm_num

/-- **The contacts of the close packing.** -/
theorem contacts : Thermo47.cuboct.card = 12 ∧ Nat.fib Thermo47.cuboct.card = Thermo47.cuboct.card ^ 2 := by
  have h : Thermo47.cuboct.card = 12 := by decide
  rw [h]; exact ⟨rfl, by decide⟩

/-- **Not in eight dimensions.** -/
theorem eight_not : ¬ ∃ k, Nat.fib k = (SpherePacking.kissingNumber 8).toNat ^ 2 := by
  have h : (SpherePacking.kissingNumber 8).toNat = 240 := by rw [RH.PackingJoins.kissingNumber_eight]; rfl
  rw [h, square_iff]; norm_num

/-- **Not in twenty-four.** -/
theorem twentyfour_not : ¬ ∃ k, Nat.fib k = (SpherePacking.kissingNumber 24).toNat ^ 2 := by
  have h : (SpherePacking.kissingNumber 24).toNat = 196560 := by rw [RH.PackingJoins.kissingNumber_twentyFour]; rfl
  rw [h, square_iff]; norm_num

end RH.NightSpace.SquareTwelve

#print axioms RH.NightSpace.SquareTwelve.square_iff
#print axioms RH.NightSpace.SquareTwelve.own_index
#print axioms RH.NightSpace.SquareTwelve.a_series
#print axioms RH.NightSpace.SquareTwelve.d_series
#print axioms RH.NightSpace.SquareTwelve.contacts
#print axioms RH.NightSpace.SquareTwelve.eight_not
#print axioms RH.NightSpace.SquareTwelve.twentyfour_not
