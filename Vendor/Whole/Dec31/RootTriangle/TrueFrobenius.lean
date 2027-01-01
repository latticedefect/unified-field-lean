import Vendor.Whole.Dec31.RootTriangle.RootTriangle
import Mathlib.Algebra.CharP.Frobenius

/-!
# The Frobenius `x ↦ x^p` on the triangle's pair

Tom, 2026-12-31: "areyou sure.. the frobiues". `RootTriangle.lean` calls `φ²`, `φ⁻²` a Frobenius pair for its shape `X² − tX + q` only: its
product is `1`, not a prime, and it lies off Ramanujan's circle (`not_on_circle`), so it is not the pair of a curve at any prime. Here is what
Frobenius itself does to it, in a field of characteristic `p` with `x² = x + 1` (so `x` is `φ` mod `p`, `1 − x` its partner, and the
triangle's pair is `x²`, `(1 − x)²`).

* **`frobenius_is_fib`**: `x^p = F(p) x + F(p − 1)`: Frobenius on the golden ratio is a pair of neighbouring Fibonacci numbers.
* **`frobenius_fixes_or_swaps`**: it fixes `x` or swaps it with `1 − x`; **`frobenius_adds`**: either way `x^p + (1 − x)^p = 1`.
* **`two_swaps`**, **`three_swaps`**: at `2` and `3` it swaps the triangle's pair. **`five_meets`**: at `5` the two are one number.
  **`eleven_fixes`**: at `11` it fixes them, since `F(11) = 89 ≡ 1` and `F(10) = 55 ≡ 0`.
-/

set_option autoImplicit false

namespace RH.RootTriangle

/-- `x^(n+1) = F(n+1) x + F(n)` wherever `x² = x + 1`. -/
theorem golden_pow {K : Type*} [CommRing K] {x : K} (hx : x ^ 2 = x + 1) (n : ℕ) :
    x ^ (n + 1) = Nat.fib (n + 1) * x + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two]
    push_cast
    linear_combination (Nat.fib (n + 1) : K) * hx

variable {K : Type*} [Field K] {x : K}

/-- **Frobenius on the golden ratio is two neighbouring Fibonacci numbers.** -/
theorem frobenius_is_fib (p : ℕ) [Fact p.Prime] [CharP K p] (hx : x ^ 2 = x + 1) :
    frobenius K p x = Nat.fib p * x + Nat.fib (p - 1) := by
  have h := golden_pow hx (p - 1)
  rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at h
  rw [frobenius_def, h]

/-- **Frobenius fixes the golden ratio or swaps it with its partner.** -/
theorem frobenius_fixes_or_swaps (p : ℕ) [Fact p.Prime] [CharP K p] (hx : x ^ 2 = x + 1) :
    frobenius K p x = x ∨ frobenius K p x = 1 - x := by
  have h := congrArg (frobenius K p) hx
  rw [map_pow, map_add, map_one] at h
  have : (frobenius K p x - x) * (frobenius K p x - (1 - x)) = 0 := by linear_combination h - hx
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- **It lets them add**: the two images always sum to `1`, and the images of the squares to `3`. -/
theorem frobenius_adds (p : ℕ) [Fact p.Prime] [CharP K p] (hx : x ^ 2 = x + 1) :
    frobenius K p x + frobenius K p (1 - x) = 1 ∧
      frobenius K p (x ^ 2) + frobenius K p ((1 - x) ^ 2) = 3 ∧ frobenius K p (x ^ 2) * frobenius K p ((1 - x) ^ 2) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_add, add_sub_cancel, map_one]
  · rw [← map_add, show x ^ 2 + (1 - x) ^ 2 = 1 + 1 + 1 by linear_combination 2 * hx, map_add, map_add, map_one]; norm_num
  · rw [← map_mul, show x ^ 2 * (1 - x) ^ 2 = 1 by linear_combination (x ^ 2 - x + 1) * hx, map_one]

/-- **At `2` Frobenius swaps the triangle's pair.** -/
theorem two_swaps [CharP K 2] (hx : x ^ 2 = x + 1) :
    x ^ 2 = 1 - x ∧ (x ^ 2) ^ 2 = (1 - x) ^ 2 := by
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have h : x ^ 2 = 1 - x := by linear_combination hx + x * h2
  exact ⟨h, by rw [h]⟩

/-- **At `3` Frobenius swaps the triangle's pair.** -/
theorem three_swaps [CharP K 3] (hx : x ^ 2 = x + 1) :
    x ^ 3 = 1 - x ∧ (x ^ 2) ^ 3 = (1 - x) ^ 2 := by
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h : x ^ 3 = 1 - x := by linear_combination (x + 1) * hx + x * h3
  exact ⟨h, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

/-- **At `5` the pair meets**: `x = 1 − x = 3`, and both squares are `−1`. -/
theorem five_meets [CharP K 5] (hx : x ^ 2 = x + 1) : x = 3 ∧ 1 - x = 3 ∧ x ^ 2 = -1 ∧ (1 - x) ^ 2 = -1 := by
  have h5 : (5 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 5
  have h : x = 3 := by
    have : (x - 3) ^ 2 = 0 := by linear_combination hx + (2 - x) * h5
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  subst h
  exact ⟨rfl, by linear_combination -h5, by linear_combination 2 * h5, by linear_combination h5⟩

/-- **At `11` Frobenius fixes the pair**: `x^11 = 89 x + 55`, and `89 = 1`, `55 = 0` mod `11`. -/
theorem eleven_fixes [CharP K 11] (hx : x ^ 2 = x + 1) : x ^ 11 = 89 * x + 55 ∧ x ^ 11 = x := by
  have h11 : (11 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 11
  have h := golden_pow hx 10
  rw [show Nat.fib (10 + 1) = 89 by decide, show Nat.fib 10 = 55 by decide] at h
  push_cast at h
  exact ⟨h, by linear_combination h + (8 * x + 5) * h11⟩

/-- **The triangle's pair is off Ramanujan's circle, at every size.** Scaled to product `q > 0` its sum is `3√q`, above the bound `2√q`; so its
hole has its horizons apart. -/
theorem not_on_circle :
    (∀ q : ℝ, 0 < q → ¬ (3 * √q) ^ 2 ≤ 4 * q) ∧
      RH.KerrComplexTime.rp (3 / 4) (√1 / 2) ≠ RH.KerrComplexTime.rm (3 / 4) (√1 / 2) := by
  refine ⟨fun q hq h => ?_, fun h => ?_⟩
  · rw [mul_pow, Real.sq_sqrt hq.le] at h; linarith
  · have := (RH.RhoDelta.horizons_meet_iff (q := 1) (lam := 3) (by norm_num)).1 h
    norm_num at this

end RH.RootTriangle
