import Vendor.Whole.Dec30.TwinLink.EveryPrimeTwin
import Vendor.Whole.Dec30.FibSquares.FibSquares

/-!
# The twin square is the sixth shell: `11 · 13 + 1 = 144 = F(12)`

Tom, 2026-12-30: "wire the twin square into the sixth shell".

The golden ladder reads `E₈` shell by shell through the golden window, rung `m` at the shell `vᵀE₈v = 2 F(2m)`
(`RH.GoldenLadder.window_rung`). The fifth shell is shell 55, `F(10)`, with `120 · 144` points; the sixth is shell `F(12) = 144`. The
twin square of `(11, 13)`, `11 · 13 + 1 = 12²`, is both: the number of copies of the 600-cell on the fifth shell, and the index of the
sixth.

**What was there**, used by name: the golden ladder `RH.GoldenLadder.ladder_length_even'` (`F(2m) + ⌊F(2m)φ⌋φ = (2 + φ) F_m φ^m` on
the even rungs), `window_rung`, `rung_count_even` (the even rung `m` has as many points as there are icosians of squared length
`(2 + φ) F_m`); Cohn's theorem `RH.FibSquares.fib_isSquare_iff` (the square Fibonacci numbers are `F(0), F(1), F(2), F(12)`); shell 55
`RH.SeedShell.shell_fifty_five` (`120 · (12 · 12)`); the twin square `twin_square`, `twin_is_vacuum_square`, `middle_is_vacuum`; the
counts at the inert 2 and the ramified `2 + φ`, `RH.IcosianPrimes.count_two`, `count_ramified`.

* `fib_twelve`: `F(12) = 144 = 11 · 13 + 1 = 12²`, and `F(6) = 8`.
* **`twin_square_fib_iff`**: for twin primes `(p, p + 2)`, `F(n) = p (p + 2) + 1` exactly when `n = 12` and `p = 11`: the only twin
  square that is a Fibonacci number is 144.
* **`rung_twin_square_iff`**: so the only rung of the golden ladder whose shell is a twin square is the sixth, at the twins `(11, 13)`.
* `sixth_shell_length`: the sixth shell's length through the window is `144 + 232 φ = 8 (2 + φ) φ⁶`.
* `sixth_shell_count`: its points are the icosians of squared length `8 (2 + φ) = 2³ (2 + φ)`, over the inert prime 2 and the ramified
  prime `2 + φ`, whose own counts are `120 (4 + 1)` and `120 (5 + 1)`.
* **`twin_square_sixth_shell`**: the twin square of `(11, 13)` is the vacuum's square at 11, the number of 600-cells on the fifth shell,
  and the index of the sixth.

**What it teaches.** The twin square turns the ladder by one rung. On the fifth shell the count is a square, `(11 + 1)²`, one factor for
each prime above 11; read as a shell index it is the sixth rung, `F(12)`. A square is Fibonacci only at 0, 1 and 144, so no other twin pair
does this: the step from the fifth shell to the sixth through the twin square happens once. On the sixth shell the twins are gone: its
length `8 (2 + φ) φ⁶` lives over 2 and `√5`, an inert prime and the ramified one, with no split prime at all.

**Triviality check.** `twin_square_fib_iff` is Cohn's theorem applied to `(p + 1)²`; the rest reads the ladder at `m = 6`. Not here: the
count of the sixth shell itself (the icosians of squared length `8 (2 + φ)`; by the Hecke recursion it is `120 (1 + 4 + 16 + 64)(1 + 5)`,
which needs the prime power `2³` at the inert 2 and multiplicativity across the ramified prime).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open scoped Matrix

local notation "φ" => goldenRatio

/-- `F(12) = 144 = 11 · 13 + 1 = 12²`, and `F(6) = 8`. -/
theorem fib_twelve : Nat.fib 12 = 144 ∧ Nat.fib 12 = 11 * 13 + 1 ∧ Nat.fib 12 = 12 ^ 2 ∧ Nat.fib 6 = 8 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **The only twin square that is a Fibonacci number is 144**, at the twins `(11, 13)`. -/
theorem twin_square_fib_iff {p n : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) :
    Nat.fib n = p * (p + 2) + 1 ↔ n = 12 ∧ p = 11 := by
  constructor
  · intro h
    have hsq : IsSquare (Nat.fib n) := ⟨p + 1, by rw [h, twin_square]; ring⟩
    have hp2 := hp.two_le
    rcases (RH.FibSquares.fib_isSquare_iff n).1 hsq with rfl | rfl | rfl | rfl
    · simp at h
    · simp at h; nlinarith
    · simp at h; nlinarith
    · refine ⟨rfl, ?_⟩
      rw [fib_twelve.1] at h
      have h' : (p + 1) ^ 2 = 12 ^ 2 := by rw [← twin_square]; omega
      have := (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) h'
      omega
  · rintro ⟨rfl, rfl⟩
    decide

/-- **The only rung of the golden ladder whose shell is a twin square is the sixth**, at the twins `(11, 13)`. -/
theorem rung_twin_square_iff {p m : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) :
    Nat.fib (2 * m) = p * (p + 2) + 1 ↔ m = 6 ∧ p = 11 := by
  rw [twin_square_fib_iff hp hq]
  constructor
  · rintro ⟨h, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨rfl, hp⟩; exact ⟨rfl, hp⟩

/-- **The sixth shell's length through the window**: `144 + ⌊144 φ⌋ φ = 8 (2 + φ) φ⁶`. -/
theorem sixth_shell_length :
    ((11 * 13 + 1 : ℕ) : ℝ) + ⌊((11 * 13 + 1 : ℕ) : ℝ) * φ⌋ * φ = 8 * (2 + φ) * φ ^ 6 := by
  have h := RH.GoldenLadder.ladder_length_even' (m := 6) ⟨3, rfl⟩
  rw [show 2 * 6 = 12 from rfl, fib_twelve.2.1, fib_twelve.2.2.2] at h
  rw [h]; push_cast; ring

/-- **The sixth shell's points are the icosians of squared length `8 (2 + φ) = 2³ (2 + φ)`.** -/
theorem sixth_shell_count :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * (11 * 13 + 1) ∧ RH.SeedShell.across v < φ⁻¹}.ncard =
      {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 2 ^ 3 * (2 + φ)}.ncard := by
  have h := RH.GoldenLadder.rung_count_even (m := 6) ⟨3, rfl⟩
  rw [show 2 * 6 = 12 from rfl, fib_twelve.2.1, fib_twelve.2.2.2] at h
  have e : (2 + φ) * ((8 : ℕ) : ℝ) = 2 ^ 3 * (2 + φ) := by push_cast; ring
  rw [e] at h
  convert h using 4 <;> norm_num

/-- **The twin square of `(11, 13)` turns the ladder by one rung.** It is the vacuum's square at 11; the fifth shell (shell 55) has
`120 · (11 · 13 + 1)` points; the sixth shell is shell `11 · 13 + 1 = F(12)`, of length `8 (2 + φ) φ⁶`, its points the icosians of
squared length `2³ (2 + φ)`, over the inert 2 (`120 (4 + 1)` icosians) and the ramified `2 + φ` (`120 (5 + 1)`); and no other twin pair
gives a Fibonacci shell. -/
theorem twin_square_sixth_shell :
    Nat.Prime 11 ∧ Nat.Prime 13 ∧
    ((11 * 13 + 1 : ℕ) : ℝ) = ((11 : ℝ) ^ (0 : ℝ) + (11 : ℝ) ^ (1 - 0 : ℝ)) ^ 2 ∧
    {v : Fin 8 → ℤ | v ⬝ᵥ (CartanMatrix.E₈ *ᵥ v) = 2 * 55 ∧ RH.SeedShell.across v < φ⁻¹}.ncard = 120 * (11 * 13 + 1) ∧
    Nat.fib 10 = 55 ∧ Nat.fib 12 = 11 * 13 + 1 ∧
    ((11 * 13 + 1 : ℕ) : ℝ) + ⌊((11 * 13 + 1 : ℕ) : ℝ) * φ⌋ * φ = 8 * (2 + φ) * φ ^ 6 ∧
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * (11 * 13 + 1) ∧ RH.SeedShell.across v < φ⁻¹}.ncard =
      {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 2 ^ 3 * (2 + φ)}.ncard ∧
    {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 2}.ncard = 120 * (4 + 1) ∧
    {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 2 + φ}.ncard = 120 * (5 + 1) ∧
    (∀ p m : ℕ, p.Prime → (p + 2).Prime → (Nat.fib (2 * m) = p * (p + 2) + 1 ↔ m = 6 ∧ p = 11)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, by decide, fib_twelve.2.1, sixth_shell_length, sixth_shell_count,
    RH.IcosianPrimes.count_two, RH.IcosianPrimes.count_ramified, fun p m hp hq => rung_twin_square_iff hp hq⟩
  · exact twin_is_vacuum_square (p := 11) (by norm_num)
  · rw [RH.SeedShell.shell_fifty_five]

end RH.TwinLink
