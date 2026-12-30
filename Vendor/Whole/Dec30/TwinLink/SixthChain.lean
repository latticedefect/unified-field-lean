import Vendor.Whole.Dec30.TwinLink.SixthShell

/-!
# The sixth shell in the twin chain: the twin link at `(11, 13)` reads the wave one below `F(12)`

Tom, 2026-12-30: "wire the sixth shell into the twin chain".

The twin chain (joins 436, 452) reads a table wave between twin primes at one below the square of the vacuum, `b(p) b(p + 2) = b(K² − 1)`.
At `(11, 13)` the square is `144 = F(12)`, the index of the sixth shell of the golden ladder (join 455). So the wave is read one below the
sixth shell, and by Cohn's theorem at no other twin pair one below a Fibonacci number.

**What was there**, used by name: `wave_twin_link`, `twin_phase_eleven`, `twin_tilt_eleven`, `twin_is_vacuum_square`, `twin_square`
(joins 420, 429); `twin_chain_every_prime` (join 452); `fib_twelve`, `twin_square_fib_iff`, `sixth_shell_length`, `sixth_shell_count`
(join 455); `RH.SeedShell.shell_fifty_five`.

* **`wave_sixth_shell`**: for every table wave, `b(11) b(13) = b(F(12) − 1)`: the twin link at `(11, 13)` reads the wave one below the
  sixth shell's index.
* **`link_fib_iff`**: for twin primes `(p, p + 2)`, the twin link's argument plus one, `(p + 1)²`, is a Fibonacci number `F(n)` exactly
  when `n = 12` and `p = 11`.
* **`twin_chain_sixth`**: for every table wave, the twin chain at the sixth shell: the link reads `b` at `F(12) − 1`; the vacuum's square at
  11 is `F(12)`; Kuznetsov's first term meets `(11, 13)` at `48π − π/6 = 4π √F(12) − 2π/√F(12)`, to within `π/1728`; the tilt moves it by
  at most `v/(π √(F(12) − 1))`; the fifth shell (shell `F(10) = 55`) has `120 · F(12)` points; the sixth shell, of length
  `8 (2 + φ) φ⁶`, has as many points as there are icosians of squared length `2³ (2 + φ)`; and at every twin pair whose lower twin splits
  the link reads `b` one below the count of the lower twin's icosians over 120.

**What it teaches.** Every quantity the twin chain attaches to `(11, 13)` is a function of one Fibonacci number. The wave is read at
`F(12) − 1`, Kuznetsov's phase is set by `√F(12) = 12`, the tilt by `√(F(12) − 1) = √143`, and the fifth shell holds `F(12)` copies of the
600-cell; the next rung of the ladder sits at `F(12)`. The twin chain at `(11, 13)` is a step of the golden ladder from the fifth shell to
the sixth, and it is the only twin pair that is one: a square is Fibonacci only at 0, 1 and 144.

**Triviality check.** `wave_sixth_shell` is `wave_twin_link` at `p = 11` with `(11 + 1)² − 1 = F(12) − 1`; `link_fib_iff` is
`twin_square_fib_iff`; `twin_chain_sixth` assembles. The new reading is that the twin link's argument at `(11, 13)` is the sixth shell
less one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open scoped Matrix
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => goldenRatio

/-- **The twin link at `(11, 13)` reads the wave one below the sixth shell**: `b(11) b(13) = b(F(12) − 1)`. -/
theorem wave_sixth_shell {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    ∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ b 11 * b 13 = b (Nat.fib 12 - 1) := by
  obtain ⟨b, hb, hbl, hlink⟩ := wave_twin_link hw
  refine ⟨b, hb, hbl, ?_⟩
  have h := hlink 11 (by norm_num) (by norm_num)
  rw [fib_twelve.1]
  exact h

/-- **The twin link's argument plus one is Fibonacci only at `(11, 13)`**: `(p + 1)² = F(n)` exactly when `n = 12` and `p = 11`. -/
theorem link_fib_iff {p n : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) : (p + 1) ^ 2 = Nat.fib n ↔ n = 12 ∧ p = 11 := by
  rw [← twin_square, eq_comm]
  exact twin_square_fib_iff hp hq

/-- **The twin chain at the sixth shell.** For every table wave: the twin link at `(11, 13)` reads `b` at `F(12) − 1`, and no other twin
pair reads it one below a Fibonacci number; the vacuum's square at 11 is `F(12)`; Kuznetsov's first term meets `(11, 13)` at
`48π − π/6` to within `π/1728`, with `12 = √F(12)`; the tilt moves it by at most `v/(π √(F(12) − 1))`; the fifth shell has `120 · F(12)`
points; the sixth shell, of length `8 (2 + φ) φ⁶`, has as many points as icosians of squared length `2³ (2 + φ)`; and at every twin pair with
a split lower twin the link reads `b` one below the count of its icosians over 120. -/
theorem twin_chain_sixth {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) {t : ℝ} (ht : 0 < t) {v : ℝ} (hv : 0 ≤ v) :
    -- the link at (11, 13) reads the wave one below the sixth shell, and only there
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ b 11 * b 13 = b (Nat.fib 12 - 1)) ∧
    (∀ p n : ℕ, p.Prime → (p + 2).Prime → ((p + 1) ^ 2 = Nat.fib n ↔ n = 12 ∧ p = 11)) ∧
    -- the vacuum's square at 11 is F(12)
    ((Nat.fib 12 : ℕ) : ℝ) = ((11 : ℝ) ^ (0 : ℝ) + (11 : ℝ) ^ (1 - 0 : ℝ)) ^ 2 ∧
    -- Kuznetsov's phase at (11, 13), with 12 = √F(12), and the tilt there, with 143 = F(12) − 1
    (Nat.fib 12 = 12 ^ 2 ∧ 48 * π - π / 6 - π / 1728 ≤ 4 * π * √(11 * 13) ∧ 4 * π * √(11 * 13) ≤ 48 * π - π / 6) ∧
    (Nat.fib 12 - 1 = 143 ∧ |(-Real.arsinh (2 * t / (4 * π * √143))) * (2 * v / t)| ≤ v / (π * √143)) ∧
    -- the fifth shell holds F(12) copies of the 600-cell; the sixth shell is at F(12)
    (Nat.fib 10 = 55 ∧
      {w : Fin 8 → ℤ | w ⬝ᵥ (CartanMatrix.E₈ *ᵥ w) = 2 * 55 ∧ RH.SeedShell.across w < φ⁻¹}.ncard = 120 * Nat.fib 12) ∧
    (((Nat.fib 12 : ℕ) : ℝ) + ⌊((Nat.fib 12 : ℕ) : ℝ) * φ⌋ * φ = 8 * (2 + φ) * φ ^ 6 ∧
      {w : Fin 8 → ℤ | RH.DLadder.Qi w = 2 * Nat.fib 12 ∧ RH.SeedShell.across w < φ⁻¹}.ncard =
        {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 2 ^ 3 * (2 + φ)}.ncard) ∧
    -- at every split lower twin the link reads b one below the icosian count over 120
    (∀ (p : ℕ) [Fact p.Prime], (p + 2).Prime → (p % 5 = 1 ∨ p % 5 = 4) →
      (icoSet p).ncard = 120 * (((p + 1) ^ 2 - 1) + 1)) := by
  have hf := fib_twelve
  refine ⟨wave_sixth_shell hw, fun p n hp hq => link_fib_iff hp hq, ?_, ⟨hf.2.2.1, twin_phase_eleven⟩,
    ⟨by rw [hf.1], (twin_tilt_eleven ht hv).2.2⟩, ⟨by decide, ?_⟩, ⟨?_, ?_⟩, fun p _ hq h5 => ?_⟩
  · rw [hf.2.1]; exact twin_is_vacuum_square (p := 11) (by norm_num)
  · rw [RH.SeedShell.shell_fifty_five, hf.1]
  · rw [hf.2.1]; exact sixth_shell_length
  · have h := sixth_shell_count
    rw [hf.2.1]
    convert h using 4
    norm_num
  · exact (twin_chain_every_prime hw hq h5).2.2.2.2

end RH.TwinLink
