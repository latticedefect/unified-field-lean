import Vendor.Whole.Dec30.TwinLink.SixthChain

/-!
# The twin chain on the golden ladder: a rung whose Lucas number is a lower twin carries the twin square

Tom, 2026-12-30: "wire the twin chain into the golden ladder".

The golden ladder reads `E₈` through the golden window rung by rung, rung `m` at the shell `vᵀE₈v = 2 F(2m)`. On an odd rung whose Lucas
number `L_m` is a prime `p` the rung has `120 (p + 1)²` points (`RH.GoldenLadder.prime_rung`). When `p + 2` is prime too, that is `120`
times the twin square of `(p, p + 2)`, and the twin chain stands on the rung: the twin link reads every table wave one below the rung's
count over 120. Shell 55 was the first case; it is not the only one.

**What was there**, used by name: the golden ladder `RH.GoldenLadder.prime_rung`, `rung_count_odd`, `lucas_add_two`, `card_T`, `GPrime`
(GoldenLadder session); `lucas` (`Vendor/Whole/Oct30/Lucas.lean`); the twin chain `wave_twin_link`, `middle_is_vacuum`, `twin_square`,
`twin_chain_sixth`, `link_fib_iff` (this folder).

* **`lucas_twin_rung`**: on every odd rung `m` with `L_m = p` and `p`, `p + 2` prime, the rung has `120 (p (p + 2) + 1)` points.
* **`twin_chain_on_rung`**: there, for every table wave, `b(p) b(p + 2) = b(K² − 1)` with `K = p + 1` the vacuum at `p`, each prime above
  `p` carries `120 K` icosians, and the rung has `120 K² = 120 ((K² − 1) + 1)` points.
* `lucas_mod_three`, **`twin_rung_mod_eight`**: the Lucas numbers have period 8 modulo 3, and `L_m + 2` is divisible by 3 when
  `m ≡ 1, 3 (mod 8)`; so a twin rung has `m ≡ 5` or `7 (mod 8)`.
* **`lucas_twin_rungs`**: rungs 5, 7 and 13 are twin rungs: `L₅ = 11`, `L₇ = 29`, `L₁₃ = 521`, with the twin pairs `(11, 13)`, `(29, 31)`,
  `(521, 523)`; shells `F(10) = 55`, `F(14) = 377`, `F(26) = 121393` hold `120 · 12²`, `120 · 30²`, `120 · 522²` points. The odd rungs 9, 11,
  15, 17, 19 are not (`L + 2` is `78 = 2 · 3 · 13`, `201 = 3 · 67`, `1366 = 2 · 683`, `3573 = 3 · 1191`, `9351 = 3 · 3117`).
* **`ladder_twin_chain`**: the twin chain on the ladder: every twin rung carries the twin square, twin rungs sit at `m ≡ 5, 7 (mod 8)`,
  rungs 5, 7, 13 are twin rungs, and only rung 5's twin square is itself a shell of the ladder (`F(12)`, the sixth).

**What it teaches.** The twin chain is a property of rungs, not of shell 55. A rung of the golden ladder counts the icosians of one norm;
on an odd rung with a prime Lucas number that count is a square, `(L_m + 1)²`, one factor for each prime above `L_m`; and a square of the
form `(p + 1)²` is a twin square exactly when `p + 2` is prime. So the ladder carries the twin link at every rung whose Lucas number is a
lower twin: rung 5 with `(11, 13)`, rung 7 with `(29, 31)`, rung 13 with `(521, 523)`. Their positions are forced modulo 8 by the Lucas
numbers modulo 3. Only at rung 5 does the twin square land on another rung, `F(12)`, because a square is Fibonacci only at 144.

**Triviality check.** `lucas_twin_rung` is `prime_rung` with `twin_square`; `twin_rung_mod_eight` is the period of the Lucas numbers
modulo 3; the instances are computations. The reading is the twin chain moved from one shell to every twin rung of the ladder.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => goldenRatio

/-- The points of rung `m`: the shell `vᵀE₈v = 2 F(2m)` in the golden window. -/
def rungSet (m : ℕ) : Set (Fin 8 → ℤ) :=
  {v | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ RH.SeedShell.across v < φ⁻¹}

/-- **A twin rung carries the twin square**: on an odd rung with `L_m = p`, `p` and `p + 2` prime, `120 (p (p + 2) + 1)` points. -/
theorem lucas_twin_rung {m p : ℕ} (hm : Odd m) [Fact p.Prime] (hL : lucas m = p) :
    (rungSet m).ncard = 120 * (p * (p + 2) + 1) := by
  rw [rungSet, RH.GoldenLadder.prime_rung hm p hL, twin_square]

/-- **The twin chain on a twin rung.** For every table wave: the twin link at `(p, p + 2)` reads `b` at `K² − 1`; `K = p + 1` is the vacuum
at `p`; each prime above `p` carries `120 K` icosians; the rung has `120 K²` points, one more than the link's argument, times 120. -/
theorem twin_chain_on_rung {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) {m p : ℕ} (hm : Odd m) [hp : Fact p.Prime]
    (hq : (p + 2).Prime) (hL : lucas m = p) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ n : ℕ, n.Prime → b n = lam n / (√(n : ℝ) : ℂ)) ∧ b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    (p : ℝ) ^ (0 : ℝ) + (p : ℝ) ^ (1 - 0 : ℝ) = ((p + 1 : ℕ) : ℝ) ∧
    (p ≠ 2 → p ≠ 5 → ∀ P : RH.GoldenLadder.GPrime p, (RH.GoldenLadder.Tn P.q).card = 120 * (p + 1)) ∧
    (rungSet m).ncard = 120 * (p + 1) ^ 2 ∧
    (rungSet m).ncard = 120 * (((p + 1) ^ 2 - 1) + 1) := by
  obtain ⟨b, hb, hbl, hlink⟩ := wave_twin_link hw
  have hc : (rungSet m).ncard = 120 * (p + 1) ^ 2 := RH.GoldenLadder.prime_rung hm p hL
  refine ⟨⟨b, hb, hbl, hlink p hp.out hq⟩, middle_is_vacuum hp.out.one_lt,
    fun hp2 hp5 P => RH.GoldenLadder.card_T P hp2 hp5, hc, ?_⟩
  rw [hc, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.succ_pos p))]

/-! ### Where the twin rungs can be -/

/-- **The Lucas numbers have period 8 modulo 3**: `2, 1, 0, 1, 1, 2, 0, 2`. -/
theorem lucas_period (n : ℕ) : lucas (n + 8) % 3 = lucas n % 3 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h1 h2 =>
    have e1 : lucas (n + 2 + 8) = lucas (n + 1 + 8) + lucas (n + 8) := by
      rw [show n + 2 + 8 = (n + 8) + 2 by ring, RH.GoldenLadder.lucas_add_two, show n + 8 + 1 = n + 1 + 8 by ring]
    have e2 : lucas (n + 2) = lucas (n + 1) + lucas n := RH.GoldenLadder.lucas_add_two n
    omega

theorem lucas_mod_three (m : ℕ) : lucas m % 3 = lucas (m % 8) % 3 := by
  have key : ∀ q r : ℕ, lucas (r + 8 * q) % 3 = lucas r % 3 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [show r + 8 * (q + 1) = (r + 8 * q) + 8 by ring, lucas_period, ih]
  conv_lhs => rw [← Nat.mod_add_div m 8]
  exact key _ _

/-- **A twin rung sits at `m ≡ 5` or `7 (mod 8)`**: for odd `m` with `L_m = p` and `p`, `p + 2` prime. -/
theorem twin_rung_mod_eight {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hq : (p + 2).Prime) (hL : lucas m = p) :
    m % 8 = 5 ∨ m % 8 = 7 := by
  have hp2 := hp.two_le
  have h3 : ¬ (3 ∣ p + 2) := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h
    omega
  have hmod := lucas_mod_three m
  rw [hL] at hmod
  have hodd : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
    obtain ⟨n, rfl⟩ := hm; omega
  have l1 : lucas 1 % 3 = 1 := by decide
  have l3 : lucas 3 % 3 = 1 := by decide
  rcases hodd with h | h | h | h
  · exfalso; apply h3
    rw [h, l1] at hmod
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · exfalso; apply h3
    rw [h, l3] at hmod
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · exact Or.inl h
  · exact Or.inr h

/-! ### The twin rungs below 20 -/

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 521) := ⟨by norm_num⟩

/-- **Rungs 5, 7 and 13 are twin rungs**: `(11, 13)`, `(29, 31)`, `(521, 523)`, with `120 · 12²`, `120 · 30²`, `120 · 522²` points on shells
`55`, `377`, `121393`; and the odd rungs 9, 11, 15, 17, 19 are not. -/
theorem lucas_twin_rungs :
    (lucas 5 = 11 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧ Nat.fib 10 = 55 ∧ (rungSet 5).ncard = 120 * (11 * 13 + 1)) ∧
    (lucas 7 = 29 ∧ Nat.Prime 29 ∧ Nat.Prime 31 ∧ Nat.fib 14 = 377 ∧ (rungSet 7).ncard = 120 * (29 * 31 + 1)) ∧
    (lucas 13 = 521 ∧ Nat.Prime 521 ∧ Nat.Prime 523 ∧ Nat.fib 26 = 121393 ∧ (rungSet 13).ncard = 120 * (521 * 523 + 1)) ∧
    (lucas 9 + 2 = 78 ∧ lucas 11 + 2 = 201 ∧ lucas 15 + 2 = 1366 ∧ lucas 17 + 2 = 3573 ∧ lucas 19 + 2 = 9351 ∧
      ¬ Nat.Prime 78 ∧ ¬ Nat.Prime 201 ∧ ¬ Nat.Prime 1366 ∧ ¬ Nat.Prime 3573 ∧ ¬ Nat.Prime 9351) := by
  refine ⟨⟨by decide, by norm_num, by norm_num, by decide, lucas_twin_rung ⟨2, rfl⟩ (by decide)⟩,
    ⟨by decide, by norm_num, by norm_num, by decide, lucas_twin_rung ⟨3, rfl⟩ (by decide)⟩,
    ⟨by decide, by norm_num, by norm_num, by decide, lucas_twin_rung ⟨6, rfl⟩ (by decide)⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- **The twin chain on the golden ladder.** Every odd rung whose Lucas number is a lower twin carries the twin square as its count, and the
twin link reads every table wave one below that count over 120; such rungs sit at `m ≡ 5, 7 (mod 8)`; rungs 5, 7 and 13 are twin rungs;
and only rung 5's twin square is itself a shell of the ladder, `F(12)`, the sixth. -/
theorem ladder_twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∀ (m p : ℕ) [Fact p.Prime], Odd m → (p + 2).Prime → lucas m = p →
      (rungSet m).ncard = 120 * (p * (p + 2) + 1) ∧
      ∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ n : ℕ, n.Prime → b n = lam n / (√(n : ℝ) : ℂ)) ∧
        b p * b (p + 2) = b ((rungSet m).ncard / 120 - 1)) ∧
    (∀ m p : ℕ, Odd m → p.Prime → (p + 2).Prime → lucas m = p → m % 8 = 5 ∨ m % 8 = 7) ∧
    (rungSet 5).ncard = 120 * (11 * 13 + 1) ∧ (rungSet 7).ncard = 120 * (29 * 31 + 1) ∧
    (rungSet 13).ncard = 120 * (521 * 523 + 1) ∧
    (∀ p n : ℕ, p.Prime → (p + 2).Prime → ((p + 1) ^ 2 = Nat.fib n ↔ n = 12 ∧ p = 11)) := by
  obtain ⟨⟨-, -, -, -, h5⟩, ⟨-, -, -, -, h7⟩, ⟨-, -, -, -, h13⟩, -⟩ := lucas_twin_rungs
  refine ⟨fun m p _ hm hq hL => ⟨lucas_twin_rung hm hL, ?_⟩, fun m p hm hp hq hL => twin_rung_mod_eight hm hp hq hL,
    h5, h7, h13, fun p n hp hq => link_fib_iff hp hq⟩
  obtain ⟨b, hb, hbl, hlink⟩ := wave_twin_link hw
  refine ⟨b, hb, hbl, ?_⟩
  rw [lucas_twin_rung hm hL, twin_square, Nat.mul_div_cancel_left _ (by norm_num)]
  exact hlink p Fact.out hq

end RH.TwinLink
