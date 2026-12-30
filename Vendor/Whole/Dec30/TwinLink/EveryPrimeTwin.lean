import Vendor.Whole.Dec30.TwinLink.OneChain
import Vendor.Whole.Dec30.IcosianPrimes.EveryPrime
import Vendor.Whole.Dec30.GoldenLadder.EverySplit

/-!
# The twin chain at every prime: the vacuum counts the icosians, and the twin square counts those of every split lower twin

Tom, 2026-12-30: "wire every_prime into the twin chain".

The twin chain (`twin_chain`, join 436) had one coincidence at its centre: at `(11, 13)` the twin middle `K = 12`, free light's value at the
lower twin, is the number of pentagon steps of shell 55. With the count at every prime (`RH.IcosianPrimes.every_prime`, join 446) it is
no coincidence and not tied to 11.

**What was there**, used by name: `twin_chain`, `wave_twin_link`, `middle_is_vacuum`, `twin_square`, `twin_is_vacuum_square`,
`shell_is_twin_square` (this folder); `RH.IcosianPrimes.every_prime` (`120 (N π + 1)` at every prime of `ℤ[φ]`, any totally positive
generator); `RH.IcosianPrimes.inert_count`; `RH.GoldenLadder.split_count` (`120 (p + 1)²` icosians of squared length `p` at every
split `p`), `card_T`, `GPrime`.

* **`vacuum_counts_every_prime`**: at every prime `π` the icosians of reduced norm `π` number `120 · (N⁰ + N¹)`, `N = N π`: 120 times
  free light's value at the norm (`middle_is_vacuum` read at `p`, `ℓ²`, `4`, `5`).
* **`twin_square_counts`**: for every twin pair `(p, p + 2)` whose lower twin splits (`p ≡ ±1 (mod 5)`), the icosians of squared length
  `p` number `120 (p (p + 2) + 1)`, `120` times the square of the twin middle, the vacuum at `p`. Shell 55's `120 · 144` is the case 11.
* `inert_twin`: when the lower twin is inert the count is `120 (p² + 1)`, which is not `120 (p + 1)²`: the twin square counts the
  icosians exactly at a split lower twin.
* `twin_has_split`: every twin pair beyond `(5, 7)` has a split twin (the lower one when `p ≡ ±1`, the upper when `p ≡ 2 (mod 5)`).
* **`twin_chain_every_prime`**: for every table wave and every twin pair with a split lower twin: the wave's twin link reads `b` at
  `K² − 1`; `K = p + 1` is the vacuum at `p`; each prime above `p` carries `120 K` icosians, `p` itself `120 K²`, so the twin link reads
  the wave one below the count divided by 120.
* **`twin_chain_primes`**: `twin_chain` together with all of this.

**What it teaches.** The middle of a twin pair is the Hecke degree at the lower twin. On the waves' side it is the vacuum a twin product
sits one below, `p (p + 2) = K² − 1`; on the icosians' side, when `p` splits into two primes of norm `p`, each carries `K` steps up to
units and their products are the `K²` icosians of squared length `p`. So the argument at which the wave's twin link reads `b` is one
below the number of icosians of the lower twin (divided by the 120 units), for every split lower twin, not only 11. When the lower
twin is inert the one prime above it has norm `p²` and `p² + 1` steps, and the square does not appear.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => goldenRatio

/-- The set of icosians of squared length `c`. -/
def icoSet (c : ℝ) : Set (Quaternion ℝ) := {x | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = c}

theorem vac (n : ℕ) (hn : 1 < n) : (n : ℝ) ^ (0 : ℝ) + (n : ℝ) ^ (1 - 0 : ℝ) = (n : ℝ) + 1 := by
  rw [middle_is_vacuum hn]; push_cast; ring

/-- **The vacuum counts the icosians at every prime**: `120 (N⁰ + N¹)` icosians of reduced norm `π`, `N = N π`, for every prime `π`
of `ℤ[φ]` and every totally positive generator. -/
theorem vacuum_counts_every_prime :
    (∀ (p : ℕ) [Fact p.Prime] (P : RH.GoldenLadder.GPrime p), p ≠ 2 → p ≠ 5 → ∀ k : ℤ,
      ((icoSet ((φ ^ 2) ^ k * RH.SeedShell.gold P.q)).ncard : ℝ) = 120 * ((p : ℝ) ^ (0 : ℝ) + (p : ℝ) ^ (1 - 0 : ℝ))) ∧
    (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → (l % 5 = 2 ∨ l % 5 = 3) → ∀ k : ℤ,
      ((icoSet ((φ ^ 2) ^ k * l)).ncard : ℝ) = 120 * (((l ^ 2 : ℕ) : ℝ) ^ (0 : ℝ) + ((l ^ 2 : ℕ) : ℝ) ^ (1 - 0 : ℝ))) ∧
    (∀ k : ℤ, ((icoSet ((φ ^ 2) ^ k * 2)).ncard : ℝ) = 120 * (((4 : ℕ) : ℝ) ^ (0 : ℝ) + ((4 : ℕ) : ℝ) ^ (1 - 0 : ℝ))) ∧
    (∀ k : ℤ, ((icoSet ((φ ^ 2) ^ k * (2 + φ))).ncard : ℝ) =
      120 * (((5 : ℕ) : ℝ) ^ (0 : ℝ) + ((5 : ℕ) : ℝ) ^ (1 - 0 : ℝ))) := by
  obtain ⟨h1, h2, h3, h4⟩ := RH.IcosianPrimes.every_prime
  refine ⟨fun p _ P hp2 hp5 k => ?_, fun l hl h2' h5 k => ?_, fun k => ?_, fun k => ?_⟩
  · have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [vac p hp, icoSet, h1 p P hp2 hp5 k]; push_cast; ring
  · have hl1 : 1 < l ^ 2 := Nat.one_lt_pow (by norm_num) (Fact.out : l.Prime).one_lt
    rw [vac (l ^ 2) hl1, icoSet, h2 l h2' h5 k]; push_cast; ring
  · rw [vac 4 (by norm_num), icoSet, h3 k]; push_cast; ring
  · rw [vac 5 (by norm_num), icoSet, h4 k]; push_cast; ring

/-- **The twin square counts the icosians of every split lower twin**: `120 (p (p + 2) + 1)` icosians of squared length `p`, the square of
the twin middle, the vacuum at `p`. -/
theorem twin_square_counts (p : ℕ) [hp : Fact p.Prime] (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    (icoSet p).ncard = 120 * (p * (p + 2) + 1) ∧
    ((icoSet p).ncard : ℝ) = 120 * ((p : ℝ) ^ (0 : ℝ) + (p : ℝ) ^ (1 - 0 : ℝ)) ^ 2 := by
  have h := RH.GoldenLadder.split_count p h5
  have e : (icoSet p).ncard = 120 * (p * (p + 2) + 1) := by rw [icoSet, h, twin_square]
  refine ⟨e, ?_⟩
  rw [e, ← twin_is_vacuum_square hp.out.one_lt]; push_cast; ring

/-- At an inert lower twin the count is `120 (p² + 1)`, not `120 (p + 1)²`. -/
theorem inert_twin (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    (icoSet p).ncard = 120 * (p ^ 2 + 1) ∧ (icoSet p).ncard ≠ 120 * (p * (p + 2) + 1) := by
  have h := RH.IcosianPrimes.inert_count p h2 h5
  have e : (icoSet p).ncard = 120 * (p ^ 2 + 1) := h
  refine ⟨e, ?_⟩
  rw [e]
  have := hp.out.pos
  intro h'
  nlinarith

/-- **Every twin pair beyond `(5, 7)` has a split twin.** -/
theorem twin_has_split {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 < p) :
    (p % 5 = 1 ∨ p % 5 = 4) ∨ ((p + 2) % 5 = 1 ∨ (p + 2) % 5 = 4) := by
  have hp5 : p % 5 ≠ 0 := by
    intro h
    have h' : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 h'
    omega
  have hq5 : (p + 2) % 5 ≠ 0 := by
    intro h
    have h' : 5 ∣ p + 2 := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).1 h'
    omega
  omega

/-- **The twin chain at every split lower twin.** For every table wave and every twin pair `(p, p + 2)` with `p ≡ ±1 (mod 5)`: the wave's
twin link reads `b` at `K² − 1`; `K = p + 1` is the vacuum at `p`; each prime above `p` carries `120 K` icosians and `p` itself
`120 K²`, one above the argument of the twin link, times the 120 units. -/
theorem twin_chain_every_prime {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) {p : ℕ} [hp : Fact p.Prime]
    (hq : (p + 2).Prime) (h5 : p % 5 = 1 ∨ p % 5 = 4) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ n : ℕ, n.Prime → b n = lam n / (√(n : ℝ) : ℂ)) ∧ b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    (p : ℝ) ^ (0 : ℝ) + (p : ℝ) ^ (1 - 0 : ℝ) = ((p + 1 : ℕ) : ℝ) ∧
    (∀ P : RH.GoldenLadder.GPrime p, (RH.GoldenLadder.Tn P.q).card = 120 * (p + 1)) ∧
    (icoSet p).ncard = 120 * (p + 1) ^ 2 ∧
    (icoSet p).ncard = 120 * (((p + 1) ^ 2 - 1) + 1) := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp5 : p ≠ 5 := by rintro rfl; omega
  obtain ⟨b, hb, hbl, hlink⟩ := wave_twin_link hw
  have hc : (icoSet p).ncard = 120 * (p + 1) ^ 2 := RH.GoldenLadder.split_count p h5
  refine ⟨⟨b, hb, hbl, hlink p hp.out hq⟩, middle_is_vacuum hp.out.one_lt,
    fun P => RH.GoldenLadder.card_T P hp2 hp5, hc, ?_⟩
  rw [hc, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.succ_pos p))]

/-- **The twin chain with every prime.** `twin_chain` for the wave, the vacuum counting the icosians at every prime of `ℤ[φ]`, the twin
square counting them at every split lower twin, and a split twin in every pair beyond `(5, 7)`. -/
theorem twin_chain_primes {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) {t : ℝ} (ht : 0 < t) (v : NNReal) :
    -- the twin chain (join 436)
    ((∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
        ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
      ∀ K : ℝ, 2 ≤ K → 4 * π * K - 2 * π / K - π / K ^ 3 ≤ 4 * π * √(K ^ 2 - 1) ∧
        4 * π * √(K ^ 2 - 1) ≤ 4 * π * K - 2 * π / K) ∧
    -- the vacuum counts the icosians at every split prime
    (∀ (p : ℕ) [Fact p.Prime] (P : RH.GoldenLadder.GPrime p), p ≠ 2 → p ≠ 5 →
      ((RH.GoldenLadder.Tn P.q).card : ℝ) = 120 * ((p : ℝ) ^ (0 : ℝ) + (p : ℝ) ^ (1 - 0 : ℝ))) ∧
    -- the twin square counts the icosians of every split lower twin
    (∀ (p : ℕ) [Fact p.Prime], (p + 2).Prime → (p % 5 = 1 ∨ p % 5 = 4) →
      (icoSet p).ncard = 120 * (p * (p + 2) + 1)) ∧
    -- every twin pair beyond (5, 7) has a split twin
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 5 < p → (p % 5 = 1 ∨ p % 5 = 4) ∨ ((p + 2) % 5 = 1 ∨ (p + 2) % 5 = 4)) := by
  obtain ⟨⟨h1, -⟩, h2, -⟩ := twin_chain hw ht v
  refine ⟨⟨h1, h2⟩, fun p _ P hp2 hp5 => ?_, fun p _ _ h5 => (twin_square_counts p h5).1,
    fun p hp hq h5 => twin_has_split hp hq h5⟩
  rw [vac p (Fact.out : p.Prime).one_lt, RH.GoldenLadder.card_T P hp2 hp5]; push_cast; ring

end RH.TwinLink
