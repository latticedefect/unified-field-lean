import Vendor.Whole.Dec30.GoldenLadder.RungNine
import Vendor.Oct31.ThermoCore

/-!
# Every odd rung whose Lucas number is `2ᵃ` (`a ≤ 2`) times a squarefree odd number

**What the tree had**, used here by name: the identity `L_n² − 5 F_n² = 4 (−1)ⁿ` (`Thermo47.lucas_sq_sub_vendored`, for the
Lucas numbers of `ThermoCore`; the same object as the `lucas` of `Vendor/Whole/Oct30/Lucas.lean` that the ladder uses, joined here
by `lucas_eq_thermo`), quadratic reciprocity at 5 (Mathlib's `ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one`, as `exists_root`
uses it), `lucas_odd_mod5`, the counts at a split prime and at 1, 2, 4 (`count_split`, `card_Tn_one`, `count_two`, `count_four`),
the product across a split prime (`count_mul`), and the rung counts (`rung_count_odd`).

* `split_of_dvd_lucas`: every odd prime dividing a Lucas number of odd index is `±1` modulo 5. From `L_m² = 5 F_m² − 4`, 5 is a
  square modulo `p`, so `p` is a square modulo 5.
* **`count_squarefree`**: for distinct primes `p₁, …, p_k ≡ ±1 (mod 5)` and `a ≤ 2`, there are
  `120 (1 + 4 + ⋯ + 4ᵃ) ∏ (p_i + 1)²` icosians of reduced norm `2ᵃ p₁ ⋯ p_k`; by induction on the primes with `count_mul`.
* **`odd_rung`**: on every odd rung `m` with `L_m = 2ᵃ n`, `a ≤ 2`, `n` odd and squarefree, the shell `F(2m)` of `E₈` in the golden
  window has `120 (1 + ⋯ + 4ᵃ) ∏_{p | n} (p + 1)²` points. Below 80 this is every odd rung but 55 (`11² | L₅₅`).
* The rungs with two or more split primes up to 29: `rung_fifteen` (`L₁₅ = 4 · 11 · 31`), `rung_twentyone` (`4 · 29 · 211`),
  `rung_twentythree` (`139 · 461`), `rung_twentyfive` (`11 · 101 · 151`), `rung_twentyseven` (`4 · 19 · 5779`),
  `rung_twentynine` (`59 · 19489`).

**What it teaches.** The count of a rung is a product of local factors, one per prime of `L_m`: `(p + 1)²` at each split prime, the
two projective lines over `𝔽_p`, and `1 + 4 + ⋯ + 4ᵃ` at the inert 2. The primes of an odd rung are never inert or ramified apart
from 2: `L_m² − 5 F_m² = −4` makes 5 a square modulo each odd one. So every odd rung is a product of split factors and one factor at
2, and the golden window counts the divisors of `L_m` in `ℤ[φ]` by their norms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell Real

local notation "φ" => goldenRatio

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ### The primes of an odd rung split -/

/-- The ladder's Lucas numbers are `ThermoCore`'s. -/
theorem lucas_eq_thermo : ∀ n : ℕ, lucas n = Thermo47.lucas n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [lucas_add_two, Thermo47.lucas, lucas_eq_thermo (n + 1), lucas_eq_thermo n]

theorem lucas_sq_odd {m : ℕ} (hm : Odd m) : lucas m ^ 2 = 5 * (Nat.fib m : ℤ) ^ 2 - 4 := by
  have h := Thermo47.lucas_sq_sub_vendored m
  rw [← lucas_eq_thermo, hm.neg_one_pow] at h
  linarith

/-- The squares modulo 5 are 0, 1, 4. -/
theorem sq_mod_five : ∀ k : ℕ, k < 5 → ∀ s : ZMod 5, (k : ZMod 5) = s * s → k = 0 ∨ k = 1 ∨ k = 4 := by decide

/-- **Every odd prime of an odd rung splits in `ℤ[φ]`.** -/
theorem split_of_dvd_lucas {m : ℕ} (hm : Odd m) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hd : (p : ℤ) ∣ lucas m) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  have h5 : p ≠ 5 := by
    rintro rfl
    obtain ⟨n, rfl⟩ := hm
    have := lucas_odd_mod5 n
    push_cast at hd
    omega
  have hz : ((lucas m : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  have h1 : (5 : ZMod p) * ((Nat.fib m : ℕ) : ZMod p) ^ 2 = 4 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) (lucas_sq_odd hm)
    simp only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at this
    rw [hz] at this
    linear_combination -this
  have h2 : (2 : ZMod p) ≠ 0 := two_ne hp2
  have hF : ((Nat.fib m : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at h1
    apply h2
    have h4 : (2 : ZMod p) ^ 2 = 0 := by linear_combination -h1
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h4
  have hsq5 : IsSquare ((5 : ℕ) : ZMod p) := by
    refine ⟨2 / (Nat.fib m : ZMod p), ?_⟩
    field_simp
    push_cast
    linear_combination h1
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2
  obtain ⟨r, hr⟩ := hrec.2 hsq5
  rw [← ZMod.natCast_mod p 5] at hr
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hne0 : p % 5 ≠ 0 := by
    intro h0
    exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  rcases sq_mod_five (p % 5) hlt r hr with h | h | h
  · exact absurd h hne0
  · exact Or.inl h
  · exact Or.inr h

/-! ### The count at `2ᵃ` times a squarefree product of split primes -/

/-- The factor at the inert 2: `1 + 4 + ⋯ + 4ᵃ`, the norms of the ideals of `ℤ[φ]` dividing `2ᵃ`. -/
def twoFac (a : ℕ) : ℕ := ∑ i ∈ Finset.range (a + 1), 4 ^ i

theorem count_two_pow (a : ℕ) (ha : a ≤ 2) : (Tn (((2 ^ a : ℕ) : ℤ), 0)).card = 120 * twoFac a := by
  interval_cases a
  · simp only [pow_zero, Nat.cast_one, twoFac, zero_add, Finset.sum_range_one]; exact card_Tn_one
  · simp only [pow_one, Nat.cast_ofNat, twoFac, Finset.sum_range_succ, Finset.sum_range_zero]; rw [count_two]; norm_num
  · norm_num only [twoFac, Finset.sum_range_succ, Finset.sum_range_zero]; rw [count_four]

/-- **`120 (1 + ⋯ + 4ᵃ) ∏ (p + 1)²` icosians of reduced norm `2ᵃ ∏ p`**, for distinct primes `p ≡ ±1 (mod 5)`. -/
theorem count_squarefree (a : ℕ) (ha : a ≤ 2) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ (p % 5 = 1 ∨ p % 5 = 4)) :
    (Tn (((2 ^ a * ∏ p ∈ s, p : ℕ) : ℤ), 0)).card = 120 * twoFac a * ∏ p ∈ s, (p + 1) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simpa using count_two_pow a ha
  | insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self p s)
    have ih' := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    have : Fact p.Prime := ⟨hp.1⟩
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hp5 : p ≠ 5 := by rintro rfl; omega
    obtain ⟨P⟩ := exists_gprime p hp.2
    have hcop : ((2 ^ a * ∏ q ∈ s, q : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      rcases (Nat.Prime.dvd_mul hp.1).1 hd with h2 | hprod
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 (hp.1.dvd_of_dvd_pow h2))
      · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.1.prime _).1 hprod
        have hqp := (Nat.prime_dvd_prime_iff_eq hp.1 (hs q (Finset.mem_insert_of_mem hq)).1).1 hpq
        exact hps (hqp ▸ hq)
    have hm := count_mul P hp2 hp5 (2 ^ a * ∏ q ∈ s, q) hcop
    rw [count_split P hp2 hp5, ih'] at hm
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    have e : ((2 ^ a * (p * ∏ q ∈ s, q) : ℕ) : ℤ) = ((2 ^ a * ∏ q ∈ s, q : ℕ) : ℤ) * p := by push_cast; ring
    rw [e]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 120 by norm_num)
    rw [hm]; ring

/-- The same, for the icosians of squared length `2ᵃ ∏ p` as real quaternions. -/
theorem squarefree_ncard (a : ℕ) (ha : a ≤ 2) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ (p % 5 = 1 ∨ p % 5 = 4)) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 2 ^ a * ∏ p ∈ s, (p : ℝ)}.ncard =
      120 * twoFac a * ∏ p ∈ s, (p + 1) ^ 2 := by
  rw [← count_squarefree a ha s hs, ← ncard_icosian]
  push_cast
  rfl

/-! ### The odd rungs -/

/-- **A rung from the factors of its Lucas number.** -/
theorem rung_of_factors {m : ℕ} (hm : Odd m) (a : ℕ) (ha : a ≤ 2) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ (p % 5 = 1 ∨ p % 5 = 4)) (hL : lucas m = ((2 ^ a * ∏ p ∈ s, p : ℕ) : ℤ)) :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < φ⁻¹}.ncard =
      120 * twoFac a * ∏ p ∈ s, (p + 1) ^ 2 := by
  rw [rung_count_odd hm, hL, Int.cast_natCast, ncard_icosian, count_squarefree a ha s hs]

/-- **Every odd rung whose Lucas number is `2ᵃ n`, `a ≤ 2`, `n` odd and squarefree**: the shell `F(2m)` of `E₈` in the golden
window has `120 (1 + ⋯ + 4ᵃ) ∏_{p | n} (p + 1)²` points. -/
theorem odd_rung {m : ℕ} (hm : Odd m) (a n : ℕ) (ha : a ≤ 2) (hn : Squarefree n) (hodd : Odd n)
    (hL : lucas m = 2 ^ a * n) :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < φ⁻¹}.ncard =
      120 * twoFac a * ∏ p ∈ n.primeFactors, (p + 1) ^ 2 := by
  have hs : ∀ p ∈ n.primeFactors, p.Prime ∧ (p % 5 = 1 ∨ p % 5 = 4) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpn)
    refine ⟨hpp, split_of_dvd_lucas hm p hp2 ?_⟩
    rw [hL]
    exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hpn) _
  apply rung_of_factors hm a ha _ hs
  rw [Nat.prod_primeFactors_of_squarefree hn, hL]
  push_cast; rfl

theorem rung_hs (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) (h5 : ∀ p ∈ s, p % 5 = 1 ∨ p % 5 = 4) :
    ∀ p ∈ s, p.Prime ∧ (p % 5 = 1 ∨ p % 5 = 4) := fun p hp => ⟨h p hp, h5 p hp⟩

/-- **Rung 15**: `L₁₅ = 1364 = 4 · 11 · 31`, `120 · 21 · 12² · 32²` points. -/
theorem rung_fifteen :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 15) ∧ across v < φ⁻¹}.ncard = 120 * 21 * (12 ^ 2 * 32 ^ 2) := by
  rw [rung_of_factors (by decide) 2 le_rfl {11, 31}
    (rung_hs _ (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num)
      (by decide)) (by decide)]
  decide

/-- **Rung 21**: `L₂₁ = 24476 = 4 · 29 · 211`, `120 · 21 · 30² · 212²` points. -/
theorem rung_twentyone :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 21) ∧ across v < φ⁻¹}.ncard = 120 * 21 * (30 ^ 2 * 212 ^ 2) := by
  rw [rung_of_factors (by decide) 2 le_rfl {29, 211}
    (rung_hs _ (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num)
      (by decide)) (by decide)]
  decide

/-- **Rung 23**: `L₂₃ = 64079 = 139 · 461`, `120 · 140² · 462²` points. -/
theorem rung_twentythree :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 23) ∧ across v < φ⁻¹}.ncard = 120 * (140 ^ 2 * 462 ^ 2) := by
  rw [rung_of_factors (by decide) 0 (by norm_num) {139, 461}
    (rung_hs _ (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num)
      (by decide)) (by decide)]
  decide

/-- **Rung 25**: `L₂₅ = 167761 = 11 · 101 · 151`, `120 · 12² · 102² · 152²` points. -/
theorem rung_twentyfive :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 25) ∧ across v < φ⁻¹}.ncard =
      120 * (12 ^ 2 * 102 ^ 2 * 152 ^ 2) := by
  rw [rung_of_factors (by decide) 0 (by norm_num) {11, 101, 151}
    (rung_hs _ (by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num)
      (by decide)) (by decide)]
  decide

/-- **Rung 27**: `L₂₇ = 439204 = 4 · 19 · 5779`, `120 · 21 · 20² · 5780²` points. -/
theorem rung_twentyseven :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 27) ∧ across v < φ⁻¹}.ncard = 120 * 21 * (20 ^ 2 * 5780 ^ 2) := by
  rw [rung_of_factors (by decide) 2 le_rfl {19, 5779}
    (rung_hs _ (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num)
      (by decide)) (by decide)]
  decide

/-- **Rung 29**: `L₂₉ = 1149851 = 59 · 19489`, `120 · 60² · 19490²` points. -/
theorem rung_twentynine :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 29) ∧ across v < φ⁻¹}.ncard = 120 * (60 ^ 2 * 19490 ^ 2) := by
  rw [rung_of_factors (by decide) 0 (by norm_num) {59, 19489}
    (rung_hs _ (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num)
      (by decide)) (by decide)]
  decide

end RH.GoldenLadder

end
