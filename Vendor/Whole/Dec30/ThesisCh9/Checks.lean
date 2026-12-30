import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Thesis chapter 9: the arithmetic behind its shells, its composite Hecke degrees and its loop-coefficient primes

Tom, 2026-12-30: "so prove it all in lean". The review of `thesis_final` ch. 9 checked these outside Lean; here they are proved.

**§9.5.10b, the empty FCC shells.** The chapter finds the FCC lattice empty at `d² = 28` and reads it as "the gauge gap".
* `not_sum_three_sq`: no integers have `x² + y² + z² = 4ᵃ(8b + 7)` (the easy half of Legendre's three-square theorem: squares
  are `0, 1, 4 mod 8`, and a sum `≡ 0 mod 4` forces all three even).
* `fcc_empty`: so the FCC norms `28, 60, 92, 112, 124, 156, 188` (all `≤ 200` of that form) carry no point; an integer point of
  even norm has even coordinate sum (`fcc_parity`), so these are the FCC lattice's empty shells.
* `fcc_shells`, `fcc_cumulative`: the counts on the first fifteen shells, `12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0,
  48`, and `248` points on the first twelve.

**§9.5.10b, the composite Hecke degrees.** On a Brandt tower the photon is an eigenvector of `T n` with value `σ₁(n)`
(`RH.NaturalHodge` `BrandtTower.photon_eigen`), so the degree of `T n` is `σ₁(n)` whatever the level.
`sigma_degrees`: `σ₁(12) = 28`, `σ₁(14) = σ₁(15) = 24`, `σ₁(28) = 56`, `σ₁(60) = σ₁(92) = 168`, `σ₁(188) = 336`,
`σ₁(210) = 576`. The chapter's readings of these as `dim E₇`, `|PSL(2, 7)|`, `24²` are readings of divisor sums.

**§9.5.4, the "cross-loop prime pattern".** The chapter reads the elliptic leading coefficients `c₂ = 3360` (`C₄`, `ℙ⁷[4]`)
and `10103940` (`C₅`, `ℙ¹¹[6]`) as carrying "the first ℓ framework primes", and predicts `13` for `C₆` on `ℙ¹³[7]`.
* `c2_four`, `c2_six`: `2⁴ · 3360 = 4⁴ · 5 · 6 · 7` and `2⁸ · 10103940 = 6⁶ · 7 ⋯ 11`: both are `nⁿ (n + 1) ⋯ (2n − 1)` over a power
  of 2.
* `primeFactors_window`: for every `n ≥ 1` the primes of `nⁿ (n + 1) ⋯ (2n − 1)` are exactly the primes below `2n`.
So the pattern is forced by the degree: `{2, 3, 5, 7}` at `n = 4`, `{2, …, 11}` at `n = 6`, and `13` at `n = 7` necessarily
(`primes_seven`). It tests nothing. (Here `c₂` is matched to this form at the two printed values only.)

**§9.5.7, the `C₅` correction `2/13`.** `fractions_within`: with `C₄` from Laporta (to 18 digits), exactly 17 reduced fractions
`a/b`, `0 < a < b ≤ 20`, put `−3C₄ + a/b` within one standard error of Volkov's `5.891(61)`, `2/13` among them. A correction
chosen from small fractions to land in that window is not selected by it.

**Triviality check.** `not_sum_three_sq` is a real proof by descent; the counts are kernel computations; `primeFactors_window`
is proved for every `n`.
-/

set_option autoImplicit false

namespace RH.ThesisCh9

/-! ## Three squares -/

theorem three_sq_mod_eight : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide

theorem sq_mod_four (x : ℤ) : (Even x ∧ x ^ 2 % 4 = 0) ∨ (Odd x ∧ x ^ 2 % 4 = 1) := by
  rcases Int.even_or_odd x with hx | hx
  · left
    obtain ⟨k, rfl⟩ := hx
    refine ⟨⟨k, rfl⟩, ?_⟩
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    rw [this]; omega
  · exact Or.inr ⟨hx, Int.sq_mod_four_eq_one_of_odd hx⟩

/-- **The easy half of Legendre's theorem**: `x² + y² + z² ≠ 4ᵃ(8b + 7)`. -/
theorem not_sum_three_sq (a b : ℕ) : ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    intro x y z h
    have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
    push_cast at h8
    have e8 : (8 : ZMod 8) = 0 := by decide
    simp only [one_mul, e8, zero_mul, zero_add] at h8
    exact three_sq_mod_eight _ _ _ h8
  | succ a ih =>
    intro x y z h
    have h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by
      rw [h, pow_succ]; simp [mul_assoc, Int.mul_emod_right, mul_comm]
    have hsum : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = (x ^ 2 % 4 + y ^ 2 % 4 + z ^ 2 % 4) % 4 := by omega
    have ev : ∀ w : ℤ, w ^ 2 % 4 = 0 → Even w := fun w hw => by
      rcases sq_mod_four w with ⟨he, -⟩ | ⟨-, h1⟩
      · exact he
      · omega
    have hX := sq_mod_four x
    have hY := sq_mod_four y
    have hZ := sq_mod_four z
    have hx0 : x ^ 2 % 4 = 0 := by
      rcases hX with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases hY with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases hZ with ⟨-, h3⟩ | ⟨-, h3⟩ <;> omega
    have hy0 : y ^ 2 % 4 = 0 := by
      rcases hX with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases hY with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases hZ with ⟨-, h3⟩ | ⟨-, h3⟩ <;> omega
    have hz0 : z ^ 2 % 4 = 0 := by
      rcases hX with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases hY with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases hZ with ⟨-, h3⟩ | ⟨-, h3⟩ <;> omega
    obtain ⟨x', rfl⟩ := ev x hx0
    obtain ⟨y', rfl⟩ := ev y hy0
    obtain ⟨z', rfl⟩ := ev z hz0
    apply ih x' y' z'
    have : (x' + x') ^ 2 + (y' + y') ^ 2 + (z' + z') ^ 2 = 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) := by ring
    rw [this, show (4 : ℤ) ^ (a + 1) = 4 ^ a * 4 from pow_succ 4 a] at h
    linarith

/-- An integer point of even norm has even coordinate sum: it is a point of the FCC lattice. -/
theorem fcc_parity (x y z : ℤ) (h : Even (x ^ 2 + y ^ 2 + z ^ 2)) : Even (x + y + z) := by
  have e : x + y + z = (x ^ 2 + y ^ 2 + z ^ 2) - (x * (x - 1) + y * (y - 1) + z * (z - 1)) := by ring
  rw [e]
  refine h.sub ?_
  exact ((Int.even_mul_pred_self x).add (Int.even_mul_pred_self y)).add (Int.even_mul_pred_self z)

/-- **The empty FCC shells up to norm 200**: `28, 60, 92, 112, 124, 156, 188` are `4ᵃ(8b + 7)`, so no integer point has them. -/
theorem fcc_empty : ∀ n ∈ ({28, 60, 92, 112, 124, 156, 188} : Finset ℤ), ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 ≠ n := by
  intro n hn x y z
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact_mod_cast not_sum_three_sq 1 0 x y z
  · exact_mod_cast not_sum_three_sq 1 1 x y z
  · exact_mod_cast not_sum_three_sq 1 2 x y z
  · exact_mod_cast not_sum_three_sq 2 0 x y z
  · exact_mod_cast not_sum_three_sq 1 3 x y z
  · exact_mod_cast not_sum_three_sq 1 4 x y z
  · exact_mod_cast not_sum_three_sq 1 5 x y z

/-! ## The first fifteen FCC shells -/

/-- The points of the FCC lattice (even coordinate sum) in the box `[−6, 6]³`, which holds every point of norm `≤ 36`. -/
def fccBox : List (ℤ × ℤ × ℤ) :=
  ((List.range 13).map (fun i : ℕ => (i : ℤ) - 6)).flatMap fun x =>
    ((List.range 13).map (fun i : ℕ => (i : ℤ) - 6)).flatMap fun y =>
      ((List.range 13).map (fun i : ℕ => (i : ℤ) - 6)).filterMap fun z =>
        if (x + y + z) % 2 = 0 then some (x, y, z) else none

/-- The number of FCC points of norm `n`. -/
def fccShell (n : ℤ) : ℕ := (fccBox.filter fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n).length

/-- **The first fifteen shells** (norms `2, 4, …, 30`). -/
theorem fcc_shells :
    (List.range 15).map (fun k : ℕ => fccShell (2 * ((k : ℤ) + 1))) =
      [12, 6, 24, 12, 24, 8, 48, 6, 36, 24, 24, 24, 72, 0, 48] := by decide +kernel

/-- **`248` points on the first twelve shells.** -/
theorem fcc_cumulative : ((List.range 12).map (fun k : ℕ => fccShell (2 * ((k : ℤ) + 1)))).sum = 248 := by decide +kernel

/-! ## The composite Hecke degrees are divisor sums -/

theorem sigma_degrees :
    ArithmeticFunction.sigma 1 12 = 28 ∧ ArithmeticFunction.sigma 1 14 = 24 ∧ ArithmeticFunction.sigma 1 15 = 24 ∧
      ArithmeticFunction.sigma 1 28 = 56 ∧ ArithmeticFunction.sigma 1 60 = 168 ∧ ArithmeticFunction.sigma 1 92 = 168 ∧
      ArithmeticFunction.sigma 1 188 = 336 ∧ ArithmeticFunction.sigma 1 210 = 576 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## The loop-coefficient primes are forced -/

theorem c2_four : 2 ^ 4 * 3360 = 4 ^ 4 * (5 * 6 * 7) := by norm_num

theorem c2_six : 2 ^ 8 * 10103940 = 6 ^ 6 * (7 * 8 * 9 * 10 * 11) := by norm_num

/-- **The primes of `nⁿ (n + 1) ⋯ (2n − 1)` are exactly the primes below `2n`.** -/
theorem primeFactors_window (n : ℕ) (hn : 1 ≤ n) :
    (n ^ n * ∏ k ∈ Finset.Ico (n + 1) (2 * n), k).primeFactors = (Finset.range (2 * n)).filter Nat.Prime := by
  have hprod : (∏ k ∈ Finset.Ico (n + 1) (2 * n), k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k hk => by have := (Finset.mem_Ico.1 hk).1; omega
  have hpow : n ^ n ≠ 0 := pow_ne_zero _ (by omega)
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    refine ⟨?_, hp⟩
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
    · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h); omega
    · obtain ⟨k, hk, hpk⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
      have := Nat.le_of_dvd (by have := (Finset.mem_Ico.1 hk).1; omega) hpk
      have := (Finset.mem_Ico.1 hk).2; omega
  · rintro ⟨hlt, hp⟩
    refine ⟨hp, ?_, mul_ne_zero hpow hprod⟩
    by_cases hpn : p ∣ n
    · exact Dvd.dvd.mul_right (dvd_pow hpn (by omega)) _
    · apply Dvd.dvd.mul_left
      apply (Prime.dvd_finsetProd_iff hp.prime _).2
      by_cases hle : n < p
      · exact ⟨p, Finset.mem_Ico.2 ⟨hle, hlt⟩, dvd_rfl⟩
      · push Not at hle
        refine ⟨p * (n / p + 1), Finset.mem_Ico.2 ⟨?_, ?_⟩, dvd_mul_right _ _⟩
        · have := Nat.lt_mul_div_succ n hp.pos; linarith
        · have h1 : p * (n / p) ≤ n := Nat.mul_div_le n p
          have h2 : p * (n / p) ≠ n := fun h => hpn ⟨n / p, h.symm⟩
          have e : p * (n / p + 1) = p * (n / p) + p := by ring
          rw [e]
          omega

/-- At `n = 7` (`ℙ¹³[7]`) the primes are `2, 3, 5, 7, 11, 13`: the "prediction" of `13` is the window. -/
theorem primes_seven :
    (7 ^ 7 * ∏ k ∈ Finset.Ico 8 14, k).primeFactors = {2, 3, 5, 7, 11, 13} := by
  rw [show (14 : ℕ) = 2 * 7 by rfl, primeFactors_window 7 (by norm_num)]
  decide

/-! ## The `C₅` window -/

/-- Laporta's `C₄` to 18 digits. -/
def c4 : ℚ := -1912245764926445574 / 10 ^ 18

/-- The reduced fractions `a/b`, `0 < a < b ≤ 20`, with `−3C₄ + a/b` within `0.061` of `5.891`. -/
def window : List (ℕ × ℕ) :=
  ((List.range 21).flatMap fun b => (List.range b).map fun a => (a, b)).filter fun ab =>
    0 < ab.1 ∧ Nat.gcd ab.1 ab.2 = 1 ∧ |(-3 * c4 + (ab.1 : ℚ) / ab.2) - 5891 / 1000| ≤ 61 / 1000

/-- **Seventeen small fractions land in Volkov's window, `2/13` among them.** -/
theorem fractions_within : window.length = 17 ∧ (2, 13) ∈ window := by decide +kernel

end RH.ThesisCh9
