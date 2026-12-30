import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.CharP.Lemmas

/-!
# One rule at each prime: `x² = Px − Q`, with `φ` and Frobenius as two of its cases

Tom, 2026-12-30: "so it all of number theory just frobeienuz is thjus tthe phi^(interer) and the phi idnetitiest that build everything and we just see a shadow", "its shows the communicatie and addition with the phi identities", "and the imaginary", "see if you can put it all in lean".

Everything here is proved in place from Mathlib. The tree has these facts already, used nowhere below and listed so they can be found: `RH.LucasDiophantine.heckePow_eq_lucasU` (Hecke's harmonics are Lucas sequences), `RH.LucasDiophantine.lucas_norm` (the norm equation), `RH.PositiveGeometry.frob_golden_of_rule`, `frob_root` (Frobenius on a root mod `p`), `RH.GluedGenus.five_isSquare_iff_vendored` (reciprocity at `5`).

**1. Two numbers fix every power.** `seq P Q` is `U₀ = 0`, `U₁ = 1`, `U_{n+2} = P U_{n+1} − Q U_n`.
* **`pow_rule`**: if `x² = Px − Q` then `x^{n+1} = U_{n+1} x − Q U_n`, in any commutative ring.
* **`phi_pow`**: `φ` is the case `P = 1`, `Q = −1`: `φ^{n+1} = F_{n+1} φ + F_n`. Multiplying by `φ` is adding: `phi_add`, `φ^{n+2} = φ^{n+1} + φⁿ`.
* **`power_sums`**: Frobenius at `p` is the case `P = a_p`, `Q = p`: the power sums `αᵏ + βᵏ` of its two roots follow `V_{k+2} = a_p V_{k+1} − p V_k` from `V₀ = 2`, `V₁ = a_p`.
* **`same_mass_pow`**: `(αᵏ + βᵏ)² − (αᵏ − βᵏ)² = 4(αβ)ᵏ`: the shadow squared less the hidden part squared is fixed by `Q` alone.

**2. Real or imaginary.**
* **`turn`**: if `P² < 4Q` (real `P`, `Q`) every root `z` of `z² − Pz + Q = 0` has `Im z ≠ 0`, `Re z = P/2`, `|z|² = Q`, and `z + z̄ = P`: the two roots are a turn and its mirror, of size `√Q`, and their sum, the shadow, is real.
* **`boost`**: if `P² > 4Q` the two roots are real and different, and their product is `Q`: one grows as the other shrinks.
* `phi_is_boost`: `φ` has `P² − 4Q = 5 > 0`. `hasse_is_turn`: a Frobenius with `a² < 4p` has `P² − 4Q < 0`.

**3. Frobenius on `φ` itself.** **`phi_frobenius`**: in a field of characteristic `p ∉ {2, 5}`, a root of `x² = x + 1` has `xᵖ = x` when `p ≡ ±1 (mod 5)` and `xᵖ = 1 − x` when `p ≡ ±2`: raising to the `p`-th power either fixes `φ` or flips it to its partner `−1/φ`. The steps: `(2x − 1)² = 5`; `(2x − 1)ᵖ = 2xᵖ − 1` (Frobenius adds); `(2x − 1)ᵖ = 5^{(p−1)/2}(2x − 1)`; Euler's criterion; reciprocity at `5` (`five_square_iff`).

**What it teaches.** `φ` and Frobenius obey one law, and the law keeps both adding and multiplying. Which side of `P² = 4Q` a root is on decides whether it is a boost, as `φ` is, or a turn, as every Frobenius on a curve is; what we see of a turn is its sum `P`.

**Triviality check.** `pow_rule` and `same_mass_pow` are algebra; `turn` and `boost` are the quadratic formula; `phi_frobenius` is Euler's criterion with reciprocity. The content is that one statement covers `φ`, Frobenius and the turn.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneRule

open Real

/-! ## 1. Two numbers fix every power -/

/-- `U₀ = 0`, `U₁ = 1`, `U_{n+2} = P U_{n+1} − Q U_n`. -/
def seq {R : Type*} [CommRing R] (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => P * seq P Q (n + 1) - Q * seq P Q n

/-- **Two numbers fix every power**: `x² = Px − Q` gives `x^{n+1} = U_{n+1} x − Q U_n`. -/
theorem pow_rule {R : Type*} [CommRing R] {P Q x : R} (hx : x ^ 2 = P * x - Q) (n : ℕ) :
    x ^ (n + 1) = seq P Q (n + 1) * x - Q * seq P Q n := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [pow_succ, ih, show n + 1 + 1 = n + 2 from rfl, seq]
    linear_combination (seq P Q (n + 1)) * hx

/-- `φ² = φ + 1`. -/
theorem phi_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [goldenRatio]
  linear_combination h / 4

/-- **Multiplying by `φ` is adding**: `φ^{n+2} = φ^{n+1} + φⁿ`. -/
theorem phi_add (n : ℕ) : goldenRatio ^ (n + 2) = goldenRatio ^ (n + 1) + goldenRatio ^ n := by
  rw [pow_add, phi_sq, pow_succ]; ring

/-- `U(1, −1)` is Fibonacci. -/
theorem seq_fib (n : ℕ) : seq (1 : ℝ) (-1) n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => simp [seq]
  | more n h1 h2 =>
    rw [seq, h1, h2, Nat.fib_add_two]; push_cast; ring

/-- **`φ` is the case `P = 1`, `Q = −1`**: `φ^{n+1} = F_{n+1} φ + F_n`. -/
theorem phi_pow (n : ℕ) : goldenRatio ^ (n + 1) = Nat.fib (n + 1) * goldenRatio + Nat.fib n := by
  have h := pow_rule (P := (1 : ℝ)) (Q := -1) (x := goldenRatio) (by rw [phi_sq]; ring) n
  rw [h, seq_fib, seq_fib]; ring

/-- **Frobenius at `p` is the case `P = a`, `Q = p`**: the power sums of the two roots `α + β = a`, `αβ = p`. -/
theorem power_sums {R : Type*} [CommRing R] {α β a q : R} (hs : α + β = a) (hp : α * β = q) (k : ℕ) :
    α ^ (k + 2) + β ^ (k + 2) = a * (α ^ (k + 1) + β ^ (k + 1)) - q * (α ^ k + β ^ k) ∧
      α ^ 0 + β ^ 0 = 2 ∧ α ^ 1 + β ^ 1 = a := by
  refine ⟨?_, by norm_num, by rw [pow_one, pow_one, hs]⟩
  rw [← hs, ← hp]; ring

/-- **The shadow squared less the hidden part squared is fixed by `Q`**: `(αᵏ + βᵏ)² − (αᵏ − βᵏ)² = 4(αβ)ᵏ`. -/
theorem same_mass_pow {R : Type*} [CommRing R] (α β : R) (k : ℕ) :
    (α ^ k + β ^ k) ^ 2 - (α ^ k - β ^ k) ^ 2 = 4 * (α * β) ^ k := by
  rw [mul_pow]; ring

/-! ## 2. Real or imaginary -/

/-- **Below the line `P² = 4Q` a root is a turn**: imaginary part not zero, real part `P/2`, size `√Q`, and with its mirror
it sums to `P`. -/
theorem turn {P Q : ℝ} (h : P ^ 2 < 4 * Q) {z : ℂ} (hz : z ^ 2 - P * z + Q = 0) :
    z.im ≠ 0 ∧ z.re = P / 2 ∧ Complex.normSq z = Q ∧ z + (starRingEnd ℂ) z = P := by
  have hre : z.re ^ 2 - z.im ^ 2 - P * z.re + Q = 0 := by
    have := congrArg Complex.re hz
    simp [sq, Complex.mul_re] at this; linarith
  have him : 2 * z.re * z.im - P * z.im = 0 := by
    have := congrArg Complex.im hz
    simp [sq, Complex.mul_im] at this; linarith
  have hy : z.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg (2 * z.re - P)]
  have hx : z.re = P / 2 := by
    have : z.im * (2 * z.re - P) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hy
    · linarith
  refine ⟨hy, hx, ?_, ?_⟩
  · rw [Complex.normSq_apply]; rw [hx] at hre ⊢; nlinarith
  · apply Complex.ext <;> simp [hx]

/-- **Above the line a root is a boost**: two real roots, different, with product `Q`. -/
theorem boost {P Q : ℝ} (h : 4 * Q < P ^ 2) :
    ∃ a b : ℝ, a ≠ b ∧ a + b = P ∧ a * b = Q ∧ a ^ 2 - P * a + Q = 0 ∧ b ^ 2 - P * b + Q = 0 := by
  have hD : 0 < P ^ 2 - 4 * Q := by linarith
  have hs := Real.sq_sqrt hD.le
  have hp := Real.sqrt_pos.2 hD
  refine ⟨(P + √(P ^ 2 - 4 * Q)) / 2, (P - √(P ^ 2 - 4 * Q)) / 2, ?_, by ring, ?_, ?_, ?_⟩
  · intro e; linarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- `φ` is a boost: `1² − 4·(−1) = 5 > 0`. -/
theorem phi_is_boost : 4 * (-1 : ℝ) < 1 ^ 2 := by norm_num

/-- A Frobenius inside Hasse's bound is a turn. -/
theorem hasse_is_turn {a p : ℝ} (h : a ^ 2 < 4 * p) {z : ℂ} (hz : z ^ 2 - a * z + p = 0) :
    z.im ≠ 0 ∧ Complex.normSq z = p ∧ z + (starRingEnd ℂ) z = a :=
  let ⟨h1, _, h3, h4⟩ := turn h hz
  ⟨h1, h3, h4⟩

/-! ## 3. Frobenius on `φ` itself -/

/-- The squares mod `5` are `0, 1, 4`. -/
theorem squares_mod_five : IsSquare (1 : ZMod 5) ∧ IsSquare (4 : ZMod 5) ∧ ¬ IsSquare (2 : ZMod 5) ∧ ¬ IsSquare (3 : ZMod 5) := by
  refine ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ?_, ?_⟩ <;> · rintro ⟨c, hc⟩; revert hc; revert c; decide

/-- **Reciprocity at `5`**: for a prime `p ∉ {2, 5}`, `5` is a square mod `p` exactly when `p ≡ ±1 (mod 5)`. -/
theorem five_square_iff (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    IsSquare (5 : ZMod p) ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2
  have h5 : ((5 : ℕ) : ZMod p) = (5 : ZMod p) := by norm_num
  rw [h5] at h
  rw [← h, show (p : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) by rw [ZMod.natCast_mod]]
  have hp0 : p % 5 ≠ 0 := fun h0 =>
    hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize p % 5 = r at hp0 hlt ⊢
  have sq1 := squares_mod_five.1
  have sq4 := squares_mod_five.2.1
  have ns2 := squares_mod_five.2.2.1
  have ns3 := squares_mod_five.2.2.2
  interval_cases r <;> simp_all

/-- **Frobenius on `φ`**: in characteristic `p ∉ {2, 5}`, a root of `x² = x + 1` is fixed by `x ↦ xᵖ` when `p ≡ ±1 (mod 5)`
and sent to its partner `1 − x` when `p ≡ ±2 (mod 5)`. -/
theorem phi_frobenius {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hp2 : p ≠ 2) (hp5 : p ≠ 5) {x : K}
    (hx : x ^ 2 = x + 1) : ((p % 5 = 1 ∨ p % 5 = 4) → x ^ p = x) ∧ ((p % 5 = 2 ∨ p % 5 = 3) → x ^ p = 1 - x) := by
  -- `r = 2x − 1` has `r² = 5`
  have hr2 : (2 * x - 1) ^ 2 = (5 : K) := by linear_combination 4 * hx
  -- Frobenius adds and fixes whole numbers: `rᵖ = 2xᵖ − 1`
  have h2p : (2 : K) ^ p = 2 := by
    have h := map_ofNat (frobenius K p) 2
    rwa [frobenius_def] at h
  have hfrob : (2 * x - 1) ^ p = 2 * x ^ p - 1 := by
    rw [sub_pow_char, mul_pow, h2p, one_pow]
  -- `rᵖ = 5^{(p−1)/2} r`
  have hodd : 2 * (p / 2) + 1 = p := Nat.two_mul_div_two_add_one_of_odd (hp.out.odd_of_ne_two hp2)
  have hrp : (2 * x - 1) ^ p = (5 : K) ^ (p / 2) * (2 * x - 1) := by
    conv_lhs => rw [← hodd]
    rw [pow_succ, pow_mul, hr2]
  -- Euler's criterion, read in `K`
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1 ((CharP.cast_eq_zero_iff (ZMod p) p 5).1 h'))
  have hcast : (5 : K) ^ (p / 2) = ZMod.castHom (dvd_refl p) K ((5 : ZMod p) ^ (p / 2)) := by
    rw [map_pow, map_ofNat]
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff K p 2).1 h'))
  constructor
  · intro hm
    have h1 : (5 : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p h5).1 ((five_square_iff p hp2 hp5).2 hm)
    have e : 2 * x ^ p - 1 = 2 * x - 1 := by rw [← hfrob, hrp, hcast, h1, map_one, one_mul]
    have : 2 * (x ^ p - x) = 0 := by linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  · intro hm
    have hns : ¬ IsSquare (5 : ZMod p) := by rw [five_square_iff p hp2 hp5]; omega
    have h1 : (5 : ZMod p) ^ (p / 2) = -1 :=
      (ZMod.pow_div_two_eq_neg_one_or_one p h5).resolve_left fun h => hns ((ZMod.euler_criterion p h5).2 h)
    have e : 2 * x ^ p - 1 = -(2 * x - 1) := by rw [← hfrob, hrp, hcast, h1, map_neg, map_one, neg_one_mul]
    have : 2 * (x ^ p - (1 - x)) = 0 := by linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)

end RH.OneRule
