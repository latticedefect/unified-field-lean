import Mathlib
import Vendor.Oct31.ThermoCore

/-!
# The only square Fibonacci numbers are 0, 1 and 144

Tom, 2026-12-30: "Prove the 144 theorem", "Full Lean proof that 0, 1 and 144 are the only square Fibonacci numbers".

The theorem is J. H. E. Cohn's (*On square Fibonacci numbers*, J. London Math. Soc. 39, 1964). The origin document
(`docs/DERIVATION_CHAIN_CLEAN.md`, §1.4.3, §T.9b) cites it as the reason that `12² = F(12)` closes and `6²`, `24²` do not.

**What the tree had**, used here by name: the doubling orbit `Thermo47.cheb 3`, `3, 7, 47, 2207, …` (square and subtract 2), and
`Thermo47.cheb3_eq_lucas_vendored`: its members are the Lucas numbers `L(2), L(4), L(8), L(16), …`. The theorem itself was there only
up to `n < 31`, by the kernel (`Thermo47.fib_squares_upto`). From Mathlib: the Fibonacci numbers at every whole index (`Int.fib`), their
addition formula and Cassini's identity, and the Jacobi symbol of `−1`.

**The proof.**
* `lz n = 2 F(n + 1) − F(n)`, the Lucas number at every whole index (`lz_nat`).
* **`fib_step`**: `F(m + 2k) + F(m) = L(k) F(m + k)` for even `k`; `lz_step`, the same for `L`. So a shift by `2k` changes the sign modulo
  `L(k)`, and so does a shift by `2k` times any odd number (`flip`, `fib_flip`, `lz_flip`).
* **`orbit_mod_four`**: every member of the orbit `3, 7, 47, 2207, …` is `3` modulo `4`. **`no_square`**: so `−y²` is not a square modulo any
  of them, for `y` prime to it. After `3` none is divisible by `3` (`orbit_three`).
* **`lucas_isSquare_iff`**: `L(n)` is a square only at `n = 1, 3`. For even `n` it is two away from a square; for odd `n` it is `−1` or `−4`
  modulo a member of the orbit, the one picked by how often 2 divides `n − 1` or `n − 3`.
* **`lucas_two_mul_sq_iff`**: `L(n)` is twice a square only at `n = 0, 6`.
* **`fib_isSquare_iff`**: `F(n)` is a square only at `n = 0, 1, 2, 12`. For odd `n` it is `−1` modulo a member of the orbit. For `n = 2m`,
  `F(2m) = F(m) L(m)` with a common factor of at most 2, so `L(m)` is a square or twice one, and the two theorems above leave
  `m = 1` and `m = 0, 6`.
* **`square_fib_values`**: the values are `0, 1, 144`. **`square_closure`**: for `k ≥ 2`, `k²` is a Fibonacci number exactly when `k = 12`.

**What it teaches.** The numbers that keep 144 alone are the doubling orbit of 3. Each is one less than a multiple of 4, so `−1` is not a
square there, and a Fibonacci number met again after a shift comes back with its sign changed. The orbit starts at 3, the free value
`2 + 1` at the prime 2, and each step doubles the boost: `3 = φ² + φ⁻²`, `7 = φ⁴ + φ⁻⁴`, `47 = φ⁸ + φ⁻⁸`.

**Triviality check.** Nothing is assumed, and the statement is about every `n`, not a range. The content is `flip` with
`orbit_mod_four`; the rest is the case split. The closure `square_closure` is about numbers. That space has three dimensions because its
kissing number is 12 is a reading and not a theorem of this file.
-/

set_option autoImplicit false

namespace RH.FibSquares

open Thermo47 (cheb)

/-! ### Lucas numbers at every whole index -/

/-- The Lucas number at a whole index, `L(n) = 2 F(n + 1) − F(n)`. -/
def lz (n : ℤ) : ℤ := 2 * Int.fib (n + 1) - Int.fib n

/-- At the natural numbers it is the tree's Lucas number. -/
theorem lz_nat : ∀ n : ℕ, lz n = Thermo47.lucas n
  | 0 => by simp [lz, Thermo47.lucas]
  | 1 => by simp [lz, Thermo47.lucas]
  | n + 2 => by
    rw [Thermo47.lucas, ← lz_nat (n + 1), ← lz_nat n]
    simp only [lz]
    have h1 := Int.fib_add_two (n : ℤ)
    have h2 := Int.fib_add_two ((n : ℤ) + 1)
    push_cast
    rw [show (n : ℤ) + 2 + 1 = n + 1 + 2 by ring, show (n : ℤ) + 1 + 1 = n + 2 by ring, h2, show (n : ℤ) + 1 + 1 = n + 2 by ring, h1]
    ring

theorem fib_pred (n : ℤ) : Int.fib (n - 1) = Int.fib (n + 1) - Int.fib n := by
  have h := Int.fib_add_two (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, show n - 1 + 1 = n by ring] at h
  linarith

/-- Addition in the coordinates `F(n), F(n + 1)`. -/
theorem fib_add' (m k : ℤ) :
    Int.fib (m + k) = (Int.fib (m + 1) - Int.fib m) * Int.fib k + Int.fib m * Int.fib (k + 1) := by
  rw [Int.fib_add, fib_pred]

theorem fib_add_succ (m k : ℤ) :
    Int.fib (m + k + 1) = Int.fib m * Int.fib k + Int.fib (m + 1) * Int.fib (k + 1) := by
  have h := fib_add' (m + 1) k
  have h2 := Int.fib_add_two m
  rw [show m + 1 + k = m + k + 1 by ring, show m + 1 + 1 = m + 2 by ring, h2] at h
  rw [h]; ring

/-- Cassini's identity at an even index. -/
theorem cassini_even {k : ℤ} (hk : Even k) :
    Int.fib (k + 1) ^ 2 - Int.fib k * Int.fib (k + 1) - Int.fib k ^ 2 = 1 := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq k
  rw [fib_pred, (Int.natAbs_even.2 hk).neg_one_pow] at h
  linarith

/-- Cassini's identity at an odd index. -/
theorem cassini_odd {k : ℤ} (hk : Odd k) :
    Int.fib (k + 1) ^ 2 - Int.fib k * Int.fib (k + 1) - Int.fib k ^ 2 = -1 := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq k
  rw [fib_pred, (Int.natAbs_odd.2 hk).neg_one_pow] at h
  linarith

/-! ### A shift by `2k` changes the sign modulo `L(k)` -/

/-- **`F(m + 2k) + F(m) = L(k) F(m + k)`** for even `k`. -/
theorem fib_step (m : ℤ) {k : ℤ} (hk : Even k) :
    Int.fib (m + k + k) + Int.fib m = lz k * Int.fib (m + k) := by
  rw [fib_add' (m + k) k, fib_add_succ, fib_add' m k, lz]
  linear_combination -Int.fib m * cassini_even hk

/-- The same for the Lucas numbers. -/
theorem lz_step (m : ℤ) {k : ℤ} (hk : Even k) : lz (m + k + k) + lz m = lz k * lz (m + k) := by
  have h0 := fib_step m hk
  have h1 := fib_step (m + 1) hk
  rw [show m + 1 + k + k = m + k + k + 1 by ring, show m + 1 + k = m + k + 1 by ring] at h1
  rw [show lz (m + k + k) = 2 * Int.fib (m + k + k + 1) - Int.fib (m + k + k) from rfl,
    show lz (m + k) = 2 * Int.fib (m + k + 1) - Int.fib (m + k) from rfl, show lz m = 2 * Int.fib (m + 1) - Int.fib m from rfl]
  linear_combination 2 * h1 - h0

/-- A sequence that changes sign modulo `M` under a shift by `K` changes sign under `K` times any odd number. -/
theorem flip {X : ℤ → ℤ} {M K : ℤ} (h : ∀ m, M ∣ X (m + K) + X m) (c : ℤ) {g : ℕ} (hg : Odd g) :
    M ∣ X (c + K * g) + X c := by
  obtain ⟨j, rfl⟩ := hg
  induction j with
  | zero => simpa using h c
  | succ j ih =>
    have h1 := h (c + K * ((2 * j + 1 : ℕ) : ℤ))
    have h2 := h (c + K * ((2 * j + 1 : ℕ) : ℤ) + K)
    have e : c + K * ((2 * (j + 1) + 1 : ℕ) : ℤ) = c + K * ((2 * j + 1 : ℕ) : ℤ) + K + K := by push_cast; ring
    rw [e]
    have := (h2.sub h1).add ih
    refine this.trans (dvd_of_eq ?_)
    ring

/-! ### The orbit `3, 7, 47, 2207, …` -/

/-- The orbit's members are the Lucas numbers `L(2), L(4), L(8), …`. -/
theorem orbit_eq (s : ℕ) : cheb 3 s = lz ((2 : ℤ) ^ (s + 1)) := by
  rw [Thermo47.cheb3_eq_lucas_vendored, ← lz_nat]; push_cast; rfl

/-- **Every member of the orbit is `3` modulo `4`.** -/
theorem orbit_mod_four : ∀ s : ℕ, cheb 3 s % 4 = 3
  | 0 => by decide
  | s + 1 => by
    have h := orbit_mod_four s
    rw [Thermo47.cheb, pow_two, Int.sub_emod, Int.mul_emod, h]
    norm_num

theorem orbit_pos : ∀ s : ℕ, 3 ≤ cheb 3 s
  | 0 => le_rfl
  | s + 1 => by
    have h := orbit_pos s
    rw [Thermo47.cheb]; nlinarith

/-- After `3` itself, no member of the orbit is divisible by `3`. -/
theorem orbit_three : ∀ s : ℕ, cheb 3 (s + 1) % 3 ≠ 0
  | 0 => by decide
  | s + 1 => by
    have h := orbit_three s
    rw [Thermo47.cheb, pow_two, Int.sub_emod, Int.mul_emod]
    have : cheb 3 (s + 1) % 3 = 1 ∨ cheb 3 (s + 1) % 3 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num

/-- **`−y²` is not a square modulo a number that is `3` modulo `4`**, for `y` prime to it. -/
theorem no_square {M : ℤ} (hM : M % 4 = 3) (hpos : 0 < M) {x y : ℤ} (hc : IsCoprime y M) (h : M ∣ x ^ 2 + y ^ 2) : False := by
  lift M to ℕ using hpos.le
  have h4 : M % 4 = 3 := by exact_mod_cast hM
  have hJ : jacobiSym (-1) M = -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)), ZMod.χ₄_nat_three_mod_four h4]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨((u * x : ℤ) : ZMod M), ?_⟩
  rw [← Int.cast_mul, eq_comm, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : u * x * (u * x) - -1 = u ^ 2 * (x ^ 2 + y ^ 2) + M * (v * (1 + u * y)) := by
    linear_combination (-(1 + u * y)) * huv
  rw [e]
  exact dvd_add (h.mul_left _) (dvd_mul_right _ _)

/-- The shift that the orbit's member `s` sees: `2 · 2^(s+1)`. -/
theorem even_pow (s : ℕ) : Even ((2 : ℤ) ^ (s + 1)) := ⟨2 ^ s, by ring⟩

theorem fib_flip (s : ℕ) (c : ℤ) {g : ℕ} (hg : Odd g) : cheb 3 s ∣ Int.fib (c + 2 ^ (s + 2) * g) + Int.fib c := by
  apply flip (K := 2 ^ (s + 2)) _ c hg
  intro m
  have h := fib_step m (even_pow s)
  rw [show m + (2 : ℤ) ^ (s + 2) = m + 2 ^ (s + 1) + 2 ^ (s + 1) by ring, h, orbit_eq]
  exact dvd_mul_right _ _

theorem lz_flip (s : ℕ) (c : ℤ) {g : ℕ} (hg : Odd g) : cheb 3 s ∣ lz (c + 2 ^ (s + 2) * g) + lz c := by
  apply flip (K := 2 ^ (s + 2)) _ c hg
  intro m
  have h := lz_step m (even_pow s)
  rw [show m + (2 : ℤ) ^ (s + 2) = m + 2 ^ (s + 1) + 2 ^ (s + 1) by ring, h, orbit_eq]
  exact dvd_mul_right _ _

/-- A nonzero multiple of `4` is `2^(s+2)` times an odd number. -/
theorem split_four {d : ℕ} (hd : d ≠ 0) (h4 : 4 ∣ d) : ∃ s g : ℕ, Odd g ∧ d = 2 ^ (s + 2) * g := by
  obtain ⟨e, rfl⟩ := h4
  obtain ⟨s, g, hg, he⟩ := Nat.exists_eq_two_pow_mul_odd (n := e) (by omega)
  exact ⟨s, g, hg, by rw [he]; ring⟩

/-- A nonzero multiple of `8` is `2^(s+3)` times an odd number. -/
theorem split_eight {d : ℕ} (hd : d ≠ 0) (h8 : 8 ∣ d) : ∃ s g : ℕ, Odd g ∧ d = 2 ^ (s + 1 + 2) * g := by
  obtain ⟨e, rfl⟩ := h8
  obtain ⟨s, g, hg, he⟩ := Nat.exists_eq_two_pow_mul_odd (n := e) (by omega)
  exact ⟨s, g, hg, by rw [he]; ring⟩

theorem orbit_odd (s : ℕ) : IsCoprime (2 : ℤ) (cheb 3 s) := by
  have h := orbit_mod_four s
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm, ← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨-1, (cheb 3 s + 1) / 2, by omega⟩

theorem orbit_coprime_three (s : ℕ) : IsCoprime (3 : ℤ) (cheb 3 (s + 1)) := by
  exact Int.prime_three.coprime_iff_not_dvd.2 fun hd => orbit_three s (Int.emod_eq_zero_of_dvd hd)

/-! ### Which Lucas numbers are squares, and which are twice a square -/

theorem lz_double_even {m : ℤ} (hm : Even m) : lz (2 * m) = lz m ^ 2 - 2 := by
  have h := lz_step 0 hm
  rw [show 0 + m + m = 2 * m by ring, zero_add, show lz 0 = 2 by simp [lz]] at h
  linear_combination h

theorem lz_double_odd {m : ℤ} (hm : Odd m) : lz (2 * m) = lz m ^ 2 + 2 := by
  have h1 := fib_add' m m
  have h2 := fib_add_succ m m
  have h := cassini_odd hm
  rw [show m + m = 2 * m by ring] at h1 h2
  simp only [lz]
  rw [h1, h2]
  linear_combination (-2) * h

/-- **`L(n)` is a square only at `n = 1` and `n = 3`.** -/
theorem lz_sq {n : ℕ} {x : ℤ} (h : lz n = x ^ 2) : n = 1 ∨ n = 3 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- two away from a square
    exfalso
    have key : ∀ a b : ℤ, a ^ 2 - 2 ≠ b ^ 2 ∧ a ^ 2 + 2 ≠ b ^ 2 := by
      intro a b
      have ha : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
        rcases Int.even_or_odd' a with ⟨c, rfl | rfl⟩
        · left; ring_nf; omega
        · right; ring_nf; omega
      have hb : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
        rcases Int.even_or_odd' b with ⟨c, rfl | rfl⟩
        · left; ring_nf; omega
        · right; ring_nf; omega
      omega
    push_cast at h
    rcases Int.even_or_odd (m : ℤ) with hm | hm
    · exact (key _ _).1 ((lz_double_even hm).symm.trans h)
    · exact (key _ _).2 ((lz_double_odd hm).symm.trans h)
  · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · -- `n = 1 + 4j`
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · left; rfl
      exfalso
      obtain ⟨s, g, hg, hd⟩ := split_four (d := 4 * j) (by omega) (dvd_mul_right _ _)
      have hf := lz_flip s 1 hg
      have e : ((2 * (2 * j) + 1 : ℕ) : ℤ) = 1 + 2 ^ (s + 2) * g := by
        have : ((4 * j : ℕ) : ℤ) = 2 ^ (s + 2) * g := by rw [hd]; push_cast; ring
        push_cast at this ⊢; linarith
      rw [← e, h, show lz 1 = 1 ^ 2 by simp [lz]] at hf
      exact no_square (orbit_mod_four s) (by linarith [orbit_pos s]) isCoprime_one_left hf
    · -- `n = 3 + 4j`
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · right; rfl
      exfalso
      obtain ⟨s, g, hg, hd⟩ := split_four (d := 4 * j) (by omega) (dvd_mul_right _ _)
      have hf := lz_flip s 3 hg
      have e : ((2 * (2 * j + 1) + 1 : ℕ) : ℤ) = 3 + 2 ^ (s + 2) * g := by
        have : ((4 * j : ℕ) : ℤ) = 2 ^ (s + 2) * g := by rw [hd]; push_cast; ring
        push_cast at this ⊢; linarith
      rw [← e, h, show lz 3 = 2 ^ 2 by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, lz_nat]; decide] at hf
      exact no_square (orbit_mod_four s) (by linarith [orbit_pos s]) (orbit_odd s) hf

/-- `2 (x² + y²)` is divisible by an odd number only when `x² + y²` is. -/
theorem half_dvd {s : ℕ} {x y : ℤ} (h : cheb 3 s ∣ 2 * x ^ 2 + 2 * y ^ 2) : cheb 3 s ∣ x ^ 2 + y ^ 2 :=
  (orbit_odd s).symm.dvd_of_dvd_mul_left (by rwa [mul_add])

/-- **`L(n)` is twice a square only at `n = 0` and `n = 6`.** -/
theorem lz_two_sq {n : ℕ} {x : ℤ} (h : lz n = 2 * x ^ 2) : n = 0 ∨ n = 6 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · -- `n = 4j`
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · left; rfl
      exfalso
      obtain ⟨s, g, hg, hd⟩ := split_four (d := 4 * j) (by omega) (dvd_mul_right _ _)
      have hf := lz_flip s 0 hg
      have e : ((2 * (2 * j) : ℕ) : ℤ) = 0 + 2 ^ (s + 2) * g := by
        have : ((4 * j : ℕ) : ℤ) = 2 ^ (s + 2) * g := by rw [hd]; push_cast; ring
        push_cast at this ⊢; linarith
      rw [← e, h, show lz 0 = 2 * 1 ^ 2 by simp [lz]] at hf
      exact no_square (orbit_mod_four s) (by linarith [orbit_pos s]) isCoprime_one_left (half_dvd hf)
    · rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
      · -- `n = 2 + 8i = −6 + 8(i + 1)`
        exfalso
        obtain ⟨s, g, hg, hd⟩ := split_eight (d := 8 * (i + 1)) (by omega) (dvd_mul_right _ _)
        have hf := lz_flip (s + 1) (-6) hg
        have e : ((2 * (2 * (2 * i) + 1) : ℕ) : ℤ) = -6 + 2 ^ (s + 1 + 2) * g := by
          have : ((8 * (i + 1) : ℕ) : ℤ) = 2 ^ (s + 1 + 2) * g := by rw [hd]; push_cast; ring
          push_cast at this ⊢; linarith
        rw [← e, h, show lz (-6) = 2 * 3 ^ 2 by decide] at hf
        exact no_square (orbit_mod_four _) (by linarith [orbit_pos (s + 1)]) (orbit_coprime_three s) (half_dvd hf)
      · -- `n = 6 + 8i`
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · right; rfl
        exfalso
        obtain ⟨s, g, hg, hd⟩ := split_eight (d := 8 * i) (by omega) (dvd_mul_right _ _)
        have hf := lz_flip (s + 1) 6 hg
        have e : ((2 * (2 * (2 * i + 1) + 1) : ℕ) : ℤ) = 6 + 2 ^ (s + 1 + 2) * g := by
          have : ((8 * i : ℕ) : ℤ) = 2 ^ (s + 1 + 2) * g := by rw [hd]; push_cast; ring
          push_cast at this ⊢; linarith
        rw [← e, h, show lz 6 = 2 * 3 ^ 2 by decide] at hf
        exact no_square (orbit_mod_four _) (by linarith [orbit_pos (s + 1)]) (orbit_coprime_three s) (half_dvd hf)
  · -- odd index: `x⁴ + 1 = 5 f²`, impossible modulo 8
    exfalso
    have hc := cassini_odd (k := ((2 * m + 1 : ℕ) : ℤ)) (by push_cast; exact ⟨m, rfl⟩)
    have hsq : (2 * x ^ 2) ^ 2 + 4 = 5 * Int.fib ((2 * m + 1 : ℕ) : ℤ) ^ 2 := by
      rw [← h, lz]; linear_combination 4 * hc
    set f := Int.fib ((2 * m + 1 : ℕ) : ℤ)
    have hf : Even f := by
      have : Even (5 * f ^ 2) := by rw [← hsq]; exact ⟨2 * (x ^ 2) ^ 2 + 2, by ring⟩
      rcases Int.even_mul.1 this with h5 | h5
      · exact absurd h5 (by decide)
      · exact (Int.even_pow.1 h5).1
    obtain ⟨a, ha⟩ := hf
    have h8 : (x ^ 4 + 1 : ZMod 8) = 5 * (a : ZMod 8) ^ 2 := by
      have : x ^ 4 + 1 = 5 * a ^ 2 := by rw [ha] at hsq; linarith
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) this
    have key : ∀ x a : ZMod 8, x ^ 4 + 1 ≠ 5 * a ^ 2 := by decide
    exact key _ _ h8

/-- **`L(n)` is a square exactly at `n = 1` and `n = 3`** (the values 1 and 4), for the tree's Lucas numbers. -/
theorem lucas_isSquare_iff (n : ℕ) : IsSquare (Thermo47.lucas n) ↔ n = 1 ∨ n = 3 := by
  constructor
  · rintro ⟨x, hx⟩
    exact lz_sq (x := x) (by rw [lz_nat, hx, pow_two])
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

/-- **`L(n)` is twice a square exactly at `n = 0` and `n = 6`** (the values 2 and 18). -/
theorem lucas_two_mul_sq_iff (n : ℕ) : (∃ x : ℤ, Thermo47.lucas n = 2 * x ^ 2) ↔ n = 0 ∨ n = 6 := by
  constructor
  · rintro ⟨x, hx⟩
    exact lz_two_sq (x := x) (by rw [lz_nat, hx])
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩

/-! ### The Fibonacci squares -/

/-- `F(n) = x²` with `n` odd only at `n = 1`. -/
theorem fib_odd_sq {n : ℕ} (hn : Odd n) {x : ℤ} (h : Int.fib n = x ^ 2) : n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · -- `n = 1 + 4j`
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    exfalso
    obtain ⟨s, g, hg, hd⟩ := split_four (d := 4 * j) (by omega) (dvd_mul_right _ _)
    have hf := fib_flip s 1 hg
    have e : ((2 * (2 * j) + 1 : ℕ) : ℤ) = 1 + 2 ^ (s + 2) * g := by
      have : ((4 * j : ℕ) : ℤ) = 2 ^ (s + 2) * g := by rw [hd]; push_cast; ring
      push_cast at this ⊢; linarith
    rw [← e, h, show Int.fib 1 = 1 ^ 2 by simp] at hf
    exact no_square (orbit_mod_four s) (by linarith [orbit_pos s]) isCoprime_one_left hf
  · -- `n = −1 + 4(j + 1)`
    exfalso
    obtain ⟨s, g, hg, hd⟩ := split_four (d := 4 * (j + 1)) (by omega) (dvd_mul_right _ _)
    have hf := fib_flip s (-1) hg
    have e : ((2 * (2 * j + 1) + 1 : ℕ) : ℤ) = -1 + 2 ^ (s + 2) * g := by
      have : ((4 * (j + 1) : ℕ) : ℤ) = 2 ^ (s + 2) * g := by rw [hd]; push_cast; ring
      push_cast at this ⊢; linarith
    rw [← e, h, show Int.fib (-1) = 1 ^ 2 by simp] at hf
    exact no_square (orbit_mod_four s) (by linarith [orbit_pos s]) isCoprime_one_left hf

theorem fib_double (m : ℤ) : Int.fib (2 * m) = Int.fib m * lz m := by rw [Int.fib_two_mul, lz]

/-- If `a b` is a square, `b ≥ 0`, and every common divisor of `a` and `b` divides 2, then `b` is a square or twice a square. -/
theorem sq_or_two_sq {a b x : ℤ} (hb : 0 ≤ b) (hab : a * b = x ^ 2) (hd : (Int.gcd a b : ℤ) ∣ 2) :
    (∃ y, b = y ^ 2) ∨ ∃ y, b = 2 * y ^ 2 := by
  have hg : Int.gcd a b = 1 ∨ Int.gcd a b = 2 := (Nat.dvd_prime Nat.prime_two).1 (by exact_mod_cast hd)
  rcases hg with hg | hg
  · left
    obtain ⟨y, hy | hy⟩ := Int.sq_of_gcd_eq_one (a := b) (b := a) (c := x) (by rw [Int.gcd_comm]; exact hg) (by rw [mul_comm]; exact hab)
    · exact ⟨y, hy⟩
    · refine ⟨0, ?_⟩
      nlinarith [sq_nonneg y]
  · right
    obtain ⟨a', ha'⟩ : (2 : ℤ) ∣ a := by have := Int.gcd_dvd_left a b; rwa [hg] at this
    obtain ⟨b', hb'⟩ : (2 : ℤ) ∣ b := by have := Int.gcd_dvd_right a b; rwa [hg] at this
    have hx : Even x := by
      have : Even (x ^ 2) := by rw [← hab, ha']; exact ⟨a' * b, by ring⟩
      exact (Int.even_pow.1 this).1
    obtain ⟨x', hx'⟩ := hx
    have hg' : Int.gcd b' a' = 1 := by
      have := hg
      rw [ha', hb', Int.gcd_mul_left] at this
      rw [Int.gcd_comm]
      simpa using this
    obtain ⟨y, hy | hy⟩ := Int.sq_of_gcd_eq_one (a := b') (b := a') (c := x') hg' (by
      rw [ha', hb', hx'] at hab; linarith)
    · exact ⟨y, by rw [hb', hy]⟩
    · refine ⟨0, ?_⟩
      have : 0 ≤ b' := by linarith
      nlinarith [sq_nonneg y]

/-- Every common divisor of `F(m)` and `L(m)` divides 2. -/
theorem gcd_fib_lz (m : ℤ) : (Int.gcd (Int.fib m) (lz m) : ℤ) ∣ 2 := by
  set d : ℤ := (Int.gcd (Int.fib m) (lz m) : ℤ)
  have h1 : d ∣ Int.fib m := Int.gcd_dvd_left _ _
  have h2 : d ∣ lz m := Int.gcd_dvd_right _ _
  have h3 : d ∣ 2 * Int.fib (m + 1) := by
    have := h2.add h1
    rwa [lz, sub_add_cancel] at this
  -- `d` is prime to `F(m + 1)`, by Cassini
  have hcop : IsCoprime d (Int.fib (m + 1)) := by
    have hc : IsCoprime (Int.fib m) (Int.fib (m + 1)) := by
      rcases Int.even_or_odd m with hm | hm
      · exact ⟨-(Int.fib (m + 1)) - Int.fib m, Int.fib (m + 1), by linear_combination cassini_even hm⟩
      · exact ⟨Int.fib (m + 1) + Int.fib m, -Int.fib (m + 1), by linear_combination -cassini_odd hm⟩
    exact hc.of_isCoprime_of_dvd_left h1
  exact hcop.dvd_of_dvd_mul_right h3

/-- **The only square Fibonacci numbers are `F(0) = 0`, `F(1) = F(2) = 1` and `F(12) = 144`** (Cohn 1964). -/
theorem fib_isSquare_iff (n : ℕ) : IsSquare (Nat.fib n) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 12 := by
  constructor
  · rintro ⟨x, hx⟩
    have hz : Int.fib n = (x : ℤ) ^ 2 := by rw [Int.fib_natCast, hx]; push_cast; ring
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · left; rfl
      push_cast at hz
      rw [fib_double] at hz
      have hL : 0 ≤ lz m := by
        have hF : 0 < Int.fib m := by rw [Int.fib_natCast]; exact_mod_cast Nat.fib_pos.2 hm
        by_contra hneg
        nlinarith [sq_nonneg (x : ℤ)]
      rcases sq_or_two_sq hL hz (gcd_fib_lz m) with ⟨y, hy⟩ | ⟨y, hy⟩
      · rcases lz_sq hy with rfl | rfl
        · right; right; left; rfl
        · -- `m = 3`: `F(6) = 8`
          exfalso
          have : x * x = 8 := by rw [← hx]; decide
          have hx3 : x < 3 := by nlinarith
          interval_cases x <;> omega
      · rcases lz_two_sq hy with rfl | rfl
        · omega
        · right; right; right; rfl
    · right; left; exact fib_odd_sq ⟨m, rfl⟩ hz
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨12, by decide⟩

/-- **The square Fibonacci numbers are 0, 1 and 144.** -/
theorem square_fib_values : {a : ℕ | IsSquare a ∧ ∃ n, Nat.fib n = a} = {0, 1, 144} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, n, rfl⟩
    rcases (fib_isSquare_iff n).1 hs with rfl | rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, rfl⟩, 0, rfl⟩
    · exact ⟨⟨1, rfl⟩, 1, rfl⟩
    · exact ⟨⟨12, rfl⟩, 12, by decide⟩

/-- **The closure `12² = 144` is alone**: for `k ≥ 2`, `k²` is a Fibonacci number exactly when `k = 12`. -/
theorem square_closure {k : ℕ} (hk : 2 ≤ k) : (∃ n, Nat.fib n = k ^ 2) ↔ k = 12 := by
  constructor
  · rintro ⟨n, hn⟩
    have hm : k ^ 2 ∈ ({0, 1, 144} : Set ℕ) := by
      rw [← square_fib_values]; exact ⟨⟨k, pow_two k⟩, n, hn⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h
    · nlinarith
    · nlinarith
    · nlinarith [show k ≤ 12 by nlinarith, show 12 ≤ k by nlinarith]
  · rintro rfl
    exact ⟨12, by decide⟩

end RH.FibSquares
