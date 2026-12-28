import Vendor.Whole.Dec27.Collatz.Words
import Vendor.Whole.Dec27.Collatz.CycleLens

/-!
# The holonomy of a word: its diagonal is everything a trace sees, its corner is the order

Tom, 2026-12-27: "okay lets commit, and chase where to wire".

**What was there.** The tree reads loops through traces of ordered products: Mayer's transfer operator through its traces over
words (`RH.GravityLaw.ClassicalLimit.hasSum_Tr_pow`), Matsuura and Ohta's zeta with matrix weights on the edges through its
Wilson loops (`RH.IharaKM.cycle_expansion`, `loopSum`, `charpolyRev`), the covers through Hecke's commuting operators
(`RH.GravityLaw.HoleLattice.coverAll_comm`). For Collatz: the composite of a pattern written as a matrix, `(3^m S; 0 2^K)`,
conjugate to its zoom over `ℚ` always (`pattern_conj_rat`) and over `ℤ` exactly on a cycle (`pattern_cycle_iff_lens`); the
Frobenius word `σ₃^m σ₂^{−k}` (`frobWord`, `Words`).

**The holonomy** (§1). `letter true = (3 1; 0 2)` and `letter false = (1 0; 0 2)`, the Möbius matrices of `(3x + 1)/2` and
`x/2`; `holo ε k` is their ordered product along the first `k` letters, later steps on the left. **`holo_eq`**: it is the
composite, `(3^{m_k} S_k; 0 2^k)`. The order of the letters enters only through the corner `S_k`.

**What a trace sees** (§2). **`trace_holo_pow`**: `tr(H^j) = 3^{mj} + 2^{kj}` for every `j`; **`charpolyRev_holo`**:
`det(1 − X H) = (1 − 3^m X)(1 − 2^k X)`. So every Wilson loop of the word and every one-loop factor of a zeta built from them sees
only the counts `(k, m)`: **`holo_trace_eq_of_count`**, two words with the same counts have the same traces of every power, and
the same `det(1 − X H)`, however their letters are ordered. Over `ℚ` the two are conjugate (`pattern_conj_rat`), so every
class function over a field agrees on them.

**What the order decides** (§3). **`holo_scalar_mod_iff`**: `H ≡ c · 1 mod N` exactly when `N ∣ 2^k − 3^m` and `N ∣ S`.
**`frobWord_eq_one_iff_holo`**: the Frobenius word of `n` is trivial on `ℚ(ζ_N)` exactly when the two diagonal entries of the
holonomy agree mod `N` (a repeated eigenvalue mod `N`). **`cycle_iff_holo_scalar`**: a pattern with `3^m < 2^K` carries a
whole-number cycle exactly when its holonomy is scalar mod its gap `2^K − 3^m`; **`cycle_iff_holo_lens`**: exactly when it is
conjugate to its diagonal over `ℤ`. Mod a prime of the gap the holonomy has one eigenvalue twice; it is a scalar there, or a
Jordan block, and that is the cycle test at that prime.

**What it teaches.** A loop's holonomy is an element of the Borel group: a diagonal part, the two characters `3^m` and
`2^k`, and a corner `S`, the extension class between them. Everything abelian in the tree attached to the loop is a function of
the diagonal: the multiplier, the Frobenius word, the weight, the Frey discriminant, every trace and every Wilson loop. The
order of the steps, the only thing that separates a cycle from a loop of fractions, is the extension class `S mod (2^k − 3^m)`,
and it is seen only by integral conjugacy, or equivalently by whether the holonomy is a scalar or a Jordan block mod the primes
of the gap. The tree's zetas and traces cannot detect it; an object that does has to see the integral lattice the holonomy
acts on.

**Triviality check.** `holo_eq` is the composite of Möbius matrices by induction; `trace_holo_pow` is the diagonal of a power of
an upper triangular matrix; `holo_scalar_mod_iff` reads entries; the cycle statements are `pattern_cycle_iff` and
`pattern_cycle_iff_lens` through `holo_eq`. **Not here:** an invariant of the tree that detects the corner.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Polynomial

/-! ## 1. The holonomy -/

/-- The Möbius matrix of one step: `(3x + 1)/2` at an odd letter, `x/2` at an even one. -/
def letter (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ := if b then !![3, 1; 0, 2] else !![1, 0; 0, 2]

/-- The holonomy of the first `k` letters of `ε`: the ordered product, later steps on the left. -/
def holo (ε : ℕ → Bool) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => letter (ε k) * holo ε k

/-- **The holonomy is the composite** `(3^{m_k} S_k; 0 2^k)`. -/
theorem holo_eq (ε : ℕ → Bool) (k : ℕ) : holo ε k = !![(3 : ℤ) ^ patOdd ε k, (patGap ε k : ℤ); 0, 2 ^ k] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [holo, patOdd, patGap]
  | succ k ih =>
    rw [holo, ih, patOdd_succ, patGap]
    by_cases h : ε k = true
    · simp only [letter, h, if_true]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring
    · simp only [letter, h, Bool.false_eq_true, if_false]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

/-! ## 2. What a trace sees -/

/-- Powers of an upper triangular `2 × 2` matrix keep the diagonal powers. -/
theorem upper_pow (a b d : ℤ) (j : ℕ) :
    (!![a, b; 0, d] ^ j) 0 0 = a ^ j ∧ (!![a, b; 0, d] ^ j) 1 1 = d ^ j ∧ (!![a, b; 0, d] ^ j) 1 0 = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> (rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; simp [h0, h1, h2, pow_succ])

/-- **Every trace of every power sees only the counts**: `tr(H^j) = 3^{mj} + 2^{kj}`. -/
theorem trace_holo_pow (ε : ℕ → Bool) (k j : ℕ) :
    ((holo ε k) ^ j).trace = (3 : ℤ) ^ (patOdd ε k * j) + 2 ^ (k * j) := by
  rw [holo_eq, Matrix.trace_fin_two]
  obtain ⟨h0, h1, -⟩ := upper_pow ((3 : ℤ) ^ patOdd ε k) (patGap ε k : ℤ) (2 ^ k) j
  rw [h0, h1, ← pow_mul, ← pow_mul]

/-- **The one-loop factor**: `det(1 − X H) = (1 − 3^m X)(1 − 2^k X)`. -/
theorem charpolyRev_holo (ε : ℕ → Bool) (k : ℕ) :
    (holo ε k).charpolyRev = (1 - C ((3 : ℤ) ^ patOdd ε k) * X) * (1 - C ((2 : ℤ) ^ k) * X) := by
  have hM : (1 - (X : ℤ[X]) • (holo ε k).map C) =
      !![1 - C ((3 : ℤ) ^ patOdd ε k) * X, -(C (patGap ε k : ℤ) * X); 0, 1 - C ((2 : ℤ) ^ k) * X] := by
    rw [holo_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [Matrix.charpolyRev, hM]
  convert Matrix.det_fin_two_of (1 - C ((3 : ℤ) ^ patOdd ε k) * X) (-(C (patGap ε k : ℤ) * X)) 0
    (1 - C ((2 : ℤ) ^ k) * X) using 2
  ring

/-- **Two words with the same counts have the same traces of every power and the same one-loop factor**, however their
letters are ordered. -/
theorem holo_trace_eq_of_count {ε ε' : ℕ → Bool} {k : ℕ} (h : patOdd ε k = patOdd ε' k) :
    (∀ j, ((holo ε k) ^ j).trace = ((holo ε' k) ^ j).trace) ∧ (holo ε k).charpolyRev = (holo ε' k).charpolyRev := by
  refine ⟨fun j => by rw [trace_holo_pow, trace_holo_pow, h], by rw [charpolyRev_holo, charpolyRev_holo, h]⟩

/-! ## 3. What the order decides -/

/-- **The holonomy is scalar mod `N` exactly when `N` divides the gap and the corner.** -/
theorem holo_scalar_mod_iff (ε : ℕ → Bool) (k N : ℕ) :
    (holo ε k).map (Int.castRingHom (ZMod N)) = ((2 : ZMod N) ^ k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) ↔
      (N : ℤ) ∣ 2 ^ k - 3 ^ patOdd ε k ∧ (N : ℤ) ∣ patGap ε k := by
  rw [holo_eq]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp at h00 h01
    refine ⟨?_, ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h00]; ring
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h01
  · rintro ⟨h1, h2⟩
    have e1 : ((2 : ℤ) ^ k - 3 ^ patOdd ε k : ZMod N) = 0 := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 h1
    have e2 : ((patGap ε k : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 h2
    push_cast at e1 e2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e2]
    linear_combination -e1

/-- **The Frobenius word is trivial on `ℚ(ζ_N)` exactly when the holonomy's diagonal entries agree mod `N`.** -/
theorem frobWord_eq_one_iff_holo (N : ℕ) [NeZero N] (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (k n : ℕ) :
    frobWord N h2 h3 k n = 1 ↔
      ((holo (natPat n) k 0 0 : ℤ) : ZMod N) = ((holo (natPat n) k 1 1 : ℤ) : ZMod N) := by
  rw [frobWord_eq_one_iff, holo_eq, patOdd_natPat, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  push_cast
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- **A pattern carries a whole-number cycle exactly when its holonomy is scalar mod its gap.** -/
theorem cycle_iff_holo_scalar (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      (holo ε K).map (Int.castRingHom (ZMod (2 ^ K - 3 ^ patOdd ε K))) =
        ((2 : ZMod (2 ^ K - 3 ^ patOdd ε K)) ^ K) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ K - 3 ^ patOdd ε K))) := by
  rw [pattern_cycle_iff ε hlt, holo_scalar_mod_iff]
  have e : (((2 ^ K - 3 ^ patOdd ε K : ℕ) : ℕ) : ℤ) = (2 : ℤ) ^ K - 3 ^ patOdd ε K := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  rw [e]
  exact ⟨fun h => ⟨dvd_refl _, h⟩, fun h => h.2⟩

/-- **A pattern carries a whole-number cycle exactly when its holonomy is conjugate to its diagonal over `ℤ`.** -/
theorem cycle_iff_holo_lens (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, (g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 ∨ g 0 0 * g 1 1 - g 0 1 * g 1 0 = -1) ∧
        holo ε K * g = g * !![(3 : ℤ) ^ patOdd ε K, 0; 0, 2 ^ K] := by
  rw [holo_eq]
  exact pattern_cycle_iff_lens ε hlt

end RH.Collatz
