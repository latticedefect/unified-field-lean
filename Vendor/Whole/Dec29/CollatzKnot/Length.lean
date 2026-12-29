import Vendor.Whole.Dec29.CollatzKnot.CollatzKnot
import Vendor.Whole.Dec27.Collatz.LoopDen

/-!
# The billiard word against the gap: no identity from trace and Dedekind sum, Minkowski's identity instead

Tom, 2026-12-29: "Length against the gap. Look for an identity tying the billiard word's trace and Dedekind sum to S mod
2^K − 3^m".

**What was there.** The billiard word `bword` of a pattern, its axis, its knot `2m − K` and Dedekind's formula for it
(`RH.CollatzKnot`); the composite `holo ε K = (3^m S; 0 2^K)` (`RH.Collatz.holo_eq`); the loop point `S/(2^K − 3^m)`, its
denominator `|D|/gcd(D, S)` (`RH.Collatz.patLoopPt`, `den_div_int`), the order of the composite's turn about the cusp mod `D`
(`RH.CollatzTable.addOrderOf_gap_translation`); the gap prime to 2 and to 3 (`gap_not_two`, `gap_not_three`). Minkowski's
function is not in the tree or in Mathlib.

**1. The turn's order belongs to the closed orbit.**
* `shift`, `patOdd_head`, **`patGap_head`**: `S_{k+1}(ε) = [ε₀] 3^{m_k(ε')} + 2 S_k(ε')`, `ε'` the pattern after its first step.
* `rot`, **`rotate_gap`**: rotating the pattern by one step gives `2S' = S` after an even step, `2S' = 3S + D` after an odd one.
* **`gcd_rotate`**, **`loopDen_rotate`**: so `gcd(D, S)` and the loop point's denominator `D/gcd(D, S)` do not change: the order of
  the turn about the cusp is an invariant of the cyclic pattern, that is of the closed orbit of the billiard (`cycle_conj`).

**2. The billiard's trace and Dedekind sum do not see it.**
* `bwordL`, `flipJ`, **`bword_transpose`**: the word read backwards is `J Wᵀ J`; `trace_bwordL`: the same trace;
  **`bwordL_time_reversal`**: it is `P W⁻¹ P`, `P = diag(−1, 1)`: the same closed geodesic run backwards and reflected in the
  wall `x = 0`.
* **`pair_words`**, `pair_reversed`, `pair_dedekind`, **`pair_loop`**: the pattern `101001000` and its reverse `000100101` have the
  words `(41 11; 26 7)` and `(7 11; 26 41)`: trace `48`, corner `c = 26`, Dedekind sums `s(7, 26) = s(41, 26) = 2/13`, knot `−3`,
  the same counts; their gap is `485`, their corners `S = 53` and `520`, and their turns have orders `485` and `97`.
* **`no_trace_dedekind_criterion`**: no function of `K`, `m`, the trace, the corner `c` and the Dedekind sum `s(d, c)` of the billiard
  word gives the loop point's denominator.

**3. Minkowski's identity.** `MinkowskiEq F`: `F(x + 1) = (F x + 1)/2`, `F(x/(x + 1)) = F x/2` on `[0, ∞)`, the functional equations
of `F(x) = ?(x/(1 + x))`, Minkowski's question-mark function (Minkowski 1904; Salem 1943): a named statement, not proved here.
* `mobR`, `mobR_mul`, `mobR_T`, `mobR_R`; `bin`: the binary number of the pattern read from its first step.
* **`minkowski_word`**: under `MinkowskiEq F`, `F(W x) = (F x + bin)/2^K`: `F` turns the billiard word into the binary steps
  `x ↦ (x + 1)/2` (odd) and `x ↦ x/2` (even), the Collatz steps with `3` replaced by `1`.
* `fixPt_pos`, `mobR_fixPt`, **`minkowski_loop`**: `F` of the orbit's fixed point is `bin/(2^K − 1)`.
* **`minkowski_scaling`**, **`mob_near_fix`**: near the fixed point `F` contracts by `2^{−K}` while the billiard word contracts by
  `1/(λ(cx + d)) → 1/λ²`: the length `2 log λ` against the gap `K log 2`.

**4. One family, at `q = 1` and `q = 3`.** `letterQ q`: `(q 1; 0 2)` at an odd step, `(1 0; 0 2)` at an even one; `rholo q ε k` their
product in the order of the steps.
* **`rholo_eq`**: it is `(q^m C_q; 0 2^k)`. **`corner_one`**: `C₁ = bin`. **`rholo_three`**, **`corner_three`**: at `q = 3` it is the Collatz
  composite of the pattern read backwards, and `C₃` its corner `S`.
* **`one_family`**: under `MinkowskiEq F`, `F(fixPt W_ε) = C₁/(2^K − 1)`, and the loop point of the pattern read backwards is
  `C₃/(2^K − 3^m)`.

**What it teaches.** The trace and the Dedekind sum of the billiard word cannot carry `S mod D`: a pattern and its reverse are one
billiard trajectory run in the two directions, with the same length, the same corner, the same Dedekind sum and the same knot,
and the turn about the cusp has order 485 one way and 97 the other. The cycle test is not invariant under reversing time on the
billiard, while length, knot and Dedekind sum are. What does carry `S` is Minkowski's function, which is not Möbius: it carries
the billiard's two shears to the binary steps, so the orbit's fixed point goes to the binary loop point `C₁/(2^K − 1)`, and the
Collatz loop point is the same corner of the same matrix family at `q = 3`, over `2^K − 3^m`. The orbit's length enters only
through the scaling at the fixed point, `λ²` against `2^K`.

**Triviality check.** `rotate_gap` is the recursion of `S` read from the other end; `gcd_rotate` uses only that `D` is odd and prime
to 3. The pair is computed. `minkowski_word` and `minkowski_loop` assume Minkowski's functional equations, named, and are the
conjugacy written out; at stdout, with `?` from the continued fraction, `F(fixPt W)` and `C₁/(2^K − 1)` agree to about 90 digits for
six words. `rholo_eq` and `corner_one` are matrix multiplication. **Not here:** Minkowski's function in Lean (since in
`Minkowski.lean`, from the continued fraction, with `minkowskiEq_mink` and `one_family_mink`); a function of the
billiard class that does give `gcd(D, S)`; the reversal behaviour of whether a pattern closes (only `1 → 2 → 1` is known to close).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzKnot

open Finset Matrix RH.Collatz RH.EraKnot RH.GhysLink RH.DedekindSum RH.GravityLaw.ClassicalLimit

/-! ## 1. The turn's order belongs to the closed orbit -/

/-- The pattern after its first step. -/
def shift (ε : ℕ → Bool) (i : ℕ) : Bool := ε (i + 1)

theorem patOdd_zero (ε : ℕ → Bool) : patOdd ε 0 = 0 := by simp [patOdd]

theorem patOdd_head (ε : ℕ → Bool) : ∀ k, patOdd ε (k + 1) = (if ε 0 then 1 else 0) + patOdd (shift ε) k
  | 0 => by rw [patOdd_succ, patOdd_zero, patOdd_zero]; ring
  | k + 1 => by
    rw [patOdd_succ ε (k + 1), patOdd_head ε k, patOdd_succ (shift ε) k]
    simp only [shift]; ring

/-- **The corner read from the first step**: `S_{k+1}(ε) = [ε₀] 3^{m_k(ε')} + 2 S_k(ε')`. -/
theorem patGap_head (ε : ℕ → Bool) : ∀ k, patGap ε (k + 1) = (if ε 0 then 3 ^ patOdd (shift ε) k else 0) + 2 * patGap (shift ε) k
  | 0 => by cases h : ε 0 <;> simp [patGap, patOdd, h]
  | k + 1 => by
    have ih := patGap_head ε k
    rw [patGap, ih, patOdd_succ (shift ε) k]
    show _ = _ + 2 * (if shift ε k then 3 * patGap (shift ε) k + 2 ^ k else patGap (shift ε) k)
    simp only [shift]
    by_cases h : ε (k + 1) = true <;> by_cases h0 : ε 0 = true <;> simp [h, h0, pow_succ] <;> ring

theorem patGap_congr {ε ε' : ℕ → Bool} : ∀ k, (∀ i < k, ε i = ε' i) → patGap ε k = patGap ε' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [patGap, patGap, patGap_congr k (fun i hi => h i (by omega)), h k (by omega)]

theorem patOdd_congr {ε ε' : ℕ → Bool} : ∀ k, (∀ i < k, ε i = ε' i) → patOdd ε k = patOdd ε' k
  | 0, _ => by rw [patOdd_zero, patOdd_zero]
  | k + 1, h => by
    rw [patOdd_succ, patOdd_succ, patOdd_congr k (fun i hi => h i (by omega)), h k (by omega)]

/-- The pattern of `n + 1` steps rotated by one: its first step moved to the end. -/
def rot (ε : ℕ → Bool) (n : ℕ) (i : ℕ) : Bool := if i < n then ε (i + 1) else ε 0

theorem rot_low (ε : ℕ → Bool) (n : ℕ) : ∀ i < n, rot ε n i = shift ε i := fun i hi => by simp [rot, shift, hi]

theorem patOdd_rot (ε : ℕ → Bool) (n : ℕ) : patOdd (rot ε n) (n + 1) = patOdd ε (n + 1) := by
  rw [patOdd_succ, patOdd_congr n (rot_low ε n), patOdd_head]
  simp only [rot, lt_irrefl, if_false]; ring

/-- **Rotation and the corner**: `2S' = S` after an even first step, `2S' = 3S + D` after an odd one. -/
theorem rotate_gap (ε : ℕ → Bool) (n : ℕ) :
    2 * (patGap (rot ε n) (n + 1) : ℤ) =
      if ε 0 then 3 * (patGap ε (n + 1) : ℤ) + (2 ^ (n + 1) - 3 ^ patOdd ε (n + 1)) else (patGap ε (n + 1) : ℤ) := by
  rw [patGap, patGap_congr n (rot_low ε n), patGap_head, patOdd_head]
  simp only [rot, lt_irrefl, if_false]
  cases h : ε 0 <;> simp [pow_succ] <;> ring

/-- **The gap's common divisor with the corner is the same for every rotation.** -/
theorem gcd_rotate (ε : ℕ → Bool) (n : ℕ) :
    Int.gcd (2 ^ (n + 1) - 3 ^ patOdd ε (n + 1)) (patGap (rot ε n) (n + 1)) =
      Int.gcd (2 ^ (n + 1) - 3 ^ patOdd ε (n + 1)) (patGap ε (n + 1)) := by
  set D : ℤ := 2 ^ (n + 1) - 3 ^ patOdd ε (n + 1) with hD
  set S : ℤ := (patGap ε (n + 1) : ℤ) with hS
  set S' : ℤ := (patGap (rot ε n) (n + 1) : ℤ) with hS'
  have r : 2 * S' = if ε 0 then 3 * S + D else S := rotate_gap ε n
  have odd2 : ¬ (2 : ℤ) ∣ D := gap_not_two (Nat.succ_pos n) _
  have c2 : ∀ g : ℤ, g ∣ D → IsCoprime g 2 := fun g hg =>
    ((Int.prime_two.irreducible.coprime_iff_not_dvd).2 fun h => odd2 (h.trans hg)).symm
  -- every common divisor of `D` and `S'` divides `S`, and conversely
  have one : ∀ g : ℤ, g ∣ D → g ∣ S' → g ∣ S := fun g gD gS' => by
    have g1 : g ∣ 2 * S' := dvd_mul_of_dvd_right gS' 2
    rw [r] at g1
    cases h : ε 0
    · simpa [h] using g1
    · simp only [h, if_true] at g1
      have g3 : g ∣ 3 * S := by simpa using dvd_sub g1 gD
      have hm : 0 < patOdd ε (n + 1) := by rw [patOdd_head, h]; simp
      have c3 : IsCoprime g 3 :=
        ((Int.prime_three.irreducible.coprime_iff_not_dvd).2 fun h3 => gap_not_three (n + 1) hm (h3.trans gD)).symm
      exact c3.dvd_of_dvd_mul_left g3
  have two : ∀ g : ℤ, g ∣ D → g ∣ S → g ∣ S' := fun g gD gS => by
    have g2 : g ∣ 2 * S' := by
      rw [r]; cases ε 0
      · simpa using gS
      · simpa using dvd_add (dvd_mul_of_dvd_right gS 3) gD
    exact (c2 g gD).dvd_of_dvd_mul_left g2
  have hab : Int.gcd D S' ∣ Int.gcd D S :=
    Int.dvd_gcd (Int.gcd_dvd_left D S') (one _ (Int.gcd_dvd_left D S') (Int.gcd_dvd_right D S'))
  have hba : Int.gcd D S ∣ Int.gcd D S' :=
    Int.dvd_gcd (Int.gcd_dvd_left D S) (two _ (Int.gcd_dvd_left D S) (Int.gcd_dvd_right D S))
  exact Nat.dvd_antisymm hab hba

theorem gap_ne_zero (ε : ℕ → Bool) (n : ℕ) : ((2 : ℤ) ^ (n + 1) - 3 ^ patOdd ε (n + 1)) ≠ 0 := fun h =>
  gap_not_two (Nat.succ_pos n) (patOdd ε (n + 1)) (by rw [h]; exact dvd_zero 2)

theorem patLoopPt_int (ε : ℕ → Bool) (K : ℕ) :
    patLoopPt ε K = ((patGap ε K : ℤ) : ℚ) / (((2 : ℤ) ^ K - 3 ^ patOdd ε K : ℤ) : ℚ) := by
  simp [patLoopPt]

/-- **The loop point's denominator, the order of the turn about the cusp, is the same for every rotation of the pattern**:
it belongs to the closed orbit of the billiard. -/
theorem loopDen_rotate (ε : ℕ → Bool) (n : ℕ) : (patLoopPt (rot ε n) (n + 1)).den = (patLoopPt ε (n + 1)).den := by
  rw [patLoopPt_int, patLoopPt_int, patOdd_rot, den_div_int _ _ (gap_ne_zero ε n), den_div_int _ _ (gap_ne_zero ε n),
    gcd_rotate]

/-! ## 2. The billiard's trace and Dedekind sum do not see it -/

/-- The word read backwards: later steps on the left. -/
def bwordL (ε : ℕ → Bool) : ℕ → M2
  | 0 => !![1, 0; 0, 1]
  | k + 1 => shear (ε k) * bwordL ε k

/-- The swap of the two coordinates. -/
def flipJ : M2 := !![0, 1; 1, 0]

theorem flipJ_sq : flipJ * flipJ = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, flipJ] <;> simp

theorem shear_flip (b : Bool) : flipJ * (shear b)ᵀ * flipJ = shear b := by
  cases b <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, flipJ, shear, shT, shR] <;> simp)

theorem id2_mul (M : M2) : !![1, 0; 0, 1] * M = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem flipJ_flipJ (X : M2) : flipJ * (flipJ * X) = X := by rw [← Matrix.mul_assoc, flipJ_sq, id2_mul]

/-- `J Mᵀ J` swaps the diagonal entries. -/
theorem flip_transpose (M : M2) : flipJ * Mᵀ * flipJ = !![M 1 1, M 0 1; M 1 0, M 0 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, flipJ] <;> simp

/-- **Read backwards, the word is `J Wᵀ J`.** -/
theorem bword_transpose (ε : ℕ → Bool) : ∀ k, flipJ * (bword ε k)ᵀ * flipJ = bwordL ε k
  | 0 => by
    rw [flip_transpose, bword_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [bwordL]
  | k + 1 => by
    rw [bword_succ, bwordL]
    calc flipJ * (bword ε k * shear (ε k))ᵀ * flipJ = flipJ * ((shear (ε k))ᵀ * (bword ε k)ᵀ) * flipJ := by
          rw [Matrix.transpose_mul]
      _ = (flipJ * (shear (ε k))ᵀ * flipJ) * (flipJ * (bword ε k)ᵀ * flipJ) := by
          simp only [Matrix.mul_assoc, flipJ_flipJ]
      _ = shear (ε k) * bwordL ε k := by rw [shear_flip, bword_transpose ε k]

theorem trace_bwordL (ε : ℕ → Bool) (k : ℕ) : (bwordL ε k).trace = (bword ε k).trace := by
  rw [← bword_transpose, flip_transpose, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp; ring

/-- **Read backwards, the word is the inverse reflected**: `J Wᵀ J = (d b; c a)`, which is `P W⁻¹ P` with `P = diag(−1, 1)` at
determinant one: the same closed geodesic run backwards and reflected in the wall `x = 0`. -/
theorem bwordL_time_reversal (ε : ℕ → Bool) (k : ℕ) :
    bwordL ε k = !![bword ε k 1 1, bword ε k 0 1; bword ε k 1 0, bword ε k 0 0] ∧
      !![-1, 0; 0, 1] * !![bword ε k 1 1, -bword ε k 0 1; -bword ε k 1 0, bword ε k 0 0] * !![-1, 0; 0, 1] =
        !![bword ε k 1 1, bword ε k 0 1; bword ε k 1 0, bword ε k 0 0] := by
  refine ⟨by rw [← bword_transpose, flip_transpose], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `101001000`. -/
def patA (i : ℕ) : Bool := decide (i = 0 ∨ i = 2 ∨ i = 5)
/-- `000100101`, the same read backwards. -/
def patB (i : ℕ) : Bool := decide (i = 3 ∨ i = 6 ∨ i = 8)

theorem pair_reversed : ∀ i < 9, patB i = patA (8 - i) := by decide

theorem pair_words : bword patA 9 = !![41, 11; 26, 7] ∧ bword patB 9 = !![7, 11; 26, 41] := by
  constructor
  · simp only [bword, shear, patA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [shT, shR, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [bword, shear, patB]
    ext i j; fin_cases i <;> fin_cases j <;> simp [shT, shR, Matrix.mul_apply, Fin.sum_univ_two]

theorem pair_counts : patOdd patA 9 = 3 ∧ patOdd patB 9 = 3 ∧ patGap patA 9 = 53 ∧ patGap patB 9 = 520 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **The same Dedekind sum**: `s(7, 26) = s(41, 26) = 2/13`, from Dedekind's formula and the knot `2m − K = −3`. -/
theorem pair_dedekind : ded 7 26 = 2 / 13 ∧ ded 41 26 = 2 / 13 := by
  obtain ⟨wA, wB⟩ := pair_words
  have hA := bword_dedekind patA 9 (by rw [wA]; simp)
  have hB := bword_dedekind patB 9 (by rw [wB]; simp)
  rw [pair_counts.1] at hA
  rw [pair_counts.2.1] at hB
  rw [wA, turnsOf] at hA
  rw [wB, turnsOf] at hB
  simp at hA hB
  constructor <;> linarith

/-- **A pattern and its reverse**: the same counts, trace, corner, Dedekind sum and knot, and turns of orders `485` and `97`. -/
theorem pair_loop : (patLoopPt patA 9).den = 485 ∧ (patLoopPt patB 9).den = 97 := by
  have hD : ((2 : ℤ) ^ 9 - 3 ^ 3) = 485 := by norm_num
  constructor
  · rw [patLoopPt_int, pair_counts.1, pair_counts.2.2.1, hD, den_div_int _ _ (by norm_num)]; norm_num
  · rw [patLoopPt_int, pair_counts.2.1, pair_counts.2.2.2, hD, den_div_int _ _ (by norm_num)]; norm_num

/-- **No function of the counts, the trace, the corner `c` and the Dedekind sum `s(d, c)` of the billiard word gives the loop
point's denominator.** -/
theorem no_trace_dedekind_criterion : ¬ ∃ F : ℕ → ℕ → ℤ → ℤ → ℚ → ℕ, ∀ (ε : ℕ → Bool) (K : ℕ),
    (patLoopPt ε K).den = F K (patOdd ε K) (bword ε K).trace (bword ε K 1 0) (ded (bword ε K 1 1) (bword ε K 1 0)) := by
  rintro ⟨F, hF⟩
  obtain ⟨wA, wB⟩ := pair_words
  obtain ⟨dA, dB⟩ := pair_dedekind
  have a := hF patA 9
  have b := hF patB 9
  rw [pair_loop.1, pair_counts.1, wA] at a
  rw [pair_loop.2, pair_counts.2.1, wB] at b
  simp [Matrix.trace_fin_two] at a b
  rw [dA] at a
  rw [dB] at b
  omega

/-! ## 3. Minkowski's identity -/

/-- **Minkowski's functional equations** on `[0, ∞)`, those of `F(x) = ?(x/(1 + x))`: the shear `x ↦ x + 1` becomes
`y ↦ (y + 1)/2`, the shear `x ↦ x/(x + 1)` becomes `y ↦ y/2` (Minkowski 1904; Salem 1943). A named statement. -/
def MinkowskiEq (F : ℝ → ℝ) : Prop := ∀ x : ℝ, 0 ≤ x → F (x + 1) = (F x + 1) / 2 ∧ F (x / (x + 1)) = F x / 2

/-- A matrix acting on the half line. -/
def mobR (M : M2) (x : ℝ) : ℝ := ((M 0 0 : ℝ) * x + M 0 1) / ((M 1 0 : ℝ) * x + M 1 1)

theorem shear_pos (b : Bool) : Pos (shear b) := by
  cases b
  · exact links_R₁'.1.1
  · exact links_T₁'.1.1

theorem mobR_den_pos {M : M2} (h : Pos M) {x : ℝ} (hx : 0 ≤ x) : 0 < (M 1 0 : ℝ) * x + M 1 1 := by
  have c : (0 : ℝ) ≤ M 1 0 := by exact_mod_cast h.c
  have d : (0 : ℝ) < M 1 1 := by exact_mod_cast Pos.d_pos h
  positivity

theorem mobR_nonneg {M : M2} (h : Pos M) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mobR M x := by
  have a : (0 : ℝ) ≤ M 0 0 := by exact_mod_cast h.a
  have b : (0 : ℝ) ≤ M 0 1 := by exact_mod_cast h.b
  exact div_nonneg (by positivity) (mobR_den_pos h hx).le

theorem mobR_mul {M N : M2} (hM : Pos M) (hN : Pos N) {x : ℝ} (hx : 0 ≤ x) : mobR (M * N) x = mobR M (mobR N x) := by
  have hq := (mobR_den_pos hN hx).ne'
  have hu : mobR N x * ((N 1 0 : ℝ) * x + N 1 1) = (N 0 0 : ℝ) * x + N 0 1 := by rw [mobR, div_mul_cancel₀ _ hq]
  have d1 := (mobR_den_pos (hM.mul hN) hx).ne'
  have d2 := (mobR_den_pos hM (mobR_nonneg hN hx)).ne'
  rw [mobR, mobR, div_eq_div_iff d1 d2]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((M 0 1 : ℝ) * M 1 0 - M 0 0 * M 1 1) * hu

theorem mobR_T (x : ℝ) : mobR shT x = x + 1 := by simp [mobR, shT]
theorem mobR_R (x : ℝ) : mobR shR x = x / (x + 1) := by simp [mobR, shR]

/-- The binary number of the first `k` steps, read from the first: `bin (k + 1) = 2 bin k + [ε k]`. -/
def bin (ε : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * bin ε k + (if ε k then 1 else 0)

/-- **Minkowski's function turns the billiard word into the binary steps**: `F(W x) = (F x + bin)/2^k`. -/
theorem minkowski_word {F : ℝ → ℝ} (hF : MinkowskiEq F) (ε : ℕ → Bool) :
    ∀ k {x : ℝ}, 0 ≤ x → F (mobR (bword ε k) x) = (F x + bin ε k) / 2 ^ k
  | 0, x, _ => by simp [bword_zero, mobR, bin]
  | k + 1, x, hx => by
    rw [bword_succ, mobR_mul (bword_pos ε k) (shear_pos (ε k)) hx,
      minkowski_word hF ε k (mobR_nonneg (shear_pos (ε k)) hx)]
    cases h : ε k
    · change (F (mobR shR x) + _) / _ = _
      rw [mobR_R, (hF x hx).2]; simp [bin, h, pow_succ]; field_simp; try ring
    · change (F (mobR shT x) + _) / _ = _
      rw [mobR_T, (hF x hx).1]; simp [bin, h, pow_succ]; field_simp; try ring

/-- The fixed point in front is positive. -/
theorem fixPt_pos {M : M2} {y l : ℝ} (A : Axis M y l) (hb : 0 < M 0 1) : 0 < y := by
  have top := A.top
  have bot := A.bot
  have tr := A.trace_eq
  have l1 := A.big
  have c0 := A.low'
  have b0 : (0 : ℝ) < M 0 1 := by exact_mod_cast hb
  have il : l⁻¹ < l := (inv_lt_one_of_one_lt₀ l1).trans l1
  by_contra k
  push Not at k
  have y0 : y ≠ 0 := fun e => by rw [e] at top; linarith
  have yn : y < 0 := lt_of_le_of_ne k y0
  have la : l < M 0 0 := by nlinarith
  have ld : l < M 1 1 := by nlinarith
  linarith

/-- The fixed point is fixed. -/
theorem mobR_fixPt {M : M2} {y l : ℝ} (A : Axis M y l) : mobR M y = y := by
  rw [mobR, A.top, A.bot]; field_simp [A.l0.ne']

section
variable {F : ℝ → ℝ} (hF : MinkowskiEq F) (ε : ℕ → Bool) (K : ℕ) (hT : ∃ i < K, ε i = true) (hR : ∃ i < K, ε i = false)
include hF hT hR

omit hF in
theorem fix_nonneg : 0 ≤ fixPt (bword ε K) := (fixPt_pos (bword_axis ε K hT hR) (bword_top ε K hT)).le

/-- **Minkowski's identity for a closed orbit**: `F` of its fixed point is the binary loop point `bin/(2^K − 1)`. -/
theorem minkowski_loop : F (fixPt (bword ε K)) = bin ε K / (2 ^ K - 1) := by
  have hy := fix_nonneg ε K hT hR
  have e := minkowski_word hF ε K hy
  rw [mobR_fixPt (bword_axis ε K hT hR)] at e
  obtain ⟨i, hi, -⟩ := hT
  have hK : (1 : ℝ) < 2 ^ K := one_lt_pow₀ (by norm_num) (by omega)
  rw [eq_div_iff (by linarith)]
  field_simp at e
  linarith

/-- **Near the orbit `F` contracts by `2^{−K}`.** -/
theorem minkowski_scaling {x : ℝ} (hx : 0 ≤ x) :
    F (mobR (bword ε K) x) - F (fixPt (bword ε K)) = (F x - F (fixPt (bword ε K))) / 2 ^ K := by
  have hy := fix_nonneg ε K hT hR
  have e := minkowski_word hF ε K hy
  rw [mobR_fixPt (bword_axis ε K hT hR)] at e
  rw [minkowski_word hF ε K hx]
  conv_lhs => rw [e]
  ring
end

/-- **Near its fixed point the billiard word contracts by `1/(λ(cx + d))`**, which is `1/λ²` at the point. -/
theorem mob_near_fix {M : M2} {y l : ℝ} (A : Axis M y l) {x : ℝ} (hx : (M 1 0 : ℝ) * x + M 1 1 ≠ 0) :
    mobR M x - y = (x - y) / (l * ((M 1 0 : ℝ) * x + M 1 1)) := by
  have l0 := A.l0.ne'
  have top := A.top
  have bot := A.bot
  have tr := A.trace_eq
  have dt : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast A.pos.det
  have il : l * l⁻¹ = 1 := mul_inv_cancel₀ l0
  have ea : (M 0 0 : ℝ) - M 1 0 * y = l⁻¹ := by linarith
  have eb : (M 0 1 : ℝ) - M 1 1 * y = -(y * l⁻¹) := by linear_combination top - y * tr
  rw [mobR, div_sub' hx, div_eq_div_iff hx (mul_ne_zero l0 hx)]
  linear_combination (l * ((M 1 0 : ℝ) * x + M 1 1)) * (x * ea + eb) + (x - y) * ((M 1 0 : ℝ) * x + M 1 1) * il

/-! ## 4. One family, at `q = 1` and `q = 3` -/

/-- The step at `q`: `(q 1; 0 2)` odd, `(1 0; 0 2)` even. At `q = 3` the Collatz letter, at `q = 1` the binary step. -/
def letterQ (q : ℤ) (b : Bool) : M2 := if b then !![q, 1; 0, 2] else !![1, 0; 0, 2]

/-- Their product in the order of the steps, later steps on the right. -/
def rholo (q : ℤ) (ε : ℕ → Bool) : ℕ → M2
  | 0 => !![1, 0; 0, 1]
  | k + 1 => rholo q ε k * letterQ q (ε k)

/-- The corner of the family: `C_{k+1} = 2 C_k + [ε k] q^{m_k}`. -/
def corner (q : ℤ) (ε : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | k + 1 => 2 * corner q ε k + (if ε k then q ^ patOdd ε k else 0)

/-- **The family is `(q^m C_q; 0 2^k)`.** -/
theorem rholo_eq (q : ℤ) (ε : ℕ → Bool) : ∀ k, rholo q ε k = !![q ^ patOdd ε k, corner q ε k; 0, 2 ^ k]
  | 0 => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rholo, corner, patOdd]
  | k + 1 => by
    rw [rholo, rholo_eq q ε k, patOdd_succ]
    cases h : ε k <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [letterQ, corner, h, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring)

/-- **At `q = 1` the corner is the binary number.** -/
theorem corner_one (ε : ℕ → Bool) : ∀ k, corner 1 ε k = bin ε k
  | 0 => rfl
  | k + 1 => by rw [corner, corner_one ε k, bin]; cases ε k <;> simp

theorem rholo_head (q : ℤ) (ε : ℕ → Bool) : ∀ k, rholo q ε (k + 1) = letterQ q (ε 0) * rholo q (shift ε) k
  | 0 => by rw [rholo, rholo, rholo, id2_mul, mul_id2]
  | k + 1 => by
    rw [rholo, rholo_head q ε k, rholo, Matrix.mul_assoc]; rfl

theorem holo_congr {ρ ρ' : ℕ → Bool} : ∀ k, (∀ i < k, ρ i = ρ' i) → holo ρ k = holo ρ' k
  | 0, _ => rfl
  | k + 1, h => by rw [holo, holo, holo_congr k (fun i hi => h i (by omega)), h k (by omega)]

theorem letterQ_three (b : Bool) : letterQ 3 b = letter b := by cases b <;> rfl

/-- **At `q = 3` the family is the Collatz composite of the pattern read backwards.** -/
theorem rholo_three : ∀ (k : ℕ) (ε : ℕ → Bool), rholo 3 ε k = holo (fun i => ε (k - 1 - i)) k
  | 0, ε => by
    rw [holo_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rholo, patOdd, patGap]
  | k + 1, ε => by
    rw [rholo_head, rholo_three k (shift ε), holo, letterQ_three]
    congr 1
    · simp
    · apply holo_congr
      intro i hi
      simp only [shift]
      congr 1
      omega

/-- **At `q = 3` the corner is the Collatz corner `S` of the pattern read backwards**, with the same count of odd steps. -/
theorem corner_three (ε : ℕ → Bool) (k : ℕ) :
    corner 3 ε k = patGap (fun i => ε (k - 1 - i)) k ∧ patOdd (fun i => ε (k - 1 - i)) k = patOdd ε k := by
  have e := rholo_three k ε
  rw [rholo_eq, holo_eq] at e
  have e01 := congrFun (congrFun e 0) 1
  have e00 := congrFun (congrFun e 0) 0
  simp at e01 e00
  exact ⟨e01, e00.symm⟩

/-- **One family**: under Minkowski's functional equations, `F` of the billiard orbit's fixed point is the corner at `q = 1` over
`2^K − 1`, and the loop point of the pattern read backwards is the corner at `q = 3` over `2^K − 3^m`. -/
theorem one_family {F : ℝ → ℝ} (hF : MinkowskiEq F) (ε : ℕ → Bool) (K : ℕ) (hT : ∃ i < K, ε i = true)
    (hR : ∃ i < K, ε i = false) :
    F (fixPt (bword ε K)) = (corner 1 ε K : ℝ) / (2 ^ K - 1) ∧
      patLoopPt (fun i => ε (K - 1 - i)) K = (corner 3 ε K : ℚ) / (2 ^ K - 3 ^ patOdd ε K) := by
  refine ⟨by rw [corner_one, minkowski_loop hF ε K hT hR]; push_cast; rfl, ?_⟩
  obtain ⟨c3, o3⟩ := corner_three ε K
  rw [patLoopPt, c3, o3]
  push_cast; rfl

end RH.CollatzKnot
