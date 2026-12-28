import Vendor.Whole.Dec27.Collatz.CycleCircuit
import Vendor.Whole.Dec25.PenroseFocusing.Lens

/-!
# A Collatz cycle is the zoom seen through whole gaps: the lens of the modular group

Tom, 2026-12-27: "formalize it in lean and chase.. its the solution", "crycle and tree's we have it litterally it was in our videos",
"ricci flow and the lens", "light cone", "its in hte explainer video". The explainer's lens (`scripts/explainer/STORYBOARD_3B1B.md`,
III.5; `RH.PenroseFocusing.flight`, `lens`, `unit_bench`): a gap of length `s` moves a bundle `τ ↦ τ + s`, a lens swings it, and one unit
gap `T` with one unit lens make every element of `SL(2, ℤ)`.

**The zoom and the composite** (§1). An upper triangular `(a S; 0 b)`, `a ≠ b`, is conjugate to its zoom `(a 0; 0 b)` by an integral
matrix of determinant `±1` exactly when `b − a` divides `S` (**`upper_conj_iff`**). On a cycle the composite of the steps is the zoom
`(3^m 0; 0 2^K)` carried `n` unit gaps along, `T^n (3^m 0; 0 2^K) T^{−n}` (**`cycle_gaps`**, `ModularGroup.T`).

**Every whole loop point is a cycle** (§2). If the loop of a pattern `ε` passes through a whole number `N`, the loop is made of whole
numbers with the parities of `ε`: forward, `2^i x_i` is whole (`pat_affine`); backward from `x_K = N`, `3^c x_i` is whole
(`patOrbit_add`); `2^i` and `3^c` are coprime, so `x_i` is whole (`whole_of_two_three`), and then `(3x + 1)/2` and `x/2` are the Collatz
steps of `x_i`. **`whole_loop_is_cycle`**: `N` is a Collatz cycle with the pattern `ε`.

**The theorem** (§3). **`pattern_cycle_iff`**: for a pattern of `K ≥ 1` steps with `3^m < 2^K`, there is a whole-number Collatz cycle with
that pattern exactly when `2^K − 3^m` divides `S`. **`pattern_cycle_iff_lens`**: exactly when its composite `(3^m S; 0 2^K)` is conjugate to
the zoom `(3^m 0; 0 2^K)` in `GL(2, ℤ)`, the group of the gaps and the lens. Every pattern's composite is conjugate to its zoom over `ℚ`,
by the gap of length `S/(2^K − 3^m)` (`pattern_conj_rat`): the loops of fractions are the zoom seen through a fractional gap.
`fifth_no_cycle`: the pattern `odd, even, even` has no cycle, since `5 ∤ 1`; its loop `1/5 → 4/5 → 2/5` needs the gap `1/5`.

**Where it is decided** (§4). `2^K − 3^m` is prime to 2 and to 3 (`gap_not_two`, `gap_not_three`), so the loop point
`S/(2^K − 3^m)` is integral at 2 and at 3 for every pattern, a 2-adic and a 3-adic integer: the trees at 2 and 3 and the real place
(the circle, the staircase, the light cone) are the same for the loops of fractions and of whole numbers. A cycle is decided at the
primes of the gap `2^K − 3^m`, and nowhere else.

**Triviality check.** `upper_conj_iff` is the eigenvector computation of a `2 × 2` triangular matrix. `whole_loop_is_cycle` is Böhm and
Sontacchi's correspondence (1978) for whole loop points. What is added is the reading: the whole-number cycles are the patterns whose
composite is the zoom seen through whole gaps, and the condition lives at the primes of `2^K − 3^m`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset Real Matrix

/-! ## 1. The zoom and the composite -/

/-- **An upper triangular matrix is conjugate to its zoom in `GL(2, ℤ)` exactly when `b − a` divides `S`.** -/
theorem upper_conj_iff {a b S : ℤ} (hab : a ≠ b) :
    (∃ g : Matrix (Fin 2) (Fin 2) ℤ, (g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 ∨ g 0 0 * g 1 1 - g 0 1 * g 1 0 = -1) ∧
        !![a, S; 0, b] * g = g * !![a, 0; 0, b]) ↔ (b - a) ∣ S := by
  constructor
  · rintro ⟨g, hdet, hg⟩
    have e10 := congrFun (congrFun hg 1) 0
    have e01 := congrFun (congrFun hg 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e10 e01
    have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hr : g 1 0 = 0 := by
      have : (b - a) * g 1 0 = 0 := by linear_combination e10
      exact (mul_eq_zero.1 this).resolve_left hba
    rw [hr, mul_zero, sub_zero] at hdet
    have hs : g 1 1 = 1 ∨ g 1 1 = -1 := by
      rcases hdet with h | h
      · exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h)
      · have h' : g 1 1 * (-g 0 0) = 1 := by linear_combination -h
        exact Int.eq_one_or_neg_one_of_mul_eq_one h'
    have key : S * g 1 1 = (b - a) * g 0 1 := by linear_combination e01
    rcases hs with h1 | h1
    · rw [h1, mul_one] at key
      exact ⟨g 0 1, key⟩
    · rw [h1] at key
      exact ⟨-g 0 1, by linear_combination -key⟩
  · rintro ⟨n, hn⟩
    refine ⟨!![1, n; 0, 1], Or.inl (by simp), ?_⟩
    rw [hn]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **On a cycle the composite is the zoom carried `n` unit gaps along**: `T^n (3^m 0; 0 2^K) T^{−n} = (3^m S; 0 2^K)`. -/
theorem cycle_gaps {n K : ℕ} (hK : orbit n K = n) :
    (↑(ModularGroup.T ^ (n : ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * !![(3 : ℤ) ^ (oddSteps n K).card, 0; 0, 2 ^ K] *
        (↑(ModularGroup.T ^ (-(n : ℤ))) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(3 : ℤ) ^ (oddSteps n K).card, (gapSum n K : ℤ); 0, 2 ^ K] := by
  rw [ModularGroup.coe_T_zpow, ModularGroup.coe_T_zpow]
  exact (cycle_matrix_iff n K).1 hK

/-! ## 2. Every whole loop point is a cycle -/

theorem patOrbit_add (ε : ℕ → Bool) (x : ℚ) (i j : ℕ) :
    patOrbit ε x (i + j) = patOrbit (fun t => ε (i + t)) (patOrbit ε x i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show patStep (ε (i + j)) (patOrbit ε x (i + j)) = patStep (ε (i + j)) (patOrbit (fun t => ε (i + t)) (patOrbit ε x i) j)
    rw [ih]

/-- If `2^i x` and `3^c x` are whole, so is `x`. -/
theorem whole_of_two_three {x : ℚ} {i c : ℕ} {A B : ℤ} (hA : (2 : ℚ) ^ i * x = A) (hB : (3 : ℚ) ^ c * x = B) :
    ∃ z : ℤ, x = z := by
  have hc : IsCoprime ((2 : ℤ) ^ i) ((3 : ℤ) ^ c) := IsCoprime.pow ⟨-1, 1, by norm_num⟩
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨u * A + v * B, ?_⟩
  have huv' : (u : ℚ) * 2 ^ i + v * 3 ^ c = 1 := by exact_mod_cast huv
  push_cast
  rw [← hA, ← hB]
  linear_combination -x * huv'

theorem patStep_nonneg (b : Bool) {x : ℚ} (hx : 0 ≤ x) : 0 ≤ patStep b x := by
  unfold patStep
  split_ifs <;> positivity

theorem patOrbit_nonneg (ε : ℕ → Bool) {x : ℚ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ patOrbit ε x k := by
  induction k with
  | zero => exact hx
  | succ k ih => exact patStep_nonneg _ ih

/-- The loop of a whole loop point is whole at every step. -/
theorem whole_loop_whole (ε : ℕ → Bool) {K N : ℕ} (hN : patOrbit ε N K = N) {i : ℕ} (hi : i ≤ K) :
    ∃ a : ℕ, patOrbit ε N i = a := by
  have hf := pat_affine ε N i
  set y := patOrbit ε N i with hy
  have hb := pat_affine (fun t => ε (i + t)) y (K - i)
  rw [← patOrbit_add, Nat.add_sub_cancel' hi, hN] at hb
  obtain ⟨z, hz⟩ := whole_of_two_three (A := 3 ^ patOdd ε i * N + patGap ε i)
    (B := 2 ^ (K - i) * N - patGap (fun t => ε (i + t)) (K - i)) (x := y)
    (by rw [hf]; push_cast; ring) (by push_cast; linarith)
  have h0 : 0 ≤ y := patOrbit_nonneg ε (by positivity) i
  have hz0 : 0 ≤ z := by exact_mod_cast hz ▸ h0
  refine ⟨z.toNat, ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hz0).symm

/-- **A whole loop point is a Collatz cycle with the pattern.** -/
theorem whole_loop_is_cycle (ε : ℕ → Bool) {K N : ℕ} (hN : patOrbit ε N K = N) :
    orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true) := by
  have step : ∀ i ≤ K, patOrbit ε N i = orbit N i ∧ ∀ j < i, (orbit N j % 2 = 1 ↔ ε j = true) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨by simp [patOrbit, orbit_zero], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨b, hb⟩ := whole_loop_whole ε hN hi
      have hs : patStep (ε i) (orbit N i) = b := by rw [← h1]; exact hb
      have hT := two_mul_T (orbit N i)
      have hpar : orbit N i % 2 = 1 ↔ ε i = true := by
        unfold patStep at hs
        by_cases he : ε i = true
        · rw [if_pos he] at hs
          have : (3 * orbit N i + 1 : ℚ) = 2 * b := by linarith [hs, show ((3 * orbit N i + 1) / 2 : ℚ) * 2 = 3 * orbit N i + 1 by ring]
          have : 3 * orbit N i + 1 = 2 * b := by exact_mod_cast this
          exact ⟨fun _ => he, fun _ => by omega⟩
        · rw [if_neg he] at hs
          have : (orbit N i : ℚ) = 2 * b := by linarith [hs, show ((orbit N i : ℚ) / 2) * 2 = orbit N i by ring]
          have : orbit N i = 2 * b := by exact_mod_cast this
          exact ⟨fun h => absurd h (by omega), fun h => absurd h he⟩
      refine ⟨?_, ?_⟩
      · rw [hb, orbit_succ]
        unfold patStep at hs
        by_cases he : ε i = true
        · have ho : orbit N i % 2 = 1 := hpar.2 he
          rw [if_neg (by omega)] at hT
          rw [if_pos he] at hs
          have : (2 * T (orbit N i) : ℚ) = 3 * orbit N i + 1 := by exact_mod_cast hT
          have hb' : (b : ℚ) = (3 * orbit N i + 1) / 2 := hs.symm
          rw [hb']
          linarith
        · have he' : orbit N i % 2 = 0 := by
            have := hpar.not.2 he
            omega
          rw [if_pos he'] at hT
          rw [if_neg he] at hs
          have : (2 * T (orbit N i) : ℚ) = orbit N i := by exact_mod_cast hT
          have hb' : (b : ℚ) = orbit N i / 2 := hs.symm
          rw [hb']
          linarith
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h2 j hj
        · exact hpar
  obtain ⟨h1, h2⟩ := step K le_rfl
  refine ⟨?_, h2⟩
  have : ((orbit N K : ℕ) : ℚ) = N := by rw [← h1, hN]
  exact_mod_cast this

/-! ## 3. The theorem -/

theorem patOdd_congr {ε ε' : ℕ → Bool} {k : ℕ} (h : ∀ i < k, ε i = ε' i) : patOdd ε k = patOdd ε' k := by
  unfold patOdd
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, he⟩; exact ⟨hi, (h i hi) ▸ he⟩
  · rintro ⟨hi, he⟩; exact ⟨hi, (h i hi).symm ▸ he⟩

theorem patGap_congr {ε ε' : ℕ → Bool} {k : ℕ} (h : ∀ i < k, ε i = ε' i) : patGap ε k = patGap ε' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [patGap, patGap, ih (fun i hi => h i (by omega)), h k (by omega)]

/-- **A pattern is the pattern of a whole-number cycle exactly when `2^K − 3^m` divides `S`.** -/
theorem pattern_cycle_iff (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      ((2 : ℤ) ^ K - 3 ^ patOdd ε K) ∣ (patGap ε K : ℤ) := by
  constructor
  · rintro ⟨N, hK, hpar⟩
    have hagree : ∀ i < K, natPat N i = ε i := by
      intro i hi
      unfold natPat
      by_cases he : ε i = true
      · have h1 := (hpar i hi).2 he
        rw [he]
        exact decide_eq_true (by omega)
      · have h1 : ¬orbit N i % 2 = 1 := fun h => he ((hpar i hi).1 h)
        have he' : ε i = false := by simpa using he
        rw [he']
        exact decide_eq_false (by omega)
    have hd := cycle_dvd hK
    rw [← patOdd_natPat, ← patGap_natPat, patOdd_congr hagree, patGap_congr hagree] at hd
    exact hd
  · rintro ⟨q, hq⟩
    have hD : (0 : ℤ) < 2 ^ K - 3 ^ patOdd ε K := by
      have : ((3 ^ patOdd ε K : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast hlt
      push_cast at this
      linarith
    have hq0 : 0 ≤ q := by
      have h0 : (0 : ℤ) ≤ patGap ε K := Nat.cast_nonneg _
      rw [hq] at h0
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_pos_of_neg hD hneg
      linarith
    refine ⟨q.toNat, whole_loop_is_cycle ε ?_⟩
    have hK0 : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · subst h; simp at hlt
      · exact h
    have hloop := pat_loop_pos ε hK0
    have hval : (patGap ε K : ℚ) / (2 ^ K - 3 ^ patOdd ε K) = (q.toNat : ℚ) := by
      have hDq : (2 : ℚ) ^ K - 3 ^ patOdd ε K ≠ 0 := by
        have : ((2 : ℤ) ^ K - 3 ^ patOdd ε K : ℤ) ≠ 0 := hD.ne'
        exact_mod_cast this
      rw [div_eq_iff hDq]
      have hq' : ((patGap ε K : ℤ) : ℚ) = ((((2 : ℤ) ^ K - 3 ^ patOdd ε K) * q : ℤ) : ℚ) := by rw [hq]
      push_cast at hq'
      rw [hq', show ((q.toNat : ℕ) : ℚ) = (q : ℚ) by exact_mod_cast Int.toNat_of_nonneg hq0]
      ring
    rw [hval] at hloop
    exact hloop

/-- **The lens**: a pattern is the pattern of a whole-number cycle exactly when its composite `(3^m S; 0 2^K)` is conjugate to the
zoom `(3^m 0; 0 2^K)` in `GL(2, ℤ)`. -/
theorem pattern_cycle_iff_lens (ε : ℕ → Bool) {K : ℕ} (hlt : 3 ^ patOdd ε K < 2 ^ K) :
    (∃ N : ℕ, orbit N K = N ∧ ∀ i < K, (orbit N i % 2 = 1 ↔ ε i = true)) ↔
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, (g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 ∨ g 0 0 * g 1 1 - g 0 1 * g 1 0 = -1) ∧
        !![(3 : ℤ) ^ patOdd ε K, (patGap ε K : ℤ); 0, 2 ^ K] * g = g * !![(3 : ℤ) ^ patOdd ε K, 0; 0, 2 ^ K] := by
  rw [pattern_cycle_iff ε hlt, upper_conj_iff]
  have : ((3 ^ patOdd ε K : ℕ) : ℤ) < ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast hlt
  push_cast at this
  exact this.ne

/-- **Over `ℚ` every composite is its zoom**, seen through the gap `S/(2^K − 3^m)`. -/
theorem pattern_conj_rat (ε : ℕ → Bool) {K : ℕ} (hne : (2 : ℚ) ^ K ≠ 3 ^ patOdd ε K) :
    !![(3 : ℚ) ^ patOdd ε K, (patGap ε K : ℚ); 0, 2 ^ K] * !![(1 : ℚ), (patGap ε K : ℚ) / (2 ^ K - 3 ^ patOdd ε K); 0, 1] =
      !![(1 : ℚ), (patGap ε K : ℚ) / (2 ^ K - 3 ^ patOdd ε K); 0, 1] * !![(3 : ℚ) ^ patOdd ε K, 0; 0, 2 ^ K] := by
  have hD : (2 : ℚ) ^ K - 3 ^ patOdd ε K ≠ 0 := sub_ne_zero.2 hne
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- **The pattern `odd, even, even` has no whole-number cycle**: `5 ∤ 1`. -/
theorem fifth_no_cycle : ¬∃ N : ℕ, orbit N 3 = N ∧ ∀ i < 3, (orbit N i % 2 = 1 ↔ fifthPat i = true) := by
  have h1 : patOdd fifthPat 3 = 1 := by decide
  have h2 : patGap fifthPat 3 = 1 := by decide
  rw [pattern_cycle_iff fifthPat (by rw [h1]; norm_num), h1, h2]
  norm_num

/-! ## 4. Where it is decided -/

/-- `2^K − 3^m` is odd. -/
theorem gap_not_two {K : ℕ} (hK : 0 < K) (m : ℕ) : ¬(2 : ℤ) ∣ 2 ^ K - 3 ^ m := by
  intro h
  have h2 : (2 : ℤ) ∣ 2 ^ K := dvd_pow_self 2 hK.ne'
  have h3 : (2 : ℤ) ∣ 3 ^ m := by
    have := dvd_sub h2 h
    simpa using this
  have := Int.prime_two.dvd_of_dvd_pow h3
  norm_num at this

/-- `2^K − 3^m` is prime to 3. -/
theorem gap_not_three (K : ℕ) {m : ℕ} (hm : 0 < m) : ¬(3 : ℤ) ∣ 2 ^ K - 3 ^ m := by
  intro h
  have h3 : (3 : ℤ) ∣ 3 ^ m := dvd_pow_self 3 hm.ne'
  have h2 : (3 : ℤ) ∣ 2 ^ K := by
    have := dvd_add h h3
    simpa using this
  have := Int.prime_three.dvd_of_dvd_pow h2
  norm_num at this

end RH.Collatz
