import Vendor.Whole.Dec29.CollatzWindow.Million

/-!
# The 2-adic and 3-adic sides of one number: the start is the word read at 2, the present is the word read at 3

Tom, 2026-12-29: "Tie the 2-adic and 3-adic sides in Lean".

**What was there.** The composite of `K` steps, `2^K x_K = 3^m n + S` (`orbit_affine`); Terras's bijection: the word of the first
`K` steps is the residue of the start mod `2^K` (`terras`, `word_dvd`, `parity_mod`), and the shift rule `orbit_shift_full`. The loop
point `L = S/(2^K − 3^m)` of the word, read at 2 (`two_pow_dvd_loop`: `L ≡ n mod 2^K`) and at the real place (`orbit_sub_loopPt`:
`x_K − L = (3^m/2^K)(n − L)`), and `collatz_iff_loop` (§LoopPoint). `whole_of_two_three` and `gap_not_two`, `gap_not_three`
(CycleLens): every loop point is integral at 2 and 3, so a cycle is decided at the primes of `2^K − 3^m`. A run of `k` odd steps:
start `≡ −1 mod 2^k` exactly when end `≡ −1 mod 3^k` (`three_adic_iff_two_adic`, `odd_run_end`). The 3-adic reading of a general word
was not there.

**1. One identity at three places.** **`loop_three`**: `S − (2^K − 3^m) x_K = 3^m (x_K − n)`, beside the tree's
`S − (2^K − 3^m) n = 2^K (x_K − n)`. **`loop_two_three`**: the loop point of a number's own word is `≡ n (mod 2^K)` and
`≡ x_K (mod 3^m)`, displaced by the same `x_K − n` at both primes. At 2 it sits at the start, at 3 at the present.

**2. The ends of a word are one class mod `3^m`** (Terras read at 3). **`ends_of_word`**: the numbers `T^K(n')` over all `n'` with
the word of `n` are exactly the `x ≥ T^K(r)` with `3^m ∣ x − T^K(r)`, `r = n mod 2^K`. A word is an affine bijection from a ball of
radius `2^{−K}` at 2 onto a ball of radius `3^{−m}` at 3, `r + 2^K t ↦ T^K(r) + 3^m t`. This is `three_adic_iff_two_adic` for every word,
not only runs of odd steps.

**3. The two readings.** `twoRead ε K`: the residue `a < 2^K` with `3^m a + S ≡ 0 (mod 2^K)`; `threeRead ε K`: the residue
`b < 3^m` with `2^K b ≡ S (mod 3^m)`; both computed from the word alone. **`patGap_le`**: `2^m S ≤ 2^K (3^m − 2^m)`, the real reading
`S/(2^K 3^m) ≤ 2^{−m}(1 − (2/3)^m)`. **`orbit_bound`**: `(x_K + 1)/3^m ≤ n/2^K + 2^{−m}`. **`both_readings`**: for every `n ≥ 1`
and every `K` with `2n ≤ 2^K`, the 2-adic reading of the word of `n` is `n` and its 3-adic reading is `T^K(n)`: from that length on,
at every length at once, the start is the word read at 2 and the present is the word read at 3. **`word_readings`**: for every word
the 2-adic reading realizes it, and its present is the 3-adic reading or that plus `3^m`.

**4. The conjecture at 2 and 3.** **`cycle_iff_readings`**: for `2n ≤ 2^K`, `T^K(n) = n` exactly when the two readings of the word of
`n` agree. **`collatz_iff_readings`**: the conjecture holds exactly when for every `n ≥ 1` the 3-adic reading of its own word is 1
at some length `K` with `2n ≤ 2^K`. **`escape_reading`**: for an orbit that never reaches 1 the 3-adic reading is above `10^6` at every
such length.

**5. Two words read.** **`readings_seven`**: the word of 7 of length 8 reads 7 at 2 and 8 at 3; **`readings_27`**: the word of 27 of
length 12 reads 27 and 137; **`readings_one`**: the word of 1 of length 2 reads 1 at both, the cycle.

**What it teaches.** A whole number is a word whose 2-adic reading has stopped moving, and its orbit is the same word's 3-adic
reading. A cycle is a word whose two readings agree; an escape is a frozen 2-adic reading whose 3-adic reading never comes down. The
loop point carries both: 2-adically it is the start, 3-adically the present, and the real place (`drops_iff_loop`) decides whether
the start lies above it. The tie is one identity, `2^K x_K = 3^m n + S`, read at 2, 3 and ∞; it does not close the conjecture. It
places the remaining question at the real place and at the primes of `2^K − 3^m`, where the loop point's integrality is decided
(CycleLens). Nothing at 2 or 3 alone separates a whole number from a 2-adic one.

**Triviality check.** `loop_three` is `orbit_affine` rearranged; `ends_of_word` is the shift rule with Terras; `patGap_le` is an
induction on the word; the readings are `orbit_affine` in `ZMod (2^K)` and `ZMod (3^m)` with the size bound. `cycle_iff_readings` and
`collatz_iff_readings` restate `T^K(n) = n` and reaching 1 through `both_readings`; they move no range. **Not here:** `NoDivergence`;
`NoNontrivialCycle`; a reason why a frozen 2-adic reading forces the 3-adic reading down.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset RH.Collatz

/-! ## 1. One identity at three places -/

/-- **At 3**: `S − (2^K − 3^m) x_K = 3^m (x_K − n)`. -/
theorem loop_three (n k : ℕ) :
    (gapSum n k : ℤ) - (2 ^ k - 3 ^ (oddSteps n k).card) * orbit n k = 3 ^ (oddSteps n k).card * ((orbit n k : ℤ) - n) := by
  have h := orbit_affine n k
  have h' : ((2 ^ k * orbit n k : ℕ) : ℤ) = ((3 ^ (oddSteps n k).card * n + gapSum n k : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linear_combination (-1 : ℤ) * h'

theorem three_pow_dvd_loop (n k : ℕ) :
    (3 : ℤ) ^ (oddSteps n k).card ∣ (gapSum n k : ℤ) - (2 ^ k - 3 ^ (oddSteps n k).card) * orbit n k :=
  ⟨(orbit n k : ℤ) - n, loop_three n k⟩

/-- **The loop point of a number's own word sits at the start 2-adically and at the present 3-adically**, displaced by the same
`x_K − n` at both primes. -/
theorem loop_two_three (n k : ℕ) : ∃ d : ℤ,
    (gapSum n k : ℤ) - (2 ^ k - 3 ^ (oddSteps n k).card) * n = 2 ^ k * d ∧
    (gapSum n k : ℤ) - (2 ^ k - 3 ^ (oddSteps n k).card) * orbit n k = 3 ^ (oddSteps n k).card * d :=
  ⟨(orbit n k : ℤ) - n, loop_identity n k, loop_three n k⟩

/-! ## 2. The ends of a word are one class mod `3^m` -/

/-- Starts with one word have the odd count of the residue. -/
theorem card_oddSteps_mod (n k : ℕ) : (oddSteps (n % 2 ^ k) k).card = (oddSteps n k).card :=
  (affine_congr k fun _ hi => (parity_mod n hi).symm).1

/-- **Terras read at 3**: the ends `T^K(n')` over all `n'` with the word of `n` are exactly the `x ≥ T^K(r)` with
`3^m ∣ x − T^K(r)`, `r = n mod 2^K`. -/
theorem ends_of_word (n k x : ℕ) :
    (∃ n', word k n' = word k n ∧ orbit n' k = x) ↔
      orbit (n % 2 ^ k) k ≤ x ∧ 3 ^ (oddSteps n k).card ∣ x - orbit (n % 2 ^ k) k := by
  constructor
  · rintro ⟨n', hw, rfl⟩
    have hd := word_dvd (word_eq_iff.1 hw)
    have hmod : n' % 2 ^ k = n % 2 ^ k := by
      have := (Nat.modEq_iff_dvd (n := 2 ^ k) (a := n) (b := n')).2 (by exact_mod_cast hd)
      exact this.symm
    have e := orbit_shift_full (n' % 2 ^ k) (n' / 2 ^ k) k
    rw [Nat.mod_add_div] at e
    rw [e, hmod, card_oddSteps_mod]
    exact ⟨Nat.le_add_right _ _, ⟨n' / 2 ^ k, by omega⟩⟩
  · rintro ⟨hle, t, ht⟩
    refine ⟨n % 2 ^ k + 2 ^ k * t, ?_, ?_⟩
    · rw [word_mod k (n % 2 ^ k + 2 ^ k * t), word_mod k n]
      congr 1
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    · rw [orbit_shift_full, card_oddSteps_mod]
      omega

/-! ## 3. The two readings -/

/-- **The 2-adic reading** of the first `K` letters: the residue `a < 2^K` with `3^m a + S ≡ 0 (mod 2^K)`. -/
def twoRead (ε : ℕ → Bool) (K : ℕ) : ℕ :=
  ((-(patGap ε K : ZMod (2 ^ K))) * ((3 : ZMod (2 ^ K)) ^ patOdd ε K)⁻¹).val

/-- **The 3-adic reading** of the first `K` letters: the residue `b < 3^m` with `2^K b ≡ S (mod 3^m)`. -/
def threeRead (ε : ℕ → Bool) (K : ℕ) : ℕ :=
  ((patGap ε K : ZMod (3 ^ patOdd ε K)) * ((2 : ZMod (3 ^ patOdd ε K)) ^ K)⁻¹).val

/-- **The real reading is small**: `2^m S ≤ 2^K (3^m − 2^m)`. -/
theorem patGap_le (ε : ℕ → Bool) : ∀ K, 2 ^ patOdd ε K * patGap ε K ≤ 2 ^ K * (3 ^ patOdd ε K - 2 ^ patOdd ε K)
  | 0 => by simp [patGap]
  | K + 1 => by
    have ih := patGap_le ε K
    have hBA : 2 ^ patOdd ε K ≤ 3 ^ patOdd ε K := Nat.pow_le_pow_left (by norm_num) _
    rw [patOdd_succ]
    by_cases h : ε K = true
    · simp only [h, if_true, patGap]
      have e1 : 3 ^ (patOdd ε K + 1) - 2 ^ (patOdd ε K + 1) =
          3 * (3 ^ patOdd ε K - 2 ^ patOdd ε K) + 2 ^ patOdd ε K := by
        rw [pow_succ, pow_succ]; omega
      rw [e1]
      calc 2 ^ (patOdd ε K + 1) * (3 * patGap ε K + 2 ^ K)
          = 6 * (2 ^ patOdd ε K * patGap ε K) + 2 * 2 ^ patOdd ε K * 2 ^ K := by ring
        _ ≤ 6 * (2 ^ K * (3 ^ patOdd ε K - 2 ^ patOdd ε K)) + 2 * 2 ^ patOdd ε K * 2 ^ K := by gcongr
        _ = 2 ^ (K + 1) * (3 * (3 ^ patOdd ε K - 2 ^ patOdd ε K) + 2 ^ patOdd ε K) := by ring
    · simp only [h, if_false, patGap, Bool.false_eq_true, add_zero]
      calc 2 ^ patOdd ε K * patGap ε K ≤ 2 ^ K * (3 ^ patOdd ε K - 2 ^ patOdd ε K) := ih
        _ ≤ 2 ^ (K + 1) * (3 ^ patOdd ε K - 2 ^ patOdd ε K) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem gapSum_le (n K : ℕ) :
    2 ^ (oddSteps n K).card * gapSum n K ≤ 2 ^ K * (3 ^ (oddSteps n K).card - 2 ^ (oddSteps n K).card) := by
  have := patGap_le (natPat n) K
  rwa [patGap_natPat, patOdd_natPat] at this

/-- **The present against the past**: `2^m 2^K (x_K + 1) ≤ 3^m (2^m n + 2^K)`, i.e. `(x_K + 1)/3^m ≤ n/2^K + 2^{−m}`. -/
theorem orbit_bound (n K : ℕ) :
    2 ^ (oddSteps n K).card * 2 ^ K * (orbit n K + 1) ≤
      3 ^ (oddSteps n K).card * (2 ^ (oddSteps n K).card * n + 2 ^ K) := by
  have hA := orbit_affine n K
  have hG := gapSum_le n K
  have hBA : 2 ^ (oddSteps n K).card ≤ 3 ^ (oddSteps n K).card := Nat.pow_le_pow_left (by norm_num) _
  have e : 2 ^ K * (3 ^ (oddSteps n K).card - 2 ^ (oddSteps n K).card) + 2 ^ K * 2 ^ (oddSteps n K).card =
      2 ^ K * 3 ^ (oddSteps n K).card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hBA]
  calc 2 ^ (oddSteps n K).card * 2 ^ K * (orbit n K + 1)
      = 2 ^ (oddSteps n K).card * (2 ^ K * orbit n K) + 2 ^ K * 2 ^ (oddSteps n K).card := by ring
    _ = 2 ^ (oddSteps n K).card * (3 ^ (oddSteps n K).card * n) + 2 ^ (oddSteps n K).card * gapSum n K +
        2 ^ K * 2 ^ (oddSteps n K).card := by rw [hA]; ring
    _ ≤ 2 ^ (oddSteps n K).card * (3 ^ (oddSteps n K).card * n) +
        2 ^ K * (3 ^ (oddSteps n K).card - 2 ^ (oddSteps n K).card) + 2 ^ K * 2 ^ (oddSteps n K).card := by gcongr
    _ = 3 ^ (oddSteps n K).card * (2 ^ (oddSteps n K).card * n + 2 ^ K) := by rw [add_assoc, e]; ring

/-- **After `K` steps from a start below `2^K (1 − 2^{−m})`, the orbit is below `3^m`.** -/
theorem orbit_lt_three_pow {n K : ℕ}
    (h : 2 ^ (oddSteps n K).card * n + 2 ^ K ≤ 2 ^ ((oddSteps n K).card + K)) : orbit n K < 3 ^ (oddSteps n K).card := by
  have hb := orbit_bound n K
  have hpos : 0 < 2 ^ (oddSteps n K).card * 2 ^ K := by positivity
  have : 2 ^ (oddSteps n K).card * 2 ^ K * (orbit n K + 1) ≤
      2 ^ (oddSteps n K).card * 2 ^ K * 3 ^ (oddSteps n K).card := by
    calc _ ≤ _ := hb
      _ ≤ 3 ^ (oddSteps n K).card * 2 ^ ((oddSteps n K).card + K) := Nat.mul_le_mul_left _ h
      _ = _ := by rw [pow_add]; ring
  have := Nat.le_of_mul_le_mul_left this hpos
  omega

/-- **The start is the word read at 2**: for `n < 2^K`, the 2-adic reading of the word of `n` is `n`. -/
theorem twoRead_natPat {n K : ℕ} (h : n < 2 ^ K) : twoRead (natPat n) K = n := by
  unfold twoRead
  rw [patGap_natPat, patOdd_natPat]
  have hA := orbit_affine n K
  have hz : ((2 ^ K * orbit n K : ℕ) : ZMod (2 ^ K)) =
      ((3 ^ (oddSteps n K).card * n + gapSum n K : ℕ) : ZMod (2 ^ K)) := by rw [hA]
  push_cast at hz
  have h0 : ((2 : ZMod (2 ^ K)) ^ K) = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ K)
  rw [h0, zero_mul] at hz
  have hu : ((3 : ZMod (2 ^ K)) ^ (oddSteps n K).card) * ((3 : ZMod (2 ^ K)) ^ (oddSteps n K).card)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one (3 ^ (oddSteps n K).card)
      (Nat.Coprime.pow (oddSteps n K).card K (by norm_num : Nat.Coprime 3 2))
    exact_mod_cast this
  have hs : -(gapSum n K : ZMod (2 ^ K)) = (3 : ZMod (2 ^ K)) ^ (oddSteps n K).card * n := by
    linear_combination hz
  rw [hs, mul_comm ((3 : ZMod (2 ^ K)) ^ (oddSteps n K).card), mul_assoc, hu, mul_one, ZMod.val_natCast_of_lt h]

/-- **The present is the word read at 3**: if `T^K(n) < 3^m`, the 3-adic reading of the word of `n` is `T^K(n)`. -/
theorem threeRead_natPat {n K : ℕ} (h : orbit n K < 3 ^ (oddSteps n K).card) : threeRead (natPat n) K = orbit n K := by
  unfold threeRead
  rw [patGap_natPat, patOdd_natPat]
  have hA := orbit_affine n K
  have hz : ((2 ^ K * orbit n K : ℕ) : ZMod (3 ^ (oddSteps n K).card)) =
      ((3 ^ (oddSteps n K).card * n + gapSum n K : ℕ) : ZMod (3 ^ (oddSteps n K).card)) := by rw [hA]
  push_cast at hz
  have h0 : ((3 : ZMod (3 ^ (oddSteps n K).card)) ^ (oddSteps n K).card) = 0 := by
    exact_mod_cast ZMod.natCast_self (3 ^ (oddSteps n K).card)
  rw [h0, zero_mul, zero_add] at hz
  have hu : ((2 : ZMod (3 ^ (oddSteps n K).card)) ^ K) * ((2 : ZMod (3 ^ (oddSteps n K).card)) ^ K)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one (2 ^ K) (Nat.Coprime.pow K _ (by norm_num) : Nat.Coprime (2 ^ K) (3 ^ (oddSteps n K).card))
    exact_mod_cast this
  rw [← hz, mul_comm ((2 : ZMod (3 ^ (oddSteps n K).card)) ^ K), mul_assoc, hu, mul_one, ZMod.val_natCast_of_lt h]

/-- **Both readings, at every length at once**: for `n ≥ 1` and every `K` with `2n ≤ 2^K`, the word of `n` read at 2 is `n` and
read at 3 is `T^K(n)`. -/
theorem both_readings {n K : ℕ} (hn : 1 ≤ n) (hK : 2 * n ≤ 2 ^ K) :
    twoRead (natPat n) K = n ∧ threeRead (natPat n) K = orbit n K := by
  refine ⟨twoRead_natPat (by omega), threeRead_natPat (orbit_lt_three_pow ?_)⟩
  have hm : 1 ≤ (oddSteps n K).card := by
    by_contra h0
    have h0' : (oddSteps n K).card = 0 := by omega
    have hG := gapSum_le n K
    rw [h0', pow_zero, one_mul, pow_zero, Nat.sub_self, mul_zero] at hG
    have hA := orbit_affine n K
    rw [h0', pow_zero, one_mul, show gapSum n K = 0 by omega, add_zero] at hA
    have := orbit_pos (by omega : 0 < n) K
    have : 2 ^ K ≤ 2 ^ K * orbit n K := Nat.le_mul_of_pos_right _ this
    omega
  have h2 : 2 ≤ 2 ^ (oddSteps n K).card := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hm
  rw [pow_add]
  have a1 : 2 * (2 ^ (oddSteps n K).card * n) ≤ 2 ^ (oddSteps n K).card * 2 ^ K := by
    calc 2 * (2 ^ (oddSteps n K).card * n) = 2 ^ (oddSteps n K).card * (2 * n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hK
  have a2 : 2 * 2 ^ K ≤ 2 ^ (oddSteps n K).card * 2 ^ K := Nat.mul_le_mul_right _ h2
  omega

/-- **Every word**: its 2-adic reading realizes it, and the realizer's present is the 3-adic reading or that plus `3^m`. -/
theorem word_readings (ε : ℕ → Bool) (K : ℕ) :
    twoRead ε K < 2 ^ K ∧ (∀ i < K, natPat (twoRead ε K) i = ε i) ∧
      (orbit (twoRead ε K) K = threeRead ε K ∨ orbit (twoRead ε K) K = threeRead ε K + 3 ^ patOdd ε K) := by
  obtain ⟨r, hr⟩ := (terras K).2 (fun i : Fin K => ε i)
  have hpat : ∀ i < K, natPat (r : ℕ) i = ε i := fun i hi => congrFun hr ⟨i, hi⟩
  have hO : patOdd (natPat (r : ℕ)) K = patOdd ε K := patOdd_congr hpat
  have hG : patGap (natPat (r : ℕ)) K = patGap ε K := patGap_congr hpat
  have h2 : twoRead ε K = r := by
    have := twoRead_natPat r.isLt
    unfold twoRead at this ⊢
    rwa [hO, hG] at this
  rw [h2]
  refine ⟨r.isLt, hpat, ?_⟩
  -- the present of `r` is congruent to the 3-adic reading mod `3^m` and below `2 · 3^m`
  have hb := orbit_bound r K
  rw [← patOdd_natPat, hO] at hb
  have hlt : orbit r K < 2 * 3 ^ patOdd ε K := by
    have hpos : 0 < 2 ^ patOdd ε K * 2 ^ K := by positivity
    have hr' : 2 ^ patOdd ε K * (r : ℕ) + 2 ^ K ≤ 2 * (2 ^ patOdd ε K * 2 ^ K) := by
      have : 2 ^ patOdd ε K * (r : ℕ) < 2 ^ patOdd ε K * 2 ^ K := Nat.mul_lt_mul_of_pos_left r.isLt (by positivity)
      have : 2 ^ K ≤ 2 ^ patOdd ε K * 2 ^ K := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have : 2 ^ patOdd ε K * 2 ^ K * (orbit r K + 1) ≤ 2 ^ patOdd ε K * 2 ^ K * (2 * 3 ^ patOdd ε K) := by
      calc _ ≤ _ := hb
        _ ≤ 3 ^ patOdd ε K * (2 * (2 ^ patOdd ε K * 2 ^ K)) := Nat.mul_le_mul_left _ hr'
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_left this hpos
    omega
  set N := 3 ^ patOdd ε K with hN
  have hNpos : 0 < N := by positivity
  have : NeZero N := ⟨hNpos.ne'⟩
  have hcong : ((orbit r K : ℕ) : ZMod N) = ((threeRead ε K : ℕ) : ZMod N) := by
    unfold threeRead
    rw [ZMod.natCast_zmod_val]
    have hA := orbit_affine r K
    rw [← patOdd_natPat, ← patGap_natPat, hO, hG] at hA
    have hz : ((2 ^ K * orbit r K : ℕ) : ZMod N) = ((N * r + patGap ε K : ℕ) : ZMod N) := by rw [hA]
    push_cast at hz
    rw [ZMod.natCast_self, zero_mul, zero_add] at hz
    have hu : ((2 : ZMod N) ^ K) * ((2 : ZMod N) ^ K)⁻¹ = 1 := by
      have := ZMod.coe_mul_inv_eq_one (2 ^ K) (Nat.Coprime.pow K _ (by norm_num) : Nat.Coprime (2 ^ K) (3 ^ patOdd ε K))
      exact_mod_cast this
    rw [← hz, mul_comm ((2 : ZMod N) ^ K), mul_assoc, hu, mul_one]
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ N).1 hcong
  have hbN : threeRead ε K < N := by unfold threeRead; exact ZMod.val_lt _
  rw [Nat.mod_eq_of_lt hbN] at hmod
  have hdiv := Nat.div_add_mod (orbit r K) N
  have hq : orbit r K / N < 2 := (Nat.div_lt_iff_lt_mul hNpos).2 (by linarith)
  interval_cases hq' : orbit r K / N
  · left; omega
  · right; omega

/-! ## 4. The conjecture at 2 and 3 -/

/-- **A cycle is a word whose two readings agree**: for `n ≥ 1` and `2n ≤ 2^K`, `T^K(n) = n` exactly when the 2-adic and 3-adic
readings of the word of `n` are equal. -/
theorem cycle_iff_readings {n K : ℕ} (hn : 1 ≤ n) (hK : 2 * n ≤ 2 ^ K) :
    orbit n K = n ↔ twoRead (natPat n) K = threeRead (natPat n) K := by
  obtain ⟨h2, h3⟩ := both_readings hn hK
  rw [h2, h3]
  exact eq_comm

/-- **The conjecture read at 3**: every `n ≥ 1` has a length `K` with `2n ≤ 2^K` at which the 3-adic reading of its own word is 1. -/
theorem collatz_iff_readings :
    CollatzConjecture ↔ ∀ n, 1 ≤ n → ∃ K, 2 * n ≤ 2 ^ K ∧ threeRead (natPat n) K = 1 := by
  constructor
  · intro hC n hn
    obtain ⟨k, hk⟩ := hC n (by omega)
    have hn2 : 2 * n ≤ 2 ^ n := by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have : j < 2 ^ j := Nat.lt_two_pow_self
      rw [pow_succ]; omega
    have hlen : ∀ K, k + n ≤ K → 2 * n ≤ 2 ^ K := fun K hK =>
      le_trans hn2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases orbit_after_one hk n with h | h
    · exact ⟨k + n, hlen _ le_rfl, by rw [(both_readings hn (hlen _ le_rfl)).2, h]⟩
    · refine ⟨k + n + 1, hlen _ (by omega), ?_⟩
      rw [(both_readings hn (hlen _ (by omega))).2, orbit_succ, h]
      decide
  · intro h n hn
    obtain ⟨K, hK, h1⟩ := h n (by omega)
    exact ⟨K, by rw [← (both_readings (by omega) hK).2, h1]⟩

/-- **An escape's present reading stays above a million**: for an orbit that never reaches 1, the 3-adic reading of its word is
above `10^6` at every length `K` with `2n ≤ 2^K`. -/
theorem escape_reading {n K : ℕ} (hn : 1 ≤ n) (h1 : ∀ k, orbit n k ≠ 1) (hK : 2 * n ≤ 2 ^ K) :
    1000000 < threeRead (natPat n) K := by
  rw [(both_readings hn hK).2]
  exact escape_avoids_million (by omega) h1 K

/-! ## 5. Two words read -/

/-- `7 → 11 → 17 → 26 → 13 → 20 → 10 → 5 → 8`: the word of 7 read at 2 is 7 and read at 3 is 8. They differ: no cycle. -/
theorem readings_seven : twoRead (natPat 7) 8 = 7 ∧ threeRead (natPat 7) 8 = 8 := by
  have h := both_readings (n := 7) (K := 8) (by norm_num) (by norm_num)
  rwa [show orbit 7 8 = 8 by decide] at h

/-- The word of 27 of length 12 read at 2 is 27 and read at 3 is `T^12(27) = 137`. -/
theorem readings_27 : twoRead (natPat 27) 12 = 27 ∧ threeRead (natPat 27) 12 = 137 := by
  have h := both_readings (n := 27) (K := 12) (by norm_num) (by norm_num)
  rwa [show orbit 27 12 = 137 by decide] at h

/-- The word of 1 of length 2 reads 1 at both primes: the cycle `1 → 2 → 1`. -/
theorem readings_one : twoRead (natPat 1) 2 = 1 ∧ threeRead (natPat 1) 2 = 1 := by
  have h := both_readings (n := 1) (K := 2) (by norm_num) (by norm_num)
  rwa [show orbit 1 2 = 1 by decide] at h

end RH.CollatzWindow
