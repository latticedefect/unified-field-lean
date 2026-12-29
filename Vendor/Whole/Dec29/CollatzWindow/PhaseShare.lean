import Vendor.Whole.Dec29.CollatzWindow.GapPhases

/-!
# The share passing at a prime of the gap: exactly one per period of 2, and why the limit is `1/p`

Tom, 2026-12-29: "Prove the 1/p share. Prove the phase sums equidistribute over words, so each prime passes 1/p of patterns".

**What was there.** `phase`, `phaseSum`, `dvd_iff_phaseSum`, `cycle_iff_phases` (§340); `patGap`, `patOdd`, `patOdd_congr`; `bitPat`
(§334).

**What is true, at stdout.** Exactly `1/p` is false at short lengths: at `(K, m) = (13, 7)`, 273 of the 1716 patterns pass at 5, not
343.2 (**`share_thirteen_seven`**, kernel). It is the limit: over all words of length `K` the share at 5 is off by 0.004 at `K = 12`,
0.00084 at `K = 20`, 0.000012 at `K = 40`, and for fixed `(K, m)` the same, below `10^-6` by `K = 80`. Two exact statements sit under it.

**1. One per period of 2.** `lastAt ε L k`: the letters of `ε` below `L`, then halvings, one odd step at `k ≥ L`, halvings after.
**`phaseSum_lastAt`**: its phase sum is the prefix's plus `2^k 3^{−j}`, `j` the prefix's odd steps. **`window_distinct`**: as `k` runs
through `orderOf 2` consecutive places, these phase sums are pairwise distinct mod `p`; **`window_at_most_one`**: at most one of the words
passes at `p`. **`window_exact`**: when 2 generates the units mod `p` (`orderOf 2 = p − 1`), the phase sums of the `p − 1` words are every
residue except the prefix's own, each once; **`window_one_passes`**: so exactly one passes, unless the prefix already cancels. Among the
gap primes met so far 2 generates mod 5, 59, 61 and 83, and not mod 7, 23, 103, 1201, 2617.

**2. Why the limit is uniform.** `consPat b ε` puts the letter `b` in front. **`cons_odd_gap`**: `S(0w) = 2S(w)` and
`S(1w) = 2S(w) + 3^{m(w)}`. **`prepend_state`**: so the pair `(S, 3^m)` mod `N` moves by `prependMap`, `(s, u) ↦ (2s, u)` or
`(2s + u, 3u)`. **`prependMap_bijective`**: for `N` prime to 6 each move is a bijection: the walk is doubly stochastic, and the uniform law
on its states is invariant, which is the `1/p` share in the limit.

**What it teaches.** At a prime `p` of the gap the phases do not equidistribute pattern by pattern, but in every period of 2 mod `p` they
are exactly spread: sliding the last odd step through `orderOf 2` places moves its phase through `orderOf 2` distinct roots of unity, so at
most one placement cancels, and when 2 is a primitive root exactly one does. Globally, prepending a letter permutes the states `(S, 3^m)`,
so the walk forgets its start and the share tends to `1/p`. A cycle needs this one-in-`p` event at every prime of its gap at once.

**Triviality check.** `phaseSum_lastAt` and `cons_odd_gap` are inductions on the word; `window_distinct` is `pow_eq_pow_iff_modEq`;
`window_exact` is an injection between sets of size `p − 1`; `prependMap_bijective` is division by the units 2 and 3; the count is an
evaluation. **Not here:** the convergence of the walk to the uniform law (irreducibility and aperiodicity of the chain); that the
`1/p` events cannot all happen for a charged pattern.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset RH.Collatz

/-! ## 1. One per period of 2 -/

/-- The letters of `ε` below `L`, halvings up to `k`, one odd step at `k`, halvings after. -/
def lastAt (ε : ℕ → Bool) (L k : ℕ) : ℕ → Bool := fun i => if i < L then ε i else decide (i = k)

theorem phaseSum_congr (N : ℕ) {ε ε' : ℕ → Bool} {K : ℕ} (h : ∀ i < K, ε i = ε' i) :
    phaseSum N ε K = phaseSum N ε' K := by
  unfold phaseSum
  rw [filter_congr (fun i hi => by rw [h i (mem_range.1 hi)])]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 (mem_filter.1 hi).1
  unfold phase
  rw [patOdd_congr (fun j hj => h j (by omega))]

theorem lastAt_low (ε : ℕ → Bool) {L k : ℕ} : ∀ i < L, lastAt ε L k i = ε i := fun i hi => by simp [lastAt, hi]

theorem lastAt_odd_phase (N : ℕ) (ε : ℕ → Bool) {L k : ℕ} (hLk : L ≤ k) :
    ∀ j, L ≤ j → j ≤ k → patOdd (lastAt ε L k) j = patOdd ε L ∧ phaseSum N (lastAt ε L k) j = phaseSum N ε L := by
  intro j hj1 hj2
  induction j with
  | zero =>
    obtain rfl : L = 0 := by omega
    exact ⟨patOdd_congr (fun i hi => absurd hi (by omega)), phaseSum_congr N (fun i hi => absurd hi (by omega))⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj1 with h | h
    · rw [← h]
      exact ⟨patOdd_congr (lastAt_low ε), phaseSum_congr N (lastAt_low ε)⟩
    · obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
      have hlet : lastAt ε L k j = false := by simp [lastAt, show ¬ j < L by omega, show j ≠ k by omega]
      rw [patOdd_succ, phaseSum_succ, hlet, ih1, ih2]
      simp

/-- **The phase sum of `lastAt`**: the prefix's plus `2^k 3^{−j}`. -/
theorem phaseSum_lastAt (N : ℕ) (ε : ℕ → Bool) {L k : ℕ} (hLk : L ≤ k) :
    phaseSum N (lastAt ε L k) (k + 1) = phaseSum N ε L + 2 ^ k * ((3 : ZMod N)⁻¹) ^ patOdd ε L := by
  obtain ⟨h1, h2⟩ := lastAt_odd_phase N ε hLk k hLk le_rfl
  have hk : lastAt ε L k k = true := by simp [lastAt, show ¬ k < L by omega]
  rw [phaseSum_succ, hk, h2]
  simp only [if_true, phase, h1]

theorem two_ne_zero_of_order {p : ℕ} [Fact p.Prime] (hd : 0 < orderOf (2 : ZMod p)) : (2 : ZMod p) ≠ 0 := by
  intro h
  rw [h] at hd
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 (orderOf_pos_iff.1 hd)
  rw [zero_pow hn.ne'] at hpow
  exact zero_ne_one hpow

theorem inv_three_ne_zero {p : ℕ} [Fact p.Prime] (h3 : Nat.Coprime 3 p) : ((3 : ZMod p)⁻¹) ≠ 0 := by
  intro h
  have := three_mul_inv h3
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- **Through one period of 2 the phase sums are pairwise distinct.** -/
theorem window_distinct {p : ℕ} [Fact p.Prime] (h3 : Nat.Coprime 3 p) (ε : ℕ → Bool) (L : ℕ) {k₁ k₂ : ℕ}
    (h1 : L ≤ k₁) (h2 : L ≤ k₂) (hl1 : k₁ < L + orderOf (2 : ZMod p)) (hl2 : k₂ < L + orderOf (2 : ZMod p))
    (heq : phaseSum p (lastAt ε L k₁) (k₁ + 1) = phaseSum p (lastAt ε L k₂) (k₂ + 1)) : k₁ = k₂ := by
  rw [phaseSum_lastAt p ε h1, phaseSum_lastAt p ε h2, add_right_inj] at heq
  have hc : ((3 : ZMod p)⁻¹) ^ patOdd ε L ≠ 0 := pow_ne_zero _ (inv_three_ne_zero h3)
  have hpow : (2 : ZMod p) ^ k₁ = 2 ^ k₂ := mul_right_cancel₀ hc heq
  have h2ne := two_ne_zero_of_order (p := p) (by omega)
  -- two places in a window of length `orderOf 2` where `2^k` agrees are equal
  have key : ∀ a b : ℕ, a < b → (2 : ZMod p) ^ a = 2 ^ b → orderOf (2 : ZMod p) ≤ b - a := by
    intro a b hab h
    have e : (2 : ZMod p) ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e] at h
    have h1 : (2 : ZMod p) ^ (b - a) = 1 :=
      mul_left_cancel₀ (pow_ne_zero a h2ne) (by rw [mul_one]; exact h.symm)
    exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · have := key k₁ k₂ h hpow; omega
  · exact h
  · have := key k₂ k₁ h hpow.symm; omega

/-- **At most one placement in a period of 2 passes at `p`.** -/
theorem window_at_most_one {p : ℕ} [Fact p.Prime] (h3 : Nat.Coprime 3 p) (ε : ℕ → Bool) (L : ℕ) {k₁ k₂ : ℕ}
    (h1 : L ≤ k₁) (h2 : L ≤ k₂) (hl1 : k₁ < L + orderOf (2 : ZMod p)) (hl2 : k₂ < L + orderOf (2 : ZMod p))
    (hp1 : p ∣ patGap (lastAt ε L k₁) (k₁ + 1)) (hp2 : p ∣ patGap (lastAt ε L k₂) (k₂ + 1)) : k₁ = k₂ :=
  window_distinct h3 ε L h1 h2 hl1 hl2 (by rw [(dvd_iff_phaseSum h3 _ _).1 hp1, (dvd_iff_phaseSum h3 _ _).1 hp2])

/-- **When 2 generates the units mod `p`, the `p − 1` placements reach every residue but the prefix's, each once.** -/
theorem window_exact {p : ℕ} [Fact p.Prime] (h3 : Nat.Coprime 3 p) (h2gen : orderOf (2 : ZMod p) = p - 1)
    (ε : ℕ → Bool) (L : ℕ) {x : ZMod p} (hx : x ≠ phaseSum p ε L) :
    ∃ k, L ≤ k ∧ k < L + (p - 1) ∧ phaseSum p (lastAt ε L k) (k + 1) = x := by
  set f : ℕ → ZMod p := fun k => phaseSum p (lastAt ε L k) (k + 1) with hf
  have hmaps : ∀ k ∈ Ico L (L + (p - 1)), f k ∈ (univ : Finset (ZMod p)).erase (phaseSum p ε L) := by
    intro k hk
    have hk1 := (mem_Ico.1 hk).1
    refine mem_erase.2 ⟨?_, mem_univ _⟩
    rw [hf]; simp only
    rw [phaseSum_lastAt p ε hk1]
    intro h
    have : (2 : ZMod p) ^ k * ((3 : ZMod p)⁻¹) ^ patOdd ε L = 0 := by
      have := congrArg (· - phaseSum p ε L) h; simpa using this
    rcases mul_eq_zero.1 this with h0 | h0
    · have hp := (Fact.out : p.Prime).two_le
      exact pow_ne_zero _ (two_ne_zero_of_order (p := p) (by omega)) h0
    · exact pow_ne_zero _ (inv_three_ne_zero h3) h0
  have hinj : Set.InjOn f (Ico L (L + (p - 1))) := by
    intro a ha b hb hab
    exact window_distinct h3 ε L (mem_Ico.1 ha).1 (mem_Ico.1 hb).1 (by rw [h2gen]; exact (mem_Ico.1 ha).2)
      (by rw [h2gen]; exact (mem_Ico.1 hb).2) hab
  have hcard : ((univ : Finset (ZMod p)).erase (phaseSum p ε L)).card ≤ (Ico L (L + (p - 1))).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.card_Ico]
    omega
  obtain ⟨k, hk, hfk⟩ := surj_on_of_inj_on_of_card_le (fun k hk => f k) hmaps
    (fun a b ha hb h => hinj ha hb h) hcard x (mem_erase.2 ⟨hx, mem_univ _⟩)
  exact ⟨k, (mem_Ico.1 hk).1, (mem_Ico.1 hk).2, hfk.symm⟩

/-- **Exactly one placement passes**, when 2 generates the units mod `p` and the prefix does not cancel. -/
theorem window_one_passes {p : ℕ} [Fact p.Prime] (h3 : Nat.Coprime 3 p) (h2gen : orderOf (2 : ZMod p) = p - 1)
    (ε : ℕ → Bool) (L : ℕ) (hpre : phaseSum p ε L ≠ 0) :
    ∃ k, L ≤ k ∧ k < L + (p - 1) ∧ p ∣ patGap (lastAt ε L k) (k + 1) ∧
      ∀ k', L ≤ k' → k' < L + (p - 1) → p ∣ patGap (lastAt ε L k') (k' + 1) → k' = k := by
  obtain ⟨k, hk1, hk2, hk⟩ := window_exact h3 h2gen ε L (x := 0) (Ne.symm hpre)
  refine ⟨k, hk1, hk2, (dvd_iff_phaseSum h3 _ _).2 hk, fun k' h1 h2 hp => ?_⟩
  exact window_at_most_one h3 ε L h1 hk1 (by rw [h2gen]; exact h2) (by rw [h2gen]; exact hk2) hp
    ((dvd_iff_phaseSum h3 _ _).2 hk)

/-! ## 2. Why the limit is uniform -/

/-- The letter `b` put in front of `ε`. -/
def consPat (b : Bool) (ε : ℕ → Bool) : ℕ → Bool := fun i => if i = 0 then b else ε (i - 1)

/-- **`S(0w) = 2S(w)` and `S(1w) = 2S(w) + 3^{m(w)}`.** -/
theorem cons_odd_gap (b : Bool) (ε : ℕ → Bool) : ∀ K,
    patOdd (consPat b ε) (K + 1) = patOdd ε K + (if b = true then 1 else 0) ∧
      patGap (consPat b ε) (K + 1) = 2 * patGap ε K + (if b = true then 3 ^ patOdd ε K else 0)
  | 0 => by
    have h0 : consPat b ε 0 = b := by simp [consPat]
    refine ⟨?_, ?_⟩
    · rw [patOdd_succ, h0]; simp [patOdd]
    · rw [show patGap (consPat b ε) (0 + 1) = if consPat b ε 0 = true then 3 * patGap (consPat b ε) 0 + 2 ^ 0
          else patGap (consPat b ε) 0 from rfl, h0]
      cases b <;> simp [patGap, patOdd]
  | K + 1 => by
    obtain ⟨ih1, ih2⟩ := cons_odd_gap b ε K
    have hK : consPat b ε (K + 1) = ε K := by simp [consPat]
    rw [patOdd_succ, ih1, hK, patOdd_succ]
    refine ⟨by ring, ?_⟩
    rw [patGap, hK, ih2, patGap]
    by_cases he : ε K = true <;> by_cases hb : b = true <;> simp [he, hb, pow_succ] <;> ring

/-- The move of `(S, 3^m)` when a letter is put in front. -/
def prependMap (N : ℕ) (b : Bool) (su : ZMod N × ZMod N) : ZMod N × ZMod N :=
  if b = true then (2 * su.1 + su.2, 3 * su.2) else (2 * su.1, su.2)

/-- **Putting a letter in front moves `(S, 3^m)` by `prependMap`.** -/
theorem prepend_state (N : ℕ) (b : Bool) (ε : ℕ → Bool) (K : ℕ) :
    ((patGap (consPat b ε) (K + 1) : ZMod N), (3 : ZMod N) ^ patOdd (consPat b ε) (K + 1)) =
      prependMap N b ((patGap ε K : ZMod N), (3 : ZMod N) ^ patOdd ε K) := by
  obtain ⟨h1, h2⟩ := cons_odd_gap b ε K
  rw [h1, h2]
  unfold prependMap
  by_cases hb : b = true <;> simp [hb, pow_succ]
  all_goals ring

/-- **Each move is a bijection of `(ZMod N)²` for `N` prime to 6**: the walk is doubly stochastic. -/
theorem prependMap_bijective {N : ℕ} (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) (b : Bool) :
    Function.Bijective (prependMap N b) := by
  have hN : N ≠ 0 := by rintro rfl; simp at h2
  have : NeZero N := ⟨hN⟩
  rw [← Finite.injective_iff_bijective]
  have u2 : IsUnit (2 : ZMod N) := (ZMod.unitOfCoprime 2 h2).isUnit
  have u3 : IsUnit (3 : ZMod N) := (ZMod.unitOfCoprime 3 h3).isUnit
  rintro ⟨s₁, v₁⟩ ⟨s₂, v₂⟩ h
  unfold prependMap at h
  by_cases hb : b = true
  · simp only [hb, if_true, Prod.mk.injEq] at h
    have hv : v₁ = v₂ := u3.mul_left_cancel h.2
    subst hv
    have hs : s₁ = s₂ := u2.mul_left_cancel (add_right_cancel h.1)
    rw [hs]
  · simp only [hb, Bool.false_eq_true, if_false, Prod.mk.injEq] at h
    rw [u2.mul_left_cancel h.1, h.2]

/-! ## 3. Not exactly `1/p` at short length -/

/-- **At `(K, m) = (13, 7)`, 273 of the 1716 patterns pass at 5, not one in five.** -/
theorem share_thirteen_seven :
    ((range (2 ^ 13)).filter (fun r => patOdd (bitPat r) 13 = 7)).card = 1716 ∧
      ((range (2 ^ 13)).filter (fun r => patOdd (bitPat r) 13 = 7 ∧ 5 ∣ patGap (bitPat r) 13)).card = 273 ∧
      5 * 273 ≠ 1716 := by
  refine ⟨?_, ?_, by norm_num⟩ <;> decide +kernel

end RH.CollatzWindow
