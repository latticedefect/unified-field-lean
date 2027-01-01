import Vendor.Whole.Dec31.SpinningTop.TwoAdicRest

/-!
# The factor at `2` of the root number, tied to the Euler factor

Tom, 2026-12-31: "prove the root number at 2".

No local root number is defined in Mathlib, the ports or the tree: Deligne's `ε`-factor of the Weil–Deligne representation of `E/ℚ₂` is not in Lean. So the factor at `2` in the named statement `EpochRootSign` is PARI's table `w₂E`,
a function of `P mod 32`, `Q mod 32` and the class of `Q` in `ℚ₂ˣ/ℚ₂ˣ²` (`twoClass`). This file proves that wherever the epoch curve is semistable at `2`, the table is what the local theory says it must be, in terms of the Euler factor
proved in `TwoAdic.lean` and `TwoAdicRest.lean`:

* **`w₂E_mult`**: at every multiplicative epoch, `w₂E = −a₂`: `P, Q` odd with `32 ∣ P + Q` (split), and `Q = 2^v Q'`, `v ≥ 6` even, `PQ' ≡ 1 (mod 4)` (split or not).
* **`w₂E_good`**: at every epoch with good reduction at `2`, `w₂E = 1`: `P, Q` odd with `16 ∥ P + Q`, and `16 ∥ Q` with `PQ' ≡ 1 (mod 4)`.
* **`EpochRootSignTwo`**, **`epochRootSignTwo_iff`**: `EpochRootSign` is equivalent to the statement in which the factor at `2` is `−a₂` at the multiplicative epochs, `1` at the good ones, and PARI's number only at the additive ones. So PARI's table
  is now needed only where the reduction at `2` is additive.

The proofs reduce `w₂E` to the finitely many residue classes and read the table by `decide`. Checked first on all 6042 semistable coprime pairs with `Q < 300`, `|P| < 300`.

**Not here.** A definition of the local root number; the additive classes at `2`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

theorem res_mul {P : ℤ} {a n M : ℕ} (hM : M ∣ 8) (ha : P % 32 = a) : ((a * (n % 8) : ℕ) : ℤ) % M = (P * n) % M := by
  push_cast
  refine Int.ModEq.mul ?_ ?_
  · show (a : ℤ) % M = P % M
    rw [← ha, Int.emod_emod_of_dvd _ (by exact_mod_cast dvd_trans hM (by norm_num : (8 : ℕ) ∣ 32))]
  · show (n : ℤ) % 8 % M = (n : ℤ) % M
    exact Int.emod_emod_of_dvd _ (by exact_mod_cast hM)

/-- PARI's table at `2`, read at the residues `a = P mod 32`, `b = Q mod 32` and the class `c` of `Q`. -/
def w2tab (a b c : ℕ) : ℤ :=
  match w₂ECode / 3 ^ ((a * 32 + b) * 8 + c) % 3 with
  | 1 => 1
  | 2 => -1
  | _ => 0

theorem w₂E_tab (P Q : ℤ) : w₂E P Q = w2tab (P % 32).toNat (Q % 32).toNat (twoClass Q) := rfl

theorem twoClass_of {v n : ℕ} (hn : ¬ 2 ∣ n) : twoClass ((2 ^ v * n : ℕ) : ℤ) = (v % 2) * 4 + (n % 8 - 1) / 2 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero 2)
  have hf : (2 ^ v * n).factorization 2 = v := by
    rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hn0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  simp only [twoClass, Int.natAbs_natCast, hf, Nat.mul_div_cancel_left _ (pow_pos two_pos v)]

theorem mod32 {P : ℤ} : ∃ a : ℕ, a < 32 ∧ (P % 32).toNat = a ∧ P % 32 = (a : ℤ) :=
  ⟨(P % 32).toNat, by omega, rfl, by omega⟩

/-! ## `P`, `Q` odd -/

theorem tab_split : ∀ b < 32, b % 2 = 1 → w2tab ((32 - b) % 32) b ((b % 8 - 1) / 2) = -1 := by decide +kernel
theorem tab_goodA : ∀ b < 32, b % 2 = 1 → w2tab ((48 - b) % 32) b ((b % 8 - 1) / 2) = 1 := by decide +kernel

theorem twoClass_odd {Q : ℤ} (hQ : 0 < Q) (hQo : Odd Q) {b : ℕ} (hb : Q % 32 = (b : ℤ)) : twoClass Q = (b % 8 - 1) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, Q = (n : ℤ) := ⟨Q.toNat, by omega⟩
  have hn : ¬ 2 ∣ n := by intro h; obtain ⟨k, rfl⟩ := h; obtain ⟨m, hm⟩ := hQo; omega
  have e : ((2 ^ 0 * n : ℕ) : ℤ) = (n : ℤ) := by simp
  rw [← e, twoClass_of hn]; omega

/-- **Split at `2`, `P, Q` odd, `32 ∣ P + Q`: `w₂E = −1 = −a₂`.** -/
theorem w₂E_split_odd {P Q : ℤ} (hQ : 0 < Q) (hQo : Odd Q) (h32 : (32 : ℤ) ∣ P + Q) : w₂E P Q = -1 := by
  obtain ⟨b, hb32, hbn, hb⟩ := mod32 (P := Q)
  obtain ⟨a, ha32, han, ha⟩ := mod32 (P := P)
  have hbo : b % 2 = 1 := by obtain ⟨m, hm⟩ := hQo; omega
  have hab : a = (32 - b) % 32 := by omega
  rw [w₂E_tab, han, hbn, twoClass_odd hQ hQo hb, hab]; exact tab_split b hb32 hbo

/-- **Good at `2`, `P, Q` odd, `16 ∥ P + Q`: `w₂E = 1`.** -/
theorem w₂E_good_odd {P Q : ℤ} (hQ : 0 < Q) (hQo : Odd Q) {m : ℤ} (hs : P + Q = 16 * m) (hm : Odd m) : w₂E P Q = 1 := by
  obtain ⟨b, hb32, hbn, hb⟩ := mod32 (P := Q)
  obtain ⟨a, ha32, han, ha⟩ := mod32 (P := P)
  have hbo : b % 2 = 1 := by obtain ⟨k, hk⟩ := hQo; omega
  have hab : a = (48 - b) % 32 := by obtain ⟨k, hk⟩ := hm; omega
  rw [w₂E_tab, han, hbn, twoClass_odd hQ hQo hb, hab]; exact tab_goodA b hb32 hbo

/-! ## `Q` even -/

theorem tab_goodB : ∀ a < 32, ∀ q < 8, a % 2 = 1 → q % 2 = 1 → (a * q) % 4 = 1 → w2tab a 16 ((q - 1) / 2) = 1 := by decide +kernel
theorem tab_mult : ∀ a < 32, ∀ q < 8, a % 2 = 1 → q % 2 = 1 → (a * q) % 4 = 1 →
    w2tab a 0 ((q - 1) / 2) = if (a * q) % 8 = 1 then -1 else 1 := by decide +kernel

theorem Q_even_data {Q Q' : ℤ} {v : ℕ} (hQ : 0 < Q) (hQe : Q = 2 ^ v * Q') (hQ'o : Odd Q') :
    ∃ n : ℕ, Q' = (n : ℤ) ∧ ¬ 2 ∣ n ∧ twoClass Q = (v % 2) * 4 + (n % 8 - 1) / 2 := by
  have hQ'p : 0 < Q' := by
    rcases lt_trichotomy Q' 0 with h | h | h
    · have : Q < 0 := by rw [hQe]; exact mul_neg_of_pos_of_neg (by positivity) h
      omega
    · rw [h, mul_zero] at hQe; omega
    · exact h
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, Q' = (n : ℤ) := ⟨Q'.toNat, by omega⟩
  have hn : ¬ 2 ∣ n := by intro h; obtain ⟨k, rfl⟩ := h; obtain ⟨m, hm⟩ := hQ'o; omega
  refine ⟨n, rfl, hn, ?_⟩
  have e : Q = ((2 ^ v * n : ℕ) : ℤ) := by rw [hQe]; push_cast; ring
  rw [e, twoClass_of hn]

/-- **Good at `2`, `16 ∥ Q`, `PQ' ≡ 1 (mod 4)`: `w₂E = 1`.** -/
theorem w₂E_good_even {P Q Q' : ℤ} (hQ : 0 < Q) (hQe : Q = 2 ^ 4 * Q') (hQ'o : Odd Q') (hPo : Odd P) (h1 : (P * Q') % 4 = 1) :
    w₂E P Q = 1 := by
  obtain ⟨n, rfl, hn, hcl⟩ := Q_even_data hQ hQe hQ'o
  obtain ⟨a, ha32, han, ha⟩ := mod32 (P := P)
  have hQ32 : (Q % 32).toNat = 16 := by rw [hQe]; obtain ⟨m, hm⟩ := hQ'o; omega
  have hao : a % 2 = 1 := by obtain ⟨k, hk⟩ := hPo; omega
  have hqo : (n % 8) % 2 = 1 := by omega
  have haq : (a * (n % 8)) % 4 = 1 := by
    have e := res_mul (n := n) (M := 4) (by norm_num) ha
    simp only [Nat.cast_ofNat] at e
    generalize a * (n % 8) = X at e ⊢
    generalize P * (n : ℤ) = r at e h1
    omega
  rw [w₂E_tab, han, hQ32, hcl, show 4 % 2 * 4 = 0 from rfl, zero_add]
  exact tab_goodB a ha32 (n % 8) (Nat.mod_lt _ (by norm_num)) hao hqo haq

/-- **Multiplicative at `2`, `2^v ∥ Q`, `v ≥ 6` even, `PQ' ≡ 1 (mod 4)`: `w₂E = −1` (split, `PQ' ≡ 1 mod 8`) or `1` (non-split).** -/
theorem w₂E_mult_even {P Q Q' : ℤ} {j : ℕ} (hQ : 0 < Q) (hQe : Q = 2 ^ (2 * j + 6) * Q') (hQ'o : Odd Q') (hPo : Odd P) (h1 : (P * Q') % 4 = 1) :
    w₂E P Q = if (P * Q') % 8 = 1 then -1 else 1 := by
  obtain ⟨n, rfl, hn, hcl⟩ := Q_even_data hQ hQe hQ'o
  obtain ⟨a, ha32, han, ha⟩ := mod32 (P := P)
  have hQ32 : (Q % 32).toNat = 0 := by
    rw [hQe, show (2 : ℤ) ^ (2 * j + 6) * (n : ℤ) = 32 * (2 ^ (2 * j + 1) * n) by ring, Int.mul_emod_right]; rfl
  have hao : a % 2 = 1 := by obtain ⟨k, hk⟩ := hPo; omega
  have hqo : (n % 8) % 2 = 1 := by omega
  have k8 := res_mul (n := n) (M := 8) dvd_rfl ha
  have k4 := res_mul (n := n) (M := 4) (by norm_num) ha
  simp only [Nat.cast_ofNat] at k8 k4
  have haq : (a * (n % 8)) % 4 = 1 := by
    generalize a * (n % 8) = X at k4 ⊢
    generalize P * (n : ℤ) = r at k4 h1
    omega
  rw [w₂E_tab, han, hQ32, hcl, show (2 * j + 6) % 2 * 4 = 0 by omega, zero_add,
    tab_mult a ha32 (n % 8) (Nat.mod_lt _ (by norm_num)) hao hqo haq]
  have iff8 : (a * (n % 8)) % 8 = 1 ↔ (P * (n : ℤ)) % 8 = 1 := by
    generalize a * (n % 8) = X at k8 ⊢
    generalize P * (n : ℤ) = r at k8
    omega
  by_cases h8 : (P * (n : ℤ)) % 8 = 1
  · rw [if_pos (iff8.2 h8), if_pos h8]
  · rw [if_neg (fun h => h8 (iff8.1 h)), if_neg h8]

/-! ## The Euler factor and the table -/

/-- **`w₂E = −a₂` at every multiplicative epoch.** -/
theorem w₂E_mult {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) :
    (Odd P → Odd Q → (32 : ℤ) ∣ P + Q → w₂E P Q = -apAt (epochCurve ((P : ℚ) / Q)) 2) ∧
      (∀ {j : ℕ} {Q' t : ℤ}, Q = 2 ^ (2 * j + 6) * Q' → Odd Q' → P * Q' = 4 * t + 1 → w₂E P Q = -apAt (epochCurve ((P : ℚ) / Q)) 2) := by
  refine ⟨fun hPo hQo h32 => ?_, fun {j Q' t} hQe hQ'o ht => ?_⟩
  · rw [w₂E_split_odd hQ hQo h32, two_odd hc hP h1 hPo hQo, if_pos h32]
  · have hPo := odd_of_even_Q hc hQe (by omega)
    have h4 : (P * Q') % 4 = 1 := by rw [ht]; omega
    have hQe' : Q = 2 ^ (2 * (j + 1) + 4) * Q' := by rw [hQe]; ring_nf
    rw [w₂E_mult_even hQ hQe hQ'o hPo h4, two_Q_semistable hc hP h1 hQe' hQ'o ht, if_neg (Nat.succ_ne_zero j)]
    by_cases h8 : (P * Q') % 8 = 1
    · have ht' : Even t := by rw [Int.even_iff]; rw [ht] at h8; omega
      rw [if_pos h8, if_pos ht']
    · have ht' : ¬ Even t := by rw [Int.even_iff]; rw [ht] at h8; omega
      rw [if_neg h8, if_neg ht']; norm_num

/-- **`w₂E = 1` at every epoch with good reduction at `2`.** -/
theorem w₂E_good {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) :
    (Odd Q → ∀ {m : ℤ}, P + Q = 16 * m → Odd m → w₂E P Q = 1) ∧
      (∀ {Q' : ℤ}, Q = 2 ^ 4 * Q' → Odd Q' → (P * Q') % 4 = 1 → w₂E P Q = 1) :=
  ⟨fun hQo m hs hm => w₂E_good_odd hQ hQo hs hm, fun {Q'} hQe hQ'o h4 => w₂E_good_even hQ hQe hQ'o (odd_of_even_Q hc hQe (by omega)) h4⟩

/-- The factor at `2`: `−a₂` where the epoch is multiplicative at `2`, `1` where it is good, PARI's table where it is additive. -/
def w₂L (P Q : ℤ) : ℤ :=
  if (Odd P ∧ Odd Q ∧ (32 : ℤ) ∣ P + Q) ∨ (∃ j : ℕ, ∃ Q' t : ℤ, Q = 2 ^ (2 * j + 6) * Q' ∧ Odd Q' ∧ P * Q' = 4 * t + 1) then
    -apAt (epochCurve ((P : ℚ) / Q)) 2
  else if (Odd Q ∧ ∃ m : ℤ, P + Q = 16 * m ∧ Odd m) ∨ (∃ Q' : ℤ, Q = 2 ^ 4 * Q' ∧ Odd Q' ∧ (P * Q') % 4 = 1) then 1
  else w₂E P Q

theorem w₂L_eq {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) : w₂L P Q = w₂E P Q := by
  obtain ⟨hm1, hm2⟩ := w₂E_mult hc hQ hP h1
  obtain ⟨hg1, hg2⟩ := w₂E_good hc hQ
  unfold w₂L
  split_ifs with hA hB
  · rcases hA with ⟨hPo, hQo, h32⟩ | ⟨j, Q', t, hQe, hQ'o, ht⟩
    · rw [hm1 hPo hQo h32]
    · rw [hm2 hQe hQ'o ht]
  · rcases hB with ⟨hQo, m, hs, hm⟩ | ⟨Q', hQe, hQ'o, h4⟩
    · exact (hg1 hQo hs hm).symm
    · exact (hg2 hQe hQ'o h4).symm
  · rfl

/-- **`EpochRootSign` with the factor at `2` read off the Euler factor wherever the reduction at `2` is semistable.** -/
def EpochRootSignTwo : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → ∀ (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0),
    haveI := epoch_elliptic hP hQ.ne' h1
    ∀ Λ : ℂ → ℂ, IsCompletion (epochCurve ((P : ℚ) / Q)) (RH.DensityFunctional.curveL (epochCurve ((P : ℚ) / Q))) Λ →
      ∀ w : ℂ, (∀ s, Λ (2 - s) = w * Λ s) → w = ((-(w₂L P Q) * epochSign P Q : ℤ) : ℂ)

/-- **The two forms agree.** -/
theorem epochRootSignTwo_iff : EpochRootSignTwo ↔ EpochRootSign := by
  unfold EpochRootSignTwo EpochRootSign
  refine forall₂_congr fun P Q => forall_congr' fun hc => forall_congr' fun hQ => forall_congr' fun hP => forall_congr' fun h1 => ?_
  rw [w₂L_eq hc hQ hP h1]

end RH.SpinningTop
