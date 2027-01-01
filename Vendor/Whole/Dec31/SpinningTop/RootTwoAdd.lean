import Vendor.Whole.Dec31.SpinningTop.RootTwo

/-!
# The factor at `2` at the additive classes, as a readable rule

Tom, 2026-12-31: "prove the additive classes at 2"; of three routes he chose "Readable rule, named".

At the additive classes `a₂ = 0`, so the Euler factor carries no sign, and no local root number is defined in Lean. What is done here: PARI's digit table `w₂E` is replaced by an explicit rule in the `2`-adic valuations of `P`, `Q`, `P + Q`
and their odd parts, and the rule is proved equal to the table at every additive epoch. With `χ(n) = (−1/n)` (`chi4`: `1` if `n ≡ 1 mod 4`, else `−1`), and `n'` the odd part of `n`:

| `P, Q` odd | `v₂(P + Q) = 1, 3`: `−1`; `v₂(P + Q) = 2`: `χ(P) χ((P + Q)')` |
| `Q` odd, `P` even | `v₂(P) = 1`: `χ(P' Q)`; `v₂(P) = 2, 3`: `1`; `16 ∣ P`: `−1` |
| `Q` even | `v₂(Q)` odd: `χ(P Q')`; `v₂(Q) = 2`: `−1` exactly when `PQ' ≡ 5 (mod 8)`; `v₂(Q) ≥ 4` even (and `PQ' ≡ 3 mod 4`): `−1` |

* **`w₂E_add`**: at every additive epoch `w₂E = w₂A`.
* **`w₂R`**: the whole factor at `2`: `−a₂` where multiplicative, `1` where good, `w₂A` where additive. **`w₂R_eq`**: `w₂R = w₂E` at every epoch.
* **`EpochRootSignRule`**, **`epochRootSignRule_iff`**: `EpochRootSign` with `w₂R` in place of the table. The values at the additive classes remain an input, as Rizzo's tables of local root numbers at `2`
  (Rizzo, *Average root numbers for a nonconstant family of elliptic curves*, Compositio 2003) give them; the rule is checked against PARI on all 826,624 additive pairs with `Q < 1200`, `|P| < 600`, and proved equal to PARI's
  table, which depends only on `P, Q mod 32` and the class of `Q`.

**Not here.** A definition of local root numbers, so a proof of these values from one.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-- `χ₋₄` on the integers: `1` if `n ≡ 1 (mod 4)`, else `−1`. -/
def chi4 (n : ℤ) : ℤ := if n % 4 = 1 then 1 else -1
/-- The same on `ℕ`. -/
def chi4n (n : ℕ) : ℤ := if n % 4 = 1 then 1 else -1

theorem chi4_eq {z : ℤ} {m : ℕ} (h : z % 4 = (m : ℤ) % 4) : chi4 z = chi4n m := by
  unfold chi4 chi4n
  by_cases hm : m % 4 = 1
  · rw [if_pos hm, if_pos (by omega)]
  · rw [if_neg hm, if_neg (by omega)]

theorem two_decomp {Q : ℤ} (hQ : Q ≠ 0) : Q = 2 ^ qVal 2 Q * qRest 2 Q ∧ Odd (qRest 2 Q) := by
  refine ⟨by have := (Int.mul_ediv_cancel' (pow_qVal_dvd 2 Q)).symm; simpa [qRest] using this, ?_⟩
  have h := not_dvd_qRest (p := 2) Nat.prime_two hQ
  exact Int.not_even_iff_odd.1 (fun he => h (by simpa using even_iff_two_dvd.1 he))

/-- **The rule at the additive classes.** -/
def w₂A (P Q : ℤ) : ℤ :=
  if qVal 2 Q = 0 then
    if qVal 2 P = 0 then (if qVal 2 (P + Q) = 2 then chi4 P * chi4 (qRest 2 (P + Q)) else -1)
    else if qVal 2 P = 1 then chi4 (qRest 2 P * Q)
    else if qVal 2 P ≤ 3 then 1 else -1
  else if qVal 2 Q % 2 = 1 then chi4 (P * qRest 2 Q)
  else if qVal 2 Q = 2 then (if (P * qRest 2 Q) % 8 = 5 then -1 else 1)
  else -1

/-! ## The table at the additive classes -/

theorem tabA1 : ∀ a < 32, ∀ b < 32, a % 2 = 1 → b % 2 = 1 → (a + b) % 4 = 2 → w2tab a b ((b % 8 - 1) / 2) = -1 := by decide +kernel
theorem tabA2 : ∀ a < 32, ∀ b < 32, a % 2 = 1 → b % 2 = 1 → (a + b) % 8 = 4 →
    w2tab a b ((b % 8 - 1) / 2) = chi4n a * chi4n (((a + b) % 32) / 4) := by decide +kernel
theorem tabA3 : ∀ a < 32, ∀ b < 32, a % 2 = 1 → b % 2 = 1 → (a + b) % 16 = 8 → w2tab a b ((b % 8 - 1) / 2) = -1 := by decide +kernel
theorem tabB1 : ∀ a < 32, ∀ b < 32, b % 2 = 1 → a % 4 = 2 → w2tab a b ((b % 8 - 1) / 2) = chi4n ((a / 2) * b) := by decide +kernel
theorem tabB2 : ∀ a < 32, ∀ b < 32, b % 2 = 1 → (a % 8 = 4 ∨ a % 16 = 8) → w2tab a b ((b % 8 - 1) / 2) = 1 := by decide +kernel
theorem tabB3 : ∀ a < 32, ∀ b < 32, b % 2 = 1 → a % 16 = 0 → w2tab a b ((b % 8 - 1) / 2) = -1 := by decide +kernel
theorem tabC1 : ∀ a < 32, ∀ q < 32, a % 2 = 1 → q % 2 = 1 → w2tab a ((2 * q) % 32) (4 + (q % 8 - 1) / 2) = chi4n (a * (q % 8)) := by decide +kernel
theorem tabC1' : ∀ a < 32, ∀ q < 32, a % 2 = 1 → q % 2 = 1 → w2tab a ((8 * q) % 32) (4 + (q % 8 - 1) / 2) = chi4n (a * (q % 8)) := by decide +kernel
theorem tabC1'' : ∀ a < 32, ∀ q < 8, a % 2 = 1 → q % 2 = 1 → w2tab a 0 (4 + (q - 1) / 2) = chi4n (a * q) := by decide +kernel
theorem tabC2 : ∀ a < 32, ∀ q < 32, a % 2 = 1 → q % 2 = 1 →
    w2tab a ((4 * q) % 32) ((q % 8 - 1) / 2) = if (a * (q % 8)) % 8 = 5 then -1 else 1 := by decide +kernel
theorem tabC3 : ∀ a < 32, ∀ q < 32, a % 2 = 1 → q % 2 = 1 → (a * (q % 8)) % 4 = 3 → w2tab a ((16 * q) % 32) ((q % 8 - 1) / 2) = -1 := by decide +kernel
theorem tabC3' : ∀ a < 8 * 4, ∀ q < 8, a % 2 = 1 → q % 2 = 1 → (a * q) % 4 = 3 → w2tab a 0 ((q - 1) / 2) = -1 := by decide +kernel

/-! ## The conditions -/

/-- Multiplicative at `2`. -/
def MultTwo (P Q : ℤ) : Prop := (Odd P ∧ Odd Q ∧ (32 : ℤ) ∣ P + Q) ∨ (∃ j : ℕ, ∃ Q' t : ℤ, Q = 2 ^ (2 * j + 6) * Q' ∧ Odd Q' ∧ P * Q' = 4 * t + 1)
/-- Good at `2`. -/
def GoodTwo (P Q : ℤ) : Prop := (Odd Q ∧ ∃ m : ℤ, P + Q = 16 * m ∧ Odd m) ∨ (∃ Q' : ℤ, Q = 2 ^ 4 * Q' ∧ Odd Q' ∧ (P * Q') % 4 = 1)

theorem Q_mod32 {v n : ℕ} : (((2 ^ v * n : ℕ) : ℤ) % 32).toNat = (2 ^ v * (n % 32)) % 32 := by
  rw [show (((2 ^ v * n : ℕ) : ℤ) % 32) = (((2 ^ v * n) % 32 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  exact ((Nat.mod_modEq n 32).mul_left (2 ^ v)).symm

theorem pow_mod32 {v : ℕ} (hv : 5 ≤ v) (x : ℕ) : (2 ^ v * x) % 32 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 5 := ⟨v - 5, by omega⟩
  rw [pow_add, show (2 : ℕ) ^ 5 = 32 by norm_num, mul_comm (2 ^ k), mul_assoc, Nat.mul_mod_right]

theorem odd_mul_mod4 {x : ℤ} (h : Odd x) : x % 4 = 1 ∨ x % 4 = 3 := by obtain ⟨k, rfl⟩ := h; omega

/-- **At every additive epoch the table is the rule.** -/
theorem w₂E_add {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) (hm : ¬ MultTwo P Q) (hg : ¬ GoodTwo P Q) :
    w₂E P Q = w₂A P Q := by
  obtain ⟨a, ha32, han, ha⟩ := mod32 (P := P)
  obtain ⟨hQd, hQ'o⟩ := two_decomp hQ.ne'
  set vQ := qVal 2 Q with hvQ
  set Q' := qRest 2 Q with hQ'
  unfold w₂A
  rw [← hvQ, ← hQ']
  by_cases hv0 : vQ = 0
  · -- `Q` odd
    rw [if_pos hv0]
    have hQo : Odd Q := by rw [hQd, hv0, pow_zero, one_mul]; exact hQ'o
    obtain ⟨b, hb32, hbn, hb⟩ := mod32 (P := Q)
    have hbo : b % 2 = 1 := by obtain ⟨k, hk⟩ := hQo; omega
    rw [w₂E_tab, han, hbn, twoClass_odd hQ hQo hb]
    obtain ⟨hPd, hP'o⟩ := two_decomp hP
    set vP := qVal 2 P with hvP
    set P' := qRest 2 P with hP'
    by_cases hp0 : vP = 0
    · rw [if_pos hp0]
      have hPo : Odd P := by rw [hPd, hp0, pow_zero, one_mul]; exact hP'o
      have hao : a % 2 = 1 := by obtain ⟨k, hk⟩ := hPo; omega
      obtain ⟨hSd, hS'o⟩ := two_decomp h1
      set vS := qVal 2 (P + Q) with hvS
      set S' := qRest 2 (P + Q) with hS'
      have hS1 : 1 ≤ vS := by
        by_contra h; have : vS = 0 := by omega
        rw [this, pow_zero, one_mul] at hSd
        obtain ⟨k, hk⟩ := hPo; obtain ⟨l, hl⟩ := hQo; obtain ⟨m, hm'⟩ := hS'o; omega
      have hS3 : vS ≤ 3 := by
        by_contra h
        have h16 : (16 : ℤ) ∣ P + Q := by
          rw [hSd]; exact dvd_mul_of_dvd_left (by rw [show (16 : ℤ) = 2 ^ 4 by norm_num]; exact pow_dvd_pow 2 (by omega)) _
        obtain ⟨m, hm16⟩ := h16
        by_cases hme : Even m
        · exact hm (Or.inl ⟨hPo, hQo, by obtain ⟨r, hr⟩ := hme; exact ⟨r, by rw [hm16, hr]; ring⟩⟩)
        · exact hg (Or.inl ⟨hQo, m, hm16, Int.not_even_iff_odd.1 hme⟩)
      by_cases hs2 : vS = 2
      · rw [if_pos hs2]
        have hSv : P + Q = 4 * S' := by rw [hSd, hs2]; ring
        have hab : (a + b) % 8 = 4 := by obtain ⟨k, hk⟩ := hS'o; omega
        rw [tabA2 a ha32 b hb32 hao hbo hab, chi4_eq (z := P) (m := a) (by omega),
          chi4_eq (z := S') (m := ((a + b) % 32) / 4) (by obtain ⟨k, hk⟩ := hS'o; omega)]
      · rw [if_neg hs2]
        have hvs : vS = 1 ∨ vS = 3 := by omega
        rcases hvs with h | h
        · have hSv : P + Q = 2 * S' := by rw [hSd, h]; ring
          exact tabA1 a ha32 b hb32 hao hbo (by obtain ⟨k, hk⟩ := hS'o; omega)
        · have hSv : P + Q = 8 * S' := by rw [hSd, h]; ring
          exact tabA3 a ha32 b hb32 hao hbo (by obtain ⟨k, hk⟩ := hS'o; omega)
    · rw [if_neg hp0]
      by_cases hp1 : vP = 1
      · rw [if_pos hp1]
        have hPv : P = 2 * P' := by rw [hPd, hp1]; ring
        have ha4 : a % 4 = 2 := by obtain ⟨k, hk⟩ := hP'o; omega
        rw [tabB1 a ha32 b hb32 hbo ha4]
        refine (chi4_eq ?_).symm
        push_cast
        exact Int.ModEq.mul (by show P' % 4 = ((a / 2 : ℕ) : ℤ) % 4; omega) (by show Q % 4 = (b : ℤ) % 4; omega)
      · rw [if_neg hp1]
        by_cases hp3 : vP ≤ 3
        · rw [if_pos hp3]
          refine tabB2 a ha32 b hb32 hbo ?_
          rcases (show vP = 2 ∨ vP = 3 by omega) with h | h
          · have hPv : P = 4 * P' := by rw [hPd, h]; ring
            left; obtain ⟨k, hk⟩ := hP'o; omega
          · have hPv : P = 8 * P' := by rw [hPd, h]; ring
            right; obtain ⟨k, hk⟩ := hP'o; omega
        · rw [if_neg hp3]
          have h16 : (16 : ℤ) ∣ P := by
            rw [hPd]; exact dvd_mul_of_dvd_left (by rw [show (16 : ℤ) = 2 ^ 4 by norm_num]; exact pow_dvd_pow 2 (by omega)) _
          exact tabB3 a ha32 b hb32 hbo (by obtain ⟨k, hk⟩ := h16; omega)
  · -- `Q` even
    rw [if_neg hv0]
    have hPo := odd_of_even_Q hc hQd (by omega)
    have hao : a % 2 = 1 := by obtain ⟨k, hk⟩ := hPo; omega
    obtain ⟨n, hn, hn2, hcl⟩ := Q_even_data hQ hQd hQ'o
    have hno : n % 2 = 1 := by omega
    have hQn : Q = ((2 ^ vQ * n : ℕ) : ℤ) := by rw [hQd, hn]; push_cast; ring
    rw [w₂E_tab, han, hcl, hQn, Q_mod32, hn]
    have k4 := res_mul (n := n) (M := 4) (by norm_num) ha
    have k8 := res_mul (n := n) (M := 8) dvd_rfl ha
    simp only [Nat.cast_ofNat] at k4 k8
    have hno' : Odd (n : ℤ) := hn ▸ hQ'o
    have h832 : n % 8 = n % 32 % 8 := (Nat.mod_mod_of_dvd n (by norm_num)).symm
    rw [h832] at k4 k8 ⊢
    by_cases hodd : vQ % 2 = 1
    · rw [if_pos hodd, hodd, show 1 * 4 = 4 from rfl, chi4_eq (z := P * n) (m := a * (n % 32 % 8)) k4.symm]
      rcases (show vQ = 1 ∨ vQ = 3 ∨ 5 ≤ vQ by omega) with h | h | h
      · rw [h, pow_one]; exact tabC1 a ha32 (n % 32) (Nat.mod_lt _ (by norm_num)) hao (by omega)
      · rw [h, show (2 : ℕ) ^ 3 = 8 from rfl]
        exact tabC1' a ha32 (n % 32) (Nat.mod_lt _ (by norm_num)) hao (by omega)
      · rw [pow_mod32 h]; exact tabC1'' a ha32 (n % 32 % 8) (Nat.mod_lt _ (by norm_num)) hao (by omega)
    · rw [if_neg hodd, show vQ % 2 = 0 by omega, zero_mul, zero_add]
      by_cases h2 : vQ = 2
      · rw [if_pos h2, h2, show (2 : ℕ) ^ 2 = 4 from rfl, tabC2 a ha32 (n % 32) (Nat.mod_lt _ (by norm_num)) hao (by omega)]
        have iff8 : (a * (n % 32 % 8)) % 8 = 5 ↔ (P * (n : ℤ)) % 8 = 5 := by
          generalize a * (n % 32 % 8) = X at k8 ⊢
          generalize P * (n : ℤ) = r at k8
          omega
        by_cases h5 : (P * (n : ℤ)) % 8 = 5
        · rw [if_pos (iff8.2 h5), if_pos h5]
        · rw [if_neg (fun h => h5 (iff8.1 h)), if_neg h5]
      · rw [if_neg h2]
        have h3 : (P * (n : ℤ)) % 4 = 3 := by
          rcases odd_mul_mod4 (hPo.mul hno') with h | h
          · exfalso
            rcases (show vQ = 4 ∨ 6 ≤ vQ by omega) with h4 | h6
            · exact hg (Or.inr ⟨n, by rw [hQd, h4, hn], by rw [← hn]; exact hQ'o, h⟩)
            · obtain ⟨j, hj⟩ : ∃ j, vQ = 2 * j + 6 := ⟨(vQ - 6) / 2, by omega⟩
              exact hm (Or.inr ⟨j, n, (P * n - 1) / 4, by rw [hQd, hj, hn], by rw [← hn]; exact hQ'o, by omega⟩)
          · exact h
        have h3' : (a * (n % 32 % 8)) % 4 = 3 := by
          generalize a * (n % 32 % 8) = X at k4 ⊢
          generalize P * (n : ℤ) = r at k4 h3
          omega
        rcases (show vQ = 4 ∨ 6 ≤ vQ by omega) with h4 | h6
        · rw [h4, show (2 : ℕ) ^ 4 = 16 from rfl]
          exact tabC3 a ha32 (n % 32) (Nat.mod_lt _ (by norm_num)) hao (by omega) h3'
        · rw [pow_mod32 (by omega)]
          exact tabC3' a ha32 (n % 32 % 8) (Nat.mod_lt _ (by norm_num)) hao (by omega) h3'

/-! ## The whole factor at `2` -/

/-- **The factor at `2`, in words**: `−a₂` where the epoch is multiplicative at `2`, `1` where it is good, and the rule `w₂A` where it is additive. -/
def w₂R (P Q : ℤ) : ℤ :=
  if MultTwo P Q then -apAt (epochCurve ((P : ℚ) / Q)) 2 else if GoodTwo P Q then 1 else w₂A P Q

/-- **`w₂R` is PARI's table at every epoch.** -/
theorem w₂R_eq {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) : w₂R P Q = w₂E P Q := by
  obtain ⟨hm1, hm2⟩ := w₂E_mult hc hQ hP h1
  obtain ⟨hg1, hg2⟩ := w₂E_good hc hQ
  unfold w₂R
  split_ifs with hA hB
  · rcases hA with ⟨hPo, hQo, h32⟩ | ⟨j, Q', t, hQe, hQ'o, ht⟩
    · rw [hm1 hPo hQo h32]
    · rw [hm2 hQe hQ'o ht]
  · rcases hB with ⟨hQo, m, hs, hm⟩ | ⟨Q', hQe, hQ'o, h4⟩
    · exact (hg1 hQo hs hm).symm
    · exact (hg2 hQe hQ'o h4).symm
  · exact (w₂E_add hc hQ hP h1 hA hB).symm

/-- **`EpochRootSign` with the factor at `2` given by the rule.** -/
def EpochRootSignRule : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → ∀ (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0),
    haveI := epoch_elliptic hP hQ.ne' h1
    ∀ Λ : ℂ → ℂ, IsCompletion (epochCurve ((P : ℚ) / Q)) (RH.DensityFunctional.curveL (epochCurve ((P : ℚ) / Q))) Λ →
      ∀ w : ℂ, (∀ s, Λ (2 - s) = w * Λ s) → w = ((-(w₂R P Q) * epochSign P Q : ℤ) : ℂ)

/-- **The two forms agree.** -/
theorem epochRootSignRule_iff : EpochRootSignRule ↔ EpochRootSign := by
  unfold EpochRootSignRule EpochRootSign
  refine forall₂_congr fun P Q => forall_congr' fun hc => forall_congr' fun hQ => forall_congr' fun hP => forall_congr' fun h1 => ?_
  rw [w₂R_eq hc hQ hP h1]

end RH.SpinningTop
