import Vendor.Whole.Jan02.E8Level.Level

/-!
# The chapters' other trace readings at 167, over all prime levels: `tr B(5)² = 136` at 167 and 191, `tr B(3)² = 72` at 167 and 179

Tom, 2027-01-02: "Start with 137" (`dag/plans/2027-01-02_e8_level_next.md`, item 1).

**What was there.** Thesis chapter 9 §9.3.8 reads `tr B₅² + 1 = 137` at 167 and calls the four-force trace-squared identities
167-exclusive; `RH.EichlerTrace.trace_B5_sq_levels` checks it against the lepton levels 197, 263, 349 (`124, 178, 200`). Chapter 8
§8.3.1 reads `tr B₃(167)² = 72` as the 72 colour-neutral roots of `E₆`. Join 990: `6 tr B(2)² − 4h = 240 = |Φ(E₈)|` at exactly one
prime level, 167 (`RH.E8Level.twoStep_eq_240_iff`).

**Proved.**
* **`sq5_ge`**, **`sq3_ge`**: by Eichler's trace formula at every prime level (`RH.EichlerTrace.brandt_trace_sq`),
  `tr B(5)² = E_p(25) + 5 E_p(1) ≥ (p − 1)/2` and `tr B(3)² = E_p(9) + 3 E_p(1) ≥ (p − 1)/3`.
* **`sq5_eq_136_iff`**, **`trace_B5_sq_iff`**, **`plus_one_137_iff`**: for every prime level `p ≥ 7`, every definite algebra ramified
  exactly at `p` and every maximal order, `tr B(5)² + 1 = 137` exactly when `p = 167` or `p = 191`.
* **`sq3_eq_72_iff`**, **`trace_B3_sq_iff`**: for every prime level `p ≥ 5`, `tr B(3)² = 72` exactly when `p = 167` or `p = 179`.
* **`readings_at_167`**: of the three readings, the `E₈` count alone selects 167; the `137` reading is shared with 191 and the `E₆`
  reading with 179; at 179 and 191 the `E₈` count is not 240; and the two others together select 167 alone.

**What it changes.** Chapter 9's "167-exclusive" holds against the lepton levels, as `trace_B5_sq_levels` shows, and not against all
levels: at 191 the network of 2-isogenies has `tr B(5)² = 136` too. So `tr B₅² + 1 = 137` does not single out 167; the root count of
`E₈` does (join 990).

**Triviality check.** Eichler's formula and the positivity of its terms; the finite part is kernel checks of small sums, in five
chunks; the chunk from 112 to 217 leaves out 143 = 11·13, a level that is not prime where `E_p(9) + 3E_p(1)` is 72 as well. The
content is Eichler's formula at every prime level.
-/

set_option autoImplicit false

namespace RH.E8Level

open scoped Quaternion
open RH.EichlerTrace QuaternionAlgebra CerednikDrinfeld

variable {a b : ℚ}

/-- `tr B(3)²` at the level `p`, read through Eichler: `E_p(9) + 3 E_p(1)`. -/
def sq3 (p : ℕ) : ℚ := eichlerSumP p 9 + 3 * eichlerSumP p 1

/-- `tr B(5)²` at the level `p`, read through Eichler: `E_p(25) + 5 E_p(1)`. -/
def sq5 (p : ℕ) : ℚ := eichlerSumP p 25 + 5 * eichlerSumP p 1

theorem traceRange_9 : RH.CMCorners.traceRange 9 = [-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] := by decide

/-- `E_p(9)` written out over the traces. -/
theorem eichlerSumP_9 (p : ℕ) :
    eichlerSumP p 9 = 2 * hurwitzP p 0 + 2 * hurwitzP p 11 + 2 * hurwitzP p 20 + 2 * hurwitzP p 27 + 2 * hurwitzP p 32 + 2 * hurwitzP p 35 + hurwitzP p 36 := by
  have e11 : Int.toNat 11 = 11 := rfl
  have e20 : Int.toNat 20 = 20 := rfl
  have e27 : Int.toNat 27 = 27 := rfl
  have e32 : Int.toNat 32 = 32 := rfl
  have e35 : Int.toNat 35 = 35 := rfl
  have e36 : Int.toNat 36 = 36 := rfl
  rw [eichlerSumP, traceRange_9]
  norm_num
  rw [e11, e20, e27, e32, e35, e36]
  ring

theorem traceRange_25 : RH.CMCorners.traceRange 25 = [-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide

/-- `E_p(25)` written out over the traces. -/
theorem eichlerSumP_25 (p : ℕ) :
    eichlerSumP p 25 = 2 * hurwitzP p 0 + 2 * hurwitzP p 19 + 2 * hurwitzP p 36 + 2 * hurwitzP p 51 + 2 * hurwitzP p 64 + 2 * hurwitzP p 75 + 2 * hurwitzP p 84 + 2 * hurwitzP p 91 + 2 * hurwitzP p 96 + 2 * hurwitzP p 99 + hurwitzP p 100 := by
  have e19 : Int.toNat 19 = 19 := rfl
  have e36 : Int.toNat 36 = 36 := rfl
  have e51 : Int.toNat 51 = 51 := rfl
  have e64 : Int.toNat 64 = 64 := rfl
  have e75 : Int.toNat 75 = 75 := rfl
  have e84 : Int.toNat 84 = 84 := rfl
  have e91 : Int.toNat 91 = 91 := rfl
  have e96 : Int.toNat 96 = 96 := rfl
  have e99 : Int.toNat 99 = 99 := rfl
  have e100 : Int.toNat 100 = 100 := rfl
  rw [eichlerSumP, traceRange_25]
  norm_num
  rw [e19, e36, e51, e64, e75, e84, e91, e96, e99, e100]
  ring

/-- **`tr B(3)²` grows with the level**: `sq3 p ≥ (p − 1)/3`. -/
theorem sq3_ge (p : ℕ) (hp : 1 ≤ p) : ((p : ℚ) - 1) / 3 ≤ sq3 p := by
  have h0 : hurwitzP p 0 = ((p : ℚ) - 1) / 24 := by simp [hurwitzP]
  have := hurwitzP_nonneg p 11 hp
  have := hurwitzP_nonneg p 20 hp
  have := hurwitzP_nonneg p 27 hp
  have := hurwitzP_nonneg p 32 hp
  have := hurwitzP_nonneg p 35 hp
  have := hurwitzP_nonneg p 36 hp
  have := hurwitzP_nonneg p 3 hp
  have := hurwitzP_nonneg p 4 hp
  rw [sq3, eichlerSumP_9, eichlerSumP_one, h0]
  linarith

/-- **`tr B(5)²` grows with the level**: `sq5 p ≥ (p − 1)/2`. -/
theorem sq5_ge (p : ℕ) (hp : 1 ≤ p) : ((p : ℚ) - 1) / 2 ≤ sq5 p := by
  have h0 : hurwitzP p 0 = ((p : ℚ) - 1) / 24 := by simp [hurwitzP]
  have := hurwitzP_nonneg p 19 hp
  have := hurwitzP_nonneg p 36 hp
  have := hurwitzP_nonneg p 51 hp
  have := hurwitzP_nonneg p 64 hp
  have := hurwitzP_nonneg p 75 hp
  have := hurwitzP_nonneg p 84 hp
  have := hurwitzP_nonneg p 91 hp
  have := hurwitzP_nonneg p 96 hp
  have := hurwitzP_nonneg p 99 hp
  have := hurwitzP_nonneg p 100 hp
  have := hurwitzP_nonneg p 3 hp
  have := hurwitzP_nonneg p 4 hp
  rw [sq5, eichlerSumP_25, eichlerSumP_one, h0]
  linarith

theorem sq3_167 : sq3 167 = 72 := by unfold sq3; decide +kernel
theorem sq3_179 : sq3 179 = 72 := by unfold sq3; decide +kernel
theorem sq5_167 : sq5 167 = 136 := by unfold sq5; decide +kernel
theorem sq5_191 : sq5 191 = 136 := by unfold sq5; decide +kernel

theorem sq3_small_a : ∀ p ∈ (Finset.Icc 5 111).filter (fun p => p % 6 = 1 ∨ p % 6 = 5), sq3 p ≠ 72 := by
  unfold sq3; decide +kernel
theorem sq3_small_b : ∀ p ∈ (Finset.Icc 112 217).filter (fun p => p % 6 = 1 ∨ p % 6 = 5), p ≠ 143 → p ≠ 167 → p ≠ 179 → sq3 p ≠ 72 := by
  unfold sq3; decide +kernel
theorem sq5_small_a : ∀ p ∈ (Finset.Icc 7 95).filter (fun p => p % 6 = 1 ∨ p % 6 = 5), sq5 p ≠ 136 := by
  unfold sq5; decide +kernel
theorem sq5_small_b : ∀ p ∈ (Finset.Icc 96 184).filter (fun p => p % 6 = 1 ∨ p % 6 = 5), p ≠ 167 → sq5 p ≠ 136 := by
  unfold sq5; decide +kernel
theorem sq5_small_c : ∀ p ∈ (Finset.Icc 185 273).filter (fun p => p % 6 = 1 ∨ p % 6 = 5), p ≠ 191 → sq5 p ≠ 136 := by
  unfold sq5; decide +kernel

/-- A prime `p ≥ 5` is `±1 (mod 6)`. -/
theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 = 1 := by
    by_contra h0
    rcases Nat.Prime.eq_one_or_self_of_dvd hp 2 (by omega) with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    rcases Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  omega

/-- **`tr B(3)² = 72` at exactly two prime levels, 167 and 179.** -/
theorem sq3_eq_72_iff (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : sq3 p = 72 ↔ p = 167 ∨ p = 179 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hle : p ≤ 217 := by
      by_contra hgt
      replace hgt := not_le.mp hgt
      have hb := sq3_ge p (by omega)
      have : (218 : ℚ) ≤ p := by exact_mod_cast hgt
      linarith
    have hm := prime_mod_six hp h5
    by_cases h1 : p ≤ 111
    · exact sq3_small_a p (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega) h
    · have h143 : p ≠ 143 := by rintro rfl; norm_num at hp
      exact sq3_small_b p (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega) h143 hne.1 hne.2 h
  · rintro (rfl | rfl)
    · exact sq3_167
    · exact sq3_179

/-- **`tr B(5)² = 136` at exactly two prime levels, 167 and 191.** -/
theorem sq5_eq_136_iff (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : sq5 p = 136 ↔ p = 167 ∨ p = 191 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hle : p ≤ 273 := by
      by_contra hgt
      replace hgt := not_le.mp hgt
      have hb := sq5_ge p (by omega)
      have : (274 : ℚ) ≤ p := by exact_mod_cast hgt
      linarith
    have hm := prime_mod_six hp (by omega)
    by_cases h1 : p ≤ 95
    · exact sq5_small_a p (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega) h
    · by_cases h2 : p ≤ 184
      · exact sq5_small_b p (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega) hne.1 h
      · exact sq5_small_c p (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega) hne.2 h
  · rintro (rfl | rfl)
    · exact sq5_167
    · exact sq5_191

/-- **On the network of every prime level `p ≥ 7`, `tr B(5)² = 136` exactly when `p` is 167 or 191.** -/
theorem trace_B5_sq_iff (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5)).trace : ℤ) : ℚ) = 136 ↔ p = 167 ∨ p = 191 := by
  rw [brandt_trace_sq p (by omega) hdef Λ hΛ 5 Nat.prime_five (by omega)]
  have e : eichlerSumP p (5 ^ 2) + ((5 : ℕ) : ℚ) * eichlerSumP p 1 = sq5 p := by rw [sq5]; norm_num
  rw [e]
  exact sq5_eq_136_iff p hp.out h7

/-- **Chapter 9's `tr B₅² + 1 = 137` holds at exactly two prime levels, 167 and 191.** -/
theorem plus_one_137_iff (p : ℕ) [hp : Fact p.Prime] (h7 : 7 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 5)).trace : ℤ) : ℚ) + 1 = 137 ↔ p = 167 ∨ p = 191 := by
  rw [← trace_B5_sq_iff p h7 hdef Λ hΛ]
  constructor <;> intro h <;> linarith

/-- **On the network of every prime level `p ≥ 5`, `tr B(3)² = 72` exactly when `p` is 167 or 179.** -/
theorem trace_B3_sq_iff (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 3) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ 3)).trace : ℤ) : ℚ) = 72 ↔ p = 167 ∨ p = 179 := by
  rw [brandt_trace_sq p h5 hdef Λ hΛ 3 Nat.prime_three (by omega)]
  have e : eichlerSumP p (3 ^ 2) + ((3 : ℕ) : ℚ) * eichlerSumP p 1 = sq3 p := by rw [sq3]; norm_num
  rw [e]
  exact sq3_eq_72_iff p hp.out h5

theorem twoStep_179 : twoStep 179 ≠ 240 := by
  intro h; have := (twoStep_eq_240_iff 179 (by norm_num) (by norm_num)).1 h; omega
theorem twoStep_191 : twoStep 191 ≠ 240 := by
  intro h; have := (twoStep_eq_240_iff 191 (by norm_num) (by norm_num)).1 h; omega

/-- **The three readings at 167, over all prime levels.** The `E₈` count `6 tr B(2)² − 4h = 240` selects 167 alone;
`tr B(3)² = 72` (chapter 8's `E₆`) selects 167 and 179; `tr B(5)² = 136` (chapter 9's `+ 1 = 137`) selects 167 and 191; at 179 and 191
the `E₈` count is not 240; and the two trace readings together select 167 alone. -/
theorem readings_at_167 :
    (∀ p : ℕ, p.Prime → 5 ≤ p → (twoStep p = 240 ↔ p = 167)) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → (sq3 p = 72 ↔ p = 167 ∨ p = 179)) ∧
    (∀ p : ℕ, p.Prime → 7 ≤ p → (sq5 p = 136 ↔ p = 167 ∨ p = 191)) ∧
    twoStep 179 ≠ 240 ∧ twoStep 191 ≠ 240 ∧
    (∀ p : ℕ, p.Prime → 7 ≤ p → (sq3 p = 72 ∧ sq5 p = 136 ↔ p = 167)) := by
  refine ⟨fun p hp h5 => twoStep_eq_240_iff p hp h5, fun p hp h5 => sq3_eq_72_iff p hp h5,
    fun p hp h7 => sq5_eq_136_iff p hp h7, twoStep_179, twoStep_191, fun p hp h7 => ?_⟩
  rw [sq3_eq_72_iff p hp (by omega), sq5_eq_136_iff p hp h7]
  constructor
  · rintro ⟨h3 | h3, h5 | h5⟩ <;> omega
  · intro h; exact ⟨Or.inl h, Or.inl h⟩

end RH.E8Level
