import Mathlib

/-!
# Tunnell's counts: the ternary forms `x² + t y² + u z²`

For a squarefree `n` put `(m, t) = (n, 2)` when `n` is odd and `(m, t) = (n/2, 4)` when `n` is even. **Tunnell's condition**
(`TunnellCondition`) is
`#{(x, y, z) ∈ ℤ³ : x² + t y² + 8 z² = m} = 2 · #{(x, y, z) ∈ ℤ³ : x² + t y² + 32 z² = m}`,
and Tunnell's criterion (Tunnell 1983) says it holds exactly when `n` is congruent (`Tunnell.lean`).

* `repCount t u m` is `#{(x, y, z) ∈ ℤ³ : x² + t y² + u z² = m}`, counted in the box `[−m, m]³`; `repCount_eq_ncard`: the box cuts
  nothing off, it is the number of all integer solutions.
* `signedCount t m = Σ (−1)^z` over `x² + t y² + 8 z² = m` with `x` odd. For `m` odd and `t` even every solution has `x` odd, the
  solutions with `z` even are those of `x² + t y² + 32 w² = m` (`z = 2w`), so
  **`signedCount_eq`**: `signedCount t m = 2 R(t, 32; m) − R(t, 8; m)`. Tunnell's condition is `signedCount = 0`
  (`tunnellCondition_iff_signedCount`). `signedCount t m` is twice the coefficient of `qᵐ` in
  `(Σ_{x odd} q^{x²}) (Σ_z (−1)^z q^{8z²}) θ(q^t)`, which is Tunnell's weight-`3/2` form (`TunnellSeries.lean`).
* **`tunnellCondition_of_mod_eight`**: for `n ≡ 5, 6, 7 mod 8` both counts are `0`, since `x² + 2y² ≢ 5, 7` and
  `x² + 4y² ≢ 3, 7 mod 8` (a check over `ℤ/8`), so Tunnell's condition holds.
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open Finset

/-- Integer triples with every entry in `[-m, m]`. -/
noncomputable def tripleBox (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m ×ˢ Icc (-(m : ℤ)) m

/-- `R(t, u; m) = #{(x, y, z) ∈ ℤ³ : x² + t y² + u z² = m}` (`repCount_eq_ncard`: the box cuts nothing off). -/
noncomputable def repCount (t u m : ℕ) : ℕ :=
  ((tripleBox m).filter fun v => v.1 ^ 2 + (t : ℤ) * v.2.1 ^ 2 + (u : ℤ) * v.2.2 ^ 2 = (m : ℤ)).card

theorem mem_Icc_of_sq_le {x : ℤ} {m : ℕ} (h : x ^ 2 ≤ m) : x ∈ Icc (-(m : ℤ)) m := by
  have h1 : |x| ≤ x ^ 2 := by rw [← sq_abs]; exact Int.le_self_sq _
  rw [mem_Icc]
  exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- A solution of `x² + t y² + u z² = m` with `t, u ≥ 1` lies in the box `[−m, m]³`. -/
theorem mem_tripleBox_of {t u m : ℕ} {v : ℤ × ℤ × ℤ} (ht : 1 ≤ t) (hu : 1 ≤ u)
    (h : v.1 ^ 2 + (t : ℤ) * v.2.1 ^ 2 + (u : ℤ) * v.2.2 ^ 2 = (m : ℤ)) : v ∈ tripleBox m := by
  have h1 := sq_nonneg v.1
  have h2 := sq_nonneg v.2.1
  have h3 := sq_nonneg v.2.2
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hu' : (1 : ℤ) ≤ u := by exact_mod_cast hu
  simp only [tripleBox, mem_product]
  refine ⟨mem_Icc_of_sq_le ?_, mem_Icc_of_sq_le ?_, mem_Icc_of_sq_le ?_⟩ <;> nlinarith

/-- **`repCount` counts every integer solution.** -/
theorem repCount_eq_ncard {t u m : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u) :
    repCount t u m = {v : ℤ × ℤ × ℤ | v.1 ^ 2 + (t : ℤ) * v.2.1 ^ 2 + (u : ℤ) * v.2.2 ^ 2 = (m : ℤ)}.ncard := by
  rw [repCount, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_tripleBox_of ht hu h, h⟩⟩

/-- **Tunnell's condition** on a positive integer `n`: with `(m, t) = (n, 2)` for `n` odd and `(m, t) = (n/2, 4)` for `n` even,
`#{x² + t y² + 8 z² = m} = 2 · #{x² + t y² + 32 z² = m}`. -/
def TunnellCondition (n : ℕ) : Prop :=
  if n % 2 = 1 then repCount 2 8 n = 2 * repCount 2 32 n else repCount 4 8 (n / 2) = 2 * repCount 4 32 (n / 2)

noncomputable instance (n : ℕ) : Decidable (TunnellCondition n) := by unfold TunnellCondition; infer_instance

/-- `Σ (−1)^z` over the solutions of `x² + t y² + 8 z² = m` with `x` odd. -/
noncomputable def signedCount (t m : ℕ) : ℤ :=
  ∑ v ∈ (tripleBox m).filter (fun v => v.1 % 2 = 1 ∧ v.1 ^ 2 + (t : ℤ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (m : ℤ)),
    (-1 : ℤ) ^ v.2.2.natAbs

/-- For `t` even and `m` odd, every solution of `x² + t y² + 8 z² = m` has `x` odd. -/
theorem odd_of_eq {t m : ℕ} (ht : Even t) (hm : m % 2 = 1) {x y z : ℤ}
    (h : x ^ 2 + (t : ℤ) * y ^ 2 + 8 * z ^ 2 = (m : ℤ)) : x % 2 = 1 := by
  obtain ⟨s, rfl⟩ := ht
  have hx : x ^ 2 % 2 = 1 := by
    have e : x ^ 2 = m - 2 * ((s : ℤ) * y ^ 2 + 4 * z ^ 2) := by push_cast at h; linear_combination h
    rw [e]
    generalize (s : ℤ) * y ^ 2 + 4 * z ^ 2 = k
    omega
  rcases Int.emod_two_eq_zero_or_one x with h0 | h1
  · have : x ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, h0]; norm_num
    omega
  · exact h1

/-- **The signed count is `2 R(t, 32; m) − R(t, 8; m)`** for `t ≥ 1` even and `m` odd. -/
theorem signedCount_eq {t m : ℕ} (ht : Even t) (ht1 : 1 ≤ t) (hm : m % 2 = 1) :
    signedCount t m = 2 * (repCount t 32 m : ℤ) - repCount t 8 m := by
  set S := (tripleBox m).filter fun v => v.1 ^ 2 + (t : ℤ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (m : ℤ) with hSdef
  have h8 : repCount t 8 m = S.card := by simp only [repCount, Nat.cast_ofNat, hSdef]
  have hS : (tripleBox m).filter (fun v => v.1 % 2 = 1 ∧ v.1 ^ 2 + (t : ℤ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (m : ℤ)) = S := by
    apply filter_congr
    intro v _
    exact ⟨fun h => h.2, fun h => ⟨odd_of_eq ht hm h, h⟩⟩
  have hE : repCount t 32 m = (S.filter fun v => Even v.2.2).card := by
    simp only [repCount, Nat.cast_ofNat]
    apply card_nbij' (fun v => (v.1, v.2.1, 2 * v.2.2)) (fun v => (v.1, v.2.1, v.2.2 / 2))
    · rintro ⟨x, y, z⟩ hv
      simp only [mem_coe, mem_filter, hSdef] at hv ⊢
      have e : x ^ 2 + (t : ℤ) * y ^ 2 + 8 * (2 * z) ^ 2 = (m : ℤ) := by linear_combination hv.2
      exact ⟨⟨mem_tripleBox_of (u := 8) ht1 (by norm_num) (by exact_mod_cast e), e⟩, even_two_mul _⟩
    · rintro ⟨x, y, z⟩ hv
      simp only [mem_coe, mem_filter, hSdef] at hv ⊢
      obtain ⟨⟨-, he⟩, w, hw⟩ := hv
      have hz : z / 2 = w := by omega
      rw [hz]
      have e : x ^ 2 + (t : ℤ) * y ^ 2 + 32 * w ^ 2 = (m : ℤ) := by rw [hw] at he; linear_combination he
      exact ⟨mem_tripleBox_of (u := 32) ht1 (by norm_num) (by exact_mod_cast e), e⟩
    · rintro ⟨x, y, z⟩ _
      simp only [Prod.mk.injEq, true_and]
      omega
    · rintro ⟨x, y, z⟩ hv
      simp only [mem_coe, mem_filter, hSdef] at hv
      obtain ⟨-, w, hw⟩ := hv
      simp only [Prod.mk.injEq, true_and]
      omega
  have hsign : ∀ v ∈ S, (-1 : ℤ) ^ v.2.2.natAbs = if Even v.2.2 then 1 else -1 := by
    intro v _
    split_ifs with h
    · exact (Int.natAbs_even.2 h).neg_one_pow
    · exact (Nat.not_even_iff_odd.1 (by rwa [Int.natAbs_even])).neg_one_pow
  have hcard := card_filter_add_card_filter_not (s := S) (fun v => Even v.2.2)
  rw [signedCount, hS, sum_congr rfl hsign, sum_ite, sum_const, sum_const, h8, hE, ← hcard]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- **Tunnell's condition is the vanishing of the signed count**, for `n` odd or `n ≡ 2 mod 4`. -/
theorem tunnellCondition_iff_signedCount {n : ℕ} (hn : n % 2 = 1 ∨ n % 4 = 2) :
    TunnellCondition n ↔ (if n % 2 = 1 then signedCount 2 n else signedCount 4 (n / 2)) = 0 := by
  unfold TunnellCondition
  by_cases h : n % 2 = 1
  · rw [if_pos h, if_pos h, signedCount_eq even_two (by norm_num) h]
    omega
  · rw [if_neg h, if_neg h, signedCount_eq (by decide) (by norm_num) (by omega)]
    omega

/-- `x² + 2y² + u z² = m` has no solution for `8 ∣ u` and `m ≡ 5, 7 mod 8`. -/
theorem repCount_two_eq_zero {u m : ℕ} (hu : 8 ∣ u) (hm : m % 8 = 5 ∨ m % 8 = 7) : repCount 2 u m = 0 := by
  rw [repCount, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ _ h
  have key : ∀ a b : ZMod 8, a ^ 2 + 2 * b ^ 2 ≠ 5 ∧ a ^ 2 + 2 * b ^ 2 ≠ 7 := by decide
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h8
  have hu8 : (u : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hu
  rw [hu8, zero_mul, add_zero] at h8
  have hm8 : (m : ZMod 8) = ((m % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod m 8).symm
  rcases hm with h5 | h7
  · rw [h5] at hm8; exact (key x y).1 (h8.trans hm8)
  · rw [h7] at hm8; exact (key x y).2 (h8.trans hm8)

/-- `x² + 4y² + u z² = m` has no solution for `8 ∣ u` and `m ≡ 3 mod 4`. -/
theorem repCount_four_eq_zero {u m : ℕ} (hu : 8 ∣ u) (hm : m % 4 = 3) : repCount 4 u m = 0 := by
  rw [repCount, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ _ h
  have key : ∀ a b : ZMod 8, a ^ 2 + 4 * b ^ 2 ≠ 3 ∧ a ^ 2 + 4 * b ^ 2 ≠ 7 := by decide
  have h8 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h8
  have hu8 : (u : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hu
  rw [hu8, zero_mul, add_zero] at h8
  have hm8 : (m : ZMod 8) = ((m % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod m 8).symm
  rcases (by omega : m % 8 = 3 ∨ m % 8 = 7) with h3 | h7
  · rw [h3] at hm8; exact (key x y).1 (h8.trans hm8)
  · rw [h7] at hm8; exact (key x y).2 (h8.trans hm8)

/-- **For `n ≡ 5, 6, 7 mod 8` Tunnell's condition holds**: both counts are `0`. -/
theorem tunnellCondition_of_mod_eight {n : ℕ} (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : TunnellCondition n := by
  unfold TunnellCondition
  rcases h with h | h | h
  · rw [if_pos (by omega), repCount_two_eq_zero (by norm_num) (Or.inl h),
      repCount_two_eq_zero (by norm_num) (Or.inl h)]
  · rw [if_neg (by omega), repCount_four_eq_zero (by norm_num) (by omega),
      repCount_four_eq_zero (by norm_num) (by omega)]
  · rw [if_pos (by omega), repCount_two_eq_zero (by norm_num) (Or.inr h),
      repCount_two_eq_zero (by norm_num) (Or.inr h)]

/-! ## Small cases, by evaluation -/

/-- `1`: `x² + 2y² + 8z² = 1` and `x² + 2y² + 32z² = 1` have the two solutions `(±1, 0, 0)` each; `2 ≠ 2 · 2`. -/
theorem not_tunnellCondition_one : ¬ TunnellCondition 1 := by decide

/-- `3`: four solutions `(±1, ±1, 0)` of each form; `4 ≠ 2 · 4`. -/
theorem not_tunnellCondition_three : ¬ TunnellCondition 3 := by decide

/-- `2`: `x² + 4y² + 8z² = 1` and `x² + 4y² + 32z² = 1`, two solutions each. -/
theorem not_tunnellCondition_two : ¬ TunnellCondition 2 := by decide

end RH.CongruentNumber
