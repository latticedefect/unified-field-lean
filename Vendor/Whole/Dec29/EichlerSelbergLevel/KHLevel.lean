import Vendor.Whole.Dec29.EichlerSelbergLevel.CosetDecomp
import Vendor.Whole.Dec29.EichlerSelbergLevel.DivisorTerms

/-!
# The Kronecker–Hurwitz class number relation at every level `n`

`Σ_{t² < 4n} H(4n − t²)` is `1/6` of the angle-weighted count of the matrices of determinant `n` with fixed point in
`F⁻` (`Φ_E`, `Φ_Er` of `RH.EichlerSelberg.TraceSide` at weight `0`, every `n > 0`). Sorted by right coset
(`sum_pzW`), each coset `(y x; 0 D)Γ` holds `12` if `y > D`, `0` if `y < D`, and `7` or `6` on `y = D` (`cosetW_eq`):

`Σ_{D ∣ n, D < n/D} 12 (n/D) + [□](6√n + 1) = 12σ(n) − 6λ(n) + [□]` (`coset_total`), so

**`classSum_zero_level`**: `Σ_{t² < 4n} H(4n − t²) = 2σ(n) − λ(n) + [□]/6` for every `n ≥ 1`
(Hurwitz–Kronecker; the `[□]/6` is the two scalar traces `t = ±2√n`, which the tree's `hurwitz12 0 = 0` leaves out;
classically `H(0) = −1/12` and the relation reads `Σ_{t² ≤ 4n} H(4n − t²) = 2σ(n) − λ(n)`).
-/

set_option autoImplicit false

noncomputable section

open Finset RH.DeuringCount RH.EichlerSelberg

namespace RH.EichlerSelbergLevel

/-- The weight of the cosets `(y x; 0 D)Γ`, `0 ≤ x < y`, summed over `x`. -/
theorem sum_cosetW_x {D : ℕ} (hD : 0 < D) {m : ℕ} (hm : 0 < m) :
    ∑ x ∈ Finset.range m, cosetW D x m =
      if (D : ℤ) < m then 12 * (m : ℤ) else if (D : ℤ) = m then 6 * (m : ℤ) + 1 else 0 := by
  have e : ∀ x ∈ Finset.range m, cosetW D x m =
      if (D : ℤ) < m then 12 else if (D : ℤ) = m then (6 + if x = 0 then 1 else 0) else 0 := by
    intro x hx
    have hx' := Finset.mem_range.1 hx
    rw [cosetW_eq (by exact_mod_cast hD) (by positivity) (by exact_mod_cast hx')]
    split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl e]
  by_cases h1 : (D : ℤ) < m
  · simp only [if_pos h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · by_cases h2 : (D : ℤ) = m
    · simp only [if_neg h1, if_pos h2]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_eq' (Finset.range m) 0,
        if_pos (Finset.mem_range.2 hm), nsmul_eq_mul]
      ring
    · simp only [if_neg h1, if_neg h2, Finset.sum_const_zero]

/-- `Σ_{d ∣ n} [d² = n] = [□]`. -/
theorem sum_sq_ind {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (if d * d = n then (1 : ℚ) else 0) = sqInd n := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold sqInd
  by_cases h : IsSquare n
  · obtain ⟨r, rfl⟩ := h
    rw [if_pos ⟨r, rfl⟩]
    have hr : 0 < r := by rcases Nat.eq_zero_or_pos r with h | h <;> [simp [h] at hn; exact h]
    have e : (r * r).divisors.filter (fun a => a * a = r * r) = {r} := by
      ext a
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨-, ha⟩
        exact Nat.mul_self_inj.1 ha
      · intro ha
        rw [ha]
        exact ⟨⟨⟨r, rfl⟩, by positivity⟩, rfl⟩
    rw [e, Finset.card_singleton]; norm_num
  · rw [if_neg h]
    have e : n.divisors.filter (fun a => a * a = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ ha
      exact h ⟨a, ha.symm⟩
    rw [e, Finset.card_empty]; norm_num

/-- **The total weight of the cosets of determinant `n`**: `12σ(n) − 6λ(n) + [□]`. -/
theorem coset_total {n : ℕ} (hn : 0 < n) :
    ((∑ D ∈ n.divisors, ∑ x ∈ Finset.range (n / D), cosetW D x ((n / D : ℕ) : ℤ) : ℤ) : ℚ) =
      12 * sigQ 1 n - 6 * lamQ 1 n + sqInd n := by
  have hinner : ∀ D ∈ n.divisors, ((∑ x ∈ Finset.range (n / D), cosetW D x ((n / D : ℕ) : ℤ) : ℤ) : ℚ) =
      12 * ((n / D : ℕ) : ℚ) - 6 * ((min D (n / D) : ℕ) : ℚ) + (if D * D = n then 1 else 0) +
        6 * (if D < n / D then (D : ℚ) else 0) - 6 * (if n / D < D then ((n / D : ℕ) : ℚ) else 0) := by
    intro D hD
    have hD0 : 0 < D := Nat.pos_of_mem_divisors hD
    have hdvd : D ∣ n := Nat.dvd_of_mem_divisors hD
    have hq0 : 0 < n / D := Nat.div_pos (Nat.le_of_dvd hn hdvd) hD0
    have hsq : D * D = n ↔ D = n / D := by
      constructor
      · intro h; rw [← h, Nat.mul_div_cancel _ hD0]
      · intro h; calc D * D = D * (n / D) := by rw [← h]
          _ = n := Nat.mul_div_cancel' hdvd
    rw [sum_cosetW_x hD0 hq0]
    rcases lt_trichotomy D (n / D) with h | h | h
    · have h' : (D : ℤ) < ((n / D : ℕ) : ℤ) := by exact_mod_cast h
      have hn1 : ¬ n / D < D := by omega
      have hn2 : ¬ D * D = n := by rw [hsq]; omega
      simp only [if_pos h', if_pos h, if_neg hn1, if_neg hn2, min_eq_left h.le, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast]
      ring
    · have h1 : ¬ (D : ℤ) < ((n / D : ℕ) : ℤ) := by rw [← h]; exact lt_irrefl _
      have h2 : (D : ℤ) = ((n / D : ℕ) : ℤ) := by rw [← h]
      have hn1 : ¬ n / D < D := by omega
      have hn3 : ¬ D < n / D := by omega
      have hn2 : D * D = n := hsq.2 h
      simp only [if_neg h1, if_pos h2, if_neg hn1, if_neg hn3, if_pos hn2, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
      rw [← h, min_self]
      ring
    · have hlt : ((n / D : ℕ) : ℤ) < D := by exact_mod_cast h
      have h1 : ¬ (D : ℤ) < ((n / D : ℕ) : ℤ) := by omega
      have h2 : ¬ (D : ℤ) = ((n / D : ℕ) : ℤ) := by omega
      have hn3 : ¬ D < n / D := by omega
      have hn2 : ¬ D * D = n := by rw [hsq]; omega
      simp only [if_neg h1, if_neg h2, if_pos h, if_neg hn3, if_neg hn2, min_eq_right h.le, Int.cast_zero]
      ring
  rw [Int.cast_sum, Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- `Σ (n/D) = σ`, the involution `D ↦ n/D`, and `Σ [D² = n] = [□]`
  have hsig : ∑ D ∈ n.divisors, ((n / D : ℕ) : ℚ) = sigQ 1 n := by
    unfold sigQ
    simp only [pow_one]
    exact Nat.sum_div_divisors n (fun d => (d : ℚ))
  have hinv : ∑ D ∈ n.divisors, (if n / D < D then ((n / D : ℕ) : ℚ) else 0) =
      ∑ D ∈ n.divisors, (if D < n / D then (D : ℚ) else 0) := by
    rw [← Nat.sum_div_divisors n (fun E => if E < n / E then (E : ℚ) else 0)]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hD) (Nat.mem_divisors.1 hD).2]
  have hlam : ∑ D ∈ n.divisors, ((min D (n / D) : ℕ) : ℚ) = lamQ 1 n := by
    unfold lamQ; simp only [pow_one]
  rw [hsig, hinv, hlam, sum_sq_ind hn]
  ring

theorem symTrace_zero (t n : ℤ) : RH.LefschetzTau.symTrace 0 t n = 1 := rfl

/-- `Φ₀(A)` is the coset count `Σ_{det M = n} pzW(M)`. -/
theorem Φ0_Ar {n : ℕ} (hn : 0 < n) :
    Φ 0 n Ar = ((∑ᶠ M : Mat, (if M.det = n then (pzW M : ℤ) else 0) : ℤ) : ℂ) := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  rw [finsum_eq_sum_of_support_subset _ (s := boxF n) (fun M hM => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp, Nat.cast_eq_zero] at hM
    exact mem_boxF (inBox_pzW hnZ hM.1 hM.2))]
  unfold Φ
  rw [← finsum_comp_equiv swapEquiv]
  rw [finsum_eq_sum_of_support_subset _ (s := boxF n) (fun M hM => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hM
    obtain ⟨hd, hA⟩ := hM
    simp only [swapEquiv, Equiv.coe_fn_mk, det_swap] at hd hA
    have hpz : pzW M ≠ 0 := by
      intro h0; apply hA; rw [Ar_swap, h0]; simp
    exact mem_boxF (inBox_pzW hnZ hd hpz))]
  push_cast
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [swapEquiv, Equiv.coe_fn_mk, det_swap, Ar_swap, symTrace_zero]
  split_ifs <;> simp

/-- **The Kronecker–Hurwitz class number relation at every level `n ≥ 1`**:
`Σ_{t² < 4n} H(4n − t²) = 2σ(n) − λ(n) + [□]/6`. -/
theorem classSum_zero_level {n : ℕ} (hn : 0 < n) :
    RH.WeilES.weightedClassSum n 0 = 2 * sigQ 1 n - lamQ 1 n + sqInd n / 6 := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 := Φ_E 0 (by decide) n hn
  rw [Φ_Er 0 (by decide) hnZ, Φ0_Ar hn, sum_pzW hn] at h1
  have h2 := coset_total hn
  have h4 : (((∑ D ∈ n.divisors, ∑ x ∈ Finset.range (n / D), cosetW D x ((n / D : ℕ) : ℤ) : ℤ)) : ℂ) =
      ((12 * sigQ 1 n - 6 * lamQ 1 n + sqInd n : ℚ) : ℂ) := by rw [← h2, Rat.cast_intCast]
  rw [h4] at h1
  apply Rat.cast_injective (α := ℂ)
  push_cast at h1 ⊢
  linear_combination -h1 / 24

end RH.EichlerSelbergLevel
