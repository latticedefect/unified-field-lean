import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.Hecke
import Vendor.Whole.Nov17.LeechLock

/-!
# What Hecke's theorem joins at every rank: cusp forms, Sturm, `E₄` and `Δ`

Tom, 2026-12-25. For even unimodular `L, L' ⊂ ℝⁿ`, `n = 8k`:

* **`latMF_sub_isCuspForm`**: `Θ_L − Θ_L'` is a cusp form of weight `4k` (every rank).
* **`latMF_eq_of_coeff`**, **`theta_eq_of_counts`**: `Θ_L` is any weight-`4k` form with the same coefficients up to `n/24`
  (Mathlib's Sturm bound), so the counts `#{x · x = 4m}`, `m ≤ n/24`, decide every count. **`theta_extremal`**: two lattices
  of one rank with no vectors in the shells `1, …, n/24` have the same theta series.
* **`theta_eq_of_lt`**: below rank 24 no count is needed. **`theta_eq_E4_pow`**: for `n = 8k`, `k ≤ 2`, `Θ_L = E₄^k`.
* **`theta_polynomial`**: at every rank `Θ_L = Σ_{j ≤ k/3} c_j E₄^{k−3j} Δ^j` (no `E₆`), from the same statement for every
  form of weight `4k` (`weight_four_mul_span`).
* **`theta_one_cusp`**: for `3 ≤ k ≤ 5` (ranks 24, 32, 40) `Θ_L = E₄^k + (N − 240k) E₄^{k−3} Δ` with `N` the number of roots;
  `theta_sub_one_cusp`: `Θ_L − Θ_L' = (N − N') E₄^{k−3} Δ`; **`second_shell`**: the count of the shell `x · x = 8` from `N`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaEveryRank

open Complex UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups ModularForm

/-! ## 1. Forms of weight `4k` -/

theorem coeff_sub {w : ℤ} (f g : ModularForm 𝒮ℒ w) (m : ℕ) :
    (qExpansion 1 ⇑(f - g : ModularForm 𝒮ℒ w)).coeff m = (qExpansion 1 f).coeff m - (qExpansion 1 g).coeff m := by
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub]

/-- **Sturm**: two forms of weight `w` with the same coefficients up to `w/12` are equal. -/
theorem eq_of_coeff_le {w : ℤ} (f g : ModularForm 𝒮ℒ w)
    (h : ∀ m ≤ w.toNat / 12, (qExpansion 1 f).coeff m = (qExpansion 1 g).coeff m) : f = g := by
  refine sub_eq_zero.1 (ModularForm.sturm_bound_levelOne ?_)
  have := PowerSeries.nat_le_order (qExpansion 1 ⇑(f - g : ModularForm 𝒮ℒ w)) (w.toNat / 12 + 1) fun i hi => by
    rw [coeff_sub, h i (by omega), sub_self]
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) this

/-- `E₄^k`, of weight `4k`. -/
def e4pow (k : ℕ) : ModularForm 𝒮ℒ (4 * (k : ℤ)) := ModularForm.mcast (by ring) (E₄.pow k)

theorem e4pow_apply (k : ℕ) (z : ℍ) : e4pow k z = E₄ z ^ k := by
  show (E₄.pow k) z = _
  rw [ModularForm.coe_pow]
  rfl

theorem qExpansion_e4pow (k : ℕ) : qExpansion 1 (e4pow k) = qExpansion 1 E₄ ^ k := by
  rw [show (⇑(e4pow k) : ℍ → ℂ) = ⇑(E₄.pow k) from rfl, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/-- `E₄^{k−3} Δ`, of weight `4k`, for `k ≥ 3`. -/
def e4Delta (k : ℕ) (hk : 3 ≤ k) : ModularForm 𝒮ℒ (4 * (k : ℤ)) :=
  ModularForm.mcast (by push_cast [Nat.cast_sub hk]; ring)
    ((e4pow (k - 3)).mul (ModularFormClass.modularForm CuspForm.discriminant))

theorem e4Delta_apply (k : ℕ) (hk : 3 ≤ k) (z : ℍ) : e4Delta k hk z = E₄ z ^ (k - 3) * discriminant z := by
  rw [← e4pow_apply]
  rfl

theorem qExpansion_e4Delta (k : ℕ) (hk : 3 ≤ k) :
    qExpansion 1 (e4Delta k hk) = qExpansion 1 E₄ ^ (k - 3) * qExpansion 1 CuspForm.discriminant := by
  rw [show (⇑(e4Delta k hk) : ℍ → ℂ) = ⇑(e4pow (k - 3)) * ⇑CuspForm.discriminant from rfl,
    ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, qExpansion_e4pow]

/-- The first three coefficients of a product. -/
theorem coeff_mul_three (P Q : PowerSeries ℂ) :
    (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 ∧
      (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 ∧
      (P * Q).coeff 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ]
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ]

/-- The first three coefficients of a power of `1 + a q + b q² + …`. -/
theorem coeff_pow_three (P : PowerSeries ℂ) (h0 : P.coeff 0 = 1) (k : ℕ) :
    (P ^ k).coeff 0 = 1 ∧ (P ^ k).coeff 1 = k * P.coeff 1 ∧
      (P ^ k).coeff 2 = k * P.coeff 2 + k * (k - 1) / 2 * P.coeff 1 ^ 2 := by
  induction k with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    obtain ⟨m0, m1, m2⟩ := coeff_mul_three (P ^ k) P
    rw [pow_succ, m0, m1, m2, i0, i1, i2, h0]
    refine ⟨by ring, by push_cast; ring, by push_cast; ring⟩

theorem E4_zero : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩

theorem E4_two : (qExpansion 1 E₄).coeff 2 = 2160 := by
  have hs : ArithmeticFunction.sigma 3 2 = 9 := by decide
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel, hs]

theorem e4pow_coeff (k : ℕ) : (qExpansion 1 (e4pow k)).coeff 0 = 1 ∧ (qExpansion 1 (e4pow k)).coeff 1 = 240 * k ∧
    (qExpansion 1 (e4pow k)).coeff 2 = 2160 * k + 28800 * k * (k - 1) := by
  obtain ⟨h0, h1, h2⟩ := coeff_pow_three _ E4_zero k
  rw [qExpansion_e4pow, h0, h1, h2, E₄_qExpansion_coeff_one, E4_two]
  exact ⟨rfl, by ring, by ring⟩

theorem e4Delta_coeff (k : ℕ) (hk : 3 ≤ k) : (qExpansion 1 (e4Delta k hk)).coeff 0 = 0 ∧
    (qExpansion 1 (e4Delta k hk)).coeff 1 = 1 ∧
    (qExpansion 1 (e4Delta k hk)).coeff 2 = 240 * ((k : ℂ) - 3) - 24 := by
  obtain ⟨h0, h1, -⟩ := coeff_pow_three _ E4_zero (k - 3)
  have d0 : (qExpansion 1 CuspForm.discriminant).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have d1 : (qExpansion 1 CuspForm.discriminant).coeff 1 = 1 := RH.LeechLock.tau_one
  have d2 : (qExpansion 1 CuspForm.discriminant).coeff 2 = -24 := RH.LeechLock.tau_two
  obtain ⟨m0, m1, m2⟩ := coeff_mul_three (qExpansion 1 E₄ ^ (k - 3)) (qExpansion 1 CuspForm.discriminant)
  rw [qExpansion_e4Delta, m0, m1, m2, h0, h1, d0, d1, d2, E₄_qExpansion_coeff_one, Nat.cast_sub hk]
  refine ⟨by ring, by ring, by push_cast; ring⟩

/-- **Every form of weight `4k` for `SL₂(ℤ)` is `Σ_{j ≤ k/3} c_j E₄^{k−3j} Δ^j`.** -/
theorem weight_four_mul_span (k : ℕ) : ∀ f : ModularForm 𝒮ℒ (4 * (k : ℤ)),
    ∃ c : ℕ → ℂ, ∀ z : ℍ, f z = ∑ j ∈ Finset.range (k / 3 + 1), c j * (E₄ z ^ (k - 3 * j) * discriminant z ^ j) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f
    set a := (qExpansion 1 f).coeff 0 with ha
    have hg0 : (qExpansion 1 ⇑(f - a • e4pow k : ModularForm 𝒮ℒ (4 * (k : ℤ)))).coeff 0 = 0 := by
      rw [coeff_sub, show (⇑(a • e4pow k) : ℍ → ℂ) = a • ⇑(e4pow k) from rfl,
        ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_smul, (e4pow_coeff k).1, smul_eq_mul, mul_one,
        ← ha, sub_self]
    set h := CuspForm.discriminantEquiv (ModularForm.toCuspForm (f - a • e4pow k) hg0) with hh
    have hz : ∀ z : ℍ, f z = a * E₄ z ^ k + discriminant z * h z := by
      intro z
      have h1 := ModularForm.discriminant_mul_discriminantEquiv_apply
        (ModularForm.toCuspForm (f - a • e4pow k) hg0) z
      have h2 : (ModularForm.toCuspForm (f - a • e4pow k) hg0) z = f z - a * e4pow k z := rfl
      rw [h2, e4pow_apply] at h1
      linear_combination -h1
    by_cases hk : k < 3
    · have h0 : h = 0 := rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero (by omega)) h
      refine ⟨fun _ => a, fun z => ?_⟩
      rw [hz, h0, Nat.div_eq_of_lt hk]
      simp
    · obtain ⟨c, hc⟩ := ih (k - 3) (by omega)
        (ModularForm.mcast (by push_cast [Nat.cast_sub (not_lt.1 hk)]; ring) h)
      refine ⟨fun j => Nat.casesOn j a c, fun z => ?_⟩
      have hc' : h z = ∑ j ∈ Finset.range ((k - 3) / 3 + 1),
        c j * (E₄ z ^ (k - 3 - 3 * j) * discriminant z ^ j) := hc z
      rw [hz, hc', show k / 3 + 1 = (k - 3) / 3 + 1 + 1 by omega, Finset.sum_range_succ' _ ((k - 3) / 3 + 1),
        Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k - 3 * (j + 1) = k - 3 - 3 * j by omega, pow_succ]
        ring
      · simp

/-! ## 2. Even unimodular lattices -/

variable {n : ℕ} {L L' : AddSubgroup (Fin n → ℝ)}

/-- **The difference of two theta series of one rank is a cusp form.** -/
theorem latMF_sub_isCuspForm (hL : EvenUni L) (hL' : EvenUni L') {w : ℤ} (hw : (n : ℤ) = 2 * w) :
    ModularForm.IsCuspForm (latMF hL hw - latMF hL' hw) := by
  rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero, coeff_sub, latMF_coeff, latMF_coeff, cnt_zero hL, cnt_zero hL',
    sub_self]

/-- **`Θ_L` is any form of weight `n/2` with the same coefficients up to `n/24`.** -/
theorem latMF_eq_of_coeff (hL : EvenUni L) {w : ℤ} (hw : (n : ℤ) = 2 * w) (g : ModularForm 𝒮ℒ w)
    (h : ∀ m ≤ n / 24, (cnt L m : ℂ) = (qExpansion 1 g).coeff m) : latMF hL hw = g :=
  eq_of_coeff_le _ _ fun m hm => by rw [latMF_coeff, h m (by omega)]

theorem exists_weight (hL : EvenUni L) : ∃ w : ℤ, (n : ℤ) = 2 * w := by
  obtain ⟨k, hk⟩ := rank_dvd hL
  exact ⟨4 * k, by rw [hk]; push_cast; ring⟩

/-- **The counts up to `n/24` decide the theta series and every count**, at every rank. -/
theorem theta_eq_of_counts (hL : EvenUni L) (hL' : EvenUni L') (h : ∀ m ≤ n / 24, cnt L m = cnt L' m) :
    (∀ z : ℍ, Theta L z = Theta L' z) ∧ ∀ m, cnt L m = cnt L' m := by
  obtain ⟨w, hw⟩ := exists_weight hL
  have he := latMF_eq_of_coeff hL hw (latMF hL' hw) fun m hm => by rw [latMF_coeff, h m hm]
  refine ⟨fun z => by rw [← latMF_apply hL hw, he, latMF_apply], fun m => ?_⟩
  have := latMF_coeff hL hw m
  rw [he, latMF_coeff] at this
  exact_mod_cast this.symm

/-- **Extremal lattices of one rank have one theta series**: no vectors in the shells `1, …, n/24`. -/
theorem theta_extremal (hL : EvenUni L) (hL' : EvenUni L') (h : ∀ m, 1 ≤ m → m ≤ n / 24 → cnt L m = 0)
    (h' : ∀ m, 1 ≤ m → m ≤ n / 24 → cnt L' m = 0) :
    (∀ z : ℍ, Theta L z = Theta L' z) ∧ ∀ m, cnt L m = cnt L' m :=
  theta_eq_of_counts hL hL' fun m hm => by
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · rw [cnt_zero hL, cnt_zero hL']
    · rw [h m h1 hm, h' m h1 hm]

/-- **Below rank 24 (weight below 12) the theta series depends only on the rank.** -/
theorem theta_eq_of_lt (hn : n < 24) (hL : EvenUni L) (hL' : EvenUni L') :
    (∀ z : ℍ, Theta L z = Theta L' z) ∧ ∀ m, cnt L m = cnt L' m :=
  theta_extremal hL hL' (fun _ _ _ => by omega) (fun _ _ _ => by omega)

/-- **`Θ_L = E₄^k` at rank `8k`, `k ≤ 2`**, with its coefficients. -/
theorem theta_eq_E4_pow {k : ℕ} (hk : n = 8 * k) (hk2 : k ≤ 2) (hL : EvenUni L) :
    (∀ z : ℍ, Theta L z = E₄ z ^ k) ∧ ∀ m, (cnt L m : ℂ) = (qExpansion 1 E₄ ^ k).coeff m := by
  have hw : (n : ℤ) = 2 * (4 * (k : ℤ)) := by rw [hk]; push_cast; ring
  have he := latMF_eq_of_coeff hL hw (e4pow k) fun m hm => by
    obtain rfl : m = 0 := by omega
    rw [cnt_zero hL, (e4pow_coeff k).1, Nat.cast_one]
  exact ⟨fun z => by rw [← latMF_apply hL hw, he, e4pow_apply],
    fun m => by rw [← latMF_coeff hL hw, he, qExpansion_e4pow]⟩

/-- **At every rank `8k`, `Θ_L = Σ_{j ≤ k/3} c_j E₄^{k−3j} Δ^j`.** -/
theorem theta_polynomial (hL : EvenUni L) : ∃ k : ℕ, n = 8 * k ∧ ∃ c : ℕ → ℂ, ∀ z : ℍ,
    Theta L z = ∑ j ∈ Finset.range (k / 3 + 1), c j * (E₄ z ^ (k - 3 * j) * discriminant z ^ j) := by
  obtain ⟨k, hk⟩ := rank_dvd hL
  have hw : (n : ℤ) = 2 * (4 * (k : ℤ)) := by rw [hk]; push_cast; ring
  obtain ⟨c, hc⟩ := weight_four_mul_span k (latMF hL hw)
  exact ⟨k, hk, c, fun z => by rw [← latMF_apply hL hw, hc]⟩

/-- The form `E₄^k + (N − 240k) E₄^{k−3} Δ`. -/
def oneCusp (k : ℕ) (hk : 3 ≤ k) (N : ℂ) : ModularForm 𝒮ℒ (4 * (k : ℤ)) :=
  e4pow k + (N - 240 * k) • e4Delta k hk

theorem oneCusp_coeff (k : ℕ) (hk : 3 ≤ k) (N : ℂ) (m : ℕ) : (qExpansion 1 (oneCusp k hk N)).coeff m =
    (qExpansion 1 (e4pow k)).coeff m + (N - 240 * k) * (qExpansion 1 (e4Delta k hk)).coeff m := by
  rw [show (⇑(oneCusp k hk N) : ℍ → ℂ) = ⇑(e4pow k) + ⇑((N - 240 * k) • e4Delta k hk) from rfl,
    ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add,
    show (⇑((N - 240 * k) • e4Delta k hk) : ℍ → ℂ) = (N - 240 * k) • ⇑(e4Delta k hk) from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_smul, smul_eq_mul]

theorem latMF_oneCusp {k : ℕ} (hk : n = 8 * k) (h3 : 3 ≤ k) (h5 : k ≤ 5) (hL : EvenUni L)
    (hw : (n : ℤ) = 2 * (4 * (k : ℤ))) : latMF hL hw = oneCusp k h3 (cnt L 1) := by
  refine latMF_eq_of_coeff hL hw _ fun m hm => ?_
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · rw [oneCusp_coeff, (e4pow_coeff k).1, (e4Delta_coeff k h3).1, cnt_zero hL]
    simp
  · rw [oneCusp_coeff, (e4pow_coeff k).2.1, (e4Delta_coeff k h3).2.1]
    ring

/-- **Ranks 24, 32 and 40: `Θ_L = E₄^k + (N − 240k) E₄^{k−3} Δ`**, `N` the number of roots. -/
theorem theta_one_cusp {k : ℕ} (hk : n = 8 * k) (h3 : 3 ≤ k) (h5 : k ≤ 5) (hL : EvenUni L) (z : ℍ) :
    Theta L z = E₄ z ^ k + ((cnt L 1 : ℂ) - 240 * k) * (E₄ z ^ (k - 3) * discriminant z) := by
  have hw : (n : ℤ) = 2 * (4 * (k : ℤ)) := by rw [hk]; push_cast; ring
  rw [← latMF_apply hL hw, latMF_oneCusp hk h3 h5 hL hw, ← e4pow_apply, ← e4Delta_apply k h3]
  rfl

/-- **Ranks 24, 32 and 40: `Θ_L − Θ_L' = (N − N') E₄^{k−3} Δ`.** -/
theorem theta_sub_one_cusp {k : ℕ} (hk : n = 8 * k) (h3 : 3 ≤ k) (h5 : k ≤ 5) (hL : EvenUni L) (hL' : EvenUni L')
    (z : ℍ) : Theta L z - Theta L' z = ((cnt L 1 : ℂ) - cnt L' 1) * (E₄ z ^ (k - 3) * discriminant z) := by
  rw [theta_one_cusp hk h3 h5 hL, theta_one_cusp hk h3 h5 hL']
  ring

/-- **Ranks 24, 32 and 40: the second shell from the roots.** -/
theorem second_shell {k : ℕ} (hk : n = 8 * k) (h3 : 3 ≤ k) (h5 : k ≤ 5) (hL : EvenUni L) :
    (cnt L 2 : ℤ) = 2160 * k + 28800 * k * (k - 1) + ((cnt L 1 : ℤ) - 240 * k) * (240 * ((k : ℤ) - 3) - 24) := by
  have hw : (n : ℤ) = 2 * (4 * (k : ℤ)) := by rw [hk]; push_cast; ring
  have h := latMF_coeff hL hw 2
  rw [latMF_oneCusp hk h3 h5 hL hw, oneCusp_coeff, (e4pow_coeff k).2.2, (e4Delta_coeff k h3).2.2] at h
  exact_mod_cast h.symm

end RH.ThetaEveryRank

#print axioms RH.ThetaEveryRank.coeff_sub
#print axioms RH.ThetaEveryRank.eq_of_coeff_le
#print axioms RH.ThetaEveryRank.e4pow_apply
#print axioms RH.ThetaEveryRank.qExpansion_e4pow
#print axioms RH.ThetaEveryRank.e4Delta_apply
#print axioms RH.ThetaEveryRank.qExpansion_e4Delta
#print axioms RH.ThetaEveryRank.coeff_mul_three
#print axioms RH.ThetaEveryRank.coeff_pow_three
#print axioms RH.ThetaEveryRank.E4_zero
#print axioms RH.ThetaEveryRank.E4_two
#print axioms RH.ThetaEveryRank.e4pow_coeff
#print axioms RH.ThetaEveryRank.e4Delta_coeff
#print axioms RH.ThetaEveryRank.weight_four_mul_span
#print axioms RH.ThetaEveryRank.latMF_sub_isCuspForm
#print axioms RH.ThetaEveryRank.latMF_eq_of_coeff
#print axioms RH.ThetaEveryRank.exists_weight
#print axioms RH.ThetaEveryRank.theta_eq_of_counts
#print axioms RH.ThetaEveryRank.theta_extremal
#print axioms RH.ThetaEveryRank.theta_eq_of_lt
#print axioms RH.ThetaEveryRank.theta_eq_E4_pow
#print axioms RH.ThetaEveryRank.theta_polynomial
#print axioms RH.ThetaEveryRank.oneCusp_coeff
#print axioms RH.ThetaEveryRank.latMF_oneCusp
#print axioms RH.ThetaEveryRank.theta_one_cusp
#print axioms RH.ThetaEveryRank.theta_sub_one_cusp
#print axioms RH.ThetaEveryRank.second_shell
