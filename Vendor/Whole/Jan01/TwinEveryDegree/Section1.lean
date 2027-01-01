import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.Section1Expand
import Vendor.Whole.Jan01.TwinEveryDegree.Short
import Vendor.Whole.Jan01.TwinEveryDegree.MainTerm

/-!
# Section 1: Theorem 1 from the short and long divisors

Lichtman, pp. 1–2: "For `j ≤ J` and `(C, h) = 1`, dropping `(B, h) = 1` in (1) adds only prime powers … so the added weight is at
most `Σ_{P ∣ h} deg P < n`. For `j ≤ J`, take `C` with `μ(C) ≠ 0` and `(C, h) = 1` … from Proposition 1 with `g = C` and
`a = h mod C`, `Σ_B Λ(h + CB) = qⁿ/φ(C) + O_q(q^{(1−δ)(n−j)})` (2) … Proposition 2 handles `j > J`. Thus
`S_n(h) + O_q(n² q^{n−δ(n−J)} + n⁴ q^{(1−c₁)n}) = −qⁿ Σ_{j ≤ J} j Σ_{C ∈ M_j, (C,h)=1} μ(C)/φ(C)` (3) … Substituting [the main
term], we obtain, uniformly in `h`, `S_n(h) = 𝔖_q(h) qⁿ + O_q(q^{(1−c)n})`, choosing `0 < c < min(101/400, 49δ/100, c₁)`."

* **`progSum_eq`**: `Σ_{B ∈ M_{n−j}} Λ(h + CB) = Σ_{G ∈ M_n, G ≡ h (C)} Λ(G)`.
* **`sum_not_coprime_B_le`**: dropping `(B, h) = 1` adds at most `n · ω(h) ≤ n²`.
* **`ySum_sub_le`**: for `1 ≤ j ≤ J`, `|Y_j − qⁿ a_j(h)| ≤ q^j (C₀ q^{(1−δ)(n−j)} + n²)` from `ShortDivisors`.
* **`pow_four_le`**: `n⁴ ≤ K q^{cn}`.
* **`twinCount_of_parts`**: `ShortDivisors F → LongDivisors F → MainTermBound F → TwinCountEveryDegree F`.
* **`twinCount_of`**: `ClassComparison F → ShortComplete F → TwinCountEveryDegree F`: Theorem 1 from (I) and (II).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `Σ_{B ∈ M_{n−j}} Λ(h + CB)` is the progression sum `Σ_{G ≡ h (C)} Λ(G)`. -/
theorem progSum_eq {n j : ℕ} (hjn : j ≤ n) {C h : F[X]} (hC : C.Monic) (hCj : C.natDegree = j)
    (hdeg : h.natDegree < n) :
    (progSum F n C h : ℝ) = ∑ b : Fin (n - j) → F, (polyLambda (h + C * monicOf (n - j) b) : ℝ) := by
  classical
  rw [sum_affine hjn hC hCj hdeg (fun G => (polyLambda G : ℝ))]
  unfold progSum
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hd : C ∣ monicOf n c - h
  · rw [if_pos ((modByMonic_eq_iff_dvd_sub hC).2 hd), if_pos hd]
  · rw [if_neg (fun he => hd ((modByMonic_eq_iff_dvd_sub hC).1 he)), if_neg hd]

open Classical in
/-- **Dropping `(B, h) = 1` costs at most `n²`.** -/
theorem sum_not_coprime_B_le {n j : ℕ} (hjn : j ≤ n) {C h : F[X]} (hC : C.Monic) (hCj : C.natDegree = j)
    (hh : h ≠ 0) (hdeg : h.natDegree < n) (hCh : IsCoprime C h) :
    ∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then 0 else
      (polyLambda (h + C * monicOf (n - j) b) : ℝ)) ≤ n * n := by
  have e := sum_affine hjn hC hCj hdeg (fun G => if IsCoprime G h then 0 else (polyLambda G : ℝ))
  have hiff : ∀ b : Fin (n - j) → F,
      IsCoprime (h + C * monicOf (n - j) b) h ↔ IsCoprime (monicOf (n - j) b) h := by
    intro b
    rw [show h + C * monicOf (n - j) b = C * monicOf (n - j) b + h * 1 by ring,
      IsCoprime.add_mul_left_left_iff, IsCoprime.mul_left_iff]
    exact ⟨fun h' => h'.2, fun h' => ⟨hCh, h'⟩⟩
  have hω : ((primeDivisors h).card : ℝ) ≤ n := by
    exact_mod_cast (card_primeDivisors_le_natDegree hh).trans hdeg.le
  calc _ = ∑ b : Fin (n - j) → F, (if IsCoprime (h + C * monicOf (n - j) b) h then 0 else
        (polyLambda (h + C * monicOf (n - j) b) : ℝ)) :=
        Finset.sum_congr rfl fun b _ => by
          by_cases hB : IsCoprime (monicOf (n - j) b) h <;> simp [hB, hiff b]
    _ = _ := e
    _ ≤ ∑ c : Fin n → F, (if IsCoprime (monicOf n c) h then 0 else (polyLambda (monicOf n c) : ℝ)) :=
        Finset.sum_le_sum fun c _ => by split_ifs <;> simp
    _ ≤ n * (primeDivisors h).card := sum_lambda_not_coprime_le n hh
    _ ≤ n * n := mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg _)

/-- **The short terms** (2): `|Y_j − qⁿ a_j(h)| ≤ q^j (C₀ q^{(1−δ)(n−j)} + n²)` for `1 ≤ j ≤ J`. -/
theorem ySum_sub_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hSD : ∀ (n : ℕ) (g a : F[X]), g.Monic → Squarefree g → 1 ≤ g.natDegree → g.natDegree ≤ 101 * n / 200 →
      IsCoprime a g → |(progSum F n g a : ℝ) - (Fintype.card F : ℝ) ^ n / polyTotient g| ≤
        C₀ * (Fintype.card F : ℝ) ^ ((1 - deltaQ F) * ((n - g.natDegree : ℕ) : ℝ)))
    {n j : ℕ} {h : F[X]} (hh : h ≠ 0) (hdeg : h.natDegree < n) (hj1 : 1 ≤ j) (hjJ : j ≤ 101 * n / 200) :
    |ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h| ≤
      (Fintype.card F : ℝ) ^ j * (C₀ * (Fintype.card F : ℝ) ^ ((1 - deltaQ F) * ((n - j : ℕ) : ℝ)) + n * n) := by
  classical
  have hjn : j ≤ n := by omega
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hbd0 : 0 ≤ C₀ * (Fintype.card F : ℝ) ^ ((1 - deltaQ F) * ((n - j : ℕ) : ℝ)) + n * n :=
    add_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hq0.le _)) (by positivity)
  have e : ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h =
      ∑ c : Fin j → F, (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        ((∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then
          (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0)) -
          (Fintype.card F : ℝ) ^ n / polyTotient (monicOf j c)) := by
    unfold ySum aSum
    rw [mul_sum, ← sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [e]
  calc _ ≤ ∑ c : Fin j → F, |(if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        ((∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then
          (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0)) -
          (Fintype.card F : ℝ) ^ n / polyTotient (monicOf j c))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin j → F, (C₀ * (Fintype.card F : ℝ) ^ ((1 - deltaQ F) * ((n - j : ℕ) : ℝ)) + n * n) := by
        refine Finset.sum_le_sum fun c _ => ?_
        obtain ⟨hCm, hCd⟩ := monicOf_monic_natDegree j c
        by_cases hcop : IsCoprime (monicOf j c) h
        swap
        · rw [if_neg hcop, zero_mul, abs_zero]; exact hbd0
        rw [if_pos hcop, abs_mul]
        by_cases hsq : Squarefree (monicOf j c)
        swap
        · rw [RH.TwinPrime.polyMoebius_of_not_squarefree hsq]; simp only [Int.cast_zero, abs_zero, zero_mul]
          exact hbd0
        have hprog := hSD n (monicOf j c) h hCm hsq (by rw [hCd]; exact hj1) (by rw [hCd]; exact hjJ) hcop.symm
        rw [hCd] at hprog
        have hP := progSum_eq hjn hCm hCd hdeg
        have hbad := sum_not_coprime_B_le hjn hCm hCd hh hdeg hcop
        have hsplit : (∑ b : Fin (n - j) → F, (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ)) =
            (∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then
              (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0)) +
            ∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then 0 else
              (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ)) := by
          rw [← sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        have hbad0 : 0 ≤ ∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then 0 else
            (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ)) :=
          Finset.sum_nonneg fun b _ => by split_ifs <;> simp
        have hZ : |(∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then
            (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0)) -
            (Fintype.card F : ℝ) ^ n / polyTotient (monicOf j c)| ≤
            C₀ * (Fintype.card F : ℝ) ^ ((1 - deltaQ F) * ((n - j : ℕ) : ℝ)) + n * n := by
          rw [abs_le] at hprog ⊢
          constructor <;> linarith [hprog.1, hprog.2]
        calc _ ≤ 1 * (C₀ * (Fintype.card F : ℝ) ^ ((1 - deltaQ F) * ((n - j : ℕ) : ℝ)) + n * n) :=
              mul_le_mul (abs_polyMoebius_le _) hZ (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- `n⁴ ≤ K q^{cn}` for `q > 1`, `c > 0`. -/
theorem pow_four_le {q c : ℝ} (hq : 1 < q) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, (n : ℝ) ^ 4 ≤ K * q ^ (c * n) := by
  have hlq : 0 < Real.log q := Real.log_pos hq
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = c * Real.log q / 4 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  refine ⟨(β⁻¹) ^ 4, by positivity, fun n => ?_⟩
  have h1 : β * n ≤ Real.exp (β * n) := by linarith [Real.add_one_le_exp (β * n)]
  have h2 : (β * n) ^ 4 ≤ Real.exp (β * n) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have h3 : Real.exp (β * n) ^ 4 = q ^ (c * n) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith), hβ]
    congr 1; push_cast; ring
  have h4 : (n : ℝ) ^ 4 = (β⁻¹) ^ 4 * (β * n) ^ 4 := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hβ0.ne', one_pow, one_mul]
  rw [h4, ← h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Section 1**: Theorem 1 from the short divisors, the long divisors and the main term. -/
theorem twinCount_of_parts (hSD : ShortDivisors F) (hLD : LongDivisors F) (hMT : MainTermBound F) :
    TwinCountEveryDegree F := by
  intro hF hq
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨C₀', hC₀'⟩ := hSD hF hq
  obtain ⟨c₁, hc₁, CL', hL⟩ := hLD hF hq
  obtain ⟨CM', hM⟩ := hMT (1 / 400) (by norm_num)
  have hp0 : (0 : ℝ) < ringChar F := by exact_mod_cast (ringChar_prime (F := F)).pos
  have hs : 0 < Real.sqrt (Fintype.card F) := Real.sqrt_pos.2 hq0
  have hδ0 : 0 < deltaQ F := by
    unfold deltaQ
    refine mul_pos (by norm_num) (Real.logb_pos hq1 ?_)
    rw [one_lt_div (by positivity)]
    have h0 : 0 ≤ 600 * Real.exp 1 * (ringChar F : ℝ) := by positivity
    calc 600 * Real.exp 1 * (ringChar F : ℝ) = Real.sqrt ((600 * Real.exp 1 * ringChar F) ^ 2) :=
          (Real.sqrt_sq h0).symm
      _ < Real.sqrt (Fintype.card F) := Real.sqrt_lt_sqrt (sq_nonneg _) hq
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = deltaQ F := ⟨_, rfl⟩
  rw [← hδ] at hδ0
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min (min (1 / 4) (99 * δ / 200)) (min (99 / 200) c₁) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by
    rw [hc']; exact lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by norm_num) hc₁)
  have hc'a : c' ≤ 1 / 4 := by rw [hc']; exact (min_le_left _ _).trans (min_le_left _ _)
  have hc'b : c' ≤ 99 * δ / 200 := by rw [hc']; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc'c : c' ≤ 99 / 200 := by rw [hc']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc'd : c' ≤ c₁ := by rw [hc']; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K4, hK4, hK4n⟩ := pow_four_le hq1 (half_pos hc'0)
  have hC0 : 0 ≤ max C₀' 0 := le_max_right _ _
  have hCL : 0 ≤ max CL' 0 := le_max_right _ _
  have hCM : 0 ≤ max CM' 0 := le_max_right _ _
  have hA0 : 0 ≤ max CM' 0 * Fintype.card F + max C₀' 0 + 1 + max CL' 0 := by
    have := mul_nonneg hCM hq0.le; linarith
  refine ⟨c' / 2, half_pos hc'0, (max CM' 0 * Fintype.card F + max C₀' 0 + 1 + max CL' 0) * K4,
    fun n h hh hdeg => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hsplit := twinSum_split hh hdeg
  obtain ⟨J, hJ⟩ : ∃ J, J = 101 * n / 200 := ⟨_, rfl⟩
  rw [← hJ] at hsplit
  have hJn : J ≤ n := by omega
  have hJr : (J : ℝ) ≤ 101 * n / 200 := by
    have h1 : J * 200 ≤ 101 * n := by rw [hJ]; exact Nat.div_mul_le_self (101 * n) 200
    have : (J : ℝ) * 200 ≤ 101 * n := by exact_mod_cast h1
    linarith
  have hJr' : 101 * (n : ℝ) / 200 - 1 ≤ J := by
    have h1 : 101 * n < 200 * (J + 1) := by omega
    have : (101 * n : ℝ) < 200 * ((J : ℝ) + 1) := by exact_mod_cast h1
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ j ∈ Icc 1 J, (j : ℝ) * aSum F j h := ⟨_, rfl⟩
  have hdiff : ∑ j ∈ Icc 1 J, (j : ℝ) * (ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h) =
      ∑ j ∈ Icc 1 J, (j : ℝ) * ySum n h j - (Fintype.card F : ℝ) ^ n * T := by
    rw [hT, mul_sum, ← sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmain : (twinSum F n h : ℝ) - singSeries F h * (Fintype.card F : ℝ) ^ n =
      -(∑ j ∈ Icc 1 J, (j : ℝ) * (ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h)) -
        (Fintype.card F : ℝ) ^ n * (T + singSeries F h) - longSum F n h := by
    rw [hsplit, hdiff]; ring
  have hqpos : ∀ x : ℝ, 0 ≤ (Fintype.card F : ℝ) ^ x := fun x => Real.rpow_nonneg hq0.le x
  have hQ := hqpos ((1 - c') * n)
  -- the main term
  have hb1 : (Fintype.card F : ℝ) ^ n * |T + singSeries F h| ≤
      max CM' 0 * Fintype.card F * (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
    have h1 := hM n J h hh hdeg hJn
    rw [← hT] at h1
    have h2 : |T + singSeries F h| ≤ max CM' 0 * (Fintype.card F : ℝ) ^ ((1 / 400 : ℝ) * n - (J : ℝ) / 2) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hqpos _))
    have hcn : c' * n ≤ 1 / 4 * n := mul_le_mul_of_nonneg_right hc'a hn0
    have hexp : (n : ℝ) + ((1 / 400 : ℝ) * n - (J : ℝ) / 2) ≤ 1 + (1 - c') * n := by linarith
    calc (Fintype.card F : ℝ) ^ n * |T + singSeries F h|
        ≤ (Fintype.card F : ℝ) ^ n * (max CM' 0 * (Fintype.card F : ℝ) ^ ((1 / 400 : ℝ) * n - (J : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = max CM' 0 * (Fintype.card F : ℝ) ^ ((n : ℝ) + ((1 / 400 : ℝ) * n - (J : ℝ) / 2)) := by
          rw [Real.rpow_add hq0, Real.rpow_natCast]; ring
      _ ≤ max CM' 0 * (Fintype.card F : ℝ) ^ ((1 : ℝ) + (1 - c') * n) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le hexp) hCM
      _ = _ := by rw [Real.rpow_add hq0, Real.rpow_one]; ring
  -- the short divisors
  have hb2 : |∑ j ∈ Icc 1 J, (j : ℝ) * (ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h)| ≤
      (max C₀' 0 + 1) * (n : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
    have hterm : ∀ j ∈ Icc 1 J, |(j : ℝ) * (ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h)| ≤
        (n : ℝ) * ((max C₀' 0 + 1) * (n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 - c') * n)) := by
      intro j hj
      obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.1 hj
      have hjn : j ≤ n := hjJ.trans hJn
      have hy := ySum_sub_le hC0 (fun n g a h1 h2 h3 h4 h5 =>
        (hC₀' n g a h1 h2 h3 h4 h5).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hqpos _)))
        hh hdeg hj1 (hJ ▸ hjJ)
      rw [← hδ] at hy
      have hjr : (j : ℝ) ≤ n := by exact_mod_cast hjn
      have hjJr : (j : ℝ) ≤ J := by exact_mod_cast hjJ
      have e1 : (Fintype.card F : ℝ) ^ j * (Fintype.card F : ℝ) ^ ((1 - δ) * ((n - j : ℕ) : ℝ)) =
          (Fintype.card F : ℝ) ^ ((1 - δ) * n + δ * j) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hq0, Nat.cast_sub hjn]; congr 1; ring
      have e2 : (Fintype.card F : ℝ) ^ ((1 - δ) * n + δ * j) ≤ (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
        apply Real.rpow_le_rpow_of_exponent_le hq1.le
        have a1 : δ * (99 * n / 200) ≤ δ * (n - j) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
        have a2 : c' * n ≤ 99 * δ / 200 * n := mul_le_mul_of_nonneg_right hc'b hn0
        linarith
      have e3 : (Fintype.card F : ℝ) ^ j ≤ (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hq1.le
        have a2 : c' * n ≤ 99 / 200 * n := mul_le_mul_of_nonneg_right hc'c hn0
        linarith
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
      have hy' : |ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h| ≤
          (max C₀' 0 + 1) * (n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
        refine hy.trans ?_
        calc (Fintype.card F : ℝ) ^ j * (max C₀' 0 * (Fintype.card F : ℝ) ^ ((1 - δ) * ((n - j : ℕ) : ℝ)) + n * n)
            = max C₀' 0 * ((Fintype.card F : ℝ) ^ j * (Fintype.card F : ℝ) ^ ((1 - δ) * ((n - j : ℕ) : ℝ))) +
                (n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ j := by ring
          _ ≤ max C₀' 0 * ((n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 - c') * n)) +
                (n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
              rw [e1]
              refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC0) (mul_le_mul_of_nonneg_left e3 (by positivity))
              calc (Fintype.card F : ℝ) ^ ((1 - δ) * n + δ * j) ≤ 1 * (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
                    rw [one_mul]; exact e2
                _ ≤ _ := mul_le_mul_of_nonneg_right hn2 hQ
          _ = _ := by ring
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      have hB0 : 0 ≤ (max C₀' 0 + 1) * (n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 - c') * n) :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) hQ
      exact mul_le_mul hjr hy' (abs_nonneg _) hn0
    have hB0 : 0 ≤ (n : ℝ) * ((max C₀' 0 + 1) * (n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 - c') * n)) :=
      mul_nonneg hn0 (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hQ)
    calc _ ≤ ∑ j ∈ Icc 1 J, |(j : ℝ) * (ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Icc 1 J, (n : ℝ) * ((max C₀' 0 + 1) * (n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 - c') * n)) :=
          sum_le_sum hterm
      _ ≤ (n : ℝ) * ((n : ℝ) * ((max C₀' 0 + 1) * (n : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 - c') * n))) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hB0
          exact_mod_cast (show J + 1 - 1 ≤ n by omega)
      _ = _ := by ring
  -- the long divisors
  have hb3 : |longSum F n h| ≤ max CL' 0 * (n : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
    refine (hL n h hh hdeg).trans ?_
    have hexp : (1 - c₁) * (n : ℝ) ≤ (1 - c') * n := mul_le_mul_of_nonneg_right (by linarith) hn0
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le hq1.le hexp) (hqpos _) (mul_nonneg hCL (by positivity))
  -- combine
  have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn
  have habs := abs_sub (-(∑ j ∈ Icc 1 J, (j : ℝ) * (ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h)) -
    (Fintype.card F : ℝ) ^ n * (T + singSeries F h)) (longSum F n h)
  have habs2 := abs_sub (-(∑ j ∈ Icc 1 J, (j : ℝ) * (ySum n h j - (Fintype.card F : ℝ) ^ n * aSum F j h)))
    ((Fintype.card F : ℝ) ^ n * (T + singSeries F h))
  rw [abs_neg] at habs2
  have hqn : |(Fintype.card F : ℝ) ^ n * (T + singSeries F h)| =
      (Fintype.card F : ℝ) ^ n * |T + singSeries F h| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have hb1' : max CM' 0 * Fintype.card F * (Fintype.card F : ℝ) ^ ((1 - c') * n) ≤
      max CM' 0 * Fintype.card F * (n : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
    have h0 : 0 ≤ max CM' 0 * Fintype.card F * (Fintype.card F : ℝ) ^ ((1 - c') * n) :=
      mul_nonneg (mul_nonneg hCM hq0.le) hQ
    calc _ = (max CM' 0 * Fintype.card F * (Fintype.card F : ℝ) ^ ((1 - c') * n)) * 1 := by ring
      _ ≤ (max CM' 0 * Fintype.card F * (Fintype.card F : ℝ) ^ ((1 - c') * n)) * (n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left hn4 h0
      _ = _ := by ring
  have htot : |(twinSum F n h : ℝ) - singSeries F h * (Fintype.card F : ℝ) ^ n| ≤
      (max CM' 0 * Fintype.card F + max C₀' 0 + 1 + max CL' 0) * (n : ℝ) ^ 4 *
        (Fintype.card F : ℝ) ^ ((1 - c') * n) := by
    rw [hmain]
    have e : (max CM' 0 * Fintype.card F + max C₀' 0 + 1 + max CL' 0) * (n : ℝ) ^ 4 *
        (Fintype.card F : ℝ) ^ ((1 - c') * n) =
        max CM' 0 * Fintype.card F * (n : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - c') * n) +
        (max C₀' 0 + 1) * (n : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - c') * n) +
        max CL' 0 * (n : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - c') * n) := by ring
    rw [e]
    linarith
  calc _ ≤ (max CM' 0 * Fintype.card F + max C₀' 0 + 1 + max CL' 0) * (n : ℝ) ^ 4 *
        (Fintype.card F : ℝ) ^ ((1 - c') * n) := htot
    _ ≤ (max CM' 0 * Fintype.card F + max C₀' 0 + 1 + max CL' 0) * (K4 * (Fintype.card F : ℝ) ^ (c' / 2 * n)) *
        (Fintype.card F : ℝ) ^ ((1 - c') * n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK4n n) hA0) hQ
    _ = (max CM' 0 * Fintype.card F + max C₀' 0 + 1 + max CL' 0) * K4 *
        (Fintype.card F : ℝ) ^ ((1 - c' / 2) * n) := by
        rw [mul_assoc (max CM' 0 * Fintype.card F + max C₀' 0 + 1 + max CL' 0), mul_assoc K4,
          ← Real.rpow_add hq0, ← mul_assoc]
        congr 2; ring

/-- **Theorem 1 from the two cohomological inputs**: `(I) → (II) → TwinCountEveryDegree F`. -/
theorem twinCount_of (hI : ClassComparison F) (hII : ShortComplete F) : TwinCountEveryDegree F :=
  twinCount_of_parts (shortDivisors_of hI) (longDivisors_of_shortComplete hII) mainTermBound

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.ySum_sub_le
#print axioms RH.TwinEveryDegree.twinCount_of_parts
#print axioms RH.TwinEveryDegree.twinCount_of
