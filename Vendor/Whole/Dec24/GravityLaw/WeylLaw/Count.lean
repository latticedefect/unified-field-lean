import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Lower

/-!
# Counting the modes of the grid

* `quad1_le`, `le_quad0`: the pairs of positive integers with `m² + n² < ρ` number at most `πρ/4`, the area of the quarter
  disc, and the pairs of nonnegative integers at least that; `quad0_le`: the two numbers differ by at most `2(√ρ + 1)`.
* `up_main`, `lo_main`: the sums of `1/j²` over the covering squares and of `1/(j + 1)²` over the squares inside the table
  are within `5/M` and `2/M + M/(J + 1)` of the area `π/6` of the tile.
* `upCount_le`, `le_loCount`: explicit bounds for the two numbers of modes, with main term `Λ/(4π) · π/6`.

On the proof path: the arithmetic of Weyl's law on the tile (`RH.GravityLaw.WeylLaw.weyl_remainder`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set

open scoped ENNReal Real

/-! ## 1. The quarter disc -/

theorem int_quarter {R : ℝ} (hR : 0 < R) : ∫ x in (0 : ℝ)..R, √(R ^ 2 - x ^ 2) = π / 4 * R ^ 2 := by
  have hc : Continuous fun x : ℝ => √(1 - x ^ 2) := by fun_prop
  have h1 := integral_sqrt_one_sub_sq
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _)] at h1
  have h2 : ∫ x in (-1 : ℝ)..0, √(1 - x ^ 2) = ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) fun x : ℝ => √(1 - x ^ 2)
    simp only [neg_sq, neg_zero] at this
    exact this.symm
  rw [h2] at h1
  have h3 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun x : ℝ => √(R ^ 2 - x ^ 2)) hR.ne'
  have h4 : ∀ x : ℝ, √(R ^ 2 - (R * x) ^ 2) = R * √(1 - x ^ 2) := fun x => by
    rw [show R ^ 2 - (R * x) ^ 2 = R ^ 2 * (1 - x ^ 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
  simp only [h4, mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_const_mul] at h3
  have h5 : ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = π / 4 := by linarith
  rw [h5] at h3
  field_simp at h3 ⊢
  linarith

/-- The open quarter disc. -/
def qd (ρ : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < ρ}

theorem volume_qd {ρ : ℝ} (hρ : 0 < ρ) : volume (qd ρ) = ENNReal.ofReal (π / 4 * ρ) := by
  have hR := Real.sqrt_pos.2 hρ
  have hs := Real.sq_sqrt hρ.le
  have e : qd ρ = regionBetween (fun _ => 0) (fun x => √(ρ - x ^ 2)) (Ioo 0 √ρ) := by
    ext ⟨x, y⟩
    simp only [qd, mem_ofPred_eq, regionBetween, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, (Real.lt_sqrt h1.le).2 (by nlinarith)⟩, h2, (Real.lt_sqrt h2.le).2 (by linarith)⟩
    · rintro ⟨⟨h1, _⟩, h2, h3⟩
      exact ⟨h1, h2, by linarith [(Real.lt_sqrt h2.le).1 h3]⟩
  have hc : Continuous fun x : ℝ => √(ρ - x ^ 2) := by fun_prop
  rw [e, Measure.volume_eq_prod, volume_regionBetween_eq_integral
    (integrableOn_const (by simp)) ((hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    fun x _ => Real.sqrt_nonneg _]
  congr 1
  simp only [Pi.sub_apply, sub_zero]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have := int_quarter hR
  rw [hs] at this
  exact this

/-- The unit square at `(m, n)`. -/
def usq (q : ℕ × ℕ) : Set (ℝ × ℝ) := Ico (q.1 : ℝ) (q.1 + 1) ×ˢ Ico (q.2 : ℝ) (q.2 + 1)

theorem volume_usq (q : ℕ × ℕ) : volume (usq q) = 1 := by
  rw [usq, Measure.volume_eq_prod, Measure.prod_prod]; simp

theorem mem_usq {q : ℕ × ℕ} {p : ℝ × ℝ} (hp : p ∈ usq q) : q = (⌊p.1⌋₊, ⌊p.2⌋₊) := by
  have h1 : (0 : ℝ) ≤ p.1 := le_trans (Nat.cast_nonneg _) hp.1.1
  have h2 : (0 : ℝ) ≤ p.2 := le_trans (Nat.cast_nonneg _) hp.2.1
  exact Prod.ext ((Nat.floor_eq_iff h1).2 hp.1).symm ((Nat.floor_eq_iff h2).2 hp.2).symm

theorem measurableSet_usq (q : ℕ × ℕ) : MeasurableSet (usq q) := measurableSet_Ico.prod measurableSet_Ico

theorem quad1_le {ρ : ℝ} (hρ : 0 < ρ) : ((quad1 ρ).card : ℝ) ≤ π / 4 * ρ := by
  let U : ℕ × ℕ → Set (ℝ × ℝ) := fun q => Ioo (q.1 : ℝ) (q.1 + 1) ×ˢ Ioo (q.2 : ℝ) (q.2 + 1)
  have hU : ∀ q, volume (U q) = 1 := fun q => by
    simp only [U]; rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hsub : (⋃ q ∈ quad1 ρ, U q) ⊆ qd ρ := by
    refine iUnion₂_subset fun q hq p hp => ?_
    have h := mem_quad1.1 hq
    push_cast at h
    have h1 : (0 : ℝ) < p.1 := lt_of_le_of_lt (Nat.cast_nonneg _) hp.1.1
    have h2 : (0 : ℝ) < p.2 := lt_of_le_of_lt (Nat.cast_nonneg _) hp.2.1
    have h3 := pow_le_pow_left₀ h1.le hp.1.2.le 2
    have h4 := pow_le_pow_left₀ h2.le hp.2.2.le 2
    exact ⟨h1, h2, by linarith⟩
  have hdis : ((quad1 ρ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint U := by
    refine fun q _ q' _ hne => Set.disjoint_left.2 fun p hp hp' => hne ?_
    have hs : ∀ q, U q ⊆ usq q := fun q => prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self
    rw [mem_usq (hs _ hp), mem_usq (hs _ hp')]
  have hsum : volume (⋃ q ∈ quad1 ρ, U q) = ∑ q ∈ quad1 ρ, volume (U q) :=
    measure_biUnion_finset hdis fun q _ => measurableSet_Ioo.prod measurableSet_Ioo
  have hm := measure_mono (μ := volume) hsub
  rw [hsum, volume_qd hρ, Finset.sum_congr rfl fun q _ => hU q, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hm
  exact hm

theorem le_quad0 {ρ : ℝ} (hρ : 0 < ρ) : π / 4 * ρ ≤ (quad0 ρ).card := by
  have hsub : qd ρ ⊆ ⋃ q ∈ quad0 ρ, usq q := by
    rintro p ⟨h1, h2, h3⟩
    have f1 := Nat.floor_le h1.le
    have f2 := Nat.floor_le h2.le
    refine mem_iUnion₂.2 ⟨(⌊p.1⌋₊, ⌊p.2⌋₊), mem_quad0.2 ?_, ⟨f1, Nat.lt_floor_add_one _⟩, f2, Nat.lt_floor_add_one _⟩
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) f1 2
    have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) f2 2
    linarith
  have hm := (measure_mono (μ := volume) hsub).trans (measure_biUnion_finset_le _ _)
  simp only [volume_usq, Finset.sum_const, nsmul_eq_mul, mul_one, volume_qd hρ] at hm
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hm
  exact hm

theorem quad0_le (ρ : ℝ) : ((quad0 ρ).card : ℝ) ≤ (quad1 ρ).card + 2 * (√ρ + 1) := by
  classical
  let k := ⌈√ρ⌉₊
  have hsub : quad0 ρ ⊆ (quad1 ρ).image (fun q => (q.1 + 1, q.2 + 1)) ∪
      ((Finset.range k).image (fun m => (m, 0)) ∪ (Finset.range k).image fun n => (0, n)) := by
    rintro ⟨m, n⟩ hq
    have h := mem_quad0.1 hq
    simp only at h
    have hk : ∀ {x y : ℕ}, (x : ℝ) ^ 2 + (y : ℝ) ^ 2 < ρ → x < k := fun {x y} hxy => by
      refine Nat.lt_ceil.2 ((Real.lt_sqrt (Nat.cast_nonneg _)).2 ?_)
      nlinarith [sq_nonneg (y : ℝ)]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inr (Or.inl ⟨m, hk h, rfl, hn.symm⟩)
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exact Or.inr (Or.inr ⟨n, hk (x := n) (y := m) (by linarith), hm.symm, rfl⟩)
    · refine Or.inl ⟨(m - 1, n - 1), mem_quad1.2 ?_, Nat.sub_add_cancel hm, Nat.sub_add_cancel hn⟩
      simp only [Nat.sub_add_cancel hm, Nat.sub_add_cancel hn]; exact h
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add Finset.card_image_le ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))))
  rw [Finset.card_range] at h1
  have h2 : (k : ℝ) ≤ √ρ + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have h3 : ((quad0 ρ).card : ℝ) ≤ (quad1 ρ).card + (k + k) := by exact_mod_cast h1
  linarith

/-! ## 2. The columns -/

/-- `√(4M² − x²)`, the height of the unit circle over `x/(2M)` in units of `1/(2M)`. -/
noncomputable def hgt (M : ℕ) (x : ℝ) : ℝ := √(4 * M ^ 2 - x ^ 2)

theorem hgt_ge {M : ℕ} (hM : 0 < M) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ M) : 1.73 * M ≤ hgt M x := by
  refine Real.le_sqrt_of_sq_le ?_
  have : x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 hx 2
  nlinarith [sq_nonneg (M : ℝ)]

theorem hgt_sq {M : ℕ} {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ M) : hgt M x ^ 2 = 4 * M ^ 2 - x ^ 2 := by
  refine Real.sq_sqrt ?_
  have : x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 hx 2
  nlinarith [sq_nonneg (M : ℝ)]

theorem mono_inv_hgt {M : ℕ} (hM : 0 < M) : MonotoneOn (fun x => 1 / hgt M x) (Icc (0 : ℝ) (0 + M)) := by
  intro x hx y hy hxy
  rw [zero_add] at hx hy
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := hgt_ge hM hy.1 hy.2
  refine one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) h1) (Real.sqrt_le_sqrt ?_)
  have := pow_le_pow_left₀ hx.1 hxy 2
  linarith

theorem int_inv_hgt {M : ℕ} (hM : 0 < M) : ∫ x in (0 : ℝ)..(0 + M), 1 / hgt M x = π / 6 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / 2) (fun x : ℝ => 1 / hgt M x)
    (show (2 * M : ℝ) ≠ 0 by positivity)
  have h2 : ∀ x : ℝ, 1 / hgt M (2 * M * x) = (2 * M : ℝ)⁻¹ * (1 / √(1 - x ^ 2)) := fun x => by
    unfold hgt
    rw [show 4 * (M : ℝ) ^ 2 - (2 * M * x) ^ 2 = (2 * M) ^ 2 * (1 - x ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    rw [one_div, one_div, mul_inv]
  simp only [h2, intervalIntegral.integral_const_mul] at h1
  rw [int_arcsin (by norm_num) (by norm_num), arcsin_half, smul_eq_mul, mul_zero] at h1
  rw [zero_add, show (M : ℝ) = 2 * M * (1 / 2) by ring]
  exact (mul_left_cancel₀ (by positivity) h1).symm

theorem sum_hgt {M : ℕ} (hM : 0 < M) :
    ∑ i ∈ Finset.range M, 1 / hgt M ((i + 1 : ℕ) : ℝ) ≤ π / 6 + 1 / M ∧
      π / 6 - 1 / M ≤ ∑ i ∈ Finset.range M, 1 / hgt M (i : ℝ) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := (mono_inv_hgt hM).sum_le_integral
  have h2 := (mono_inv_hgt hM).integral_le_sum
  rw [int_inv_hgt hM] at h1 h2
  simp only [zero_add] at h1 h2
  have h3 := Finset.sum_range_succ (fun i : ℕ => 1 / hgt M (i : ℝ)) M
  have h4 := Finset.sum_range_succ' (fun i : ℕ => 1 / hgt M (i : ℝ)) M
  have h5 : 1 / hgt M (M : ℝ) ≤ 1 / M := by
    refine one_div_le_one_div_of_le hM' (le_trans ?_ (hgt_ge hM hM'.le le_rfl)); nlinarith
  have h6 : 0 ≤ 1 / hgt M ((0 : ℕ) : ℝ) := one_div_nonneg.2 (Real.sqrt_nonneg _)
  constructor <;> linarith

theorem tele_up {n J : ℕ} (hn : 1 ≤ n) : ∑ j ∈ Finset.Ico n J, 1 / (j : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1 / 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total J n with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    exact one_div_nonneg.2 (by linarith)
  have key : ∀ J, n ≤ J → ∑ j ∈ Finset.Ico n J, 1 / (j : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1 / 2) - 1 / ((J : ℝ) - 1 / 2) := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base => simp
    | succ J hJ ih =>
      rw [Finset.sum_Ico_succ_top hJ]
      have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hn.trans hJ
      have : 1 / (J : ℝ) ^ 2 ≤ 1 / ((J : ℝ) - 1 / 2) - 1 / (((J + 1 : ℕ) : ℝ) - 1 / 2) := by
        push_cast
        have h1 : (0 : ℝ) < J - 1 / 2 := by linarith
        have h2 : (0 : ℝ) < J + 1 - 1 / 2 := by linarith
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hn.trans h
  have : 0 ≤ 1 / ((J : ℝ) - 1 / 2) := one_div_nonneg.2 (by linarith)
  linarith [key J h]

theorem tele_lo (n J : ℕ) : 1 / ((n : ℝ) + 1) - 1 / ((J : ℝ) + 1) ≤ ∑ j ∈ Finset.Ico n J, 1 / ((j : ℝ) + 1) ^ 2 := by
  rcases le_total J n with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, sub_nonpos]
    have : (J : ℝ) ≤ n := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · induction J, h using Nat.le_induction with
    | base => simp
    | succ J hJ ih =>
      rw [Finset.sum_Ico_succ_top hJ]
      have : 1 / ((J : ℝ) + 1) - 1 / (((J + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) ^ 2 := by
        push_cast
        have h1 : (0 : ℝ) < J + 1 := by positivity
        have h2 : (0 : ℝ) < J + 1 + 1 := by positivity
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

/-- A sum over the covering squares, column by column. -/
theorem sum_upBoxes (M J : ℕ) (f : ℕ → ℝ) : ∑ b ∈ upBoxes M J, f b.2 =
    ∑ i ∈ Finset.range M, ∑ j ∈ (Finset.range J).filter (fun j => 4 * M ^ 2 < (i + 1) ^ 2 + (j + 1) ^ 2), f j := by
  rw [upBoxes, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm

theorem sum_loBoxes (M J : ℕ) (f : ℕ → ℝ) : ∑ b ∈ loBoxes M J, f b.2 =
    ∑ i ∈ Finset.range M, ∑ j ∈ (Finset.range J).filter (fun j => 4 * M ^ 2 ≤ i ^ 2 + j ^ 2), f j := by
  rw [loBoxes, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm

/-- **The covering squares**: `∑ 1/j² ≤ π/6 + 5/M`. -/
theorem up_main {M : ℕ} (hM : 0 < M) (J : ℕ) : ∑ b ∈ upBoxes M J, 1 / (b.2 : ℝ) ^ 2 ≤ π / 6 + 5 / M := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [sum_upBoxes M J fun j => 1 / (j : ℝ) ^ 2]
  have hcol : ∀ i ∈ Finset.range M, ∑ j ∈ (Finset.range J).filter (fun j => 4 * M ^ 2 < (i + 1) ^ 2 + (j + 1) ^ 2),
      1 / (j : ℝ) ^ 2 ≤ 1 / hgt M ((i + 1 : ℕ) : ℝ) + 4 / M ^ 2 := by
    intro i hi
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Finset.mem_range.1 hi
    set g := hgt M ((i + 1 : ℕ) : ℝ) with hg
    have hge : 1.73 * (M : ℝ) ≤ g := hgt_ge hM (Nat.cast_nonneg _) hi'
    have hg0 : 0 ≤ g := by linarith
    have hsq : g ^ 2 = 4 * M ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2 := hgt_sq (Nat.cast_nonneg _) hi'
    have e : (Finset.range J).filter (fun j => 4 * M ^ 2 < (i + 1) ^ 2 + (j + 1) ^ 2) = Finset.Ico ⌊g⌋₊ J := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      rw [and_comm]
      refine and_congr_left fun _ => ?_
      rw [← Nat.lt_succ_iff, Nat.succ_eq_add_one, Nat.floor_lt hg0]
      constructor
      · intro h
        have h' : (4 * (M : ℝ) ^ 2) < ((i + 1 : ℕ) : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) (by linarith)
      · intro h
        have h1 := pow_lt_pow_left₀ h hg0 two_ne_zero
        have h' : (4 * (M : ℝ) ^ 2) < ((i + 1 : ℕ) : ℝ) ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2 := by linarith
        exact_mod_cast h'
    have hn : 1 ≤ ⌊g⌋₊ := Nat.le_floor (by push_cast; linarith)
    rw [e]
    refine (tele_up hn).trans ?_
    have hfl := Nat.lt_floor_add_one g
    have h1 : 0 < g - 3 / 2 := by linarith
    have hgp : 0 < g := by linarith
    calc 1 / ((⌊g⌋₊ : ℝ) - 1 / 2) ≤ 1 / (g - 3 / 2) := one_div_le_one_div_of_le h1 (by linarith)
      _ = 1 / g + (3 / 2) / (g * (g - 3 / 2)) := by
        rw [div_add_div _ _ hgp.ne' (by positivity), div_eq_div_iff h1.ne' (by positivity)]; ring
      _ ≤ 1 / g + 4 / M ^ 2 := by
        gcongr 1 / g + ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : 0.23 * (M : ℝ) ≤ g - 3 / 2 := by linarith
        have h4 : (1.73 * (M : ℝ)) * (0.23 * M) ≤ g * (g - 3 / 2) := by gcongr
        nlinarith
  refine (Finset.sum_le_sum hcol).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := (sum_hgt hM).1
  have h2 : (M : ℝ) * (4 / M ^ 2) = 4 / M := by field_simp
  have h3 : (5 : ℝ) / M = 1 / M + 4 / M := by ring
  rw [h2, h3]
  linarith

/-- **The squares inside the table**: `∑ 1/(j + 1)² ≥ π/6 − 2/M − M/(J + 1)`. -/
theorem lo_main {M : ℕ} (hM : 0 < M) (J : ℕ) :
    π / 6 - 2 / M - M / ((J : ℝ) + 1) ≤ ∑ b ∈ loBoxes M J, 1 / ((b.2 : ℝ) + 1) ^ 2 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [sum_loBoxes M J fun j => 1 / ((j : ℝ) + 1) ^ 2]
  have hcol : ∀ i ∈ Finset.range M, 1 / hgt M (i : ℝ) - 1 / M ^ 2 - 1 / ((J : ℝ) + 1) ≤
      ∑ j ∈ (Finset.range J).filter (fun j => 4 * M ^ 2 ≤ i ^ 2 + j ^ 2), 1 / ((j : ℝ) + 1) ^ 2 := by
    intro i hi
    have hi' : (i : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.1 hi).le
    set g := hgt M (i : ℝ) with hg
    have hge : 1.73 * (M : ℝ) ≤ g := hgt_ge hM (Nat.cast_nonneg _) hi'
    have hgp : 0 < g := by linarith
    have hsq : g ^ 2 = 4 * M ^ 2 - (i : ℝ) ^ 2 := hgt_sq (Nat.cast_nonneg _) hi'
    have e : (Finset.range J).filter (fun j => 4 * M ^ 2 ≤ i ^ 2 + j ^ 2) = Finset.Ico ⌈g⌉₊ J := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      rw [and_comm]
      refine and_congr_left fun _ => ?_
      rw [Nat.ceil_le]
      constructor
      · intro h
        have h' : (4 * (M : ℝ) ^ 2) ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 := by exact_mod_cast h
        exact le_of_sq_le_sq (by linarith) (Nat.cast_nonneg _)
      · intro h
        have h1 := pow_le_pow_left₀ hgp.le h 2
        have h' : (4 * (M : ℝ) ^ 2) ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 := by linarith
        exact_mod_cast h'
    rw [e]
    refine le_trans ?_ (tele_lo ⌈g⌉₊ J)
    have hc := Nat.ceil_lt_add_one hgp.le
    have h2 : 1 / (g + 2) ≤ 1 / ((⌈g⌉₊ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3 : 1 / g - 1 / M ^ 2 ≤ 1 / (g + 2) := by
      have e2 : 1 / g - 1 / (g + 2) = 2 / (g * (g + 2)) := by field_simp; ring
      have h4 : 2 / (g * (g + 2)) ≤ 1 / M ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : (1.73 * (M : ℝ)) * (1.73 * M) ≤ g * (g + 2) := by gcongr; linarith
        nlinarith
      linarith
    linarith
  refine le_trans ?_ (Finset.sum_le_sum hcol)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul]
  have h1 := (sum_hgt hM).2
  have h2 : (M : ℝ) * (1 / M ^ 2) = 1 / M := by field_simp
  have h3 : (2 : ℝ) / M = 1 / M + 1 / M := by ring
  have h4 : (M : ℝ) * (1 / ((J : ℝ) + 1)) = M / ((J : ℝ) + 1) := by ring
  rw [h2, h3, h4]
  linarith

/-! ## 3. The two numbers of modes -/

theorem sum_inv_le (J : ℕ) : ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log J := by
  have h := harmonic_le_one_add_log J
  unfold harmonic at h
  push_cast at h
  simpa [one_div] using h

theorem sum_inv_le' (J : ℕ) : ∑ j ∈ Finset.range J, 1 / (j : ℝ) ≤ 1 + Real.log J := by
  cases J with
  | zero => simp
  | succ J =>
    rw [Finset.sum_range_succ']
    have h1 := sum_inv_le J
    have h2 : Real.log J ≤ Real.log ((J + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos J with h | h
      · subst h; simp
      · exact Real.log_le_log (by exact_mod_cast h) (by push_cast; linarith)
    simp only [Nat.cast_zero, div_zero, add_zero]
    push_cast at h1 h2 ⊢
    linarith

theorem sqrt_rho {Λ : ℝ} (hΛ : 0 ≤ Λ) (j : ℕ) : √(rho Λ j) = √Λ / π * (1 / j) := by
  unfold rho
  rw [show π ^ 2 * (j : ℝ) ^ 2 = (π * j) ^ 2 by ring, Real.sqrt_div hΛ, Real.sqrt_sq (by positivity)]
  field_simp

theorem quarter_rho (Λ : ℝ) (j : ℕ) : π / 4 * rho Λ j = Λ / (4 * π) * (1 / (j : ℝ) ^ 2) := by
  unfold rho
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · have : (0 : ℝ) < j := by exact_mod_cast h
    have := Real.pi_pos
    field_simp

/-- **The number of low modes of the covering squares.** -/
theorem upCount_le {M : ℕ} (hM : 0 < M) (J : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    (upCount M J Λ : ℝ) ≤ Λ / (4 * π) * (π / 6 + 5 / M) + M * (2 * (√Λ / π) * (1 + Real.log J) + 2 * J) := by
  have hπ := Real.pi_pos
  unfold upCount
  push_cast
  have h1 : ∀ b ∈ upBoxes M J, ((quad0 (rho Λ b.2)).card : ℝ) ≤
      Λ / (4 * π) * (1 / (b.2 : ℝ) ^ 2) + (2 * (√Λ / π) * (1 / (b.2 : ℝ)) + 2) := by
    intro b hb
    have hj : (0 : ℝ) < b.2 := by exact_mod_cast (upBoxes_pos hb).2.2
    have hρ : 0 < rho Λ b.2 := by unfold rho; positivity
    have h2 := quad0_le (rho Λ b.2)
    have h3 := quad1_le hρ
    rw [sqrt_rho hΛ.le] at h2
    rw [quarter_rho] at h3
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (up_main hM J) (by positivity)) ?_
  rw [sum_upBoxes M J fun j => 2 * (√Λ / π) * (1 / (j : ℝ)) + 2]
  calc _ ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range J, (2 * (√Λ / π) * (1 / (j : ℝ)) + 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => by positivity
    _ = M * (2 * (√Λ / π) * ∑ j ∈ Finset.range J, 1 / (j : ℝ) + 2 * J) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_comm (J : ℝ) 2]
    _ ≤ _ := by gcongr; exact sum_inv_le' J

/-- **The number of walled modes of the squares inside the table.** -/
theorem le_loCount {M : ℕ} (hM : 0 < M) (J : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    Λ / (4 * π) * (π / 6 - 2 / M - M / ((J : ℝ) + 1)) - M * (2 * (√Λ / π) * (1 + Real.log J) + 2 * J) ≤
      (loCount M J Λ : ℝ) := by
  have hπ := Real.pi_pos
  unfold loCount
  push_cast
  have h1 : ∀ b ∈ loBoxes M J, Λ / (4 * π) * (1 / ((b.2 : ℝ) + 1) ^ 2) - (2 * (√Λ / π) * (1 / ((b.2 : ℝ) + 1)) + 2) ≤
      ((quad1 (rho Λ (b.2 + 1))).card : ℝ) := by
    intro b _
    have hρ : 0 < rho Λ (b.2 + 1) := by unfold rho; positivity
    have h2 := quad0_le (rho Λ (b.2 + 1))
    have h3 := le_quad0 hρ
    rw [sqrt_rho hΛ.le] at h2
    rw [quarter_rho] at h3
    push_cast at h2 h3
    linarith
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine sub_le_sub (mul_le_mul_of_nonneg_left (lo_main hM J) (by positivity)) ?_
  rw [sum_loBoxes M J fun j => 2 * (√Λ / π) * (1 / ((j : ℝ) + 1)) + 2]
  calc _ ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range J, (2 * (√Λ / π) * (1 / ((j : ℝ) + 1)) + 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => by positivity
    _ = M * (2 * (√Λ / π) * ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + 1) + 2 * J) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_comm (J : ℝ) 2]
    _ ≤ _ := by gcongr; exact sum_inv_le J

end RH.GravityLaw.WeylLaw
