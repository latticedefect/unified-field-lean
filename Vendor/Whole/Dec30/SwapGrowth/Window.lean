import Vendor.Whole.Dec30.SwapGrowth.SharpBox
import Vendor.Whole.Dec30.SwapGrowth.SwapGrowth

/-!
# The window of proved boxes, up to `l¹²⁺ ≤ c β`

Tom, 2026-12-30: "Widen the window: Push the proved boxes from β^(1/66) up towards β^(1/4), where gain can start".

* `wave_pure2`: the coloured waves are pure from the length `30 l (1 + log l)` on (`RH.TwistedTorus.wave_pure` has `64 l²`). The slowest makes half a turn round the small torus, so nothing much shorter will do.
* **`pass_window`**: one `K` such that for every `l ≥ 1` and `β ≥ K l¹² (1 + log l)¹⁴` both flux sectors of the torus `l` pass, at a length below `60 l (1 + log l)`. `pass_both` has `K l⁶⁶` and `128 l²`.
* **`pass_later2`**: the sector without flux then passes at every length `2ʲ` from there on.
* **`window_power`**: for every `δ > 0` the torus `l` passes for all `l ≤ c β^{1/(12+δ)}`. In whole powers, `window_thirteenth`: `K l¹³ ≤ β`.
* **`long_doubling2`**: in the whole window the number of swaps is multiplied by `4 ± e^{−r}` when the long sides `M ≥ 240 l (1 + log l)(βl² + r)` double. **`full_step2`**: and by `4 κ(2l)/κ(l)` when all four double, in the limit of long sides, with no hypothesis.

**What is left of the way to `β^{1/4}`** (by hand, not Lean). Of the `12`, four come from the walk to the tree: a gauge in which a link fluctuates like `1/√β`, whatever the side, would give `8`. Four more come from the absolute value of the cubic term, which is odd and
has mean zero. The last four are the volume: the correction of the second order to the logarithm of the partition function is of the size `l⁴/β`. A method that computes a partition function up to a small factor, as this one and the one before
do, ends there. By the computed prices of a swap its gain begins there too, at about `l = 1.6 β^{1/4}`: at that `l` the turn of one face in a swap, `π/l²`, is as small as the turn `1/√β` that every face makes by itself. To cross it one has to
compare two partition functions in which the volume cancels, and not to compute each.

**Triviality check.** `window_power` is `pass_window` with the logarithm taken into the power. `K` is not evaluated: it comes from compactness on the lattice of one site.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SwapGrowth

open MeasureTheory StatementsV3 Filter Topology Real RH.TransferOperator RH.OneBox RH.ToricCode RH.TwistedTorus

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## The waves, on a length `l log l` -/

theorem wave_pure2 {a l : ℕ} [NeZero a] [NeZero l] (h : 30 * (l : ℝ) * (1 + log l) ≤ a) : 1 - 1 / 320 ≤ detB a (2 * a) l ^ 2 / detB (2 * a) (2 * a) l := by
  have : NeZero (2 * a) := ⟨by have := NeZero.pos a; omega⟩
  have hl1 : 1 ≤ l := NeZero.pos l
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hl0 : (0 : ℝ) < l := by linarith
  have hlog := log_nonneg hl
  refine le_trans ?_ (det_purity (t := a) (a := 2 * a) (l := l))
  have hs : √(4 / (l : ℝ) ^ 2) = 2 / l := by rw [show (4 : ℝ) / l ^ 2 = (2 / l) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [hs]
  set v : ℝ := a / l with hv
  have hv1 : 30 * (1 + log l) ≤ v := by rw [hv, le_div_iff₀ hl0]; linarith
  have hv0 : 0 < v := by linarith
  have ha : (a : ℝ) = l * v := by rw [hv]; field_simp
  -- the power is at least an exponential
  have h1 : exp (2 * v / 3) ≤ (1 + 2 / (l : ℝ)) ^ a := by
    have b1 : (0 : ℝ) < 1 + 2 / l := by positivity
    have b2 : 2 / (3 * (l : ℝ)) ≤ log (1 + 2 / l) := by
      refine le_trans ?_ (one_sub_inv_le_log_of_pos b1)
      have e : 1 - (1 + 2 / (l : ℝ))⁻¹ = 2 / (l + 2) := by field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    calc exp (2 * v / 3) = exp (a * (2 / (3 * l))) := by rw [ha]; congr 1; field_simp
      _ ≤ exp (a * log (1 + 2 / l)) := exp_le_exp.2 (mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg a))
      _ = _ := by rw [exp_nat_mul, exp_log b1]
  have h2 : 7680 * (a * (l * l)) ≤ (1 + 2 / (l : ℝ)) ^ a := by
    refine le_trans ?_ h1
    have c1 : 22000 * (l : ℝ) ^ 3 ≤ exp (v / 3) := by
      have d1 : exp (10 + 3 * log l) ≤ exp (v / 3) := exp_le_exp.2 (by linarith)
      refine le_trans ?_ d1
      rw [exp_add, show 3 * log (l : ℝ) = ((3 : ℕ) : ℝ) * log l by norm_num, exp_nat_mul, exp_log hl0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have d2 := exp_one_gt_d9
      have d3 : (2.718 : ℝ) ^ 10 ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10
      rw [← exp_nat_mul] at d3
      norm_num at d3 ⊢
      linarith
    have e : exp (2 * v / 3) = exp (v / 3) * exp (v / 3) := by rw [← exp_add]; congr 1; ring
    rw [e, ha]
    have c5 : 7680 * (l * v * (l * l)) = 7680 * ((l : ℝ) ^ 3 * v) := by ring
    have c6 : (l : ℝ) ^ 3 * v ≤ (l : ℝ) ^ 3 * (exp (v / 3) * (1 / 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have f1 := quadratic_le_exp_of_nonneg (show 0 ≤ v / 3 by positivity)
      have f2 : 30 * v ≤ v ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hv0.le
      have f3 : (v / 3) ^ 2 / 2 = v ^ 2 / 18 := by ring
      rw [f3] at f1; linarith
    have c7 : 22000 * (l : ℝ) ^ 3 * exp (v / 3) ≤ exp (v / 3) * exp (v / 3) := mul_le_mul_of_nonneg_right c1 (exp_pos _).le
    have c8 : 0 < (l : ℝ) ^ 3 * exp (v / 3) := by positivity
    rw [c5]; linarith
  have h5 : 0 < (1 + 2 / (l : ℝ)) ^ a := by positivity
  have h6 : 12 * (Fintype.card (Fin (2 * a) × Fin l × Fin l) : ℝ) * ((1 + 2 / (l : ℝ)) ^ a)⁻¹ ≤ 1 / 320 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h5]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  linarith

/-! ## Both sectors pass -/

/-- **Both sectors pass**, for `β ≥ K m¹² (1 + log m)²`, `m = 2a + l`, at every length `a ≥ 30 l (1 + log l)`. The steps of `pass_both_explicit`. -/
theorem pass_both_explicit2 : ∃ K : ℝ, 1 ≤ K ∧ ∀ l a : ℕ, 1 ≤ l → 30 * (l : ℝ) * (1 + log l) ≤ a → ∀ β, K * (((2 * a + l : ℕ) : ℝ) ^ 12 * (1 + log ((2 * a + l : ℕ) : ℝ)) ^ 2) ≤ β → PassBoth β l a := by
  obtain ⟨K, hK, h⟩ := box_explicit2 (ε := 1 / 20000) (by norm_num) (by norm_num)
  refine ⟨K, hK, fun l a hl ha β hβ s hs => ?_⟩
  have i1 : NeZero l := ⟨by omega⟩
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have ha1 : 1 ≤ a := by
    have : (0 : ℝ) < a := lt_of_lt_of_le (by have := log_nonneg hl'; positivity) ha
    exact_mod_cast this
  have i2 : NeZero a := ⟨by omega⟩
  have i3 : NeZero (2 * a) := ⟨by omega⟩
  have hβ0 : 0 < β := by
    have h1 : (1 : ℝ) ≤ ((2 * a + l : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * a + l)
    have h2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 12) h1) (one_le_pow₀ (n := 2) (log_side h1).2)
    nlinarith
  have m1 : ∀ μ, side a (2 * a) l μ ≤ 2 * a + l := fun μ => by fin_cases μ <;> (simp [side]; try omega)
  have m2 : ∀ μ, side (2 * a) (2 * a) l μ ≤ 2 * a + l := fun μ => by fin_cases μ <;> simp [side]
  obtain ⟨a1, a2⟩ := h a (2 * a) l (2 * a + l) m1 β hβ
  obtain ⟨b1, b2⟩ := h (2 * a) (2 * a) l (2 * a + l) m2 β hβ
  have hp := wave_pure2 ha
  set N := Fintype.card (BX a (2 * a) l) with hN
  have hN2 : Fintype.card (BX (2 * a) (2 * a) l) = N * 2 := by simp only [hN, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hN2] at b1 b2
  have hw : 0 < wS β ^ N := pow_pos (mul_pos (pow_pos (sqrt_pos.2 hβ0) _) (pow_pos (gam_pos hβ0) _)) N
  have L1 := Lim_pos (t := a) (a := 2 * a) (l := l)
  have hL : Lim (2 * a) (2 * a) l = detB a (2 * a) l ^ 2 / detB (2 * a) (2 * a) l * Lim a (2 * a) l ^ 2 / 2 := by
    have D1 := detB_pos (t := a) (a := 2 * a) (l := l)
    have D2 := detB_pos (t := 2 * a) (a := 2 * a) (l := l)
    unfold Lim
    rw [hN2, ← hN, pow_mul]
    field_simp
  set P := detB a (2 * a) l ^ 2 / detB (2 * a) (2 * a) l
  set L := Lim a (2 * a) l
  rw [hL] at b1 b2
  have z1 : 0 ≤ wS β ^ (N * 2) * Z1 l β (2 * a) (2 * a) := mul_nonneg (by rw [pow_mul]; positivity) (by rw [Z1_eq_Zb']; exact integral_nonneg fun _ => (exp_pos _).le)
  have z1' : 0 ≤ wS β ^ N * Z1 l β a (2 * a) := mul_nonneg hw.le (by rw [Z1_eq_Zb']; exact integral_nonneg fun _ => (exp_pos _).le)
  obtain ⟨a3, a4⟩ := abs_le.1 a1
  obtain ⟨b3, -⟩ := abs_le.1 b1
  have e1 := Zs_eq (l := l) β hs ha1 (2 * a)
  have e2 := Zs_eq (l := l) β hs (show 1 ≤ 2 * a by omega) (2 * a)
  set X₁ := wS β ^ N * Zs l β s a (2 * a) with hX₁
  set X₂ := wS β ^ (N * 2) * Zs l β s (2 * a) (2 * a) with hX₂
  have hP0 : 0 < P := by linarith
  have s1 : |s| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg s) zero_le_one, sq_abs, sq, hs]; norm_num
  have f1 : X₁ = (wS β ^ N * Z0 l β a (2 * a) + s * (wS β ^ N * Z1 l β a (2 * a))) / 2 := by rw [hX₁, e1]; ring
  have f2 : X₂ = (wS β ^ (N * 2) * Z0 l β (2 * a) (2 * a) + s * (wS β ^ (N * 2) * Z1 l β (2 * a) (2 * a))) / 2 := by rw [hX₂, e2]; ring
  have g1 := abs_le.1 (show |s * (wS β ^ N * Z1 l β a (2 * a))| ≤ 2 * (1 / 20000) * L by rw [abs_mul, s1, one_mul, abs_of_nonneg z1']; exact a2)
  have g2 := abs_le.1 (show |s * (wS β ^ (N * 2) * Z1 l β (2 * a) (2 * a))| ≤ 2 * (1 / 20000) * (P * L ^ 2 / 2) by rw [abs_mul, s1, one_mul, abs_of_nonneg z1]; exact b2)
  have x1 : X₁ ≤ (1 + 13 / 20000) * L / 2 := by rw [f1]; linarith [g1.2]
  have x1' : 0 < X₁ := by rw [f1]; linarith [g1.1]
  have x2 : (1 - 13 / 20000) * (P * L ^ 2 / 2) / 2 ≤ X₂ := by rw [f2]; linarith [g2.1]
  refine ⟨(mul_pos_iff_of_pos_left hw).1 x1', ?_⟩
  have e3 : Zs l β s (2 * a) (2 * a) / Zs l β s a (2 * a) ^ 2 = X₂ / X₁ ^ 2 := by
    rw [hX₁, hX₂, pow_mul, mul_pow, mul_div_mul_left _ _ (pow_pos hw 2).ne']
  rw [e3, le_div_iff₀ (pow_pos x1' 2)]
  have x3 : X₁ ^ 2 ≤ ((1 + 13 / 20000) * L / 2) ^ 2 := pow_le_pow_left₀ x1'.le x1 2
  have x4 : (1 - 1 / 320) * L ^ 2 ≤ P * L ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg L)
  have x5 : 0 < L ^ 2 := pow_pos L1 2
  have x6 : ((1 + 13 / 20000) * L / 2) ^ 2 = (1 + 13 / 20000) ^ 2 / 4 * L ^ 2 := by ring
  have x7 : (1 - 13 / 20000) * (P * L ^ 2 / 2) / 2 = (1 - 13 / 20000) / 4 * (P * L ^ 2) := by ring
  rw [x6] at x3
  rw [x7] at x2
  linarith

/-- The size of the window in one letter: `l¹² (1 + log l)¹⁴`. -/
def win (l : ℕ) : ℝ := (l : ℝ) ^ 12 * (1 + log l) ^ 14

theorem one_le_win {l : ℕ} (hl : 1 ≤ l) : 1 ≤ win l := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl') (one_le_pow₀ (log_side hl').2)

/-- **Both flux sectors pass from `β ≥ K l¹² (1 + log l)¹⁴` on**, at a length `2ⁱ` between `30 l (1 + log l)` and twice that, with one `K` for every `l`. -/
theorem pass_window : ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, 1 ≤ l → ∀ β, K * win l ≤ β → ∃ i : ℕ, 1 ≤ i ∧ (2 : ℝ) ^ i < 60 * l * (1 + log l) ∧ PassBoth β l (2 ^ i) := by
  obtain ⟨K, hK, h⟩ := pass_both_explicit2
  refine ⟨K * (121 ^ 12 * 36), by nlinarith, fun l hl β hβ => ?_⟩
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hlog := log_nonneg hl'
  set Λ : ℝ := 1 + log l with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith
  have hlΛ : 1 ≤ (l : ℝ) * Λ := one_le_mul_of_one_le_of_one_le hl' hΛ1
  have hex : ∃ i : ℕ, 30 * (l : ℝ) * Λ ≤ 2 ^ i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (30 * (l : ℝ) * Λ) (by norm_num : (1 : ℝ) < 2)
    exact ⟨i, hi.le⟩
  classical
  set i := Nat.find hex with hi
  have h1 : 30 * (l : ℝ) * Λ ≤ 2 ^ i := Nat.find_spec hex
  have h3 : i ≠ 0 := fun h0 => by rw [h0, pow_zero] at h1; nlinarith
  have h4 : (2 : ℝ) ^ (i - 1) < 30 * l * Λ := not_le.1 (Nat.find_min hex (by omega))
  have h5 : (2 : ℝ) ^ i < 60 * l * Λ := by
    have : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
    linarith
  refine ⟨i, by omega, h5, h l (2 ^ i) hl (by push_cast; exact h1) β (le_trans ?_ hβ)⟩
  set m : ℝ := ((2 * 2 ^ i + l : ℕ) : ℝ) with hm
  have m0 : (1 : ℝ) ≤ m := by rw [hm]; exact_mod_cast (by omega : 1 ≤ 2 * 2 ^ i + l)
  have m1 : m ≤ 121 * (l * Λ) := by
    rw [hm]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hΛ1 hl0.le]
  have m2 : 1 + log m ≤ 6 * Λ := by
    have n1 := log_le_log (by linarith) m1
    rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity)] at n1
    have n2 : log Λ ≤ log l := by rw [hΛ]; linarith [log_le_sub_one_of_pos (show 0 < 1 + log (l : ℝ) by linarith)]
    have n3 : log (121 : ℝ) ≤ 5 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have d3 : (2.7 : ℝ) ^ 5 ≤ exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 5
      rw [← exp_nat_mul] at d3
      norm_num at d3 ⊢
      linarith
    rw [hΛ]; linarith
  have m3 : 0 ≤ 1 + log m := by linarith [log_nonneg m0]
  unfold win
  rw [← hΛ]
  calc K * (m ^ 12 * (1 + log m) ^ 2) ≤ K * ((121 * (l * Λ)) ^ 12 * (6 * Λ) ^ 2) := by gcongr
    _ = K * (121 ^ 12 * 36) * ((l : ℝ) ^ 12 * Λ ^ 14) := by ring

/-- **The sector without flux passes at every length from there on.** -/
theorem pass_later2 : ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, 1 ≤ l → ∀ β, K * win l ≤ β → ∀ j : ℕ, 60 * (l : ℝ) * (1 + log l) ≤ 2 ^ j → Pass β l (2 ^ j) := by
  obtain ⟨K, hK, h⟩ := pass_window
  refine ⟨K, hK, fun l hl β hβ j hj => ?_⟩
  obtain ⟨i, i1, i2, hi⟩ := h l hl β hβ
  have hβ0 : 0 ≤ β := by nlinarith [one_le_win hl]
  have hij : i ≤ j := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (i2.trans_le hj) |>.le
  have h2 : 2 ≤ 2 ^ i := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) i1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h9 := pass_later hβ0 h2 (hi 1 (by norm_num)) k
  rwa [show 2 ^ (i + k) = 2 ^ k * 2 ^ i by ring]

/-! ## The window as a power of `β` -/

/-- The logarithm goes into any power. -/
lemma win_le_rpow {δ : ℝ} (hδ : 0 < δ) {l : ℕ} (hl : 1 ≤ l) : win l ≤ (1 + 14 / δ) ^ 14 * (l : ℝ) ^ (12 + δ) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  set s := δ / 14 with hs
  have hs0 : 0 < s := by positivity
  have h1 : 1 + log l ≤ (1 + 14 / δ) * (l : ℝ) ^ s := by
    have a1 := log_le_rpow_div hl0.le hs0
    have a2 : (1 : ℝ) ≤ (l : ℝ) ^ s := one_le_rpow hl' hs0.le
    have e : (l : ℝ) ^ s / s = 14 / δ * (l : ℝ) ^ s := by rw [hs]; field_simp
    rw [e] at a1
    linarith
  have h2 := pow_le_pow_left₀ (by linarith [log_nonneg hl']) h1 14
  have e2 : ((l : ℝ) ^ s) ^ 14 = (l : ℝ) ^ δ := by rw [← rpow_natCast, ← rpow_mul hl0.le]; congr 1; rw [hs]; push_cast; field_simp
  rw [mul_pow, e2] at h2
  unfold win
  calc (l : ℝ) ^ 12 * (1 + log l) ^ 14 ≤ (l : ℝ) ^ 12 * ((1 + 14 / δ) ^ 14 * (l : ℝ) ^ δ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [rpow_add hl0, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring

/-- **The window**: for every `δ > 0`, every torus `l ≤ c β^{1/(12+δ)}` passes, at every length `2ʲ ≥ 60 l (1 + log l)`. -/
theorem window_power {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ β, 0 ≤ β → ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ c * β ^ (1 / (12 + δ)) → ∀ j : ℕ, 60 * (l : ℝ) * (1 + log l) ≤ 2 ^ j → Pass β l (2 ^ j) := by
  obtain ⟨K, hK, h⟩ := pass_later2
  set A := K * (1 + 14 / δ) ^ 14 with hA
  have hA0 : 0 < A := by positivity
  have hd : (12 : ℝ) + δ ≠ 0 := by positivity
  refine ⟨(A⁻¹) ^ (1 / (12 + δ)), by positivity, fun β hβ l hl hle j hj => h l hl β ?_ j hj⟩
  have e : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / (12 + δ))) ^ (12 + δ) = x := fun x hx => by rw [← rpow_mul hx, one_div_mul_cancel hd, rpow_one]
  have h1 := rpow_le_rpow (Nat.cast_nonneg l) hle (show 0 ≤ 12 + δ by positivity)
  rw [mul_rpow (by positivity) (by positivity), e _ (by positivity), e _ hβ] at h1
  calc K * win l ≤ K * ((1 + 14 / δ) ^ 14 * (l : ℝ) ^ (12 + δ)) := mul_le_mul_of_nonneg_left (win_le_rpow hδ hl) (by linarith)
    _ = A * (l : ℝ) ^ (12 + δ) := by rw [hA]; ring
    _ ≤ A * (A⁻¹ * β) := mul_le_mul_of_nonneg_left h1 hA0.le
    _ = β := by field_simp

/-- In whole powers: `β ≥ K l¹³`. -/
theorem window_thirteenth : ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, 1 ≤ l → ∀ β, K * (l : ℝ) ^ 13 ≤ β → ∀ j : ℕ, 60 * (l : ℝ) * (1 + log l) ≤ 2 ^ j → Pass β l (2 ^ j) := by
  obtain ⟨K, hK, h⟩ := pass_later2
  refine ⟨K * 15 ^ 14, by nlinarith, fun l hl β hβ j hj => h l hl β (le_trans ?_ hβ) j hj⟩
  have h1 := win_le_rpow one_pos hl
  rw [show (12 : ℝ) + 1 = ((13 : ℕ) : ℝ) by norm_num, rpow_natCast] at h1
  norm_num at h1
  calc K * win l ≤ K * (29192926025390625 * (l : ℝ) ^ 13) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = _ := by ring

/-! ## The gain of the long sides, in the whole window -/

/-- The gain from a length at which both sectors pass. -/
theorem gain_at {β : ℝ} {l i j : ℕ} (hl : 1 ≤ l) (hβ : 1 ≤ β) (hi1 : 1 ≤ i) (hi : PassBoth β l (2 ^ i)) {r : ℝ} (hr : 0 ≤ r) (hlt : (2 : ℝ) ^ i * (4 * (β * l ^ 2 + r)) ≤ 2 ^ j) :
    0 < swaps l β (2 ^ j) (2 ^ j) ∧ |swaps l β (2 ^ (j + 1)) (2 ^ (j + 1)) - 4 * swaps l β (2 ^ j) (2 ^ j)| ≤ exp (-r) * swaps l β (2 ^ j) (2 ^ j) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hc : 1 ≤ β * (l : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ hl1)
  have hβ0 : 0 ≤ β := by linarith
  have p2 := pow_pos (two_pos : (0 : ℝ) < 2) i
  have hij : i + 1 ≤ j := by
    have h0 : (2 : ℝ) ^ i < 2 ^ j := lt_of_lt_of_le (by nlinarith) hlt
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h0
  have hN : 4 * (β * (l : ℝ) ^ 2 + r) ≤ ((2 ^ (j - i) : ℕ) : ℝ) := by
    have e : (2 : ℝ) ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [e] at hlt
    push_cast
    exact le_of_mul_le_mul_left hlt p2
  have two : ∀ k, 1 ≤ k → 2 ≤ 2 ^ k := fun k hk => by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hi2 := two i hi1
  have hj2 := two j (by omega)
  have pp := (hi.box hβ0 hi2 (s := 1) (by norm_num)).pos _ _ hj2 hj2
  have pm := (hi.box hβ0 hi2 (s := -1) (by norm_num)).pos _ _ hj2 hj2
  have fl := swaps_floor hβ0 (show 1 ≤ 2 ^ j by omega) pp pm
  refine ⟨swaps_pos hβ0 (by omega) pp pm, (quadruple hβ0 hi1 hi hij).trans ?_⟩
  have h1 : (1 / 2 : ℝ) ^ 2 ^ (j - i) ≤ exp (-(2 * (β * l ^ 2 + r))) := half_pow_le (by linarith)
  have h2 : exp (-(2 * (β * l ^ 2 + r))) ≤ exp (-r) * exp (-(2 * (β * (l * l)))) := by
    rw [← exp_add, exp_le_exp]; nlinarith
  have h3 : exp (-(2 * (β * ((l : ℝ) * l)))) / 26 ≤ swaps l β (2 ^ j) (2 ^ j) := by
    refine le_trans ?_ fl
    have : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ j)
    nlinarith [exp_pos (-(2 * (β * ((l : ℝ) * l))))]
  calc (1 / 2 : ℝ) ^ 2 ^ (j - i) / 26 ≤ exp (-r) * exp (-(2 * (β * (l * l)))) / 26 := by linarith
    _ = exp (-r) * (exp (-(2 * (β * (l * l)))) / 26) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (exp_pos _).le

/-- **The long sides doubled, in the whole window**: for `β ≥ K l¹² (1 + log l)¹⁴` and `M = 2ʲ ≥ 240 l (1 + log l)(βl² + r)` the number of swaps is multiplied by four, up to the fraction `e^{−r}` of itself. -/
theorem long_doubling2 : ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, 1 ≤ l → ∀ β, K * win l ≤ β → ∀ r : ℝ, 0 ≤ r → ∀ j : ℕ, 240 * (l : ℝ) * (1 + log l) * (β * l ^ 2 + r) ≤ 2 ^ j →
    0 < swaps l β (2 ^ j) (2 ^ j) ∧ |swaps l β (2 ^ (j + 1)) (2 ^ (j + 1)) - 4 * swaps l β (2 ^ j) (2 ^ j)| ≤ exp (-r) * swaps l β (2 ^ j) (2 ^ j) := by
  obtain ⟨K, hK, h⟩ := pass_window
  refine ⟨K, hK, fun l hl β hβ r hr j hj => ?_⟩
  obtain ⟨i, i1, i2, hi⟩ := h l hl β hβ
  have hβ1 : 1 ≤ β := le_trans (one_le_mul_of_one_le_of_one_le hK (one_le_win hl)) hβ
  refine gain_at hl hβ1 i1 hi hr (le_trans ?_ hj)
  have h0 : 0 ≤ 4 * (β * (l : ℝ) ^ 2 + r) := by positivity
  linarith [mul_le_mul_of_nonneg_right i2.le h0]

/-- **All four sides doubled, in the whole window**: the number of swaps is multiplied by `4 κ(2l)/κ(l)` in the limit of long sides, and `κ(l) > 0`. -/
theorem full_step2 : ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, 1 ≤ l → ∀ β, K * win (2 * l) ≤ β → K * win l ≤ β →
    0 < density l β ∧ 0 < density (2 * l) β ∧ Tendsto (fun j : ℕ => swaps (2 * l) β (2 ^ (j + 1)) (2 ^ (j + 1)) / swaps l β (2 ^ j) (2 ^ j)) atTop (𝓝 (4 * density (2 * l) β / density l β)) := by
  obtain ⟨K, hK, h⟩ := pass_window
  refine ⟨K, hK, fun l hl β hβ2 hβ => ?_⟩
  obtain ⟨i, i1, -, hi⟩ := h l hl β hβ
  obtain ⟨i', i1', -, hi'⟩ := h (2 * l) (by omega) β hβ2
  have hβ0 : 0 ≤ β := by nlinarith [one_le_win hl]
  exact ⟨density_pos hβ0 i1 hi, density_pos hβ0 i1' hi', full_step hβ0 i1 hi i1' hi'⟩

end RH.SwapGrowth

end

#print axioms RH.SwapGrowth.wave_pure2
#print axioms RH.SwapGrowth.pass_both_explicit2
#print axioms RH.SwapGrowth.pass_window
#print axioms RH.SwapGrowth.pass_later2
#print axioms RH.SwapGrowth.window_power
#print axioms RH.SwapGrowth.window_thirteenth
#print axioms RH.SwapGrowth.long_doubling2
#print axioms RH.SwapGrowth.full_step2
