import Vendor.Whole.Dec25.YmChainJoins.RateBox
import Vendor.Whole.Dec24.CentreFlux.SpectralBox
import Vendor.Whole.Dec25.WeakCoupling.WeakCoupling

/-!
# The one-box criterion with a side that grows, and the inequality it still needs

**Nothing here proves a small box at weak coupling.** `RateBox` shows that at coupling `β` a small box has side more than a power
`β^{1/4}` up to a logarithm. Here the criterion is stated with a side allowed up to `exp(c β)`, the form of the physical scale.

* `GrowingBox N c` (a named proposition, **not proved**): at every large `β` some `L₀ ≤ exp(c β)` has defect below `1/80`.
  `uniformGap_of_growingBox`: it gives `UniformGap N β` at every large `β`; `growingBox_window`: for `2 ≤ N ≤ 12` the side then
  lies in `(sideRate, exp(c β)]`.
* **`SmallExcess N c`** (named, **not proved**): the one inequality `log Z(L⁴) - L⁴ f(β) < 1/1280` at one `L ≤ exp(c β)`, with
  `f` the free energy of `RH.WeakCoupling`. `growingBox_of_smallExcess`: it is enough. `torusExcess_of_half`: a box with defect at
  most `1/160` gives it at twice the side, so it is the same condition up to a factor `2` in the constant and in the side.
* `boxDefect_le_of_ratio`, `box_small_of_ratio`: the upper bound that the tree's `boxDefect_le_spectral` gives at any coupling:
  a spectral ratio `e^{-m}` on the side `2L₀` gives a defect at most `2 e^{-m(L₀-2)} e^{192 β L₀³}`. It is below `1/80` when
  `m (L₀ - 2) ≥ 192 β L₀³ + 6`. That asks for `m ≥ 192 β L₀²`, far more than the `m ∼ 1/L₀` of a box at the physical scale: the
  bound counts all states of the slice, `e^{O(β L₀³)}`, and not the thermal ones. So it is no route to `GrowingBox`.

`GrowingBox` with no bound on the side is `SmallBox N β` at every large `β`; the content added is the scale only.

Used by name: `uniformGap_of_box`, `boxDefect_le_torusExcess`, `excess_dyadic`, `boxDefect_le_spectral`, `side_ge_N`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YmChainJoins

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.OneBox RH.CentreFlux RH.WeakCoupling

/-- **The one-box criterion with a growing side (a hypothesis, not proved)**: at every large `β` some box of side
`L₀ ≤ exp(c β)` has defect below `1/80`. Meant for `c > 0`: for `c ≤ 0` it is false (no side `≥ 2` is below `exp(c β) ≤ 1`). -/
def GrowingBox (N : ℕ) (c : ℝ) : Prop :=
  ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ L₀ : ℕ, 2 ≤ L₀ ∧ (L₀ : ℝ) ≤ Real.exp (c * β) ∧ boxDefect N β L₀ < 1 / 80

/-- **The single inequality that is missing (a hypothesis, not proved)**: at every large `β` some torus of side
`L ≤ exp(c β)` has finite-size correction to the free energy below `1/1280`. Meant for `c > 0`. For `N = 2` it is
`RH.WeakCoupling.WeakExcess` (`Vendor/Whole/Dec25/WeakCoupling/WeakCoupling.lean`) with a bound on the side, and implies it. -/
def SmallExcess (N : ℕ) (c : ℝ) : Prop :=
  ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ Real.exp (c * β) ∧ torusExcess N β L < 1 / 1280

/-- `GrowingBox` gives the uniform gap at every large `β`. -/
theorem uniformGap_of_growingBox {N : ℕ} {c : ℝ} (h : GrowingBox N c) : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → UniformGap N β := by
  obtain ⟨β₀, h⟩ := h
  refine ⟨max β₀ 0, fun β hβ => ?_⟩
  obtain ⟨L₀, h2, -, hb⟩ := h β ((le_max_left _ _).trans hβ)
  exact uniformGap_of_smallBox ((le_max_right _ _).trans hβ) ⟨L₀, h2, hb⟩

/-- For `2 ≤ N ≤ 12` the side of `GrowingBox` lies between the proved lower bound and `exp(c β)`. -/
theorem growingBox_window {N : ℕ} (h2 : 2 ≤ N) (h12 : N ≤ 12) {c : ℝ} (h : GrowingBox N c) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ L₀ : ℕ, sideRate (200 * (N : ℝ) ^ 6) β < L₀ ∧ (L₀ : ℝ) ≤ Real.exp (c * β) ∧
      boxDefect N β L₀ < 1 / 80 := by
  obtain ⟨β₀, h⟩ := h
  refine ⟨max β₀ 1, fun β hβ => ?_⟩
  obtain ⟨L₀, hL, hle, hb⟩ := h β ((le_max_left _ _).trans hβ)
  exact ⟨L₀, side_ge_N h2 h12 ((le_max_right _ _).trans hβ) hL hb, hle, hb⟩

/-- **The one inequality is enough.** -/
theorem growingBox_of_smallExcess {N : ℕ} {c : ℝ} (h : SmallExcess N c) : GrowingBox N c := by
  obtain ⟨β₀, h⟩ := h
  refine ⟨max β₀ 0, fun β hβ => ?_⟩
  obtain ⟨L, hL, hle, he⟩ := h β ((le_max_left _ _).trans hβ)
  exact ⟨L, hL, hle, by linarith [boxDefect_le_torusExcess N ((le_max_right _ _).trans hβ) hL]⟩

/-- **And it is needed, up to a factor `2`**: a box with defect at most `1/160` has correction below `1/1280` at twice its side. -/
theorem torusExcess_of_half {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxDefect N β L₀ ≤ 1 / 160) :
    torusExcess N β (2 * L₀) < 1 / 1280 := by
  have h1 := excess_dyadic (box_boxZ N hβ) hL₀ (u := 1 / 160) (by norm_num) (by norm_num)
    (by unfold boxDefect at h; linarith) 0
  rw [pow_zero, one_mul] at h1
  unfold torusExcess
  refine h1.trans_lt ?_
  norm_num

/-- **The upper bound of the defect from a spectral ratio on the same slice**, at any coupling. -/
theorem boxDefect_le_of_ratio {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} [NeZero L₀] (hL₀ : 2 ≤ L₀) {m : ℝ} (hm : 0 < m)
    (h : HasRatio (transfer N (2 * L₀) β) (Real.exp (-m))) :
    boxDefect N β L₀ ≤ 2 * Real.exp (192 * β * (L₀ : ℝ) ^ 3 - m * ((L₀ : ℝ) - 2)) := by
  obtain ⟨lam, hl, hd⟩ := boxDefect_le_spectral hβ hL₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) h
  refine hd.trans ?_
  have hl0 : 0 < lam := (Real.exp_pos _).trans_le hl
  have h1 : (1 - lam ^ 2) / lam ^ 2 ≤ Real.exp (192 * β * (L₀ : ℝ) ^ 3) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : Real.exp (-(192 * β * (L₀ : ℝ) ^ 3)) ≤ lam ^ 2 := by
      have h3 := pow_le_pow_left₀ (Real.exp_pos _).le hl 2
      refine le_trans (le_of_eq ?_) h3
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast; ring
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (192 * β * (L₀ : ℝ) ^ 3)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
    nlinarith [sq_nonneg lam]
  have h5 : Real.exp (-m) ^ (L₀ - 2) = Real.exp (-(m * ((L₀ : ℝ) - 2))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_sub hL₀]; push_cast; ring
  rw [h5]
  calc _ ≤ 2 * Real.exp (-(m * ((L₀ : ℝ) - 2))) * Real.exp (192 * β * (L₀ : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- So a ratio `e^{-m}` with `m (L₀ - 2) ≥ 192 β L₀³ + 6` makes the box small. -/
theorem box_small_of_ratio {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} [NeZero L₀] (hL₀ : 2 ≤ L₀) {m : ℝ} (hm : 0 < m)
    (h : HasRatio (transfer N (2 * L₀) β) (Real.exp (-m)))
    (hbig : 192 * β * (L₀ : ℝ) ^ 3 + 6 ≤ m * ((L₀ : ℝ) - 2)) : boxDefect N β L₀ < 1 / 80 := by
  refine (boxDefect_le_of_ratio hβ hL₀ hm h).trans_lt ?_
  have h1 : Real.exp (192 * β * (L₀ : ℝ) ^ 3 - m * ((L₀ : ℝ) - 2)) ≤ Real.exp (-6) := Real.exp_le_exp.2 (by linarith)
  have h2 : (2 : ℝ) ^ 6 * 3 < Real.exp 6 := by
    have h3 : (2.7 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3 ⊢
    linarith
  have h4 : Real.exp (-6) * Real.exp 6 = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-6 : ℝ)]

end RH.YmChainJoins

#print axioms RH.YmChainJoins.uniformGap_of_growingBox
#print axioms RH.YmChainJoins.growingBox_window
#print axioms RH.YmChainJoins.growingBox_of_smallExcess
#print axioms RH.YmChainJoins.torusExcess_of_half
#print axioms RH.YmChainJoins.boxDefect_le_of_ratio
#print axioms RH.YmChainJoins.box_small_of_ratio
