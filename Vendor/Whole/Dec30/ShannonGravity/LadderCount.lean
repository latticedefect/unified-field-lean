import Vendor.Whole.Dec30.ShannonGravity.StateCount
import Vendor.Whole.Dec29.KerrPhase.KerrPhase
import Vendor.Whole.Nov20.GoldenRungs.GoldenRungs

/-!
# The ladder in the count: the hole's two levels are a boost, the area is its dilation, and one golden rung compresses it by `log φ`

Tom, 2026-12-30: "it litteraly the ladder that can compress down dilartion relativity come on".

`y = ½ log (r₊/r₋)` is the hole's rapidity (`RH.KerrPhase.rap`), `J` its spin (`angMom`), and the levels are those of `StateCount.lean`.

* **`level_boost`**: `√(upLevel/6) = J cosh y`, `√(dnLevel/6) = J sinh y`. The two levels are the energy and the momentum of a body of rest mass `J` at the rapidity `y`, and `level_gap` is
  their invariant: `upLevel − dnLevel = 6J²` at every rapidity.
* **`area_ladder`**: `A₊/4 = 2πJ e^y` and `A₋/4 = 2πJ e^{−y}`: the areas are the rest value `2πJ` dilated and compressed by the same factor. **`compression_flip`**: from the outer horizon to
  the inner the compression (`RH.GoldenRungs.compression`, `−log` of the ratio) is `2y`, the factor of `RH.KerrPhase.flip_dilation`.
* **`boost_step`**: between two holes of the same spin, a boost by `s` dilates the area by `e^s`; going down it is a compression by `s`; the invariant stays. `rest_rung`: at the bottom
  (`a = M`) nothing moves the other way and `A/4 = 2πM²`.
* **`golden_rap`**: on the golden rungs `D = 1 + φ^{2n}` the rapidity is `n` golden steps, `y = compression (φ⁻¹ⁿ) = n log φ`. **`golden_ladder_count`**: the logarithm of the number of states on
  the `n`-th golden rung over `2πJ_n φⁿ` tends to `1`.

**What it teaches.** The logarithm of the number of states is, to leading order, the rest value `2πJ` times the dilation `e^y`; compressing the hole down the ladder takes the factor `e^y` away and
leaves the extremal hole's `2πJ`.

**What it is not.** The circle of `StateCount.lean` that is `12J` times as long is not a step of this ladder: it is in the rest value `2πJ`, not in `e^y`. On the golden rungs `J_n` changes with
`n` too; one step at fixed `J` is `boost_step`. That the levels are the energy and the momentum of something is a reading of `level_boost`; no Lorentz group acts on the hole here.

**Triviality check.** `level_boost`, `area_ladder` and `boost_step` are `a cosh y = M` (`RH.KerrComplexTime.ergo_touch`) and algebra; `S = 2πJ e^{±ξ}` was in the tree on the fabric's hole
(`RH.FabricEntropy.cardy_cosh`, `inner_entropy_cosh`)
and on every Kerr hole in the readings of its fields (`RH.GravityLaw.RootIILimit.sides_cosh`, `ActionHeatSides.lean`). The join is that the two numbers a count needs are this boost. `golden_ladder_count` is `photon_count` along `q = φ^{2n}`.

Used by name: `rap`, `gap_div_mass`, `foldKerr_rap` (`KerrPhase.lean`); `ergo_touch`, `D_sq` (`KerrComplexTime.lean`); `compression`, `compression_inv_pow` (`GoldenRungs.lean`);
`area_eq_levels`, `sqrt_up`, `sqrt_dn`, `level_gap`, `photon_count` (`StateCount.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.StateCount

open Filter Topology RH.FabricEntropy RH.KerrComplexTime RH.KerrPhase RH.GoldenRungs

/-! ## 1. The hole at its rapidity -/

section hole

variable {M a : ℝ} (h : a < M) (ha : 0 < a)
include h ha

theorem gap_sinh : D M a = a * Real.sinh (rap M a) := by
  have hM : 0 < M := ha.trans h
  have key : a * Real.cosh (rap M a) = M := (ergo_touch h ha).1
  have h1 := gap_div_mass h ha
  have hc := (Real.cosh_pos (rap M a)).ne'
  rw [div_eq_iff hM.ne', Real.tanh_eq_sinh_div_cosh] at h1
  rw [h1]
  generalize Real.cosh (rap M a) = c at key hc ⊢
  generalize Real.sinh (rap M a) = s
  rw [← key]
  field_simp

/-- **The two levels are a boost**: `√(upLevel/6) = J cosh y`, `√(dnLevel/6) = J sinh y`. -/
theorem level_boost : √(upLevel M / 6) = angMom M a * Real.cosh (rap M a) ∧ √(dnLevel M a / 6) = angMom M a * Real.sinh (rap M a) := by
  have hM : 0 < M := ha.trans h
  have key : a * Real.cosh (rap M a) = M := (ergo_touch h ha).1
  constructor
  · rw [sqrt_up hM, angMom, mul_assoc, key, sq]
  · rw [sqrt_dn hM, gap_sinh h ha, angMom, mul_assoc]

/-- **The areas are the rest value dilated and compressed by one factor**: `A₊/4 = 2πJ e^y`, `A₋/4 = 2πJ e^{−y}`. -/
theorem area_ladder : area M a / 4 = 2 * Real.pi * angMom M a * Real.exp (rap M a) ∧ innerArea M a / 4 = 2 * Real.pi * angMom M a * Real.exp (-rap M a) := by
  have hM : 0 < M := ha.trans h
  have key : a * Real.cosh (rap M a) = M := (ergo_touch h ha).1
  have hd := gap_sinh h ha
  have hsq := D_sq h.le ha.le
  constructor
  · rw [area_eq_levels hM ha.le h.le, (level_boost h ha).1, (level_boost h ha).2, ← Real.cosh_add_sinh]; ring
  · have e : innerArea M a / 4 = 2 * Real.pi * (M * (M - D M a)) := by
      unfold innerArea rm
      linear_combination Real.pi * hsq
    have e2 : M - D M a = a * Real.exp (-rap M a) := by
      rw [← Real.cosh_sub_sinh, mul_sub, key, hd]
    rw [e, e2, angMom]; ring

theorem angMom_pos : 0 < angMom M a := mul_pos (ha.trans h) ha

theorem area_pos : 0 < area M a := by
  have h1 := (area_ladder h ha).1
  have := angMom_pos h ha
  have := Real.pi_pos
  have : 0 < area M a / 4 := by rw [h1]; positivity
  linarith

/-- **From the outer horizon to the inner the compression is `2y`.** -/
theorem compression_flip : compression (innerArea M a / area M a) = 2 * rap M a := by
  obtain ⟨h1, h2⟩ := area_ladder h ha
  have hJ := (mul_pos (mul_pos two_pos Real.pi_pos) (angMom_pos h ha)).ne'
  have e : innerArea M a / area M a = Real.exp (-(2 * rap M a)) := by
    rw [← div_div_div_cancel_right₀ (four_ne_zero (α := ℝ)) (innerArea M a) (area M a), h1, h2, mul_div_mul_left _ _ hJ, ← Real.exp_sub]
    congr 1; ring
  rw [e, compression, Real.log_exp, neg_neg]

/-- **One step of the ladder at fixed spin**: a boost by `s` dilates the area by `e^s`, going back is a compression by `s`, and the difference of the levels does not change. -/
theorem boost_step {M' a' s : ℝ} (h' : a' < M') (ha' : 0 < a') (hJ : angMom M' a' = angMom M a) (hs : rap M' a' = rap M a + s) :
    area M' a' = Real.exp s * area M a ∧ compression (area M a / area M' a') = s ∧ upLevel M' - dnLevel M' a' = upLevel M - dnLevel M a := by
  have h1 := (area_ladder h ha).1
  have h2 := (area_ladder h' ha').1
  have e : area M' a' = Real.exp s * area M a := by
    rw [hJ, hs, Real.exp_add] at h2
    linear_combination 4 * h2 - 4 * Real.exp s * h1
  refine ⟨e, ?_, by rw [level_gap, level_gap, hJ]⟩
  rw [e, div_mul_cancel_right₀ (area_pos h ha).ne', compression, Real.log_inv, neg_neg, Real.log_exp]

end hole

/-- **The bottom of the ladder**: on the extremal hole nothing moves the other way, and `A/4 = 2πM² = 2πJ`. -/
theorem rest_rung {M : ℝ} (hM : 0 < M) : dnLevel M M = 0 ∧ area M M / 4 = 2 * Real.pi * angMom M M := by
  have e : dnLevel M M = 0 := by unfold dnLevel angMom; ring
  refine ⟨e, ?_⟩
  rw [area_eq_levels hM hM.le le_rfl, e, sqrt_up hM, zero_div, Real.sqrt_zero, angMom]; ring

/-! ## 2. The golden rungs -/

/-- The mass of the golden rung `D = 1 + φ^{2n}`. -/
def goldM (n : ℕ) : ℝ := (Real.goldenRatio ^ (2 * n) + 1) / 4

/-- The spin parameter of the golden rung `D = 1 + φ^{2n}`. -/
def goldA (n : ℕ) : ℝ := √(Real.goldenRatio ^ (2 * n)) / 2

theorem one_lt_goldPow {n : ℕ} (hn : 1 ≤ n) : 1 < Real.goldenRatio ^ (2 * n) := one_lt_pow₀ Real.one_lt_goldenRatio (by omega)

/-- **On the golden rungs the rapidity is `n` golden steps**: `y = compression (φ⁻¹ⁿ) = n log φ`. -/
theorem golden_rap {n : ℕ} (hn : 1 ≤ n) : rap (goldM n) (goldA n) = compression (Real.goldenRatio⁻¹ ^ n) ∧ rap (goldM n) (goldA n) = n * Real.log Real.goldenRatio := by
  have h1 := foldKerr_rap (D := Real.goldenRatio ^ (2 * n) + 1) (by linarith [one_lt_goldPow hn])
  rw [add_sub_cancel_right, Real.log_pow] at h1
  have h2 : rap (goldM n) (goldA n) = n * Real.log Real.goldenRatio := by
    refine Eq.trans h1 ?_
    push_cast; ring
  exact ⟨by rw [h2, compression_inv_pow], h2⟩

theorem gold_sub {n : ℕ} (hn : 1 ≤ n) : goldA n < goldM n ∧ 0 < goldA n := by
  have h1 := one_lt_goldPow hn
  have h0 : 0 < Real.goldenRatio ^ (2 * n) := one_pos.trans h1
  have hs := Real.sqrt_pos.2 h0
  have hs1 : 1 < √(Real.goldenRatio ^ (2 * n)) := by rw [Real.lt_sqrt zero_le_one, one_pow]; exact h1
  have hsq := Real.sq_sqrt h0.le
  unfold goldA goldM
  exact ⟨by nlinarith, by positivity⟩

/-- **The count along the golden ladder**: `log (number of states) / (2πJ_n φⁿ) → 1`. -/
theorem golden_ladder_count :
    Tendsto (fun n : ℕ => Real.log (holeCount (goldM n) (goldA n)) / (2 * Real.pi * angMom (goldM n) (goldA n) * Real.goldenRatio ^ n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => Real.goldenRatio ^ (2 * n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio).comp (tendsto_id.const_mul_atTop' two_pos)
  refine (photon_count.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨h1, h2⟩ := gold_sub hn
  have e : Real.exp (rap (goldM n) (goldA n)) = Real.goldenRatio ^ n := by
    rw [(golden_rap hn).2, Real.exp_nat_mul, Real.exp_log Real.goldenRatio_pos]
  have h3 := (area_ladder h1 h2).1
  rw [e] at h3
  rw [← h3]
  rfl

end RH.StateCount
