import Vendor.Whole.Dec27.DefectClimb.CodeWords
import Vendor.Whole.Dec25.WeakCoupling.BlockedArea

/-!
# The small box and the big box, in the angle of the flux

Tom, 2026-12-27: "I want the math lean to fix and are we gettin gthe mas gap"; "small box big box".

**What the tree had**, used by name: the partition function of the torus with a plane of signs, `torusS`, and without, `torusW`; bond moving with signs, exact on the moved lattice (`decimation_sign`), so that the big torus is at most the
small one with the blocked weight, with the signs (`torusS_le_mkStep`) and without (`torusW_le_mkStep`); the blocked theory confines the flux at every coupling (`blocked_flux_area`); `seam_levels`; the angle of a flux
sector, `fluxOff`, and `weak_box_angle`, `pure_box_angle` (`CodeWords.lean`). `RH.SameTable` has the step for the purity of the box; here it is for the flux.

`SignedTorus.lean` says: "two upper bounds do not bound a ratio". This file writes down what is missing between them.

* `twist ω L q`: the torus with the plane of signs over the torus without. **`twist_is_angle`**: for Wilson's weight it is `tanh` of the angle of the flux.
* `heat`, `twistHeat`: what bond moving gives up on the torus without the signs, and with them; both are at least 0 (`heat_nonneg`, `twistHeat_nonneg`). `excess = twistHeat − heat`.
* **`twist_step`**: the big box's twist is the small box's times `e^{−excess}`. **`big_ge_small_iff`**: the big box is at least as far along as the small one exactly when **the heat does not see the twist**: the box with the
  signs loses no more than the box without.
* **`twist_chain`**: over `k` steps the excesses add up.
* **`small_box_twist`**: at every `β ≥ 0` the small box, blocked often enough, has a twist within any `x` of 1, for every side. So the small end has an angle as large as one likes, with no hypothesis.
* **`flux_passes_of_heat`**: so at every `β ≥ 0`, if the excesses of the steps add up to at most `¼`, the angle of Wilson's flux on the big box has passed 1: `tanh 1 ≤ twist`, and the flux sector is at most `e^{−2}` of the other
  (`flux_ratio_of_heat`). `passes_iff`: the exact condition for any angle.
* **`excess_ge`**, **`excess_is_flux_energy`**: the sum of the excesses is the free energy of the flux on the big box, `−log (W/Z)`, up to `−log (1 − x)`. It is never less than about 0, so the open side is the bound from above.

**What it says of the mass gap.** Not proved at weak coupling. The gap at `β` follows from `K` inequalities on the heat of the plain box, that it is at most additive in the period (`RH.SameTable.uniformGap_of_heat`). For the flux, half of what
the gap needs, the condition is weaker and is here exact: the heat has to be blind to the twist, up to `¼` in all. The other half is the states without flux (`RH.OneBox.smallBox_of_sectors3`).

**Triviality check.** `twist_step`, `twist_chain` and `passes_iff` are algebra, and `excess_is_flux_energy` says so: the sum of the excesses is not a new quantity but the energy of the flux itself, spread over the steps. What is not algebra is
`small_box_twist`, which is `blocked_flux_area`, and the sign `excess_ge`, which uses `W ≤ Z`. The ratio of the twisted and the plain partition function under decimation is the
quantity of Tomboulis's 2007 argument for confinement, to which Ito and Seiler objected; ym_gap's `ModelRate.lean` and `BondMoving.lean` give its reading of that objection, from memory and not from the papers. Nothing here answers it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open RH.WeakCoupling RH.HurwitzGauge RH.ToricCode RH.OneBox RH.CubeGlue StatementsV3
open Real

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### One step -/

theorem torusS_pos (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (w : Face L → ZMod 2) : 0 < torusS ω L w := by
  unfold torusS partS
  exact (continuous_prodS ω _ _ _).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun U => (prodS_pos ω _ _ _ U).le) (x := 1) (prodS_pos ω _ _ _ 1).ne'

/-- **The twist of the box**: the partition function with a plane of signs over the one without. -/
def twist (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (q : Pair) : ℝ := torusS ω L (planeSeam q 0 0) / torusW ω L

theorem twist_pos (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (q : Pair) : 0 < twist ω L q := div_pos (torusS_pos _ _ _) (torusW_pos _ _)

theorem twist_cast (ω : PlaqWeight 2) {L L' : ℕ} [NeZero L] [NeZero L'] (h : L = L') (q : Pair) : twist ω L q = twist ω L' q := by
  subst h; rfl

/-- The heat of the step on the plain box: what bond moving gives up. The small box has side `m`, the big one `2m`. -/
def heat (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] : ℝ := Real.log (torusW (mkStep ω) m) - Real.log (torusW ω (2 * m))

/-- The heat of the step on the box with the plane of signs. -/
def twistHeat (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] (q : Pair) : ℝ :=
  Real.log (torusS (mkStep ω) m (planeSeam q 0 0)) - Real.log (torusS ω (2 * m) (planeSeam q 0 0))

/-- **How much more the twisted box loses than the plain one.** -/
def excess (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] (q : Pair) : ℝ := twistHeat ω m q - heat ω m

theorem heat_nonneg (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] : 0 ≤ heat ω m :=
  sub_nonneg.2 (Real.log_le_log (torusW_pos _ _) (torusW_le_mkStep ω m))

theorem twistHeat_nonneg (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] (q : Pair) : 0 ≤ twistHeat ω m q :=
  sub_nonneg.2 (Real.log_le_log (torusS_pos _ _ _) (torusS_le_mkStep ω m q 0 0 0 0))

/-- **The big box's twist is the small box's times `e^{−excess}`.** -/
theorem twist_step (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] (q : Pair) :
    twist ω (2 * m) q = twist (mkStep ω) m q * exp (-excess ω m q) := by
  have a := torusS_pos ω (2 * m) (planeSeam q 0 0)
  have b := torusW_pos ω (2 * m)
  have c := torusS_pos (mkStep ω) m (planeSeam q 0 0)
  have d := torusW_pos (mkStep ω) m
  unfold twist excess twistHeat heat
  rw [show -(Real.log (torusS (mkStep ω) m (planeSeam q 0 0)) - Real.log (torusS ω (2 * m) (planeSeam q 0 0)) -
      (Real.log (torusW (mkStep ω) m) - Real.log (torusW ω (2 * m)))) =
      Real.log (torusS ω (2 * m) (planeSeam q 0 0)) + Real.log (torusW (mkStep ω) m) -
        (Real.log (torusS (mkStep ω) m (planeSeam q 0 0)) + Real.log (torusW ω (2 * m))) by ring,
    exp_sub, exp_add, exp_add, exp_log a, exp_log b, exp_log c, exp_log d]
  field_simp

/-- **The big box is at least as far along as the small one exactly when the heat does not see the twist.** -/
theorem big_ge_small_iff (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)] (q : Pair) :
    twist (mkStep ω) m q ≤ twist ω (2 * m) q ↔ twistHeat ω m q ≤ heat ω m := by
  have h := twist_pos (mkStep ω) m q
  rw [twist_step, le_mul_iff_one_le_right h, Real.one_le_exp_iff]
  unfold excess
  constructor <;> intro h' <;> linarith

/-! ### The chain -/

/-- The excesses of `k` steps, from the weight `ω` on the side `2^k m` to its `k`-fold blocked weight on the side `m`. -/
def totalExcess (q : Pair) (m : ℕ) [NeZero m] : ℕ → PlaqWeight 2 → ℝ
  | 0, _ => 0
  | k + 1, ω =>
    have : NeZero (2 ^ k * m) := ⟨mul_ne_zero (by positivity) (NeZero.ne m)⟩
    have : NeZero (2 * (2 ^ k * m)) := ⟨mul_ne_zero two_ne_zero (NeZero.ne _)⟩
    excess ω (2 ^ k * m) q + totalExcess q m k (mkStep ω)

/-- **Over `k` steps the excesses add up.** -/
theorem twist_chain (q : Pair) (m : ℕ) [NeZero m] (k : ℕ) : ∀ (ω : PlaqWeight 2) [NeZero (2 ^ k * m)],
    twist ω (2 ^ k * m) q = twist (mkIter k ω) m q * exp (-totalExcess q m k ω) := by
  induction k with
  | zero =>
    intro ω _
    rw [totalExcess, neg_zero, exp_zero, mul_one, mkIter_zero]
    exact twist_cast ω (by simp) q
  | succ k ih =>
    intro ω _
    have i1 : NeZero (2 ^ k * m) := ⟨mul_ne_zero (by positivity) (NeZero.ne m)⟩
    have i2 : NeZero (2 * (2 ^ k * m)) := ⟨mul_ne_zero two_ne_zero (NeZero.ne _)⟩
    have e : mkIter (k + 1) ω = mkIter k (mkStep ω) := Function.iterate_succ_apply _ _ _
    rw [twist_cast ω (show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring) q, twist_step, ih (mkStep ω), e, totalExcess, mul_assoc, ← exp_add]
    congr 2; ring

/-! ### The two ends -/

/-- **The small end is confined at every coupling**: blocked often enough, the twist is within `x` of 1 on every side. -/
theorem small_box_twist {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ (m : ℕ) [NeZero m] (q : Pair), 1 - x ≤ twist (mkIter k (wilson 2 hβ)) m q := by
  obtain ⟨k₀, h⟩ := blocked_flux_area hβ hx0 hx1
  refine ⟨k₀, fun k hk m _ q => ?_⟩
  have h1 := h k hk m q 0 0
  have hW := torusW_pos (mkIter k (wilson 2 hβ)) m
  have h2 : x ^ m ^ 2 ≤ x := pow_le_of_le_one hx0.le hx1.le (pow_ne_zero 2 (NeZero.ne m))
  unfold twist
  rw [le_div_iff₀ hW]
  nlinarith [mul_le_mul_of_nonneg_left h2 hW.le]

/-- For Wilson's weight the twist is that of the word of the plane, at most 1. -/
theorem twist_wilson {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (q : Pair) :
    twist (wilson 2 hβ) L q = wordZ (planeSeam (L := L) q 0 0) β / wilsonPartitionFunction 2 L β := by
  unfold twist; rw [torusS_wilson, torusW_wilson]

theorem twist_wilson_le {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} [NeZero L] (hL : 2 ≤ L) (q : Pair) : twist (wilson 2 hβ) L q ≤ 1 := by
  rw [twist_wilson, div_le_one (wilsonPartitionFunction_pos 2 L β)]
  exact wordZ_planeSeam_le hL q 0 0 hβ

/-- The two sectors of the box from its twist. -/
theorem sectors_of_twist {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (q : Pair) :
    boxZ 2 β L L L L = wilsonPartitionFunction 2 L β ∧
      fluxZ 2 negOne_central negOne_sq β L L L L = wilsonPartitionFunction 2 L β * (1 - twist (wilson 2 hβ) L q) / 2 ∧
      noFluxZ 2 negOne_central negOne_sq β L L L L = wilsonPartitionFunction 2 L β * (1 + twist (wilson 2 hβ) L q) / 2 := by
  obtain ⟨h1, h2⟩ := seam_levels q 0 0 (L := L) β
  have hZ := wilsonPartitionFunction_pos 2 L β
  refine ⟨boxZ_wilson 2 L β, ?_, ?_⟩
  · rw [h2, twist_wilson]; field_simp
  · rw [h1, twist_wilson]; field_simp

/-- **The twist is `tanh` of the angle of the flux.** -/
theorem twist_is_angle {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} [NeZero L] (hL : 2 ≤ L) (q : Pair) (hF : 0 < fluxZ 2 negOne_central negOne_sq β L L L L) :
    tanh (fluxOff (boxZ 2 β L L L L) (fluxZ 2 negOne_central negOne_sq β L L L L)) = twist (wilson 2 hβ) L q := by
  obtain ⟨h1, h2, -⟩ := sectors_of_twist hβ L q
  have hZ := wilsonPartitionFunction_pos 2 L β
  have h3 := ((fluxBox_boxZ 2 negOne_central negOne_sq hβ).lt_half L L L L hL).le
  rw [(fluxOff_eq hF h3).2.1, h1, h2]
  field_simp; ring

/-! ### What the heat has to satisfy -/

/-- **The exact condition**, for any level `y` of the twist: the excesses add up to at most `log (small end / y)`. -/
theorem passes_iff (ω : PlaqWeight 2) (q : Pair) (m k : ℕ) [NeZero m] [NeZero (2 ^ k * m)] {y : ℝ} (hy : 0 < y) :
    y ≤ twist ω (2 ^ k * m) q ↔ totalExcess q m k ω ≤ Real.log (twist (mkIter k ω) m q / y) := by
  have h := twist_pos (mkIter k ω) m q
  rw [twist_chain, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), Real.le_log_iff_exp_le (div_pos h hy), le_div_iff₀ hy, mul_comm]

theorem tanh_one_lt : tanh 1 < 77 / 100 := by
  have h1 := exp_one_lt_d9
  have h2 := exp_one_gt_d9
  have e1 : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
  have hp := exp_pos (-1)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, div_div_div_cancel_right₀ two_ne_zero, div_lt_iff₀ (by positivity)]
  nlinarith

theorem exp_quarter_gt : 778 / 1000 < exp (-(1 / 4)) := by
  have h1 := exp_one_lt_d9
  have h2 : exp (1 / 4) ^ 4 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have h3 : exp (1 / 4) < 1.2845 := by
    by_contra hc
    have h4 := pow_le_pow_left₀ (by norm_num) (not_lt.1 hc) 4
    rw [h2] at h4; norm_num at h4; linarith
  rw [exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]
  norm_num at h3 ⊢; linarith

/-- **The angle of Wilson's flux passes 1 on the big box, if the heat is blind to the twist up to `¼` in all.** At every `β ≥ 0`, for every number of steps from some one on, every small side `m` and every plane. The small end is proved. -/
theorem flux_passes_of_heat {β : ℝ} (hβ : 0 ≤ β) : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ (m : ℕ) [NeZero m] [NeZero (2 ^ k * m)] (q : Pair),
    totalExcess q m k (wilson 2 hβ) ≤ 1 / 4 → tanh 1 < twist (wilson 2 hβ) (2 ^ k * m) q := by
  obtain ⟨k₀, h⟩ := small_box_twist hβ (x := 1 / 100) (by norm_num) (by norm_num)
  refine ⟨k₀, fun k hk m _ _ q he => ?_⟩
  have h1 := h k hk m q
  have h2 : exp (-(1 / 4)) ≤ exp (-totalExcess q m k (wilson 2 hβ)) := exp_le_exp.2 (by linarith)
  have h3 := exp_quarter_gt
  have h4 := tanh_one_lt
  rw [twist_chain]
  have h5 := mul_le_mul h1 h2 (exp_pos _).le (twist_pos _ _ _).le
  norm_num at h5 ⊢
  linarith

/-- The same on the two sectors of the big box: the one with flux is below `e^{−2}` of the other. -/
theorem flux_ratio_of_heat {β : ℝ} (hβ : 0 ≤ β) : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ (m : ℕ) [NeZero m] [NeZero (2 ^ k * m)] (q : Pair),
    totalExcess q m k (wilson 2 hβ) ≤ 1 / 4 →
      fluxZ 2 negOne_central negOne_sq β (2 ^ k * m) (2 ^ k * m) (2 ^ k * m) (2 ^ k * m) <
        exp (-2) * noFluxZ 2 negOne_central negOne_sq β (2 ^ k * m) (2 ^ k * m) (2 ^ k * m) (2 ^ k * m) := by
  obtain ⟨k₀, h⟩ := flux_passes_of_heat hβ
  refine ⟨k₀, fun k hk m _ _ q he => ?_⟩
  have h1 := h k hk m q he
  obtain ⟨-, h2, h3⟩ := sectors_of_twist hβ (2 ^ k * m) q
  have hZ := wilsonPartitionFunction_pos 2 (2 ^ k * m) β
  rw [h2, h3]
  generalize twist (wilson 2 hβ) (2 ^ k * m) q = y at *
  have hc : 0 < exp 1 + exp (-1) := by positivity
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, div_div_div_cancel_right₀ two_ne_zero, div_lt_iff₀ hc] at h1
  have e1 : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
  have e2 : exp (-2) = exp (-1) * exp (-1) := by rw [← exp_add]; norm_num
  have hp := exp_pos (-1)
  have key : 1 - y < exp (-2) * (1 + y) := by
    rw [e2]; nlinarith [mul_lt_mul_of_pos_left h1 hp]
  have := mul_lt_mul_of_pos_left key hZ
  linarith

/-! ### The sum of the excesses is the energy of the flux -/

/-- **The excesses cannot add up to much less than 0**: over the whole chain the twisted box loses at least as much as the plain one, up to `−log (1 − x)`. -/
theorem excess_ge {β : ℝ} (hβ : 0 ≤ β) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ (m : ℕ) [NeZero m] [NeZero (2 ^ k * m)] (q : Pair),
    2 ≤ 2 ^ k * m → Real.log (1 - x) ≤ totalExcess q m k (wilson 2 hβ) := by
  obtain ⟨k₀, h⟩ := small_box_twist hβ hx0 hx1
  refine ⟨k₀, fun k hk m _ _ q hL => ?_⟩
  have h1 := twist_wilson_le hβ hL q
  rw [twist_chain, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h1
  exact (Real.log_le_iff_le_exp (by linarith)).2 ((h k hk m q).trans h1)

/-- **The sum of the excesses is the free energy of the flux on the big box**, `−log (W/Z)`, less that of the small box. -/
theorem excess_is_flux_energy (ω : PlaqWeight 2) (q : Pair) (m k : ℕ) [NeZero m] [NeZero (2 ^ k * m)] :
    totalExcess q m k ω = -Real.log (twist ω (2 ^ k * m) q) - -Real.log (twist (mkIter k ω) m q) := by
  rw [twist_chain, Real.log_mul (twist_pos _ _ _).ne' (exp_pos _).ne', Real.log_exp]; ring

end RH.DefectClimb

end
