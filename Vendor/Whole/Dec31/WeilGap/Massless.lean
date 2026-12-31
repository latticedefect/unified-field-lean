import Vendor.Whole.Dec31.WeilGap.ZeroSide
import Vendor.Whole.Nov17.HodgeCount.FarGhost
import Vendor.Whole.Nov21.HodgeKernel.HodgeKernel

/-!
# Massless: the bottom of the Weil form tends to `0` as the box grows

`PROOF.md` §2. The mollified cuts `e_X = ρ ⋆ Φ_X` of the kernel `Φ` of `ξ` (`RH.Door1.isWindow_molCut`,
`RH.Door1.weilBInf_molCut_self_tendsto_zero`) have `W(e_X) → 0` while `∫ e_X²` stays bounded below, so the bottom at their
levels tends to `0`; with `bottom_nonneg` and `bottom_antitone`, `bottom x → 0`.

The lower bound on `∫ e_X²`: take `ρ` the normed bump of radius `2` (so `ρ ≥ 0`, `∫ ρ = 1`). For `|w| ≤ 1` and `X ≥ 3`
the cut does not reach the support of `ρ(w − ·)`, so `e_X(w) = ∫ ρ(v) Φ(w − v) dv ≥ min_{[−3,3]} Φ =: m > 0`
(`xiKernel_pos`), and `∫ e_X² ≥ 2 m²`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology RH.Thesis RH.ConnectWeil RH.Connections.NullWindow

namespace RH.WeilGap

/-- The bump of radii `1`, `2` at `0`. -/
def massBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- The normed bump `ρ`, a window of level `e⁴`. -/
theorem massBump_window : IsWindow (Real.exp 4) (massBump.normed volume) := by
  have h := isWindow_normed massBump
  have h4 : 2 * massBump.rOut = 4 := by
    show (2 : ℝ) * 2 = 4
    norm_num
  rwa [h4] at h

/-- The normed bump has positive pole moment. -/
theorem massBump_poleMoment_pos : 0 < poleMoment (massBump.normed volume) := by
  have hw := massBump_window
  have hint := RH.ConnectWeil.int_pole hw
  have h1 : ∫ v, massBump.normed volume v * Real.exp (-1) ≤
      ∫ v, massBump.normed volume v * Real.exp (-v / 2) := by
    refine integral_mono (massBump.integrable_normed.mul_const _) hint fun v => ?_
    by_cases hv : v ∈ Function.support (massBump.normed volume)
    · rw [massBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hv
      have hv' := abs_lt.mp hv
      have h2 : massBump.rOut = 2 := rfl
      rw [h2] at hv'
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (massBump.nonneg_normed v)
    · have h0 : massBump.normed volume v = 0 := by simpa [Function.mem_support] using hv
      simp [h0]
  rw [integral_mul_const, massBump.integral_normed] at h1
  have := Real.exp_pos (-1)
  unfold poleMoment
  linarith

/-- For `|w| ≤ 1` and `X ≥ 3`, the mollified cut is at least the minimum `m` of `Φ` on `[−3, 3]`. -/
theorem molCut_ge {m : ℝ} (hm : ∀ u, |u| ≤ 3 → m ≤ xiKernel u) {X : ℝ} (hX : 3 ≤ X) {w : ℝ}
    (hw : |w| ≤ 1) : m ≤ mol (massBump.normed volume) (xiCut X) w := by
  rw [mol_apply]
  have hc := xiCut_isWindow (show 0 ≤ X by linarith)
  have hint : Integrable fun v => massBump.normed volume v * xiCut X (w - v) :=
    (massBump.continuous_normed.mul (hc.smooth.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      massBump.hasCompactSupport_normed.mul_right
  have h1 : ∫ v, massBump.normed volume v * m = m := by
    rw [integral_mul_const, massBump.integral_normed, one_mul]
  calc m = ∫ v, massBump.normed volume v * m := h1.symm
    _ ≤ ∫ v, massBump.normed volume v * xiCut X (w - v) := by
      refine integral_mono (massBump.integrable_normed.mul_const _) hint fun v => ?_
      by_cases hv : v ∈ Function.support (massBump.normed volume)
      · rw [massBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hv
        have hv' := abs_lt.mp hv
        have h2 : massBump.rOut = 2 := rfl
        rw [h2] at hv'
        have hw' := abs_le.mp hw
        have hu : |w - v| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [xiCut_eq (by linarith) (hu.trans hX)]
        exact mul_le_mul_of_nonneg_left (hm _ hu) (massBump.nonneg_normed v)
      · have h0 : massBump.normed volume v = 0 := by simpa [Function.mem_support] using hv
        simp [h0]

/-- For `X ≥ 3`, `∫ e_X² ≥ 2 m²`. -/
theorem integral_sq_molCut_ge {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ u, |u| ≤ 3 → m ≤ xiKernel u) {X : ℝ}
    (hX : 3 ≤ X) : 2 * m ^ 2 ≤ ∫ w, mol (massBump.normed volume) (xiCut X) w ^ 2 := by
  have hg := RH.Door1.isWindow_molCut (Real.one_le_exp (by norm_num)) massBump_window
    (show 0 ≤ X by linarith)
  have hle : ∀ w, Set.indicator (Icc (-1) 1) (fun _ => m ^ 2) w ≤
      mol (massBump.normed volume) (xiCut X) w ^ 2 := by
    intro w
    by_cases hw : w ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hw]
      exact pow_le_pow_left₀ hm0 (molCut_ge hm hX (abs_le.mpr hw)) 2
    · rw [Set.indicator_of_notMem hw]
      exact sq_nonneg _
  have hind : Integrable (Set.indicator (Icc (-1 : ℝ) 1) (fun _ : ℝ => m ^ 2)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  calc 2 * m ^ 2 = ∫ w, Set.indicator (Icc (-1 : ℝ) 1) (fun _ => m ^ 2) w := by
        rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
        ring
    _ ≤ _ := integral_mono hind (RH.Door1.window_sq_integrable hg) hle

/-- **The gap closes in infinite volume**: the bottom of the Weil form over unit windows of level `x` tends to `0` as
`x → ∞`. -/
theorem bottom_tendsto_zero : Tendsto RH.GroundExists.bottom atTop (𝓝 0) := by
  obtain ⟨u0, -, hmin⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) xiKernel_contDiff.continuous.continuousOn
  have hm0 : 0 < xiKernel u0 := RH.HodgeKernel.xiKernel_pos u0
  have hm : ∀ u, |u| ≤ 3 → xiKernel u0 ≤ xiKernel u := fun u hu => hmin (abs_le.mp hu)
  set m := xiKernel u0
  set Y : ℝ → ℝ := fun X => Real.exp 4 * Real.exp (2 * (X + 1)) with hYdef
  have hY1 : ∀ X : ℝ, 0 ≤ X → 1 < Y X := fun X hX => by
    have h1 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
    have h2 : 1 ≤ Real.exp (2 * (X + 1)) := Real.one_le_exp (by linarith)
    simp only [hYdef]
    nlinarith
  have hW : Tendsto (fun X : ℝ => weilBInf (mol (massBump.normed volume) (xiCut X))
      (mol (massBump.normed volume) (xiCut X))) atTop (𝓝 0) :=
    RH.Door1.weilBInf_molCut_self_tendsto_zero (Real.one_le_exp (by norm_num)) massBump_window
      (mul_ne_zero massBump_poleMoment_pos.ne' RH.Door1.poleMoment_xiKernel_ne_zero)
  have hbd : ∀ X : ℝ, 3 ≤ X → RH.GroundExists.bottom (Y X) ≤
      weilBInf (mol (massBump.normed volume) (xiCut X)) (mol (massBump.normed volume) (xiCut X)) /
        (2 * m ^ 2) := by
    intro X hX
    have hX0 : 0 ≤ X := by linarith
    have hg := RH.Door1.isWindow_molCut (Real.one_le_exp (by norm_num)) massBump_window hX0
    have hlow := RH.GroundExists.lowerAt_bottom (Y X) _ hg
    have hform : weilForm (Y X) (mol (massBump.normed volume) (xiCut X)) =
        weilBInf (mol (massBump.normed volume) (xiCut X)) (mol (massBump.normed volume) (xiCut X)) := by
      rw [weilBInf_eq_weilB (hY1 X hX0) le_rfl hg.support hg.support, weilB_self]
    have hI := integral_sq_molCut_ge hm0.le hm hX
    have hb0 := bottom_nonneg (hY1 X hX0)
    rw [le_div_iff₀ (by positivity)]
    calc RH.GroundExists.bottom (Y X) * (2 * m ^ 2)
        ≤ RH.GroundExists.bottom (Y X) * ∫ w, mol (massBump.normed volume) (xiCut X) w ^ 2 :=
          mul_le_mul_of_nonneg_left hI hb0
      _ ≤ _ := hlow
      _ = _ := hform
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact lt_of_lt_of_le ha (bottom_nonneg hx)
  · intro a ha
    have hW' := hW.div_const (2 * m ^ 2)
    rw [zero_div] at hW'
    obtain ⟨X, hXa, hX3⟩ := ((hW'.eventually (gt_mem_nhds ha)).and (eventually_ge_atTop (3 : ℝ))).exists
    filter_upwards [eventually_ge_atTop (Y X)] with x hx
    exact lt_of_le_of_lt ((bottom_antitone (hY1 X (by linarith)) hx).trans (hbd X hX3)) hXa

end RH.WeilGap
