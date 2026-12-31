import Vendor.Whole.Dec31.WeilGap.CutRate

/-!
# Rate: the gap closes exponentially fast in the level

`PROOF.md` §4. The mollified cut `e_X = ρ ⋆ Φ_X` is a window of level `x = e^{2X+6}` with `∫ e_X² ≥ 2m²`
(`integral_sq_molCut_ge`) and `|W_x(e_X)| ≤ C e^{4X} e^{−(π/2) e^{2X}}` (`weilBInf_molCut_self_le`). With
`e^{2X} = x/e⁶`:

* **`bottom_le_exp`**: `bottom x ≤ C x² e^{−π x/(2e⁶)}` for every `x ≥ e¹²`.

So the gap closes exponentially in the level `x`, which is double-exponentially in the size `L = log x / 2` of the box:
the kernel of `ξ`, `Φ(u) ≈ e^{9|u|/2 − π e^{2|u|}}`, is what the box cuts off, and what it cuts off is that small. The
receipts' numbers (`compute/receipts/2026-11-12_door_ground_states`: `9.0·10⁻²` at `x = 1.5`, `1.3·10⁻³` at `2`,
`5.5·10⁻⁸` at `3`, `7.6·10⁻¹³` at `4`) fall like `e^{−11x}`, faster than this bound's `e^{−0.0039x}`; the exponential law
is the shape, the constant is not sharp. No lower bound is proved: `bottom_pos` is qualitative.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology RH.Thesis RH.ConnectWeil RH.Connections.NullWindow

namespace RH.WeilGap

/-- **The gap closes exponentially fast in the level**: `bottom x ≤ C x² e^{−π x/(2e⁶)}` for every `x ≥ e¹²`. -/
theorem bottom_le_exp : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, Real.exp 12 ≤ x →
    RH.GroundExists.bottom x ≤ C * x ^ 2 * Real.exp (-(Real.pi / (2 * Real.exp 6) * x)) := by
  obtain ⟨C, hC0, hC⟩ := weilBInf_molCut_self_le
  obtain ⟨u0, -, hmin⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) xiKernel_contDiff.continuous.continuousOn
  have hm0 : 0 < xiKernel u0 := RH.HodgeKernel.xiKernel_pos u0
  have hm : ∀ u, |u| ≤ 3 → xiKernel u0 ≤ xiKernel u := fun u hu => hmin (abs_le.mp hu)
  set m := xiKernel u0
  refine ⟨C * Real.exp (-12) / (2 * m ^ 2), by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set X : ℝ := (Real.log x - 6) / 2 with hXdef
  have hlog : 12 ≤ Real.log x := by
    rw [← Real.log_exp 12]; exact Real.log_le_log (Real.exp_pos _) hx
  have hX3 : 3 ≤ X := by rw [hXdef]; linarith
  have hX0 : 0 ≤ X := by linarith
  -- the level of the mollified cut is `x`
  have hlev : Real.exp 4 * Real.exp (2 * (X + 1)) = x := by
    rw [← Real.exp_add, show 4 + 2 * (X + 1) = Real.log x by rw [hXdef]; ring, Real.exp_log hx0]
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx
  have hg := RH.Door1.isWindow_molCut (Real.one_le_exp (by norm_num)) massBump_window hX0
  rw [hlev] at hg
  set e := mol (massBump.normed volume) (xiCut X)
  have hform : weilForm x e = weilBInf e e := by
    rw [weilBInf_eq_weilB hx1 le_rfl hg.support hg.support, weilB_self]
  have hI := integral_sq_molCut_ge hm0.le hm hX3
  have hlow := RH.GroundExists.lowerAt_bottom x e hg
  have hb0 := bottom_nonneg hx1
  -- `bottom x · 2m² ≤ bottom x · ∫ e² ≤ W_x(e) ≤ |B_∞(e, e)|`
  have hb : RH.GroundExists.bottom x * (2 * m ^ 2) ≤ |weilBInf e e| :=
    calc RH.GroundExists.bottom x * (2 * m ^ 2) ≤ RH.GroundExists.bottom x * ∫ w, e w ^ 2 :=
          mul_le_mul_of_nonneg_left hI hb0
      _ ≤ weilForm x e := hlow
      _ = weilBInf e e := hform
      _ ≤ |weilBInf e e| := le_abs_self _
  have hB := hC X hX0
  -- `e^{4X} = x² e^{−12}` and `e^{2X} = x e^{−6}`
  have h4 : Real.exp (4 * X) = x ^ 2 * Real.exp (-12) := by
    have : 4 * X = 2 * Real.log x + (-12) := by rw [hXdef]; ring
    rw [this, Real.exp_add, show 2 * Real.log x = Real.log x + Real.log x by ring, Real.exp_add, Real.exp_log hx0]
    ring
  have h2 : Real.pi / 2 * Real.exp (2 * X) = Real.pi / (2 * Real.exp 6) * x := by
    have : 2 * X = Real.log x + (-6) := by rw [hXdef]; ring
    rw [this, Real.exp_add, Real.exp_log hx0, Real.exp_neg]
    field_simp
  rw [h4, h2] at hB
  have hm2 : 0 < 2 * m ^ 2 := by positivity
  rw [show C * Real.exp (-12) / (2 * m ^ 2) * x ^ 2 * Real.exp (-(Real.pi / (2 * Real.exp 6) * x))
      = (C * (x ^ 2 * Real.exp (-12)) * Real.exp (-(Real.pi / (2 * Real.exp 6) * x))) / (2 * m ^ 2) by ring]
  rw [le_div_iff₀ hm2]
  exact hb.trans hB

end RH.WeilGap
