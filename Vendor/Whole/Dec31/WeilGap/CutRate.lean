import Vendor.Whole.Dec31.WeilGap.TailRate
import Vendor.Whole.Dec31.WeilGap.Massless

/-!
# CutRate: the mollified cut of the kernel is null up to a double-exponentially small error

`PROOF.md` §4. With `e_X = ρ ⋆ Φ_X` (`ρ` the normed bump of `Massless`), `B_∞(e_X, e_X) = B_∞(Φ_X, ρ ⋆ e_X)`
(`RH.Connections.NullWindow.weilBInf_mol`), and `abs_weilBInf_xiCut_le` bounds it by the tail's weighted `L¹` norms
times quantities of `ρ ⋆ e_X` that are bounded uniformly in `X`, except the factor `y^{3/2} = O(e^{3X})` of its level.
With `TailRate` the whole is `O(e^{4X} e^{−(π/2) e^{2X}})`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology RH.Thesis RH.Connections.NullWindow

namespace RH.WeilGap

/-- `|ρ ⋆ f| ≤ ∫ |ρ| · sup |f|`. -/
theorem abs_mol_le_integral_mul {ρ f : ℝ → ℝ} (hρ : Integrable ρ) {S : ℝ} (hS : ∀ u, |f u| ≤ S) (w : ℝ) :
    |mol ρ f w| ≤ (∫ v, |ρ v|) * S := by
  rw [mol_apply]
  have hpt : ∀ v, ‖ρ v * f (w - v)‖ ≤ |ρ v| * S := fun v => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hS _) (abs_nonneg _)
  have key := norm_integral_le_of_norm_le (f := fun v => ρ v * f (w - v)) (hρ.abs.mul_const S)
    (Eventually.of_forall hpt)
  rw [integral_mul_const] at key
  exact key

/-- **The mollified cut is null up to a double-exponentially small error.** -/
theorem weilBInf_molCut_self_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 ≤ X →
    |weilBInf (mol (massBump.normed volume) (xiCut X)) (mol (massBump.normed volume) (xiCut X))| ≤
      C * Real.exp (4 * X) * Real.exp (-(Real.pi / 2 * Real.exp (2 * X))) := by
  have hρ : IsWindow (Real.exp 4) (massBump.normed volume) := massBump_window
  have hyρ : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hρi : Integrable (massBump.normed volume) := RH.Door1.window_integrable' hρ
  have hρc := hρ.smooth.continuous
  have hρs := RH.Thesis.CC.window_hasCompactSupport hρ
  obtain ⟨R, hR⟩ := window_bounded hρ
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  obtain ⟨K1, hK10, hK1⟩ := xiTail_weight_le_dexp (1 / 2)
  obtain ⟨K0, hK00, hK0⟩ := xiTail_weight_le_dexp 0
  obtain ⟨K3, hK30, hK3⟩ := xiTail_weight_le_dexp 3
  set Iρ : ℝ := ∫ v, |massBump.normed volume v| with hIρ
  set IK : ℝ := ∫ u, |xiKernel u| with hIK
  set Pρ : ℝ := |poleMoment (massBump.normed volume)| with hPρ
  set PK : ℝ := |poleMoment xiKernel| with hPK
  set Aρ : ℝ := ∫ τ in Ioi (0 : ℝ), |cosTransform (massBump.normed volume) τ * archKernel τ| with hAρ
  set Z : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hZ
  have hIρ0 : 0 ≤ Iρ := integral_nonneg fun _ => abs_nonneg _
  have hIK0 : 0 ≤ IK := integral_nonneg fun _ => abs_nonneg _
  have hPρ0 : 0 ≤ Pρ := abs_nonneg _
  have hPK0 : 0 ≤ PK := abs_nonneg _
  have hAρ0 : 0 ≤ Aρ := integral_nonneg fun _ => abs_nonneg _
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n => by positivity
  set H : ℝ := Iρ * (R * IK) with hH
  have hH0 : 0 ≤ H := mul_nonneg hIρ0 (mul_nonneg hR0 hIK0)
  set C1 : ℝ := 2 * (Pρ * (Pρ * (PK + K1))) * K1 with hC1
  set C2 : ℝ := 1 / Real.pi * (K0 * (Iρ * IK * Aρ)) with hC2
  set C3 : ℝ := 2 * (H * Real.exp 15 * K3) * Z with hC3
  have hC10 : 0 ≤ C1 := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  refine ⟨C1 + C2 + C3, by linarith, fun X hX => ?_⟩
  set D : ℝ := Real.exp (-(Real.pi / 2 * Real.exp (2 * X))) with hD
  set E : ℝ := Real.exp (4 * X) with hE
  have hD0 : 0 ≤ D := (Real.exp_pos _).le
  have hD1 : D ≤ 1 := by
    rw [hD, Real.exp_le_one_iff]
    have := Real.exp_pos (2 * X)
    have := Real.pi_pos
    nlinarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hED : D ≤ E * D := le_mul_of_one_le_left hD0 hE1
  -- the mollified cut and its mollification
  have he : IsWindow (Real.exp 4 * Real.exp (2 * (X + 1))) (mol (massBump.normed volume) (xiCut X)) :=
    RH.Door1.isWindow_molCut hyρ hρ hX
  have hei : Integrable (mol (massBump.normed volume) (xiCut X)) := RH.Door1.window_integrable' he
  rw [weilBInf_mol hρ (xiCut_isWindow hX) hei he.support]
  have hw : IsWindow (Real.exp 4 * (Real.exp 4 * Real.exp (2 * (X + 1))))
      (mol (massBump.normed volume) (mol (massBump.normed volume) (xiCut X))) :=
    isWindow_mol (Real.exp_pos _) (by positivity) hρ he.even he.support hei.locallyIntegrable
  have hylog : Real.exp 4 * (Real.exp 4 * Real.exp (2 * (X + 1))) = Real.exp (2 * X + 10) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hy : 1 < Real.exp 4 * (Real.exp 4 * Real.exp (2 * (X + 1))) := by
    rw [hylog, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  -- the sup
  have hcutI : (∫ u, |xiCut X u|) ≤ IK :=
    integral_mono (xiCut_integrable X).abs xiKernel_integrable.abs (fun u => abs_xiCut_le X u)
  have hesup : ∀ u, |mol (massBump.normed volume) (xiCut X) u| ≤ R * IK := fun u =>
    (abs_mol_le hR (xiCut_integrable X) u).trans (mul_le_mul_of_nonneg_left hcutI hR0)
  have hHw : ∀ w, |mol (massBump.normed volume) (mol (massBump.normed volume) (xiCut X)) w| ≤ H :=
    fun w => abs_mol_le_integral_mul hρi hesup w
  have main := abs_weilBInf_xiCut_le hy hw hHw hX
  -- the tails
  have t1 : (∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|)) ≤ K1 * D := hK1 X hX
  have t2 : (∫ u, |xiTail X u|) ≤ K0 * D := by
    have h := hK0 X hX
    simp only [zero_mul, Real.exp_zero, mul_one] at h
    exact h
  have t3 : (∫ w, |xiTail X w| * Real.exp (3 * |w|)) ≤ K3 * D := hK3 X hX
  have hT1 : 0 ≤ ∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|) :=
    integral_nonneg fun u => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hT2 : 0 ≤ ∫ u, |xiTail X u| := integral_nonneg fun u => abs_nonneg _
  have hT3 : 0 ≤ ∫ w, |xiTail X w| * Real.exp (3 * |w|) :=
    integral_nonneg fun u => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  -- the pole moment
  have hcutP : |poleMoment (xiCut X)| ≤ PK + K1 := by
    have h1 := abs_poleMoment_sub_xiCut_le X
    have h2 := abs_sub_abs_le_abs_sub (poleMoment (xiCut X)) (poleMoment xiKernel)
    rw [abs_sub_comm] at h2
    have h3 : (∫ u, |xiKernel u - xiCut X u| * Real.exp (1 / 2 * |u|)) ≤ K1 := t1.trans
      (mul_le_of_le_one_right hK10 hD1)
    linarith
  have hpw : |poleMoment (mol (massBump.normed volume) (mol (massBump.normed volume) (xiCut X)))|
      ≤ Pρ * (Pρ * (PK + K1)) := by
    rw [poleMoment_mol _ _ (RH.ConnectWeil.int_pole hρ) (RH.ConnectWeil.int_pole he),
      RH.Door1.poleMoment_molCut hρ hX, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcutP hPρ0) hPρ0
  -- the archimedean integral
  have hintρ : IntegrableOn (fun τ : ℝ => cosTransform (massBump.normed volume) τ * archKernel τ) (Ioi 0) :=
    window_cos_arch_integrable hρ
  have haw : (∫ τ in Ioi (0 : ℝ), |cosTransform (mol (massBump.normed volume)
      (mol (massBump.normed volume) (xiCut X))) τ * archKernel τ|) ≤ Iρ * IK * Aρ := by
    rw [hAρ, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun τ => abs_nonneg _)
      ((Integrable.abs hintρ).const_mul (Iρ * IK)) (Eventually.of_forall fun τ => ?_)
    show |cosTransform (mol (massBump.normed volume) (mol (massBump.normed volume) (xiCut X))) τ
      * archKernel τ| ≤ Iρ * IK * |cosTransform (massBump.normed volume) τ * archKernel τ|
    rw [cosTransform_mol hρc hρs hρ.even hei, cosTransform_mol hρc hρs hρ.even (xiCut_integrable X)]
    have h1 := abs_cosTransform_le_integral hρi τ
    have h2 := abs_cosTransform_xiCut_le X τ
    simp only [abs_mul]
    calc |cosTransform (massBump.normed volume) τ| * (|cosTransform (massBump.normed volume) τ|
          * |cosTransform (xiCut X) τ|) * |archKernel τ|
        ≤ |cosTransform (massBump.normed volume) τ| * (Iρ * IK) * |archKernel τ| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (abs_nonneg _) hIρ0) (abs_nonneg _)) (abs_nonneg _)
      _ = Iρ * IK * (|cosTransform (massBump.normed volume) τ| * |archKernel τ|) := by ring
  have hI0 : 0 ≤ ∫ τ in Ioi (0 : ℝ), |cosTransform (mol (massBump.normed volume)
      (mol (massBump.normed volume) (xiCut X))) τ * archKernel τ| := integral_nonneg fun τ => abs_nonneg _
  -- the level
  have hlev : Real.exp (3 * (Real.log (Real.exp 4 * (Real.exp 4 * Real.exp (2 * (X + 1)))) / 2))
      = Real.exp 15 * Real.exp (3 * X) := by
    rw [hylog, Real.log_exp, ← Real.exp_add]; congr 1; ring
  have h3E : Real.exp (3 * X) ≤ E := Real.exp_le_exp.mpr (by linarith)
  -- the three terms
  have s1 : 2 * |poleMoment (mol (massBump.normed volume) (mol (massBump.normed volume) (xiCut X)))|
      * (∫ u, |xiTail X u| * Real.exp (1 / 2 * |u|)) ≤ C1 * (E * D) := by
    calc _ ≤ 2 * (Pρ * (Pρ * (PK + K1))) * (K1 * D) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpw (by norm_num)) t1 hT1 (by positivity)
      _ = C1 * D := by rw [hC1]; ring
      _ ≤ C1 * (E * D) := mul_le_mul_of_nonneg_left hED hC10
  have s2 : 1 / Real.pi * ((∫ u, |xiTail X u|) * ∫ τ in Ioi (0 : ℝ), |cosTransform (mol (massBump.normed volume)
      (mol (massBump.normed volume) (xiCut X))) τ * archKernel τ|) ≤ C2 * (E * D) := by
    calc _ ≤ 1 / Real.pi * ((K0 * D) * (Iρ * IK * Aρ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul t2 haw hI0 (by positivity)) (by positivity)
      _ = C2 * D := by rw [hC2]; ring
      _ ≤ C2 * (E * D) := mul_le_mul_of_nonneg_left hED hC20
  have s3 : 2 * (H * Real.exp (3 * (Real.log (Real.exp 4 * (Real.exp 4 * Real.exp (2 * (X + 1)))) / 2))
      * ∫ w, |xiTail X w| * Real.exp (3 * |w|)) * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 ≤ C3 * (E * D) := by
    rw [hlev]
    calc 2 * (H * (Real.exp 15 * Real.exp (3 * X)) * ∫ w, |xiTail X w| * Real.exp (3 * |w|)) * Z
        ≤ 2 * (H * (Real.exp 15 * E) * (K3 * D)) * Z := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hZ0
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3E (Real.exp_pos _).le) hH0) t3 hT3 (by positivity)
      _ = C3 * (E * D) := by rw [hC3]; ring
  calc _ ≤ C1 * (E * D) + C2 * (E * D) + C3 * (E * D) := main.trans (add_le_add (add_le_add s1 s2) s3)
    _ = (C1 + C2 + C3) * E * D := by ring

end RH.WeilGap
