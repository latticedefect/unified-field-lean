import Vendor.Whole.Nov17.MollifiedCut

/-!
# TailRate: the tail of the kernel of `ξ` beyond its cut is double-exponentially small

`PROOF.md` §4. `|Φ(u)| ≤ C e^{9|u|/2 − π e^{2|u|}}` (`RH.Connections.NullWindow.xiKernel_abs_le_dexp`) and the tail
`Φ − Φ_X` vanishes on `|u| ≤ X` (`xiCut_eq`) and is at most `|Φ|` (`abs_xiTail_le`). Splitting `π e^{2|u|}` in halves,
every exponentially weighted `L¹` norm of the tail is `O(e^{−(π/2) e^{2X}})`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology RH.Thesis RH.Connections.NullWindow

namespace RH.WeilGap

/-- `e^{L u − (π/2) e^{2u}}` is integrable on `(0, ∞)`. -/
theorem integrableOn_halfdexp (L : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (L * u - Real.pi / 2 * Real.exp (2 * u))) (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos (by fun_prop) ?_
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [RH.Thesis.Polya.poly_le_exp_two_mul 0 (2 * (L + 1))] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), one_mul]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- `e^{L|u| − (π/2) e^{2|u|}}` is integrable on the line. -/
theorem integrable_halfdexp_abs (L : ℝ) :
    Integrable fun u : ℝ => Real.exp (L * |u| - Real.pi / 2 * Real.exp (2 * |u|)) := by
  have h0 : IntegrableOn (fun u : ℝ => Real.exp (L * |u| - Real.pi / 2 * Real.exp (2 * |u|))) (Ioi 0) := by
    refine (integrableOn_halfdexp L).congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu' : |u| = u := abs_of_pos hu
    show Real.exp (L * u - Real.pi / 2 * Real.exp (2 * u))
      = Real.exp (L * |u| - Real.pi / 2 * Real.exp (2 * |u|))
    rw [hu']
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (L * |u| - Real.pi / 2 * Real.exp (2 * |u|))) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h0
  have h := h1.union h0
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- **The tail is double-exponentially small**: for every weight `c` there is `K` with
`∫ |Φ − Φ_X| e^{c|u|} ≤ K e^{−(π/2) e^{2X}}` for every `X ≥ 0`. -/
theorem xiTail_weight_le_dexp (c : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 0 ≤ X →
    ∫ u, |xiTail X u| * Real.exp (c * |u|) ≤ K * Real.exp (-(Real.pi / 2 * Real.exp (2 * X))) := by
  obtain ⟨C, hC0, hC⟩ := xiKernel_abs_le_dexp
  set a : ℝ := 9 / 2 + c with ha
  have hI := integrable_halfdexp_abs a
  refine ⟨C * ∫ u, Real.exp (a * |u| - Real.pi / 2 * Real.exp (2 * |u|)),
    mul_nonneg hC0 (integral_nonneg fun u => (Real.exp_pos _).le), fun X hX => ?_⟩
  set E : ℝ := Real.exp (-(Real.pi / 2 * Real.exp (2 * X))) with hE
  have hrhs : C * (∫ u, Real.exp (a * |u| - Real.pi / 2 * Real.exp (2 * |u|))) * E
      = ∫ u, C * E * Real.exp (a * |u| - Real.pi / 2 * Real.exp (2 * |u|)) := by
    rw [integral_const_mul]; ring
  rw [hrhs]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun u => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (hI.const_mul _) (Eventually.of_forall fun u => ?_)
  show |xiTail X u| * Real.exp (c * |u|) ≤ C * E * Real.exp (a * |u| - Real.pi / 2 * Real.exp (2 * |u|))
  by_cases hu : |u| ≤ X
  · have h0 : xiTail X u = 0 := by
      unfold xiTail; rw [xiCut_eq hX hu, sub_self]
    rw [h0, abs_zero, zero_mul]
    positivity
  · have hu' : X < |u| := not_le.mp hu
    have hexp : Real.exp (2 * X) ≤ Real.exp (2 * |u|) := Real.exp_le_exp.mpr (by linarith)
    have hk : |xiTail X u| ≤ C * Real.exp (9 / 2 * |u| - Real.pi * Real.exp (2 * |u|)) :=
      (abs_xiTail_le X u).trans (hC u)
    have hpt : Real.exp (9 / 2 * |u| - Real.pi * Real.exp (2 * |u|)) * Real.exp (c * |u|)
        ≤ E * Real.exp (a * |u| - Real.pi / 2 * Real.exp (2 * |u|)) := by
      rw [hE, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := Real.pi_pos
      nlinarith
    calc |xiTail X u| * Real.exp (c * |u|)
        ≤ C * Real.exp (9 / 2 * |u| - Real.pi * Real.exp (2 * |u|)) * Real.exp (c * |u|) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = C * (Real.exp (9 / 2 * |u| - Real.pi * Real.exp (2 * |u|)) * Real.exp (c * |u|)) := by ring
      _ ≤ C * (E * Real.exp (a * |u| - Real.pi / 2 * Real.exp (2 * |u|))) :=
          mul_le_mul_of_nonneg_left hpt hC0
      _ = C * E * Real.exp (a * |u| - Real.pi / 2 * Real.exp (2 * |u|)) := by ring

end RH.WeilGap
