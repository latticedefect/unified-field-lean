import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchMixed
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSharp

set_option autoImplicit false
set_option maxHeartbeats 300000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cross.Patch

local notation "G" => SUN 2
local notation "Ω" => LatticeConfig 2

variable (P : Patch) {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : ℕ} [NeZero L]

/-- Keep the temporal plaquettes on the same U for every choice of the two boundaries. -/
def slice (β : ℝ) (x : LatticeSite L) (S : Finset E) (Z : C(Ω L × X × Y, E → G)) :
    C(Ω L, C(X × Y, ℝ)) :=
  (⟨fun t => P.correction β x t.1 S (Z t),
    by simpa only [Function.comp_def] using
      (P.continuous_correction β x S).comp (continuous_fst.prodMk Z.continuous)⟩ :
    C(Ω L × X × Y, ℝ)).curry

def T (β : ℝ) (x : LatticeSite L) (S : Finset E) (Z : C(Ω L × X × Y, E → G)) (U : Ω L) :=
  operator μ ν (P.slice β x S Z U)

theorem T_ae (β : ℝ) (x : LatticeSite L) (S : Finset E) (Z : C(Ω L × X × Y, E → G))
    (U : Ω L) (f : Lp ℝ 2 ν) :
    ∀ᵐ i ∂μ, P.T μ ν β x S Z U f i = ∫ o, P.correction β x U S (Z (U,i,o)) * f o ∂ν :=
  operator_ae μ ν (P.slice β x S Z U) f

theorem T_continuous (β : ℝ) (x : LatticeSite L) (S : Finset E) (Z : C(Ω L × X × Y, E → G)) :
    Continuous (P.T μ ν β x S Z) :=
  (operator μ ν).continuous.comp (P.slice β x S Z).continuous

def mass (β p : ℝ) (x : LatticeSite L) (Z : C(Ω L × X × Y, E → G)) (U : Ω L) : ℝ :=
  ∑ S ∈ P.masks, (fac S.card * ‖P.T μ ν β x S Z U‖) ^ p

variable {β p : ℝ} (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50)
  (x : LatticeSite L) (Z : C(Ω L × X × Y, E → G))

include hL hβ h in
theorem joint_norm (U : Ω L) :
    (∑ S ∈ P.masks, ‖P.T μ ν β x S Z U‖) ≤ ∑ S ∈ P.masks, P.mixedCost S := by
  refine Finset.sum_le_sum fun S hS => ?_
  have hb := P.correction_le hL hβ h x U hS
  have hn := (abs_nonneg _).trans (hb 1)
  exact (act_le μ ν (P.slice β x S Z U)).trans
    ((ContinuousMap.norm_le _ hn).mpr fun z => hb (Z (U,z)))

include hL hβ h in
theorem normalized_sum {A : Finset V} {d : ℕ} (hA : P.On A) (ha : A.card ≤ d) (hd : 3 ≤ d)
    (U : Ω L) :
    (∑ S ∈ P.masks, ‖(fac S.card / dst d) • P.T μ ν β x S Z U‖) ≤ 2/5 := by
  have hp : 0 < dst d := lt_of_lt_of_le (by norm_num) (dst_three hd)
  apply le_trans (b := (∑ S ∈ P.masks, ‖P.T μ ν β x S Z U‖) / dst d)
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum fun S _ => ?_
    obtain ⟨h0,h1⟩ := fac_bounds S.card
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hp.le), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) h1) hp.le
  rw [div_le_iff₀ hp]
  exact (P.joint_norm μ ν hL hβ h x Z U).trans (P.mixed_threshold hA ha hd)

include hL hβ h in
theorem signed_norm {A : Finset V} {d : ℕ} (hA : P.On A) (ha : A.card ≤ d) (hd : 3 ≤ d)
    (U : Ω L) {w : Finset E → ℝ} (hw : ∀ S ∈ P.masks, |w S| ≤ 1) :
    ‖∑ S ∈ P.masks, w S • ((fac S.card / dst d) • P.T μ ν β x S Z U)‖ ≤ 2/5 :=
  (signed_le _ _ hw).trans (P.normalized_sum μ ν hL hβ h x Z hA ha hd U)

private theorem root_bound {r b p : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b)
    (h0 : 0 ≤ r) (hr : r ≤ b ^ p) : r ^ (1/p) ≤ b := by
  have hp0 := zero_lt_one.trans_le hp
  have ht := Real.rpow_le_rpow h0 hr (by positivity : 0 ≤ 1/p)
  rwa [one_div, Real.rpow_rpow_inv hb hp0.ne', ← one_div] at ht

include hL hβ h in
theorem wilson_moment {A : Finset V} {d : ℕ} (hA : P.On A) (ha : A.card ≤ d) (hd : 3 ≤ d)
    (hp : 1 ≤ p) :
    let f := P.mass μ ν β p x Z
    Integrable (fun U => f U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      (∀ U, f U ^ (1/p) ≤ 2/5 * dst d) ∧
      (wilsonExpectation 2 L β f) ^ (1/p) ≤ 2/5 * dst d := by
  intro f
  let w := fun U => Real.exp (-wilsonAction 2 L β U)
  have hw : Continuous w := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hf : Continuous f :=
    continuous_finsetSum _ fun S _ =>
      (continuous_const.mul (P.T_continuous μ ν β x S Z).norm).rpow_const
        (fun _ => Or.inr (zero_le_one.trans hp))
  have hi := integrable_config_of_continuous (hf.mul hw)
  have hn (U : Ω L) : 0 ≤ f U :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (mul_nonneg (fac_nonneg _) (norm_nonneg _)) _
  have hd' : 0 < dst d := lt_of_lt_of_le (by norm_num) (dst_three hd)
  have hb (U : Ω L) : f U ≤ (2/5 * dst d) ^ p := by
    apply sum_powers_le _ _ hp (fun S _ => mul_nonneg (fac_nonneg S.card) (norm_nonneg _))
    apply le_trans _ ((P.joint_norm μ ν hL hβ h x Z U).trans (P.mixed_threshold hA ha hd))
    exact Finset.sum_le_sum fun S _ => mul_le_of_le_one_left (norm_nonneg _) (fac_bounds _).2
  refine ⟨hi, fun U => root_bound hp (by positivity) (hn U) (hb U),
    root_bound hp (by positivity) ?_ ?_⟩
  · exact div_nonneg (integral_nonneg fun U => mul_nonneg (hn U)
      (Real.exp_pos _).le) (wilsonPartitionFunction_pos 2 L β).le
  apply (div_le_iff₀ (wilsonPartitionFunction_pos 2 L β)).mpr
  change (∫ U, f U * w U ∂(latticeHaar 2 L)) ≤
    (2/5 * dst d)^p * ∫ U, w U ∂(latticeHaar 2 L)
  rw [← integral_const_mul]
  exact integral_mono hi ((integrable_config_of_continuous hw).const_mul _)
    fun U => mul_le_mul_of_nonneg_right (hb U) (Real.exp_pos _).le

end R35.Cross.Patch
