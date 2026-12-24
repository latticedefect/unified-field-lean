import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPScale
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPGauge

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Cross R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace

namespace R35.Block

variable {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ)
local notation "Ω" => LatticeConfig 2 L

private theorem qtest_physical_smul (a : ℝ) (F : C(Ω, ℝ)) :
    physical d β (a • F) = a • physical d β F := by
  unfold physical state
  rw [← map_smul]
  apply congrArg (embed (latticeHaar 2 L))
  ext U
  simp [amplitude, orient, mul_left_comm]

omit [NeZero L] in
private theorem qtest_support_smul {S : Finset (Link L)} {F : C(Ω, ℝ)}
    (a : ℝ) (hf : Supports S F) : Supports S (a • F) :=
  fun x y he => congrArg (fun t : ℝ => a • t) (hf x y he)

private theorem qtest_center_smul {S : Finset (Link L)} {F : C(Ω, ℝ)}
    (a : ℝ) (hf : CenteredOff d β S F) : CenteredOff d β S (a • F) := by
  intro J hj
  rw [qtest_physical_smul, real_inner_smul_right, hf J hj, mul_zero]

private theorem qtest_smul {S : Finset (Link L)} {F : C(Ω, ℝ)}
    (a : ℝ) (hf : Quiet S F) : Quiet S (a • F) :=
  fun g hg x => congrArg (fun t : ℝ => a • t) (hf g hg x)

/-- The energy test restricted to observables invariant under gauge
transformations fixing the exterior of the opposite mask. -/
def QuietTest (A B : Finset (Link L)) (c : ℝ) : Prop :=
  ∀ U V : C(Ω, ℝ), Supports (rim A B) U → Supports (rim B A) V →
    CenteredOff d β (A ∪ B) U → CenteredOff d β (A ∪ B) V →
    Quiet B U → Quiet A V →
    2 * ⟪physical d β U, physical d β V⟫ ≤
      c * (‖physical d β U‖ ^ 2 + ‖physical d β V‖ ^ 2)

private theorem qtest_pair (A B : Finset (Link L)) {c : ℝ} (hc : 0 ≤ c)
    (ht : QuietTest d β A B c) (U V : C(Ω, ℝ))
    (hu : Supports (rim A B) U) (hv : Supports (rim B A) V)
    (hu0 : CenteredOff d β (A ∪ B) U) (hv0 : CenteredOff d β (A ∪ B) V)
    (hqu : Quiet B U) (hqv : Quiet A V) :
    ⟪physical d β U, physical d β V⟫ ≤ c * ‖physical d β U‖ * ‖physical d β V‖ := by
  rcases (norm_nonneg (physical d β U)).eq_or_lt with hz | hp
  · rw [norm_eq_zero.mp hz.symm, inner_zero_left]
    exact mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)
  rcases (norm_nonneg (physical d β V)).eq_or_lt with hz | hq
  · rw [norm_eq_zero.mp hz.symm, inner_zero_right]
    exact mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)
  have hs := ht (‖physical d β V‖ • U) (‖physical d β U‖ • V)
    (qtest_support_smul _ hu) (qtest_support_smul _ hv)
    (qtest_center_smul d β _ hu0) (qtest_center_smul d β _ hv0)
    (qtest_smul _ hqu) (qtest_smul _ hqv)
  simp only [qtest_physical_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hq] at hs
  refine le_of_mul_le_mul_left ?_ (mul_pos hp hq)
  linarith only [hs]

omit [NeZero L] in
private theorem qtest_weaken {X Y : Finset (Link L)} {F : C(Ω, ℝ)}
    (hf : Supports X F) (hs : X ⊆ Y) : Supports Y F :=
  fun x y he => hf x y (fun k hk => he k (hs hk))

private theorem qtest_left (A B : Finset (Link L)) : (A ∪ B)ᶜ ⊆ Aᶜ := by
  intro k hk
  exact Finset.mem_compl.mpr fun ha => Finset.mem_compl.mp hk (Finset.mem_union_left B ha)

private theorem qtest_right (A B : Finset (Link L)) : (A ∪ B)ᶜ ⊆ Bᶜ := by
  intro k hk
  exact Finset.mem_compl.mpr fun hb => Finset.mem_compl.mp hk (Finset.mem_union_right A hb)

private theorem qtest_gain (A B : Finset (Link L)) {c : ℝ} (hc : 0 ≤ c) (ht : QuietTest d β A B c)
    (F : C(Ω, ℝ)) (hf : Supports Bᶜ F) :
    ‖physical d β (conditionalMean β A F - conditionalMean β (A ∪ B) F)‖ ≤
      c * ‖physical d β F‖ := by
  let M := conditionalMean β (A ∪ B) F
  let U := conditionalMean β A F - M
  let V := conditionalMean β B U
  have hm : Supports (A ∪ B)ᶜ M := mean_outside _ _ _
  have hu : Supports (rim A B) U := by
    intro x y he
    exact congrArg₂ (fun a b : ℝ => a - b) (mean_rim β A B F hf x y he)
      (hm x y fun k hk => he k (rim_common A B hk))
  have hua := qtest_weaken hu (rim_out A B)
  have hv : Supports (rim B A) V := mean_rim β B A U hua
  have huc : CenteredOff d β (A ∪ B) U := by
    intro J hj
    change ⟪physical d β J, physical d β (conditionalMean β A F - conditionalMean β (A ∪ B) F)⟫ = 0
    rw [physical_sub, inner_sub_right, ← mean_pair d β A J F (qtest_weaken hj (qtest_left A B)),
      ← mean_pair d β (A ∪ B) J F hj, sub_self]
  have hvc : CenteredOff d β (A ∪ B) V := by
    intro J hj
    exact (mean_pair d β B J U (qtest_weaken hj (qtest_right A B))).symm.trans (huc J hj)
  have hqf : Quiet B F := quiet_of_off hf
  have hqu : Quiet B U := quiet_sub (quiet_mean β A B F hqf) (quiet_mean β (A ∪ B) B F hqf)
  have hqv : Quiet A V := quiet_mean β B A U (quiet_of_off hua)
  apply bridge_corr hc (physical d β F) (physical d β U) (physical d β V)
  · rw [real_inner_comm, mean_pair d β A U F hua]
    have he : ⟪physical d β U, physical d β U⟫ =
        ⟪physical d β U, physical d β (conditionalMean β A F)⟫ -
          ⟪physical d β U, physical d β M⟫ :=
      by rw [← inner_sub_right, ← physical_sub]
    rw [← real_inner_comm (physical d β U) (physical d β M), huc M hm, sub_zero,
      real_inner_self_eq_norm_sq] at he
    exact he.symm
  · rw [real_inner_comm, mean_pair d β B V U (mean_outside β B U)]
    exact real_inner_self_eq_norm_sq _
  · exact mean_pair d β B F U hf
  · exact qtest_pair d β A B hc ht U V hu hv huc hvc hqu hqv

/-- The innovation and its opposite conditional average already satisfy
the two gauge invariances required by the restricted test. -/
theorem quiet_test_mean {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
    (i j : Fin n) {c : ℝ} (hc : 0 ≤ c)
    (ht : QuietTest d β (mask (h := h) d i) (mask (h := h) d j) c) :
    MeanTest d β h i j c := by
  intro F hF
  have hg : ‖physical d β (innovation d β i j F)‖ ≤ c * ‖physical d β F‖ :=
    qtest_gain d β _ _ hc ht F ((exterior_iff d j F).mp hF)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hg 2
  rw [mul_pow] at hs
  simpa only [sq, ← physical_entry d, real_inner_self_eq_norm_sq] using hs

end R35.Block
