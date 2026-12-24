import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPMain

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Cross R35.Spokes

namespace R35.Block

/-- Every continuous Haar probe is a physical observable after division
by the strictly positive square root of the normalized Wilson density. -/
theorem physical_dense {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ) :
    DenseRange (physical (L := L) d β) := by
  have hd : DenseRange (embed (latticeHaar 2 L)) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (μ := latticeHaar 2 L) (𝕜 := ℝ)
      (p := 2) (by norm_num)
  refine hd.mono ?_
  rintro _ ⟨F, rfl⟩
  let w : C(LatticeConfig 2 L, ℝ) :=
    ⟨fun U => Real.sqrt (Real.exp (-wilsonAction 2 L β U) / wilsonPartitionFunction 2 L β),
      ((Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg).div_const _).sqrt⟩
  have hw (U : LatticeConfig 2 L) : w U ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (Real.exp_pos (-wilsonAction 2 L β U))
      (wilsonPartitionFunction_pos 2 L β))).ne'
  let G : C(LatticeConfig 2 L, ℝ) :=
    ⟨fun U => F U / w U, F.continuous.div w.continuous hw⟩
  refine ⟨orient d G, ?_⟩
  unfold physical state
  apply congrArg (embed (latticeHaar 2 L))
  ext U
  change w U * orient d (orient d G) U = F U
  simp only [orient, ContinuousMap.coe_mk, twice]
  exact mul_div_cancel₀ _ (hw U)

end R35.Block



set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Cross R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace

namespace R35.Block

def VanishAt {L : ℕ} (g F : C(LatticeConfig 2 L, ℝ)) : Prop :=
  ∀ x, g x = 0 → F x = 0

variable {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ)
local notation "Ω" => LatticeConfig 2 L

theorem vanish_mean (β : ℝ) (A : Finset (Link L)) {g F : C(Ω, ℝ)}
    (hg : Supports Aᶜ g) (hf : VanishAt g F) : VanishAt g (conditionalMean β A F) := by
  intro x hx
  have he (u : Ω) : F (splice A x u) = 0 := hf _ ((unchanged hg x u).trans hx)
  let w := piece β (nearFaces A)
  change (∫ u, F (splice A x u) * w (splice A x u) ∂latticeHaar 2 L) / refresh A w x = 0
  simp only [he, zero_mul, integral_zero, zero_div]

omit [NeZero L] in
private theorem loc_vanish_smul {g F : C(Ω, ℝ)} (a : ℝ) (hf : VanishAt g F) :
    VanishAt g (a • F) := by
  intro x hx
  change a * F x = 0
  rw [hf x hx, mul_zero]

private theorem loc_physical_smul (a : ℝ) (F : C(Ω, ℝ)) :
    physical d β (a • F) = a • physical d β F := by
  unfold physical state
  rw [← map_smul]
  apply congrArg (embed (latticeHaar 2 L))
  ext U
  simp [amplitude, orient, mul_left_comm]

omit [NeZero L] in
private theorem loc_support_smul {S : Finset (Link L)} {F : C(Ω, ℝ)}
    (a : ℝ) (hf : Supports S F) : Supports S (a • F) :=
  fun x y he => congrArg (fun t : ℝ => a • t) (hf x y he)

private theorem loc_center_smul {S : Finset (Link L)} {F : C(Ω, ℝ)}
    (a : ℝ) (hf : CenteredOff d β S F) : CenteredOff d β S (a • F) := by
  intro J hj
  rw [loc_physical_smul, real_inner_smul_right, hf J hj, mul_zero]

private theorem loc_smul {S : Finset (Link L)} {F : C(Ω, ℝ)}
    (a : ℝ) (hf : Quiet S F) : Quiet S (a • F) :=
  fun g hg x => congrArg (fun t : ℝ => a • t) (hf g hg x)

def GoodQuiet (A B : Finset (Link L)) (c : ℝ) (g : C(Ω, ℝ)) : Prop :=
  ∀ U V : C(Ω, ℝ), Supports (rim A B) U → Supports (rim B A) V →
    CenteredOff d β (A ∪ B) U → CenteredOff d β (A ∪ B) V →
    Quiet B U → Quiet A V → VanishAt g U → VanishAt g V →
    2 * ⟪physical d β U, physical d β V⟫ ≤
      c * (‖physical d β U‖ ^ 2 + ‖physical d β V‖ ^ 2)

private theorem loc_pair (A B : Finset (Link L)) {c : ℝ} (hc : 0 ≤ c)
    (g : C(Ω, ℝ)) (ht : GoodQuiet d β A B c g) (U V : C(Ω, ℝ))
    (hu : Supports (rim A B) U) (hv : Supports (rim B A) V)
    (hu0 : CenteredOff d β (A ∪ B) U) (hv0 : CenteredOff d β (A ∪ B) V)
    (hqu : Quiet B U) (hqv : Quiet A V) (hzu : VanishAt g U) (hzv : VanishAt g V) :
    ⟪physical d β U, physical d β V⟫ ≤ c * ‖physical d β U‖ * ‖physical d β V‖ := by
  rcases (norm_nonneg (physical d β U)).eq_or_lt with hz | hp
  · rw [norm_eq_zero.mp hz.symm, inner_zero_left]
    exact mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)
  rcases (norm_nonneg (physical d β V)).eq_or_lt with hz | hq
  · rw [norm_eq_zero.mp hz.symm, inner_zero_right]
    exact mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)
  have hs := ht (‖physical d β V‖ • U) (‖physical d β U‖ • V)
    (loc_support_smul _ hu) (loc_support_smul _ hv)
    (loc_center_smul d β _ hu0) (loc_center_smul d β _ hv0)
    (loc_smul _ hqu) (loc_smul _ hqv) (loc_vanish_smul _ hzu) (loc_vanish_smul _ hzv)
  simp only [loc_physical_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hq] at hs
  refine le_of_mul_le_mul_left ?_ (mul_pos hp hq)
  linarith only [hs]

omit [NeZero L] in
private theorem loc_weaken {X Y : Finset (Link L)} {F : C(Ω, ℝ)}
    (hf : Supports X F) (hs : X ⊆ Y) : Supports Y F :=
  fun x y he => hf x y (fun k hk => he k (hs hk))

private theorem loc_left (A B : Finset (Link L)) : (A ∪ B)ᶜ ⊆ Aᶜ := by
  intro k hk
  exact Finset.mem_compl.mpr fun ha => Finset.mem_compl.mp hk (Finset.mem_union_left B ha)

private theorem loc_right (A B : Finset (Link L)) : (A ∪ B)ᶜ ⊆ Bᶜ := by
  intro k hk
  exact Finset.mem_compl.mpr fun hb => Finset.mem_compl.mp hk (Finset.mem_union_right A hb)

theorem localized_gain (A B : Finset (Link L)) {c : ℝ} (hc : 0 ≤ c)
    (g : C(Ω, ℝ)) (hg : Supports (A ∪ B)ᶜ g) (ht : GoodQuiet d β A B c g)
    (F : C(Ω, ℝ)) (hf : Supports Bᶜ F) (hv : VanishAt g F) :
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
  have hua := loc_weaken hu (rim_out A B)
  have hvr : Supports (rim B A) V := mean_rim β B A U hua
  have hzu : VanishAt g U := by
    intro x hx
    change conditionalMean β A F x - conditionalMean β (A ∪ B) F x = 0
    rw [vanish_mean β A (loc_weaken hg (loc_left A B)) hv x hx,
      vanish_mean β (A ∪ B) hg hv x hx, sub_self]
  have hzv : VanishAt g V := vanish_mean β B (loc_weaken hg (loc_right A B)) hzu
  have huc : CenteredOff d β (A ∪ B) U := by
    intro J hj
    change ⟪physical d β J, physical d β (conditionalMean β A F - conditionalMean β (A ∪ B) F)⟫ = 0
    rw [physical_sub, inner_sub_right, ← mean_pair d β A J F (loc_weaken hj (loc_left A B)),
      ← mean_pair d β (A ∪ B) J F hj, sub_self]
  have hvc : CenteredOff d β (A ∪ B) V := by
    intro J hj
    exact (mean_pair d β B J U (loc_weaken hj (loc_right A B))).symm.trans (huc J hj)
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
  · exact loc_pair d β A B hc g ht U V hu hvr huc hvc hqu hqv hzu hzv

end R35.Block


open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

/-- Test the spatial rims only on exteriors where g is nonzero. -/
def GoodSpatial (d : Fin 4) (β : ℝ) (A B : Finset (Link L)) (c : ℝ)
    (g : C(Ω, ℝ)) : Prop :=
  ∀ x : Ω, g x ≠ 0 → ∀ U V : C(Ω, ℝ), Supports (spatialRim d A B) U →
    Supports (spatialRim d B A) V → Quiet B U → Quiet A V →
    conditionalMean β (A ∪ B) U (onCollar (A ∪ B) x) = 0 →
    conditionalMean β (A ∪ B) V (onCollar (A ∪ B) x) = 0 →
    signedPair β (A ∪ B) c U V (onCollar (A ∪ B) x) ≤ 0

omit [NeZero L] in
private theorem good_inside {R S : Finset (Link L)} {U : C(Ω, ℝ)}
    (h : Supports (R ∩ S) U) : Supports S U :=
  fun x y he => h x y fun k hk => he k (Finset.mem_inter.mp hk).2

private theorem good_zero_fiber (β : ℝ) (S : Finset (Link L)) (c : ℝ)
    (g U V : C(Ω, ℝ)) (hg : Supports Sᶜ g)
    (hu : VanishAt g U) (hv : VanishAt g V) (x : Ω) (hx : g x = 0) :
    deficit β S c U V x ≤ 0 := by
  have hz (y : Ω) : g (splice S x y) = 0 := (unchanged hg x y).trans hx
  rw [deficit_congr β S c x (U := U) (V := V) (U' := 0) (V' := 0)
    (fun y => hu _ (hz y)) (fun y => hv _ (hz y))]
  simp [deficit_apply, refresh]

theorem good_quiet {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
    (i j : Fin n) (hh : 2 ≤ h) {c : ℝ} (g : C(LatticeConfig 2 (n*h), ℝ))
    (hg : Supports (mask (h:=h) d i ∪ mask (h:=h) d j)ᶜ g)
    (ht : GoodSpatial d β (mask (h:=h) d i) (mask (h:=h) d j) c g) :
    GoodQuiet d β (mask (h:=h) d i) (mask (h:=h) d j) c g := by
  intro U V hu hv hu0 hv0 qu qv zu zv
  let A := mask (h:=h) d i
  let B := mask (h:=h) d j
  let S := A ∪ B
  apply of_fiber_bound d β S c U V
  intro x
  by_cases hx : g x = 0
  · exact good_zero_fiber β S c g U V hg zu zv x hx
  have hu' := (fiber_congr β S x (pin_same S x U)).trans ((centered_iff d β S U).mp hu0 x)
  have hv' := (fiber_congr β S x (pin_same S x V)).trans ((centered_iff d β S V).mp hv0 x)
  rw [← deficit_congr β S c x (pin_same S x U) (pin_same S x V)]
  have pu := pin_support S _ x U hu
  have pv := pin_support S _ x V hv
  have qu' := quiet_pin S B x U Finset.subset_union_right qu
  have qv' := quiet_pin S A x V Finset.subset_union_left qv
  have hU := spatial_support d i j hh _ pu qu'
  have hV := spatial_support d j i hh (pin S x V)
    (by rw [Finset.union_comm (mask (h:=h) d j)]; exact pv) qv'
  have hp := pinned_mass_pos β S x
  rw [collar_weight β S _ (good_inside pu)] at hu'
  rw [collar_weight β S _ (good_inside pv)] at hv'
  rw [collar_deficit β S c _ _ (good_inside pu) (good_inside pv)]
  exact mul_nonpos_of_nonpos_of_nonneg (ht x hx _ _ hU hV qu' qv'
    ((mul_eq_zero.mp hu').resolve_right hp.ne') ((mul_eq_zero.mp hv').resolve_right hp.ne')) hp.le

end R35.Block
end
