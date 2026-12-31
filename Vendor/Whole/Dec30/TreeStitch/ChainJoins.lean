import Vendor.Whole.Dec29.ZeroFree.Scaling
import Vendor.Whole.Dec29.GapToStrip.Strip
import Vendor.Whole.Dec29.SU3Floor.Strip
import Vendor.Whole.Dec29.SU3Floor.Centre
import Vendor.Whole.Dec29.PatchWide.Gap

/-!
# The start of the chain from strong coupling to the mass gap, with no named input left

`RH.ZeroFree.gap_in_units_su2` and `start_to_finish_su3` (Dec29/ZeroFree/Scaling.lean, joins §283) take, besides the rate of
the box past `β₂` (`RunBound`, open) and Tom's door (`Door₃`), the named input `NoZeros N (1/28) (β₂ + δ) δ`: no zeros of the
boxes' partition functions near the real couplings up to `β₂ + δ`. Two folders of 29 December prove it and nobody fed it:
`RH.GapToStrip.noZeros_su2` (SU(2), every `B < 11/25`) and `RH.SU3Floor.noZeros_su3` (SU(3), every `B < 2/27`).

* `noZeros_mono`, `noZeros_at_su2`, `noZeros_at_su3`: the named input holds for every `β₂ < 11/25` (SU(2)) and every
  `0 ≤ β₂ < 2/27` (SU(3)).
* `gap_in_units_su2_strip`, `start_to_finish_su3_strip`: the two chains with it supplied.
* `gap_in_units_su2_wide`, `start_to_finish_su3_box`: the input is used only for a small box at `β₂` (`RH.ZeroFree.small_at`),
  and the widest proved boxes give that box directly, so the chains need no zero-free input at all for `β₂ ≤ 11/25` (SU(2))
  and `β₂ ≤ 3/20` (SU(3)), wider than the strips reach. What is left of the chain is `RunBound` past `β₂` and the door.
-/

open MeasureTheory StatementsV3 Filter Topology Real Set RH.TransferOperator RH.OneBox RH.ActionBound RH.YmChainJoins
  RH.OneTorusChain YangMills YangMills.SU3Group RH.ZeroFree

namespace RH.TreeStitch.ChainJoins

/-- `NoZeros` is monotone: a smaller rectangle, a thinner strip. -/
theorem noZeros_mono {N : ℕ} {b B δ b' B' δ' : ℝ} (h : NoZeros N b B δ) (hb : b ≤ b') (hB : B' ≤ B) (hδ : δ' ≤ δ) :
    NoZeros N b' B' δ' := by
  obtain ⟨a₀, ha⟩ := h
  exact ⟨a₀, fun a ha0 z z1 z2 z3 => ha a ha0 z (hb.trans z1) (z2.trans hB) (z3.trans_le hδ)⟩

/-- **The zero-free input for SU(2) at every `β₂ < 11/25`**, from `RH.GapToStrip.noZeros_su2`. -/
theorem noZeros_at_su2 {β₂ : ℝ} (h2 : β₂ < 11 / 25) : ∃ δ : ℝ, 0 < δ ∧ NoZeros 2 (1 / 28) (β₂ + δ) δ := by
  obtain ⟨δ₀, hδ₀, hz⟩ := RH.GapToStrip.noZeros_su2 (B := (β₂ + 11 / 25) / 2) (by linarith)
  refine ⟨min δ₀ ((11 / 25 - β₂) / 2), lt_min hδ₀ (by linarith), noZeros_mono hz (by norm_num) ?_ (min_le_left _ _)⟩
  have := min_le_right δ₀ ((11 / 25 - β₂) / 2)
  linarith

/-- **The zero-free input for SU(3) at every `0 ≤ β₂ < 2/27`**, from `RH.SU3Floor.noZeros_su3`. -/
theorem noZeros_at_su3 {β₂ : ℝ} (h1 : 0 ≤ β₂) (h2 : β₂ < 2 / 27) : ∃ δ : ℝ, 0 < δ ∧ NoZeros 3 (1 / 28) (β₂ + δ) δ := by
  obtain ⟨δ₀, hδ₀, hz⟩ := RH.SU3Floor.noZeros_su3 (B := (β₂ + 2 / 27) / 2) (by linarith) (by linarith)
  refine ⟨min δ₀ ((2 / 27 - β₂) / 2), lt_min hδ₀ (by linarith), noZeros_mono hz (by linarith) ?_ (min_le_left _ _)⟩
  have := min_le_right δ₀ ((2 / 27 - β₂) / 2)
  linarith

/-- **SU(2) in physical units, the zero-free input supplied**: for `1/28 ≤ β₂ < 11/25`, the rate of the box past `β₂` gives one
`Δ > 0` for every large torus whose spacing follows `e^{−ρ}`. -/
theorem gap_in_units_su2_strip {R ρ : ℝ → ℝ} {C c₀ β₂ : ℝ} (hβ₂ : 1 / 28 ≤ β₂) (hβ₂' : β₂ < 11 / 25) (hC : 0 ≤ C)
    (hc0 : 0 < c₀) (hρ : ∀ s, β₂ ≤ s → HasDerivAt ρ (R s) s) (hR : ∀ s, β₂ ≤ s → 0 ≤ R s) (h : RunBound 2 R C c₀ β₂)
    (T : Tori) (hβ : ∀ᶠ x in T.l, β₂ ≤ T.β x) {C₁ : ℝ} (hC₁ : 0 < C₁) (ha : ∀ᶠ x in T.l, T.a x ≤ C₁ * exp (-ρ (T.β x))) :
    FarSlices 2 T ∧ ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer 2 (T.side x) (T.β x)) (exp (-(Δ * T.a x))) := by
  obtain ⟨δ, hδ, hz⟩ := noZeros_at_su2 hβ₂'
  exact gap_in_units_su2 hβ₂ hδ hz hC hc0 hρ hR h T hβ hC₁ ha

/-- **SU(3) from strong coupling to existence with a mass gap, the zero-free input supplied**, for `1/28 ≤ β₂ < 2/27`. -/
theorem start_to_finish_su3_strip {Fam : Set Tori} (door : Door₃ Fam) {R ρ : ℝ → ℝ} {C c₀ β₂ : ℝ} (hβ₂ : 1 / 28 ≤ β₂)
    (hβ₂' : β₂ < 2 / 27) (hC : 0 ≤ C) (hc0 : 0 < c₀) (hρ : ∀ s, β₂ ≤ s → HasDerivAt ρ (R s) s)
    (hR : ∀ s, β₂ ≤ s → 0 ≤ R s) (h : RunBound 3 R C c₀ β₂)
    (hfam : ∀ T ∈ Fam, (∀ᶠ x in T.l, β₂ ≤ T.β x) ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ x in T.l, T.a x ≤ C₁ * exp (-ρ (T.β x))) :
    JointExistenceWithGapAt gauge₃ := by
  obtain ⟨δ, hδ, hz⟩ := noZeros_at_su3 (by linarith) hβ₂'
  exact start_to_finish_su3 door hβ₂ hδ hz hC hc0 hρ hR h hfam

/-- **SU(2) in physical units from the widest proved box**: for `1/28 ≤ β₂ ≤ 11/25` no zero-free input is needed. -/
theorem gap_in_units_su2_wide {R ρ : ℝ → ℝ} {C c₀ β₂ : ℝ} (hβ₂ : 1 / 28 ≤ β₂) (hβ₂' : β₂ ≤ 11 / 25) (hC : 0 ≤ C)
    (hc0 : 0 < c₀) (hρ : ∀ s, β₂ ≤ s → HasDerivAt ρ (R s) s) (hR : ∀ s, β₂ ≤ s → 0 ≤ R s) (h : RunBound 2 R C c₀ β₂)
    (T : Tori) (hβ : ∀ᶠ x in T.l, β₂ ≤ T.β x) {C₁ : ℝ} (hC₁ : 0 < C₁) (ha : ∀ᶠ x in T.l, T.a x ≤ C₁ * exp (-ρ (T.β x))) :
    FarSlices 2 T ∧ ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer 2 (T.side x) (T.β x)) (exp (-(Δ * T.a x))) := by
  have hf : FarSlices 2 T := far_of_physicalBox (physicalBox_of_run (by linarith)
    (RH.PatchWide.smallBox_wide (by linarith) hβ₂') hC hc0 hρ hR h hβ hC₁ ha)
  exact ⟨hf, gap_of_far hf⟩

/-- **SU(3) from strong coupling to existence with a mass gap, from the widest proved box**: for `1/28 ≤ β₂ ≤ 3/20` the chain
needs only the rate of the box past `β₂` and the door. -/
theorem start_to_finish_su3_box {Fam : Set Tori} (door : Door₃ Fam) {R ρ : ℝ → ℝ} {C c₀ β₂ : ℝ} (hβ₂ : 1 / 28 ≤ β₂)
    (hβ₂' : β₂ ≤ 3 / 20) (hC : 0 ≤ C) (hc0 : 0 < c₀) (hρ : ∀ s, β₂ ≤ s → HasDerivAt ρ (R s) s)
    (hR : ∀ s, β₂ ≤ s → 0 ≤ R s) (h : RunBound 3 R C c₀ β₂)
    (hfam : ∀ T ∈ Fam, (∀ᶠ x in T.l, β₂ ≤ T.β x) ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ x in T.l, T.a x ≤ C₁ * exp (-ρ (T.β x))) :
    JointExistenceWithGapAt gauge₃ :=
  target_su3 door (chainOpen₃_of_physicalBox fun T hT => by
    obtain ⟨h1, C₁, hC₁, h2⟩ := hfam T hT
    exact physicalBox_of_run (by linarith) (RH.SU3Floor.smallBox_three_twentieths (by linarith) hβ₂') hC hc0 hρ hR h h1
      hC₁ h2)

end RH.TreeStitch.ChainJoins

#print axioms RH.TreeStitch.ChainJoins.noZeros_mono
#print axioms RH.TreeStitch.ChainJoins.noZeros_at_su2
#print axioms RH.TreeStitch.ChainJoins.noZeros_at_su3
#print axioms RH.TreeStitch.ChainJoins.gap_in_units_su2_strip
#print axioms RH.TreeStitch.ChainJoins.start_to_finish_su3_strip
#print axioms RH.TreeStitch.ChainJoins.gap_in_units_su2_wide
#print axioms RH.TreeStitch.ChainJoins.start_to_finish_su3_box
