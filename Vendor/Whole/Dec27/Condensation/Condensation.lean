import Vendor.Whole.Dec23.OneBox.OneBox
import Vendor.Whole.Dec23.OneBox.FluxThree

/-!
# The gap of the 4D lattice is one box condensing at its own temperature

Tom, 2026-12-27: "the mass gap is basically look for something not to be probabilistic noise it has to be above this energy",
"we have a bose einstein condensate so we should get a collapse when temperature drops", "so that collapse the holonomy the
flipping", "Yes, start step 1".

**Used by name.** `RH.OneBox.SmallBox N β`, the one input of `UniformGap N β` (`uniformGap_of_smallBox`): one box `L₀ ≥ 2` with
`boxDefect N β L₀ < 1/80`, the defect being `1 − Z(2L₀)/Z(L₀)²` of the slice `(2L₀)³`, so one minus the purity of its
thermal state at the period `L₀`. The flips through the three planes of the slice (`boxTwist3`), the weight `Φ` of the states
with electric flux (`fluxFrac3`), the defect `u₀` of the states with none (`noFlux3Defect`), `boxDefect ≤ u₀ + 2Φ`
(`boxDefect_le_three`), `Φ ≤ boxDefect` (`fluxFrac3_le_boxDefect`), `smallBox_of_sectors3`; the eight-term formula
`Twist3.leaf_eq`; `Spectral` and the first step of `exists_top`.

**New here.**
* **`Condensed z n ε`**: in a spectral representation of `z`, one state carries at least `1 − ε` of the weight `z n`: a
  condensate of fraction at least `1 − ε` at the period `n`, that is at the temperature `1/n`.
  **`defect_le_of_condensed`**: then `1 − z(2n)/z(n)² ≤ 2ε`. **`condensed_of_defect`**: conversely a defect at most `u` gives a
  condensate of fraction at least `1 − u`. The purity defect and the condensate fraction are one quantity, up to the factor 2.
* **`seen g`**: how much the box sees the flip `g`, `1 − Z_g/Z`, with `Z_g` the box's partition function with its time circle
  closed through `g` (`twAt`). **`fluxFrac3_eq_seen`**: the weight of the electric flux is the average of `seen` over the seven
  flips other than the identity. So `Φ` small says the box no longer sees the flips.
* **`uniformGap_of_condensed`**: if one box at its own temperature hardly sees the flips (`Φ < 1/320`) and its sector with no
  flux is condensed (`ε < 1/320`), the 4D lattice has a gap at the coupling `β`, one rate for every larger side.
  `uniformGap_of_condensed_box`: the same from the whole box condensed (`ε < 1/160`).
* **`condensed_of_smallBox`**: the converse: the one box of `SmallBox` puts at least `79/80` of its thermal weight on one
  state and sees the flips with weight below `1/80`.
* `uniformGap_two_of_condensed`: `SU(2)`, with the flip `−1`.

**Test for triviality.** Nothing here is about weak coupling. The input `SmallBox N β` is unchanged; what is shown is that it
is, up to constants, the statement that one box condenses onto one state at the temperature `1/L₀` and stops seeing the
centre flips. `defect_le_of_condensed` is `z(2n) ≥ λ₀^{2n}`; `condensed_of_defect` is the first step of `exists_top`;
`fluxFrac3_eq_seen` is `leaf_eq` at the signs `+ + +`. So Tom's reading of the gap, a condensate above the noise, is exactly
the open input, and not a weaker one. One box suffices: ym_gap's thermal window over every volume (`FamilyBelowHagedorn`,
PLAN row R8ᵗ, very likely false since the excited weight is extensive) is not asked.

What is not here: that the box condenses at weak coupling, which is the open link; and a lower bound for the condensate from
the letters of `RH.HolonomyTrace` (on one box their domination is the same statement unless the letters are single states).
-/

set_option autoImplicit false

namespace RH.Condensation

open MeasureTheory StatementsV3 RH.OneBox RH.TransferOperator

/-! ## 1. The condensate fraction and the purity, for a countable spectrum -/

/-- **A condensate of fraction at least `1 − ε` at the period `n`**: in a spectral representation of `z`, one state carries at
least `1 − ε` of the weight `z n`. -/
def Condensed (z : ℕ → ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (ι : Type) (lam : ι → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ m, 2 ≤ m → HasSum (fun i => lam i ^ m) (z m)) ∧
    ∃ i₀, (1 - ε) * z n ≤ lam i₀ ^ n

/-- **A condensate makes the state nearly pure**: `1 − z(2n)/z(n)² ≤ 2ε`. -/
theorem defect_le_of_condensed {z : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hz : 0 < z n)
    (h : Condensed z n ε) : 1 - z (2 * n) / z n ^ 2 ≤ 2 * ε := by
  obtain ⟨ι, lam, h0, hs, i₀, hi₀⟩ := h
  have hB : lam i₀ ^ (2 * n) ≤ z (2 * n) :=
    le_hasSum (hs (2 * n) (by omega)) i₀ fun j _ => pow_nonneg (h0 j) _
  have hsq : ((1 - ε) * z n) ^ 2 ≤ lam i₀ ^ (2 * n) := by
    rw [mul_comm 2 n, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hz.le) hi₀ 2
  have h1 : (1 - ε) ^ 2 ≤ z (2 * n) / z n ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- **A nearly pure state has a condensate**: a defect at most `u` puts at least `1 − u` of the weight on one state. -/
theorem condensed_of_defect {z : ℕ → ℝ} (hz : Spectral z) {n : ℕ} (hn : 2 ≤ n) (hpos : 0 < z n) {u : ℝ}
    (hu : 1 - z (2 * n) / z n ^ 2 ≤ u) : Condensed z n u := by
  obtain ⟨ι, lam, h0, hs⟩ := hz
  refine ⟨ι, lam, h0, hs, ?_⟩
  by_contra hcon
  push Not at hcon
  have hP : (1 - u) * z n ^ 2 ≤ z (2 * n) := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < z n ^ 2)).1 (by linarith : 1 - u ≤ z (2 * n) / z n ^ 2)
    linarith
  obtain ⟨j, hj⟩ : ∃ j, 0 < lam j ^ n := by
    by_contra h
    push Not at h
    have : z n ≤ 0 := hasSum_le h (hs n hn) hasSum_zero
    linarith
  have hlt : z (2 * n) < (1 - u) * z n * z n := by
    refine hasSum_lt (i := j) (fun i => ?_) ?_ (hs (2 * n) (by omega)) ((hs n hn).mul_left ((1 - u) * z n))
    · show lam i ^ (2 * n) ≤ (1 - u) * z n * lam i ^ n
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right (hcon i).le (pow_nonneg (h0 i) n)
    · show lam j ^ (2 * n) < (1 - u) * z n * lam j ^ n
      rw [two_mul, pow_add]
      exact mul_lt_mul_of_pos_right (hcon j) hj
  nlinarith

/-! ## 2. The flips: how much the box sees each one -/

section box

variable {N : ℕ} {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ}

/-- **How much the box sees the flip `g`** at the period `n`: `1 − Z_g/Z`, with `Z_g` the trace of `T^n` composed with `g`. -/
noncomputable def seen (β : ℝ) (n a b c : ℕ) (g : Links N (Fin a × Fin b × Fin c) → Links N (Fin a × Fin b × Fin c)) : ℝ :=
  1 - twAt (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) g n / boxZ N β n a b c

/-- The sector with no flux is the average over the eight elements of the flip group. -/
theorem noFlux3Z_eq_avg (n a b c : ℕ) :
    noFlux3Z N hz hz2 β n a b c =
      (twAt (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) id n +
        twAt (linkHaar N _) (siteKernel N (sliceSh a b c) β) (boxTwist3 N hz hz2 β a b c).t₁.κ n +
        twAt (linkHaar N _) (siteKernel N (sliceSh a b c) β) (boxTwist3 N hz hz2 β a b c).t₂.κ n +
        twAt (linkHaar N _) (siteKernel N (sliceSh a b c) β)
          ((boxTwist3 N hz hz2 β a b c).t₁.κ ∘ (boxTwist3 N hz hz2 β a b c).t₂.κ) n +
        twAt (linkHaar N _) (siteKernel N (sliceSh a b c) β) (boxTwist3 N hz hz2 β a b c).t₃.κ n +
        twAt (linkHaar N _) (siteKernel N (sliceSh a b c) β)
          ((boxTwist3 N hz hz2 β a b c).t₁.κ ∘ (boxTwist3 N hz hz2 β a b c).t₃.κ) n +
        twAt (linkHaar N _) (siteKernel N (sliceSh a b c) β)
          ((boxTwist3 N hz hz2 β a b c).t₂.κ ∘ (boxTwist3 N hz hz2 β a b c).t₃.κ) n +
        twAt (linkHaar N _) (siteKernel N (sliceSh a b c) β)
          ((boxTwist3 N hz hz2 β a b c).t₁.κ ∘ ((boxTwist3 N hz hz2 β a b c).t₂.κ ∘ (boxTwist3 N hz hz2 β a b c).t₃.κ)) n) / 8 := by
  unfold noFlux3Z Twist3.leafB
  simp only [Twist3.sgn, if_true]
  rw [Twist3.leaf_eq _ (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- **The weight of the electric flux is the average of how much the box sees the seven flips.** -/
theorem fluxFrac3_eq_seen {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    fluxFrac3 N hz hz2 β L₀ =
      (seen β L₀ (2 * L₀) (2 * L₀) (2 * L₀) (boxTwist3 N hz hz2 β _ _ _).t₁.κ +
        seen β L₀ (2 * L₀) (2 * L₀) (2 * L₀) (boxTwist3 N hz hz2 β _ _ _).t₂.κ +
        seen β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ((boxTwist3 N hz hz2 β _ _ _).t₁.κ ∘ (boxTwist3 N hz hz2 β _ _ _).t₂.κ) +
        seen β L₀ (2 * L₀) (2 * L₀) (2 * L₀) (boxTwist3 N hz hz2 β _ _ _).t₃.κ +
        seen β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ((boxTwist3 N hz hz2 β _ _ _).t₁.κ ∘ (boxTwist3 N hz hz2 β _ _ _).t₃.κ) +
        seen β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ((boxTwist3 N hz hz2 β _ _ _).t₂.κ ∘ (boxTwist3 N hz hz2 β _ _ _).t₃.κ) +
        seen β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ((boxTwist3 N hz hz2 β _ _ _).t₁.κ ∘
          ((boxTwist3 N hz hz2 β _ _ _).t₂.κ ∘ (boxTwist3 N hz hz2 β _ _ _).t₃.κ))) / 8 := by
  have : NeZero L₀ := ⟨by omega⟩
  have hZ : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  have hid : twAt (linkHaar N (Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)))
      (siteKernel N (sliceSh (2 * L₀) (2 * L₀) (2 * L₀)) β) id L₀ = boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
    rw [boxZ_eq_trZ, trZ_eq_twAt]
  unfold fluxFrac3 seen
  rw [noFlux3Z_eq_avg, hid]
  field_simp
  ring

/-! ## 3. Condensation gives the gap, and the gap's box is condensed -/

/-- **One box condensed at its own temperature gives the gap.** If at the period `L₀` the slice `(2L₀)³` hardly sees the flips
(`Φ < 1/320`) and its sector with no flux has a condensate of fraction at least `1 − ε`, `ε < 1/320`, the 4D lattice has a
gap at the coupling `β`, with one rate at every side `L ≥ 2L₀`. -/
theorem uniformGap_of_condensed (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 320)
    (hflux : fluxFrac3 N hz hz2 β L₀ < 1 / 320)
    (hcond : Condensed (fun n => noFlux3Z N hz hz2 β n (2 * L₀) (2 * L₀) (2 * L₀)) L₀ ε) : UniformGap N β := by
  have hu : 1 - noFlux3Z N hz hz2 β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) /
      noFlux3Z N hz hz2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 ≤ 2 * ε :=
    defect_le_of_condensed (z := fun n => noFlux3Z N hz hz2 β n (2 * L₀) (2 * L₀) (2 * L₀)) hL₀ hε0 (by linarith)
      (noFlux3Z_pos hL₀ _ _ _) hcond
  have h0 : noFlux3Defect N hz hz2 β L₀ < 1 / 160 := by
    unfold noFlux3Defect
    linarith
  exact uniformGap_of_smallBox hβ (smallBox_of_sectors3 hβ hL₀ hflux h0)

end box

/-- **The whole box condensed gives the gap**: a condensate of fraction at least `1 − ε`, `ε < 1/160`, in the thermal state of
the slice `(2L₀)³` at the period `L₀`. -/
theorem uniformGap_of_condensed_box {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 160) (hcond : Condensed (fun n => boxZ N β n (2 * L₀) (2 * L₀) (2 * L₀)) L₀ ε) : UniformGap N β := by
  have hu : 1 - boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 ≤ 2 * ε :=
    defect_le_of_condensed hL₀ hε0 (by linarith) (siteZ_pos _ β) hcond
  refine uniformGap_of_box hβ hL₀ ?_
  unfold boxDefect
  linarith

/-- **The gap's one box is condensed**: the box of `SmallBox` puts at least `79/80` of the weight of its thermal state on one
state, and the weight with which it sees the flips is below `1/80`. -/
theorem condensed_of_smallBox {N : ℕ} {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β)
    (h : SmallBox N β) : ∃ L₀, 2 ≤ L₀ ∧ Condensed (fun n => boxZ N β n (2 * L₀) (2 * L₀) (2 * L₀)) L₀ (1 / 80) ∧
      fluxFrac3 N hz hz2 β L₀ < 1 / 80 := by
  obtain ⟨L₀, hL₀, hbox⟩ := h
  refine ⟨L₀, hL₀, condensed_of_defect ((box_boxZ N hβ).spec _ _ _) hL₀ (siteZ_pos _ β) ?_,
    fluxFrac3_lt_of_box hβ hL₀ hbox⟩
  unfold boxDefect at hbox
  show 1 - boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 ≤ 1 / 80
  linarith

/-- **`SU(2)`**: one box condensed at its own temperature, blind to the flips by `−1`, gives the gap. -/
theorem uniformGap_two_of_condensed {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 320) (hflux : fluxFrac3 2 negOne_central negOne_sq β L₀ < 1 / 320)
    (hcond : Condensed (fun n => noFlux3Z 2 negOne_central negOne_sq β n (2 * L₀) (2 * L₀) (2 * L₀)) L₀ ε) :
    UniformGap 2 β :=
  uniformGap_of_condensed negOne_central negOne_sq hβ hL₀ hε0 hε hflux hcond

end RH.Condensation

#print axioms RH.Condensation.defect_le_of_condensed
#print axioms RH.Condensation.condensed_of_defect
#print axioms RH.Condensation.noFlux3Z_eq_avg
#print axioms RH.Condensation.fluxFrac3_eq_seen
#print axioms RH.Condensation.uniformGap_of_condensed
#print axioms RH.Condensation.uniformGap_of_condensed_box
#print axioms RH.Condensation.condensed_of_smallBox
#print axioms RH.Condensation.uniformGap_two_of_condensed
