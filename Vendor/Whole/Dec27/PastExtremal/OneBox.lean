import Vendor.Whole.Dec27.PastExtremal.CarryOver
import Vendor.Whole.Dec27.Condensation.Condensation

/-!
# The one box at the network's ratio: how pure a box must be for the lattice to be a root at `q`

Tom, 2026-12-27: "write it both", "we should have it all please check well".

`CarryOver.lean` left the lattice owing the vacuum's share on one box. The tree has the box in three readings: its defect
(`RH.OneBox.boxDefect`, `transfer_hasRatio_of_box`: a box of defect `u < 1/80` gives the ratio `(80u)^{1/L₀}` at every side
`L ≥ 2L₀`), the condensate (`RH.Condensation.Condensed`, `defect_le_of_condensed`: a condensate of fraction `1 − ε` makes the
defect at most `2ε`), and the root (`PastExtremal.Root.lean`). Here they meet at the network's ratio `netRatio q = 2√q/(q + 1)`.

* `boxRate_lt`: the box's ratio is below the network's exactly when `80u < netRatio(q)^{L₀}` (one direction proved).
* **`root_of_box_defect`**: for every `SU(N)` and `β ≥ 0`, one box of side `L₀` with defect `u`, `80u < netRatio(q)^{L₀}`, makes
  the transfer operator of every side `L ≥ 2L₀` a strict root at `q`.
* **`root_of_condensed_box`**: the same from a condensate of fraction `1 − ε` in the thermal state of the slice `(2L₀)³` at the
  period `L₀`, with `160 ε < netRatio(q)^{L₀}`.
* **`matched_root_of_condensed_box`**: at the coupling matched to `q` for `SU(2)`, both halves at once: every excitation in every
  volume is at most `netRatio(q)⁴` (`excited_at_network`), and the condensed box pays the vacuum's share.
* `uniformGap_of_condensed_at`: so the volume-uniform gap.

**What the number says.** At strong coupling `q` is large and `netRatio q` small: the box must be very pure. As the coupling
weakens `q → 1` and `netRatio q → 1`: the demand tends to `160 ε < 1`, the condition of the tree's
`RH.Condensation.uniformGap_of_condensed_box` (`ε < 1/160`). So the network's ratio interpolates between the two ends, and at
weak coupling asks no more than the condensate the tree already names.

**Triviality check.** `root_of_box_defect` composes `transfer_hasRatio_of_box`, `pastBy_of_ratio` and `pastBy_one_iff`; the content
is the threshold `80u < netRatio(q)^{L₀}`, the network's ratio as the rate the box must beat. **Not here:** a box that condenses
at weak coupling; a box of fixed side does not (`RH.YmChainJoins.fixed_box_fails`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PastExtremal

open Real MeasureTheory StatementsV3 RH.TransferOperator RH.OneBox RH.ClosedLine.FullStep RH.ClassGaugeBridge
  RH.Condensation

/-- **The box's ratio is below the network's** when `80u < netRatio(q)^{L₀}`. -/
theorem boxRate_lt {q : ℝ} (hq : 1 < q) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 < u) (hu : 80 * u < netRatio q ^ L₀) :
    Real.exp (-(-Real.log (80 * u) / L₀)) < netRatio q := by
  have hn := netRatio_pos hq
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (show 0 < L₀ by omega)
  rw [neg_div, neg_neg, ← Real.exp_log hn]
  apply Real.exp_lt_exp.2
  rw [div_lt_iff₀ hL]
  have h := Real.log_lt_log (by positivity) hu
  rw [Real.log_pow] at h
  linarith

/-- **The network's ratio sets how pure one box must be**: for every `SU(N)` and `β ≥ 0`, one box of side `L₀` with defect `u`,
`80u < netRatio(q)^{L₀}`, makes the transfer operator of every side `L ≥ 2L₀` a strict root at `q`. -/
theorem root_of_box_defect {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 1 < q) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 < u)
    (hu : 80 * u < netRatio q ^ L₀) (hbox : boxDefect N β L₀ ≤ u) (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    StrictRootAt q (transfer N L β) := by
  have h1 : netRatio q ^ L₀ < 1 := pow_lt_one₀ (netRatio_pos hq).le (netRatio_lt_one hq) (by omega)
  have hR := transfer_hasRatio_of_box hβ hL₀ hu0 (by linarith) hbox L hL
  have hr := boxRate_lt hq hL₀ hu0 hu
  have e := link_is_network hq
  exact (pastBy_one_iff (by linarith) _).1
    (pastBy_of_ratio hq hR (by rw [e]; exact hr) (by rw [e, one_mul]; exact hr.le))

/-- **A condensed box at the network's ratio**: a condensate of fraction `1 − ε` in the thermal state of the slice `(2L₀)³` at
the period `L₀`, `160 ε < netRatio(q)^{L₀}`, makes every side `L ≥ 2L₀` a strict root at `q`, for every `SU(N)` and `β ≥ 0`. -/
theorem root_of_condensed_box {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 1 < q) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ}
    (hε0 : 0 < ε) (hε : 160 * ε < netRatio q ^ L₀)
    (hcond : Condensed (fun n => boxZ N β n (2 * L₀) (2 * L₀) (2 * L₀)) L₀ ε) (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    StrictRootAt q (transfer N L β) := by
  have h1 : netRatio q ^ L₀ < 1 := pow_lt_one₀ (netRatio_pos hq).le (netRatio_lt_one hq) (by omega)
  have hu : 1 - boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 ≤ 2 * ε :=
    defect_le_of_condensed hL₀ hε0.le (by linarith) (siteZ_pos _ β) hcond
  refine root_of_box_defect hβ hq hL₀ (by linarith : (0 : ℝ) < 2 * ε) (by linarith) ?_ L hL
  unfold boxDefect
  linarith

/-- **At the matched coupling of `SU(2)`, both halves**: every excitation in every volume is at most `netRatio(q)⁴`, and a box
condensed to `1 − ε`, `160 ε < netRatio(q)^{L₀}`, makes every side `L ≥ 2L₀` a strict root at `q`. -/
theorem matched_root_of_condensed_box {q : ℝ} (hq : 1 < q) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ} (hε0 : 0 < ε)
    (hε : 160 * ε < netRatio q ^ L₀)
    (hcond : Condensed (fun n => boxZ 2 (2 * couplingStar q) n (2 * L₀) (2 * L₀) (2 * L₀)) L₀ ε) :
    (∀ (L : ℕ) [NeZero L], low L (2 * couplingStar q) ≤ netRatio q ^ 4) ∧
      ∀ (L : ℕ) [NeZero L], 2 * L₀ ≤ L → StrictRootAt q (transfer 2 L (2 * couplingStar q)) :=
  ⟨fun L _ => excited_at_network hq L,
    fun L _ hL => root_of_condensed_box (RH.ClosedLine.two_couplingStar_pos hq).le hq hL₀ hε0 hε hcond L hL⟩

/-- **So the gap**, for every `SU(N)` and `β ≥ 0`, from one box condensed at the network's ratio of some `q > 1`. -/
theorem uniformGap_of_condensed_at {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 1 < q) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {ε : ℝ}
    (hε0 : 0 < ε) (hε : 160 * ε < netRatio q ^ L₀)
    (hcond : Condensed (fun n => boxZ N β n (2 * L₀) (2 * L₀) (2 * L₀)) L₀ ε) : UniformGap N β :=
  (uniformGap_iff_root hβ).2 ⟨q, hq, 2 * L₀, fun L _ hL => root_of_condensed_box hβ hq hL₀ hε0 hε hcond L hL⟩

end RH.PastExtremal

#print axioms RH.PastExtremal.boxRate_lt
#print axioms RH.PastExtremal.root_of_box_defect
#print axioms RH.PastExtremal.root_of_condensed_box
#print axioms RH.PastExtremal.matched_root_of_condensed_box
#print axioms RH.PastExtremal.uniformGap_of_condensed_at
