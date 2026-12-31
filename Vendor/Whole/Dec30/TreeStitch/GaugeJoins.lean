import Vendor.Whole.Dec27.PastExtremal.Root
import Vendor.Whole.Dec29.PatchWide.Gap
import Vendor.Whole.Dec29.SU3Floor.Centre
import Vendor.Whole.Dec29.SU3Floor.Floor
import Vendor.Whole.Dec27.ColourClimb.ColourClimb
import Vendor.Whole.Dec29.StateAction.States
import Vendor.Whole.Dec29.ColourMorph.HeldGap
import Vendor.Whole.Dec29.LoefflerSU3.Statement

/-!
# The widest proved gaps, carried to the statements that stopped at older ranges

Tom, 2026-12-30: "a lot of stuff not connected". The lattice gap was widened on 29 December: SU(2) to `β ≤ 11/25`
(`RH.PatchWide.uniformGap_wide`), SU(3) to `3/20` and every SU(N), `N ≥ 4`, to `1/6` (`RH.SU3Floor`). Several folders still
used the older ranges `2/5` and `1/14`, or none:

* `root_wide`, `root_three_twentieths`, `root_sixth`: the one statement of both targets, every state above the vacuum past
  extremal (`RH.PastExtremal.StrictRootAt`), on the widest ranges; `RH.PastExtremal` stopped at `2/5` and `1/14`.
* `climbs_wide`, `climbs_su3`, `climbs_sixth`: the charged sector of the colour climb (`RH.ColourClimb.share`) shrinks like
  `(1/15)^(4^k)` on the widest ranges; `climbs_everywhere` was used only from `1/14`.
* `gap_of_lowest_wide`, `gap_of_lowest_su3`, `gap_of_lowest_sixth`: the open input of `RH.StateAction`, the lowest state's
  action bound `LowestBound`, is needed only from `11/25`, `3/20`, `1/6`, not from `2/5` and `1/14`.
* `gap_held_su4`, `gap_held_sixth`, `heldGap_zero_of_uniformGap`, `heldGap_start_su3`: with one colour held, SU(4) has a gap
  to `β = 1/5`, every SU(N + 1), `N ≥ 4`, to `1/6`; and the morph path of `RH.ColourMorph` starts with a gap at `κ = 0`
  wherever the full group has one.
* `hecke_floor`: the floor of SU(3) Wilson's weight (`RH.SU3Floor.re_trace_ge`, `Re tr g ≥ −3/2`) bounds Loeffler's Hecke
  eigenvalues (`RH.LoefflerSU3`): `Re (t_{p,1}/p) ≥ −3/2` at every split prime.
-/

open RH.TransferOperator

namespace RH.TreeStitch.GaugeJoins

/-! ## The one statement on the widest ranges -/

/-- **Past extremal for SU(2) up to `β = 11/25`.** -/
theorem root_wide {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 11 / 25) :
    ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → RH.PastExtremal.StrictRootAt q (transfer 2 L β) :=
  (RH.PastExtremal.uniformGap_iff_root hβ).1 (RH.PatchWide.uniformGap_wide hβ hb)

/-- **Past extremal for SU(3) up to `β = 3/20`.** -/
theorem root_three_twentieths {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 3 / 20) :
    ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → RH.PastExtremal.StrictRootAt q (transfer 3 L β) :=
  (RH.PastExtremal.uniformGap_iff_root hβ).1 (RH.SU3Floor.uniformGap_three_twentieths hβ hb)

/-- **Past extremal for every SU(N), `N ≥ 4`, up to `β = 1/6`.** -/
theorem root_sixth {N : ℕ} (h4 : 4 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 1 / 6) :
    ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → RH.PastExtremal.StrictRootAt q (transfer N L β) :=
  (RH.PastExtremal.uniformGap_iff_root hβ).1 (RH.SU3Floor.uniformGap_sixth h4 hβ hb)

/-! ## The colour climb on the widest ranges -/

/-- **SU(2)'s charged share shrinks like `(1/15)^(4^k)` up to `β = 11/25`.** -/
theorem climbs_wide {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 11 / 25) : ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ k : ℕ,
    RH.ColourClimb.share 2 β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ (1 / 15) ^ 4 ^ k :=
  RH.ColourClimb.climbs_everywhere hβ (Or.inl (RH.PatchWide.smallBox_wide hβ h))

/-- **SU(3)'s triality sector shrinks like `(1/15)^(4^k)` up to `β = 3/20`.** -/
theorem climbs_su3 {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3 / 20) : ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ k : ℕ,
    RH.ColourClimb.share 3 β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ (1 / 15) ^ 4 ^ k :=
  RH.ColourClimb.climbs_everywhere hβ (Or.inl (RH.SU3Floor.smallBox_three_twentieths hβ h))

/-- **Every SU(N), `N ≥ 4`: the charged share shrinks like `(1/15)^(4^k)` up to `β = 1/6`.** -/
theorem climbs_sixth {N : ℕ} [NeZero N] (h4 : 4 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 6) : ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ k : ℕ,
    RH.ColourClimb.share N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ (1 / 15) ^ 4 ^ k :=
  RH.ColourClimb.climbs_everywhere hβ (Or.inl (RH.SU3Floor.smallBox_sixth h4 hβ h))

/-! ## The lowest state's action bound, needed only past the widest ranges -/

/-- **SU(2) at every coupling from `LowestBound` past `11/25`** (`RH.StateAction.gap_of_lowest` asks it from `2/5`). -/
theorem gap_of_lowest_wide {R : ℝ} {L₀ : ℕ}
    (hb : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s, 11 / 25 ≤ s → RH.StateAction.LowestBound 2 L R s) {β : ℝ} (hβ : 0 ≤ β) :
    UniformGap 2 β := by
  rcases le_total β (11 / 25) with h | h
  · exact RH.PatchWide.uniformGap_wide hβ h
  · exact RH.StateAction.uniformGap_of_lowest (by norm_num) h (RH.PatchWide.uniformGap_wide (by norm_num) le_rfl)
      fun L _ hL s hs => hb L hL s hs.1

/-- **SU(3) at every coupling from `LowestBound` past `3/20`** (`gap_of_lowest_su` asks it from `1/14`). -/
theorem gap_of_lowest_su3
    (hb : ∀ B : ℝ, ∃ (R : ℝ) (L₀ : ℕ), ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s ∈ Set.Icc (3 / 20 : ℝ) B,
      RH.StateAction.LowestBound 3 L R s) {β : ℝ} (hβ : 0 ≤ β) : UniformGap 3 β := by
  rcases le_total β (3 / 20) with h | h
  · exact RH.SU3Floor.uniformGap_three_twentieths hβ h
  · obtain ⟨R, L₀, h1⟩ := hb β
    exact RH.StateAction.uniformGap_of_lowest (by norm_num) h
      (RH.SU3Floor.uniformGap_three_twentieths (by norm_num) le_rfl) h1

/-- **Every SU(N), `N ≥ 4`, at every coupling from `LowestBound` past `1/6`.** -/
theorem gap_of_lowest_sixth {N : ℕ} (h4 : 4 ≤ N)
    (hb : ∀ B : ℝ, ∃ (R : ℝ) (L₀ : ℕ), ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ s ∈ Set.Icc (1 / 6 : ℝ) B,
      RH.StateAction.LowestBound N L R s) {β : ℝ} (hβ : 0 ≤ β) : UniformGap N β := by
  rcases le_total β (1 / 6) with h | h
  · exact RH.SU3Floor.uniformGap_sixth h4 hβ h
  · obtain ⟨R, L₀, h1⟩ := hb β
    exact RH.StateAction.uniformGap_of_lowest (by norm_num) h (RH.SU3Floor.uniformGap_sixth h4 (by norm_num) le_rfl) h1

/-! ## One colour held -/

/-- **SU(4) with one colour held has a gap up to `β = 1/5`**, from SU(3)'s box at `3/20`. -/
theorem gap_held_su4 {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 5) :
    ∃ κ₀ δ : ℝ, 0 ≤ κ₀ ∧ 0 < δ ∧ ∃ L₁ : ℕ, ∀ κ, κ₀ ≤ κ → RH.ColourMorph.HeldGap 3 β κ δ L₁ :=
  RH.ColourMorph.gap_of_block hβ (RH.SU3Floor.smallBox_three_twentieths (by positivity) (by norm_num <;> linarith))

/-- **SU(N + 1), `N ≥ 4`, with one colour held has a gap up to `β = 1/6`.** -/
theorem gap_held_sixth {N : ℕ} (h4 : 4 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 6) :
    ∃ κ₀ δ : ℝ, 0 ≤ κ₀ ∧ 0 < δ ∧ ∃ L₁ : ℕ, ∀ κ, κ₀ ≤ κ → RH.ColourMorph.HeldGap N β κ δ L₁ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : (N : ℝ) / (N + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  exact RH.ColourMorph.gap_of_block hβ
    (RH.SU3Floor.smallBox_sixth h4 (by positivity) ((mul_le_of_le_one_right hβ hr).trans h))

/-- **The morph path starts with a gap**: a gap of the full group `SU(N + 1)` is a held gap at `κ = 0`. -/
theorem heldGap_zero_of_uniformGap {N : ℕ} {β : ℝ} (h : UniformGap (N + 1) β) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₁ : ℕ, RH.ColourMorph.HeldGap N β 0 δ L₁ := by
  obtain ⟨δ, hδ, L₁, hg⟩ := h
  exact ⟨δ, hδ, L₁, fun L _ hL => by rw [RH.ColourMorph.heldT_zero]; exact hg L hL⟩

/-- **SU(3)'s morph path has a gap at `κ = 0` up to `β = 3/20`.** -/
theorem heldGap_start_su3 {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3 / 20) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₁ : ℕ, RH.ColourMorph.HeldGap 2 β 0 δ L₁ :=
  heldGap_zero_of_uniformGap (RH.SU3Floor.uniformGap_three_twentieths hβ h)

/-! ## The floor of the SU(3) weight on Loeffler's form -/

/-- **Loeffler's Hecke eigenvalues sit above the floor of the SU(3) Wilson weight**: `Re (t_{p,1}/p) ≥ −3/2` at every split
prime, because the normalised class is in SU(3) and `Re tr g ≥ −3/2` there. -/
theorem hecke_floor (L : RH.LoefflerSU3.LoefflerForm) {p : ℕ} (hp : p ∈ L.S) : -(3 / 2 : ℝ) ≤ (L.t p / p).re := by
  have h := RH.SU3Floor.re_trace_ge (L.g p)
  rwa [L.trace_eq p hp] at h

end RH.TreeStitch.GaugeJoins

#print axioms RH.TreeStitch.GaugeJoins.root_wide
#print axioms RH.TreeStitch.GaugeJoins.root_three_twentieths
#print axioms RH.TreeStitch.GaugeJoins.root_sixth
#print axioms RH.TreeStitch.GaugeJoins.climbs_wide
#print axioms RH.TreeStitch.GaugeJoins.climbs_su3
#print axioms RH.TreeStitch.GaugeJoins.climbs_sixth
#print axioms RH.TreeStitch.GaugeJoins.gap_of_lowest_wide
#print axioms RH.TreeStitch.GaugeJoins.gap_of_lowest_su3
#print axioms RH.TreeStitch.GaugeJoins.gap_of_lowest_sixth
#print axioms RH.TreeStitch.GaugeJoins.gap_held_su4
#print axioms RH.TreeStitch.GaugeJoins.gap_held_sixth
#print axioms RH.TreeStitch.GaugeJoins.heldGap_zero_of_uniformGap
#print axioms RH.TreeStitch.GaugeJoins.heldGap_start_su3
#print axioms RH.TreeStitch.GaugeJoins.hecke_floor
