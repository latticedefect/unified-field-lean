import Vendor.Whole.Dec29.YMLight.EndLossWilson
import Vendor.Whole.Dec29.TwistedTorus.Running
import Vendor.Whole.Dec29.ActionBound.Step

/-!
# The descent as Wilson-to-Wilson compressions, from the passage to the proved box at `β = 2/5` (light layer)

Tom, 2026-12-29: "Wilson chain. Restate the descent as Wilson-to-Wilson compressions ending at the proved box at 2/5".

**What was there.** The TwistedTorus session built the Wilson chain this afternoon. `RH.TwistedTorus.RunStep b β₁`: a box that is good at the
lower coupling `fall b β = max (β − b) (β/2)` is good at `β` when it is twice as large (`Good`: a small box with no flux, `good_iff_small`). It is
proved at `β ≤ 2/5` (`step_two_fifths`), false for compact light at every rate (`light_no_run`), and from `2/5` on it gives the gap at every coupling
(`run_gap`) and in continuum units for a spacing that halves at each amount `b` (`run_continuum`). Its start at `2/5` is `smallBox_two_fifths`
(`start_two_fifths`).

**The join.** YMLight's descent ran from the passage coupling `P` down the Migdal–Kadanoff flow (`WilsonStop`), which fails below the crossover
(`Steps.lean`). Here the descent from `P` is TwistedTorus's chain. A chain started at `P` only lowers the coupling, so it needs the step only on
the window `(2/5, P]`.
* **`RunStepUpTo b P`** (open): the step for `2/5 < β ≤ P`. **`runStepUpTo_of_runStep`**: TwistedTorus's step gives it.
* **`good_at_passage`**: from the window alone, a good box at `P` of side at most `A₀ (1 + 16b) 2^{P/b}`, through TwistedTorus's `chain` with the
  predicate "`β ≤ P → Good β a`", which turns the window into the whole step. **`smallBox_passage`**: `SmallBox 2 P`.
* **`physicalBox_of_run`**, **`physical_gap_of_run`**: with the compression of the passage at a good box (`PassageCompressionAt P λ η a`, `η ≤ 1/200`),
  a box of physical size `≤ λ a`, defect `≤ 3/800 + η < 1/80`, and a gap in physical units for `SU(2)`.

**What it teaches.** The Migdal–Kadanoff descent failed at strong coupling because its coupling map is forced: a step sends `a` to `256a⁴`, which
outruns the true mass below `a = 1/16`. In the Wilson chain the map is chosen (`fall b`), every weight stays Wilson's, and the strong-coupling end
is proved, the step at `β ≤ 2/5` and the box at `2/5`. So nothing fails at the bottom. Split at the passage, the open input is two pieces. One is the
compression from bare `β` to `P` by the passage block, Alpöge and Sussman's running. The other is the step on the compact window `(2/5, P]`, at
any rate `b > 0`, with no uniformity at weak coupling. The four tests: light fails the step at every rate (`light_no_run`); the box at `P` is a
fixed number of sites, so its physical size is bounded along `L = e^{cβ}`; many flavours have no passage; a first-order line in the window
breaks the step.

**Below the passage, one box at one coupling.** The passage compression needs only a small box at `P` (**`physicalBox_of_passage_box`**: any
box `s` at `P` with defect `u` and a compression with slack `η`, `u + η < 1/80`). So every route below the passage is a route to `SmallBox 2 P`:
the Migdal–Kadanoff steps (`WilsonStop`), TwistedTorus's step on the window (`smallBox_passage`), or the ActionBound session's inequality on the window,
**`smallBox_passage_of_bound`** (`RH.ActionBound.smallBox_of_bound` from the box at `2/5`). By `RH.ActionBound.bound_iff` that inequality on a
bounded range is the same as a small box at every coupling of the range. So the open input below the passage is the one-box criterion at the single
coupling `P`, and the windows are ways to reach it from the proved box at `2/5`.

**What is not trivial and what is.** `good_at_passage` is TwistedTorus's `run_reach` with the predicate restricted, so the step is needed only on
the window. The physical box is the passage compression at that box. `RunStepUpTo` and `PassageCompressionAt` are open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YMLight

open Real Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.OneTorusChain RH.YmChainJoins

/-- **The Wilson chain on the window `(2/5, P]`** (open): one doubling at the falling coupling `fall b β`, for every `β` between the proved box
and the passage coupling. -/
def RunStepUpTo (b P : ℝ) : Prop :=
  ∀ β, 2 / 5 < β → β ≤ P → ∀ a, 2 ≤ a → RH.TwistedTorus.Good (RH.TwistedTorus.fall b β) a → RH.TwistedTorus.Good β (2 * a)

theorem runStepUpTo_of_runStep {b P : ℝ} (h : RH.TwistedTorus.RunStep b (2 / 5)) : RunStepUpTo b P :=
  fun β h1 _ a ha hg => h β h1 a ha hg

theorem fall_le {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) : RH.TwistedTorus.fall b β ≤ β :=
  max_le (by linarith) (by linarith)

/-- **A good box at the passage coupling, from the window alone**: side at most `A₀ (1 + 16b) 2^{P/b}`. -/
theorem good_at_passage {b P : ℝ} (hb : 0 < b) (hP : 0 < P) (h : RunStepUpTo b P) :
    ∃ A₀ : ℕ, ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ A₀ * ((1 + 16 * b) * 2 ^ (P / b)) ∧ RH.TwistedTorus.Good P a := by
  set Q : ℝ → ℕ → Prop := fun β a => β ≤ P → RH.TwistedTorus.Good β a with hQ
  have hstep : ∀ β, 2 / 5 < β → ∀ a, 2 ≤ a → Q (RH.TwistedTorus.fall b β) a → Q β (2 * a) := fun β h1 a ha hq hβP =>
    h β h1 hβP a ha (hq ((fall_le hb.le (by linarith)).trans hβP))
  obtain ⟨k, β', h0, h2, h3, h4⟩ := RH.TwistedTorus.chain (P := Q) (r := RH.TwistedTorus.fall b) (φ := RH.TwistedTorus.width b)
    (δ := min b ((2 / 5 : ℝ) / 2)) (β₁ := 2 / 5) (lt_min hb (by norm_num))
    (fun β hβ => RH.TwistedTorus.fall_drop hβ (by norm_num)) (fun β hβ => RH.TwistedTorus.fall_pos hβ)
    (RH.TwistedTorus.one_le_width hb) (fun β _ hβ => RH.TwistedTorus.width_fall hb (by linarith)) hstep hP
  obtain ⟨A₀, hA⟩ := RH.TwistedTorus.start_uniform RH.TwistedTorus.start_two_fifths
  obtain ⟨a, ha, haA, hg⟩ := hA β' h0.le h2
  refine ⟨A₀, 2 ^ k * a, ha.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, h4 a ha (fun _ => hg) le_rfl⟩
  have h5 := h3.trans (RH.TwistedTorus.width_le hb hP)
  have h6 : (a : ℝ) ≤ A₀ := by exact_mod_cast haA
  push_cast
  calc (2 : ℝ) ^ k * a ≤ ((1 + 16 * b) * 2 ^ (P / b)) * A₀ := mul_le_mul h5 h6 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The one box at the passage coupling**, from the window alone. -/
theorem smallBox_passage {b P : ℝ} (hb : 0 < b) (hP : 0 < P) (h : RunStepUpTo b P) : SmallBox 2 P := by
  obtain ⟨-, a, ha, -, hg⟩ := good_at_passage hb hP h
  exact (RH.TwistedTorus.good_iff_small hP.le).1 ⟨a, ha, hg⟩

/-- **The Wilson chain and the passage compression put one box of bounded physical size on the family.** -/
theorem physicalBox_of_run {b P lam η : ℝ} {T : Tori} (hb : 0 < b) (hP : 0 < P) (hlam : 0 < lam) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 200)
    (h : RunStepUpTo b P) (hc : ∀ a : ℕ, 2 ≤ a → RH.TwistedTorus.Good P a → PassageCompressionAt P lam η a T) :
    PhysicalBox 2 T.l T.β T.a := by
  obtain ⟨-, a, ha, -, hg⟩ := good_at_passage hb hP h
  have hbox := RH.TwistedTorus.box_of_good hP.le ha hg
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  refine ⟨lam * a, 3 / 800 + η, by positivity, by positivity, by linarith, ?_⟩
  filter_upwards [hc a ha hg] with x ⟨ℓ, hℓ, hside, hcomp⟩
  refine ⟨ℓ * a, ha.trans (Nat.le_mul_of_pos_left _ hℓ), ?_, by linarith⟩
  have e : T.a x * ((ℓ * a : ℕ) : ℝ) = (T.a x * ℓ) * a := by push_cast; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hside ha0.le

/-- **A gap in physical units for `SU(2)`** from the Wilson chain on the window and the passage compression. -/
theorem physical_gap_of_run {b P lam η : ℝ} {T : Tori} (hb : 0 < b) (hP : 0 < P) (hlam : 0 < lam) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 200)
    (h : RunStepUpTo b P) (hc : ∀ a : ℕ, 2 ≤ a → RH.TwistedTorus.Good P a → PassageCompressionAt P lam η a T) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer 2 (T.side x) (T.β x)) (Real.exp (-(Δ * T.a x))) :=
  gap_of_far (far_of_physicalBox (physicalBox_of_run hb hP hlam hη0 hη h hc))

/-- **Any small box at the passage coupling and the passage compression put one box of bounded physical size on the family.** -/
theorem physicalBox_of_passage_box {P lam η u : ℝ} {T : Tori} {s : ℕ} (hs : 2 ≤ s) (hlam : 0 < lam) (hu0 : 0 < u) (hη0 : 0 ≤ η)
    (huη : u + η < 1 / 80) (hbox : boxDefect 2 P s ≤ u) (h : PassageCompressionAt P lam η s T) : PhysicalBox 2 T.l T.β T.a := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  refine ⟨lam * s, u + η, by positivity, by positivity, huη, ?_⟩
  filter_upwards [h] with x ⟨ℓ, hℓ, hside, hc⟩
  refine ⟨ℓ * s, hs.trans (Nat.le_mul_of_pos_left _ hℓ), ?_, by linarith⟩
  have e : T.a x * ((ℓ * s : ℕ) : ℝ) = (T.a x * ℓ) * s := by push_cast; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hside hs0.le

/-- **The one box at the passage coupling from the ActionBound inequality on the window**, started at the proved box at `2/5`. -/
theorem smallBox_passage_of_bound {K P : ℝ} (hP : 2 / 5 ≤ P) (h : RH.ActionBound.ActionBound 2 K (Set.Icc (2 / 5) P)) : SmallBox 2 P :=
  RH.ActionBound.smallBox_of_bound (by norm_num) (smallBox_two_fifths (by norm_num) le_rfl) h P ⟨hP, le_rfl⟩

end RH.YMLight
