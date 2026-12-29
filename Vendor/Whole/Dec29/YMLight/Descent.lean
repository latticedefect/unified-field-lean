import Vendor.Whole.Dec29.YMLight.Gap
import Vendor.Whole.Dec27.SameTable.SameTable
import Vendor.Whole.Dec28.CurvatureBite.SharpStep

/-!
# The descent chain from the passage: a fixed number of Migdal–Kadanoff steps to the proved flat end (light layer)

Tom, 2026-12-29: "Descent chain. Reduce it to ≤ 4P+8 log P+36 Migdal–Kadanoff steps from P to the proved strong-coupling gap".

The theory at the passage has coupling `P`, fixed, independent of the bare `β`. From there the tree's Migdal–Kadanoff machinery takes over, for
`SU(2)`:
* `RH.CurvatureBite.peak_step_sharp`: a step sends the curvature bound `K` of any plaquette weight to `fall K = K − K/(4(K + 2))`, and the clock
  `4K + 8 log K` falls by at least `1` (`fall_drop`);
* `RH.SameTable.chain`: for any weight `ω`, if at each of `n` steps the big table is no more impure than the small one (`Purer`), then
  `defB ω (2ⁿ·2) ≤ defB (mkIter n ω) 2`;
* `RH.SameTable.defB_le_of_near`: the flat end, `defB ω 2 ≤ 1536 ε` for a weight within the factor `1 − ε` of constant;
* `RH.WeakCoupling.peak_osc`: a curvature bound `K` puts the weight within `e^{−Kπ²}` of constant.

**The count.** CurvatureBite's `steps_sharp` reaches `K ≤ 1/75` in `4β + 8 log β + 36` steps; there the weight's own gap is proved (`Entered`). SameTable's
box test needs the flat end, `K ≤ 2⁻²¹`, where `defB ≤ 1536 · 2⁻²¹ π² < 1/100`, and the clock reaches it in at most `4P + 8 log P + 118` steps
(**`descentSteps_le`**): the last 82 are the small-`K` tail, where each step keeps `7/8` of `K`.

* **`near_of_peak`**: `Peak K ω → Near (Kπ²) ω`.
* **`descent_flat`**: from any weight with `Peak P`, after `descentSteps P` steps, `defB ≤ 1/100` on the box `2`.
* **`PassageDescent P λ T`**: along the family, eventually a block `ℓ` of physical length `≤ λ` and a plaquette weight `ω` with `Peak P`, with
  (the junction) the true box defect at side `ℓ s` at most `defB ω s` at `s = 2^{descentSteps P}·2`, and (the steps) `Purer` at each of the
  `descentSteps P` steps.
* **`boxDefect_le_of_descent`**, **`physicalBox_of_descent`**: a box of side `ℓ · 2^{descentSteps P} · 2`, physical size at most `λ · 2^{descentSteps P + 1}`,
  defect at most `1/100`, on the family.
* **`physical_gap_of_descent`**: for `SU(2)`, a gap in physical units along the family.

**What it teaches.** From the passage the descent to the proved end is finite and its length depends on `P` alone: at most `4P + 8 log P + 118`
Migdal–Kadanoff steps, so the box is a fixed number of passage blocks and has bounded physical size. Started from the bare coupling instead, the same
count grows like `4β`, and `4 log 2 = 2.77` against asymptotic freedom's `2.69` per unit of `β` makes the box grow in physical units (`MixCount`):
the passage is what makes the descent a physical statement. What is open is the comparisons, one at the junction and one at each step.

**What is not trivial and what is.** `descentSteps_le` and `descent_flat` are proved: the clock, the peak bound and the flat end. The rest is
SameTable's `chain` and the tree's box chain. `PassageDescent` carries the open comparisons: at the junction, their blocked theory against a
plaquette weight with curvature `P`; at each step, the true lattice against the moved one (`Purer`, ym_gap's `CompressionAt` for these weights; two-sided
bond moving cannot give it, `BondMoving.D_sandwich_sharp`).

**Correction (the same day, `Steps.lean`).** The last steps of this descent are at strong coupling, where `Purer` fails. Below a fundamental
coefficient `a = 1/16` a Migdal–Kadanoff step `a ↦ 256a⁴` makes the small table's defect fall faster than the big table's (`mk_outruns_iff`,
`not_purer_strong`), and the flat end `K ≤ 2⁻²¹` is far below that line. So `PassageDescent`, which asks `Purer` all the way down, cannot hold. The
chain has to stop at the crossover and hand over to a strong-coupling bound on the stopped weight's box (`WilsonStop`, `physical_gap_of_stop`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.YMLight

open Real Filter Topology StatementsV3 RH.HurwitzGauge RH.TransferOperator RH.OneBox RH.OneTorusChain RH.OwnTorus RH.YmChainJoins
open RH.WeakCoupling RH.CurvatureBite RH.SameTable

/-- **A curvature bound puts the weight near the constant**: `Peak K ω → Near (Kπ²) ω`. -/
theorem near_of_peak {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (h : Peak K ω) : RH.WeakCoupling.Near (K * π ^ 2) ω := fun x y => by
  have h1 := peak_osc hK h x y
  have h2 : 1 - K * π ^ 2 ≤ Real.exp (-(K * π ^ 2)) := by linarith [Real.add_one_le_exp (-(K * π ^ 2))]
  exact (mul_le_mul_of_nonneg_right h2 (ω.w_pos y).le).trans h1

/-- The steps from the passage to the flat end. -/
def descentSteps (P : ℝ) : ℕ := ⌈clock P + 117⌉₊

/-- **The count**: at most `4P + 8 log P + 118` steps. -/
theorem descentSteps_le {P : ℝ} (hP : 1 ≤ P) : (descentSteps P : ℝ) ≤ 4 * P + 8 * log P + 118 := by
  have h0 : 0 ≤ clock P + 117 := by unfold clock; linarith [log_nonneg hP]
  have h1 := Nat.ceil_lt_add_one h0
  have hc : clock P = 4 * P + 8 * log P := rfl
  unfold descentSteps
  linarith

/-- The end of the clock: `clock 2⁻²¹ > −117`. -/
theorem clock_flat : -117 < clock (1 / 2 ^ 21) := by
  have h1 : log (1 / 2 ^ 21 : ℝ) = -(21 * log 2) := by
    rw [one_div, log_inv, log_pow]; push_cast; ring
  have h2 := log_two_lt_d9
  unfold clock
  rw [h1]
  have : (0 : ℝ) < 4 * (1 / 2 ^ 21) := by positivity
  linarith

/-- **The flat end after the descent**: from any weight with curvature bound `P ≥ 1`, after `descentSteps P` steps the box `2` has defect at most
`1/100`. -/
theorem descent_flat {P : ℝ} (hP : 1 ≤ P) {ω : PlaqWeight 2} (h : Peak P ω) : defB (mkIter (descentSteps P) ω) 2 ≤ 1 / 100 := by
  set n := descentSteps P with hn
  have hp : ∀ k : ℕ, 0 < fall^[k] P ∧ clock (fall^[k] P) ≤ clock P - k ∧ Peak (fall^[k] P) (mkIter k ω) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, by simp, ?_⟩
      · simp only [Function.iterate_zero_apply]; linarith
      · simpa only [Function.iterate_zero_apply, mkIter_zero] using h
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply', mkIter_succ]
      refine ⟨fall_pos h1, ?_, peak_step_sharp h1.le h3⟩
      have := fall_drop h1
      push_cast
      linarith
  obtain ⟨h1, h2, h3⟩ := hp n
  have hend : fall^[n] P ≤ 1 / 2 ^ 21 := by
    by_contra hx
    push Not at hx
    have := clock_mono (by positivity) hx
    have hc : clock P + 117 ≤ (n : ℝ) := Nat.le_ceil _
    linarith [clock_flat]
  have hpk : Peak (1 / 2 ^ 21) (mkIter n ω) := h3.mono hend
  have hnear := near_of_peak (by positivity) hpk
  have hpi : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hε : (1 / 2 ^ 21 : ℝ) * π ^ 2 ≤ 1 := by nlinarith
  have hf := defB_le_of_near (mkIter n ω) hε hnear 2
  have hc : (((2 * 2) ^ 4 * 6 : ℕ) : ℝ) * ((1 / 2 ^ 21 : ℝ) * π ^ 2) ≤ 1 / 100 := by
    push_cast
    nlinarith
  exact hf.trans hc

/-- **The descent from the passage along a family** (false as stated at its strong-coupling tail, `Steps.lean`): eventually a block `ℓ` of physical length `≤ λ` and a plaquette weight `ω` with curvature bound
`P`, with the junction (the true box defect at side `ℓ s` at most `defB ω s` at `s = 2^{descentSteps P}·2`) and the steps (`Purer` at each). -/
def PassageDescent (P lam : ℝ) (T : Tori) : Prop :=
  ∀ᶠ x in T.l, ∃ ℓ : ℕ, 0 < ℓ ∧ T.a x * ℓ ≤ lam ∧ ∃ ω : PlaqWeight 2, Peak P ω ∧
    boxDefect 2 (T.β x) (ℓ * (2 ^ descentSteps P * 2)) ≤ defB ω (2 ^ descentSteps P * 2) ∧
    ∀ i < descentSteps P, Purer (mkIter i ω) (2 ^ (descentSteps P - 1 - i) * 2)

/-- **The box at the passage from the descent**: defect at most `1/100`. -/
theorem boxDefect_le_of_descent {P β : ℝ} (hP : 1 ≤ P) {ℓ : ℕ} {ω : PlaqWeight 2} (hω : Peak P ω)
    (hj : boxDefect 2 β (ℓ * (2 ^ descentSteps P * 2)) ≤ defB ω (2 ^ descentSteps P * 2))
    (hs : ∀ i < descentSteps P, Purer (mkIter i ω) (2 ^ (descentSteps P - 1 - i) * 2)) :
    boxDefect 2 β (ℓ * (2 ^ descentSteps P * 2)) ≤ 1 / 100 := by
  have hc := RH.SameTable.chain ω (descentSteps P) hs (descentSteps P) le_rfl
  rw [Nat.sub_self, mkIter_zero] at hc
  exact hj.trans (hc.trans (descent_flat hP hω))

/-- **The descent puts one box of bounded physical size on the family.** -/
theorem physicalBox_of_descent {P lam : ℝ} {T : Tori} (hP : 1 ≤ P) (hlam : 0 < lam) (h : PassageDescent P lam T) :
    PhysicalBox 2 T.l T.β T.a := by
  set n := descentSteps P with hn
  have hpow : (0 : ℝ) < ((2 ^ n * 2 : ℕ) : ℝ) := by positivity
  refine ⟨lam * ((2 ^ n * 2 : ℕ) : ℝ), 1 / 100, by positivity, by norm_num, by norm_num, ?_⟩
  filter_upwards [h] with x ⟨ℓ, hℓ, hside, ω, hω, hj, hs⟩
  have hL : 2 ≤ ℓ * (2 ^ n * 2) := by
    have h1 : 2 ≤ 2 ^ n * 2 := by have := Nat.one_le_two_pow (n := n); omega
    exact h1.trans (Nat.le_mul_of_pos_left _ hℓ)
  refine ⟨ℓ * (2 ^ n * 2), hL, ?_, boxDefect_le_of_descent hP hω hj hs⟩
  have e : T.a x * ((ℓ * (2 ^ n * 2) : ℕ) : ℝ) = (T.a x * ℓ) * ((2 ^ n * 2 : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hside hpow.le

/-- **A gap in physical units for `SU(2)`** along a family that carries the descent from the passage. -/
theorem physical_gap_of_descent {P lam : ℝ} {T : Tori} (hP : 1 ≤ P) (hlam : 0 < lam) (h : PassageDescent P lam T) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer 2 (T.side x) (T.β x)) (Real.exp (-(Δ * T.a x))) :=
  gap_of_far (far_of_physicalBox (physicalBox_of_descent hP hlam h))

end RH.YMLight
