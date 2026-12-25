import Vendor.Whole.Dec25.CircleBox.SpaceOperator
import Vendor.Whole.Dec25.CircleBox.Physical
import Vendor.Whole.Dec25.CircleBox.Shared

/-!
# The one-box method on the circle of tables, with nothing assumed

The theorems of this folder that carried the hypothesis `SpaceSpectral`, with it supplied by `spaceSpectral` (`SpaceOperator.lean`).

* `twoWay`: the partition function of the circle is a `TwoWay`.
* `gap_of_box`: **one box gives one gap at every larger number of tables**: a box `t × N`, `N ≥ 2` even, of defect at most `u < 1/20` gives
  `λ_1 - λ_0 ≥ -log(5u)/t` on every circle of `M ≥ N` tables.
* `gap_small`: **at small coupling, `0 ≤ ε ≤ epsStar T`, the gap is at least `gammaStar T > 0` at every number of tables.**
  `exists_uniform_gap`: the same with the constants quantified.
* `ladder`, `uniformGap_of_smallBox`, `core_coupling_bounded`, `continuumCore_of_box'`: the forms used for `ContinuumCore`.

What is still assumed in `continuumCore_of_box'` is the small box `CircleSmallBox` along the couplings, the bound `UniformTime`, and the
two clauses on the limits, `SpeedOne` and `Interacting`. `core_coupling_bounded` says that the couplings of `ContinuumCore` leave the
window `ε ≤ epsStar T` of `gap_small`, so that theorem does not give the small box there.

Used by name: `circle_twoWay`, `circle_gap_of_box`, `circle_gap_small`, `circle_ladder`, `circleUniformGap_of_smallBox`,
`core_coupling_strong`, `continuumCore_of_box`. New: only the removal of the hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints Filter

variable {κ : Type*} (T : WaveSystem κ)

theorem twoWay {ε t₀ : ℝ} (hε : 0 ≤ ε) (ht : 0 < t₀) : TwoWay fun n N => circleZ T ε (n * t₀) N :=
  circle_twoWay T hε ht (spaceSpectral T hε)

/-- **One box gives one gap at every larger number of tables.** No hypothesis but the box. -/
theorem gap_of_box {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) {N : ℕ} (hN : 2 ≤ N) (he : Even N) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 20)
    (hD : circleBox T ε t N ≤ u) (M : ℕ) [NeZero M] (hM : N ≤ M) : -Real.log (5 * u) / t ≤ lamN T M 1 ε - lamN T M 0 ε :=
  circle_gap_of_box T hε ht (spaceSpectral T hε) hN he hu0 hu hD M hM

/-- **At small coupling one gap holds at every number of tables.** No hypothesis. -/
theorem gap_small {ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ epsStar T) (M : ℕ) [NeZero M] : gammaStar T ≤ lamN T M 1 ε - lamN T M 0 ε :=
  circle_gap_small T hε h (spaceSpectral T hε) M

theorem exists_uniform_gap : ∃ ε₀ γ : ℝ, 0 < ε₀ ∧ 0 < γ ∧ ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ (M : ℕ) [NeZero M],
    γ ≤ lamN T M 1 ε - lamN T M 0 ε :=
  ⟨epsStar T, gammaStar T, epsStar_pos T, gammaStar_pos T, fun _ h0 h1 M _ => gap_small T h0 h1 M⟩

/-- The circle's instance of the abstract ladder. -/
theorem ladder {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) {N : ℕ} (hN : 2 ≤ N) (he : Even N) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 20)
    (hD : circleBox T ε t N ≤ u) (M : {M : ℕ // N ≤ M}) : ∃ i₀ : ℕ, haveI : NeZero M.1 := ⟨by have := M.2; omega⟩
      ∀ i, i ≠ i₀ → Real.exp (-(t / 2 * lamN T M.1 i ε)) ≤
        Real.exp (Real.log (5 * u) / (2 : ℕ)) * Real.exp (-(t / 2 * lamN T M.1 i₀ ε)) :=
  circle_ladder T hε ht (spaceSpectral T hε) hN he hu0 hu hD M

variable {L : ℝ} {g : ℕ → ℝ} {A : ℕ → ℕ → Obs}

/-- **The one box gives the uniform gap** in the units of the continuum. -/
theorem uniformGap_of_smallBox (hL : 0 < L) (hg : ∀ n, 0 < g n) (H : CircleSmallBox T L g) : CircleUniformGap T L g :=
  circleUniformGap_of_smallBox T hL hg (fun n => spaceSpectral T (epsL_nonneg g n)) H

/-- **The couplings of `ContinuumCore` leave the window of small coupling for good.** No hypothesis. -/
theorem core_coupling_bounded (H : CoreAt T L g A) (hL : 0 < L) : ∀ᶠ n in atTop, epsStar T < epsL g n :=
  core_coupling_strong T H hL fun _ h0 _ => spaceSpectral T h0

/-- **`ContinuumCore` from the one box and the clauses that do not concern the gap.** -/
theorem continuumCore_of_box' (H : ∀ L : ℝ, 0 < L → ∃ (g : ℕ → ℝ) (A : ℕ → ℕ → Obs), (∀ n, 0 < g n) ∧
    (∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) ∧ UniformTime T g A L ∧ CircleSmallBox T L g ∧
    ∀ (p : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p → Converges L T g A p K →
      SpeedOne K ∧ Interacting K) : ContinuumCore T :=
  continuumCore_of_box T fun L hL => by
    obtain ⟨g, A, h1, h2, h3, h4, h5⟩ := H L hL
    exact ⟨g, A, h1, h2, h3, fun n => spaceSpectral T (epsL_nonneg g n), h4, h5⟩

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.twoWay
#print axioms RH.GravityLaw.CircleBox.gap_of_box
#print axioms RH.GravityLaw.CircleBox.gap_small
#print axioms RH.GravityLaw.CircleBox.exists_uniform_gap
#print axioms RH.GravityLaw.CircleBox.ladder
#print axioms RH.GravityLaw.CircleBox.uniformGap_of_smallBox
#print axioms RH.GravityLaw.CircleBox.core_coupling_bounded
#print axioms RH.GravityLaw.CircleBox.continuumCore_of_box'
