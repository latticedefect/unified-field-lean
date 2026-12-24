import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.Zeros
import Vendor.Nov08.Lvl3WeilForm

/-!
# The truncated Weil form and the Stability Lemma

The window form `W_x(g)` of the explicit formula, term by term, and the one
open statement of the stability route:

* `IsWindow` — even smooth test functions supported in `[−(log x)/2, (log x)/2]`;
* the ingredients `poleMoment`, `cosTransform`, `autocorr`, `archKernel`,
  `primeComb` — all built from Mathlib's own objects (`Complex.digamma`,
  `ArithmeticFunction.vonMangoldt`, the Lebesgue integral);
* `weilForm` — `W_x(g) = 2M₀² + (1/π)∫ ĝ² k − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`;
* `StabilityHypothesis` — `W_x ⪰ 0` on all windows and levels: the ONE open
  joint, carried as a `Prop` (never an axiom);
* Stability ⟹ RH (`vacuum_stability_implies_rh`) is in `CriterionClosed.lean`, from the proved Weil
  criterion `weil_criterion_windows_proved`;
* `stability_of_norm_identity` / `stability_of_sq_representation` — any
  norm-square representation of `W_x` closes Stability (squares are not
  negative).

## Physical reading (the disguise map)

`weilForm` is **the vacuum energy of a window**, and `StabilityHypothesis` is
**vacuum stability**: no window can extract more from the primes than the
pole and the arch pay in. Term by term:

* `2·poleMoment²` — **the perfect square** (receipts 75/92): the pole term is
  `+(√2·M₀)²`, one paid photon square, rank-one exactly on the critical line;
  in the odd sector the same pole pays `−2M₀²`. The parity split is the
  mechanism's part 1.
* `archKernel` — the Riemann–Siegel density `2θ′`; **a thermal kernel in
  disguise** (its partial-fraction form is a Matsubara tower, receipt 91).
* `primeComb` — the matter extraction; the per-place weight `n^{−1/2}` is
  **minimal exactly at σ = ½** (kernel-checked per place in 428,
  `BackwardChain.comb_weight_eq_iff`) — criticality per prime, the Ward
  protection of the σ-line (428: `WardSigmaWeld`).
* `autocorr_eq_zero_of_window` — the comb's cutoff `n ≤ x` is forced by the
  window's own support: **adversary and probe are built from the same
  integers** (the δ-cell mechanism).

Provenance: `lean_rh_v428/ClassicalRH/Confluence/StabilityTheorem.lean`,
ported 2026-07-03 with the PoleParity cross-link dropped (not load-bearing).
Statements are meaning-fixed by the ledger (`proof.md`, "THE STABILITY
THEOREM, WRITTEN ONCE", 2026-07-02).
Audit: `Λ`, `digamma`, bump windows, integrals — Mathlib; no sphere-packing
overlap for the form itself (the packing analogue of this statement is the
Cohn–Elkies LP bound, structurally parallel, not substitutable).
-/

namespace RiemannHypothesis

open MeasureTheory
open scoped ArithmeticFunction

/-! ## The window class -/

/-! ## The Weil-form ingredients -/

/-! ## The Stability Lemma and the conditional theorem -/

/-- **THE STABILITY LEMMA** (the one open statement): `W_x ⪰ 0` for every
window level and every window. This `Prop` is the entire open mathematics of
the stability route, carried as a hypothesis, never as an axiom. -/
def StabilityHypothesis : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g

/-! ## The closing shape: squares are not negative -/

/-- If some map `T` into a seminormed group represents the Weil form as
`W_x(g) = ‖T x g‖²` on windows, Stability follows — positivity by construction. -/
theorem stability_of_norm_identity {H : Type*} [SeminormedAddGroup H]
    (T : ℝ → (ℝ → ℝ) → H)
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖T x g‖ ^ 2) :
    StabilityHypothesis := by
  intro x hx g hg
  rw [h x hx g hg]
  exact sq_nonneg _

/-- A pointwise square representation of the Weil form on windows closes
Stability. -/
theorem stability_of_sq_representation
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → ∃ r : ℝ, weilForm x g = r ^ 2) :
    StabilityHypothesis := by
  intro x hx g hg
  obtain ⟨r, hr⟩ := h x hx g hg
  rw [hr]
  exact sq_nonneg r

/-! ## Window calculus -/

/-- The window class is inhabited at every level `x > 1` (non-vacuity of
`StabilityHypothesis`): a smooth even bump supported well inside the box. -/
theorem exists_window (x : ℝ) (hx : 1 < x) : ∃ g : ℝ → ℝ, IsWindow x g := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hrin : (0 : ℝ) < Real.log x / 8 := by linarith
  have hlt : Real.log x / 8 < Real.log x / 4 := by linarith
  set f : ContDiffBump (0 : ℝ) := ⟨Real.log x / 8, Real.log x / 4, hrin, hlt⟩ with hf
  refine ⟨f, ⟨f.contDiff, f.neg, ?_⟩⟩
  intro w hw
  refine f.zero_of_le_dist ?_
  show Real.log x / 4 ≤ dist w (0 : ℝ)
  rw [Real.dist_eq, sub_zero]
  linarith

end RiemannHypothesis
