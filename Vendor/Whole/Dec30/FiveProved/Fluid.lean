import Vendor.Whole.Dec30.FiveProved.Named

/-!
# Fefferman's (A) is false: Alpöge and Buckmaster's unforced blow-up, named

Tom, 2026-12-30: "yeah they are hiding everywhere find it and solve it", "the mechanism of their proofs". The tree states the Clay
problem's alternative (A) (`RH.ColeyProblems.NavierStokesA`, `Vendor/Whole/Dec25/ColeyProblems/Statements.lean`): for every
viscosity `ν > 0` and every divergence-free Schwartz field `u₀` there is a smooth solution on `[0, ∞) × ℝ³` with bounded energy. It
was stated without proof and used by nothing.

**Their theorem.** L. Alpöge and T. Buckmaster, finite-time blow-up of the unforced Navier–Stokes equations on `ℝ³` and `𝕋³`, with
Lean (github.com/tristanbuckmaster/navier-stokes, read for ym_gap at `ad53419`, 2026-11-20: `.lake/ym_gap/PLAN.md`, the
Navier–Stokes and Euler overlap). Its mechanism, as the tree has read it: a self-similar profile periodic in logarithmic time up to a
rotation, `W(s + P, y) = R W(s, R⁻¹ y)` (`RH.HiggsTorus` `TurnedPeriod`); a monodromy that is a contraction plus a compact operator,
so finitely many unstable directions (`dichotomyHolds`, `finite_spectrum_outside`); those directions removed by a choice of the datum
through Brouwer's theorem, proved by Sperner's parity of doors (`exists_fixedPoint_box`); the stretching term averaged over a period
and the rotations, then absorbed (`stretch_mean_bound`). The three named theorems compile at ym_gap's pin
(`.lake/ym_gap/scratch_ns_mine/RESULTS.md`, standard axioms). Their Lean takes the profile's numerical certificate as an input, and
the certificate was not public when the tree last read the repository (2026-12-25; `Vendor/Whole/Dec25/HiggsTorus/HiggsTorus.lean`).

* **`AlpogeBuckmaster`** (a named statement): some `ν > 0` and some divergence-free Schwartz `u₀` have no smooth solution of bounded
  energy for all time. Part of what is named: that their datum satisfies Fefferman's decay, and that blow-up of their solution
  excludes every smooth bounded-energy solution with the same datum (uniqueness of smooth solutions).
* **`not_navierStokesA`**: `AlpogeBuckmaster → ¬ NavierStokesA`.
* **`navierStokesC_unforced`**: it is also (C) with the force `0`, at their viscosity (`RH.FiveProved.isForcedSolution_zero_iff`).

**What it teaches.** The fluid answers its own prize problem by the same three steps the tree meets on the lattice: a profile that
repeats itself under a rescaling (the block flow's fixed point), finitely many directions that grow (the tree's vacuum, the one
negative square of the Yang–Mills pencil), and the stretching averaged before it is bounded (the patch inequality behind
`RH.PatchWide.uniformGap_wide`). The difference is the sign: the fluid's stretching wins, and the gap needs it to lose.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FiveProved

open RH.ColeyProblems

/-- **Alpöge and Buckmaster's unforced blow-up** (a named statement): there are a viscosity and a divergence-free Schwartz datum
with no smooth solution of Navier–Stokes on `[0, ∞) × ℝ³` with bounded energy. -/
def AlpogeBuckmaster : Prop :=
  ∃ ν : ℝ, 0 < ν ∧ ∃ u₀ : SchwartzMap E3 E3, (∀ x, divergence u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ), IsNavierStokesSolution ν u₀ u p

/-- **Fefferman's alternative (A) is false**, on Alpöge and Buckmaster's theorem. -/
theorem not_navierStokesA (h : AlpogeBuckmaster) : ¬ NavierStokesA := by
  intro H
  obtain ⟨ν, hν, u₀, hdiv, hno⟩ := h
  exact hno (H ν hν u₀ hdiv)

/-- **The same datum is (C) with no force**: at their viscosity, the force `0` (a Schwartz function of `(t, x)`) has no smooth
solution of bounded energy. -/
theorem navierStokesC_unforced (h : AlpogeBuckmaster) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ u₀ : SchwartzMap E3 E3, (∀ x, divergence u₀ x = 0) ∧
      ∃ f : SchwartzMap (ℝ × E3) E3, ¬ ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
        IsForcedSolution ν (fun t x => f (t, x)) u₀ u p := by
  obtain ⟨ν, hν, u₀, hdiv, hno⟩ := h
  refine ⟨ν, hν, u₀, hdiv, 0, ?_⟩
  rintro ⟨u, p, hs⟩
  have h0 : IsForcedSolution ν (fun _ _ => 0) u₀ u p := by simpa using hs
  exact hno ⟨u, p, (isForcedSolution_zero_iff ν u₀ u p).1 h0⟩

end RH.FiveProved

end
