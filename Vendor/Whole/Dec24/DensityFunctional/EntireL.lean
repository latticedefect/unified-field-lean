import Vendor.Whole.Dec24.DensityFunctional.EulerLSeries
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.XL.Modularity
import OAI.NumberTheory.RankCircuits.Analytic.HW.Radial

/-!
# The entire `L`-function of an elliptic curve over `ℚ`

Tom, 2026-12-24: "now do the existence of the entire L". `EllipticPresentation.lean` and `EulerLSeries.lean` take an `L` with
`HW.IsLFunction E L` as given: entire, and the product of the curve's local factors right of `3/2`. That such an `L` exists is the
modularity theorem with Hecke's continuation. OpenAI's Lean has it, and its import cone (1,369 modules of `Ports/OpenaiErh`) was compiled
in this tree on 2026-12-25, so here it is used by name.

What is used, by name, from OpenAI's port:
* `OAI.NumberTheory.RankCircuits.LT.modularity : XL.Modularity`: every elliptic curve over `ℚ` has an atlas, the coefficients of a
  weight-two cusp form with a Fricke sign, whose polynomial at every prime is Mathlib's local polynomial of the curve.
* `XL.Modularity.completion`: so every elliptic curve over `ℚ` has an entire `L` with a completion `Λ`, entire, with
  `Λ(s) = N^{s/2} (2π)^{−s} Γ(s) L(s)` for `Re s > 0` and `Λ(2 − s) = ±Λ(s)` (`HW.IsCompletion`).
* `HW.IsLFunction.unique`: two entire functions that are the product of the local factors right of `3/2` are equal.

What is proved here.
* `exists_completion`, **`exists_isLFunction`**, `existsUnique_isLFunction`: every elliptic curve `E` over `ℚ` has exactly one entire `L`
  that is the product of its local factors right of `3/2`.
* `curveL E`: that function. `isLFunction_curveL`, `curveL_eq_lSeries` (it is Mathlib's `E.LSeries` right of `3/2`), `eq_curveL`,
  `curveL_completion` (it has the completion and the functional equation).
* **`curve_rank_residue_entire`**: for every elliptic curve over `ℚ`, with no hypothesis, there are tempered coefficients whose excess
  has a continuation, and every continuation `E'` has `(s − 1) E'(s) → −(order of curveL E at 1)`.
* `order_curveL_eq_rank`, **`rank_density_curve_entire`**: under `RH.BsdRank.WeakBSD`, the order of `curveL E` at `1` is the rank of
  `E(ℚ)`, and the residue is `−rank E(ℚ)`.

`WeakBSD` is proved (2026-12-25): OpenAI's `OAI.NumberTheory.BSD.WeakBSD`, its whole cone of 14,697 modules compiled, is
`RH.DensityFunctional.weakBSD_rat` in `WeakBSDProof.lean`. It is a hypothesis of the last two only because this file comes first in the
imports; `order_curveL_eq_finrank` and `rank_density_curve_unconditional` there are the two without it, and `WeakBSDApplied.lean` has
what follows (`L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite, the Riemann hypothesis for `L(E, s)`, the parity of the rank).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFunctional

open Filter Topology
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-! ## 1. Existence and uniqueness -/

/-- **Every elliptic curve over `ℚ` has an entire `L`-function with a completion and a functional equation.** It is OpenAI's
`LT.modularity` with `XL.Modularity.completion`. -/
theorem exists_completion (E : WeierstrassCurve ℚ) [E.IsElliptic] : ∃ L Λ : ℂ → ℂ, IsCompletion E L Λ :=
  XL.Modularity.completion LT.modularity E inferInstance

/-- **Every elliptic curve over `ℚ` has an entire `L` that is the product of its local factors right of `3/2`.** -/
theorem exists_isLFunction (E : WeierstrassCurve ℚ) [E.IsElliptic] : ∃ L : ℂ → ℂ, IsLFunction E L := by
  obtain ⟨L, Λ, h⟩ := exists_completion E
  exact ⟨L, h.1⟩

/-- There is exactly one. -/
theorem existsUnique_isLFunction (E : WeierstrassCurve ℚ) [E.IsElliptic] : ∃! L : ℂ → ℂ, IsLFunction E L := by
  obtain ⟨L, hL⟩ := exists_isLFunction E
  exact ⟨L, hL, fun L' hL' => OAI.NumberTheory.RankCircuits.HW.IsLFunction.unique hL' hL⟩

/-- **The `L`-function of an elliptic curve over `ℚ`**: the entire function that is the product of its local factors right of `3/2`. -/
def curveL (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℂ → ℂ := (exists_isLFunction E).choose

theorem isLFunction_curveL (E : WeierstrassCurve ℚ) [E.IsElliptic] : IsLFunction E (curveL E) :=
  (exists_isLFunction E).choose_spec

/-- Right of `3/2` it is Mathlib's `L`-series of the curve. -/
theorem curveL_eq_lSeries (E : WeierstrassCurve ℚ) [E.IsElliptic] {s : ℂ} (hs : 3 / 2 < s.re) : curveL E s = E.LSeries s :=
  isLFunction_eq_lSeries (isLFunction_curveL E) hs

/-- Every entire product of the local factors is `curveL E`. -/
theorem eq_curveL {E : WeierstrassCurve ℚ} [E.IsElliptic] {L : ℂ → ℂ} (hL : IsLFunction E L) : L = curveL E :=
  OAI.NumberTheory.RankCircuits.HW.IsLFunction.unique hL (isLFunction_curveL E)

/-- **`curveL E` has a completion and a functional equation.** -/
theorem curveL_completion (E : WeierstrassCurve ℚ) [E.IsElliptic] : ∃ Λ : ℂ → ℂ, IsCompletion E (curveL E) Λ := by
  obtain ⟨L, Λ, h⟩ := exists_completion E
  obtain rfl : L = curveL E := eq_curveL h.1
  exact ⟨Λ, h⟩

/-! ## 2. The rank on the densities, with no `L` in the hypotheses -/

/-- **The analytic rank of an elliptic curve over `ℚ` is minus the residue of the excess of its densities.** With no hypothesis: there
are tempered coefficients `c` whose excess has a continuation, and every continuation `E'` has
`(s − 1) E'(s) → −(order of curveL E at 1)`. -/
theorem curve_rank_residue_entire (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-(analyticOrderNatAt (curveL E) 1 : ℂ))) :=
  curve_rank_residue E (isLFunction_curveL E)

theorem analyticOrderAt_curveL_ne_top (E : WeierstrassCurve ℚ) [E.IsElliptic] : analyticOrderAt (curveL E) 1 ≠ ⊤ := by
  obtain ⟨c, G, hP, -⟩ := exists_presentation E (isLFunction_curveL E)
  have hne : curveL E (((2 : ℝ) + 1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [hP.eq 2 (by norm_num)]
    exact mul_ne_zero (hP.ne 2 (by norm_num)) (Complex.exp_ne_zero _)
  exact RH.TailsLandau.analyticOrderAt_ne_top_of_entire (isLFunction_curveL E).1 hne 1

/-- **Under `WeakBSD` the order of `curveL E` at `1` is the rank of `E(ℚ)`.** -/
theorem order_curveL_eq_rank (E : WeierstrassCurve ℚ) [E.IsElliptic] (hBSD : RH.BsdRank.WeakBSD E.toAffine) :
    analyticOrderNatAt (curveL E) 1 = Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨L₀, hL₀, h₀⟩ := hBSD
  have hmer : meromorphicOrderAt (curveL E) 1 = ((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) := by
    rw [RH.BsdRank.order_unique (IsLFunction.hasMeromorphicContinuation (isLFunction_curveL E)) hL₀, h₀]
    rfl
  have han : AnalyticAt ℂ (curveL E) 1 := (isLFunction_curveL E).1.analyticAt 1
  have hcast : analyticOrderAt (curveL E) 1 = ((analyticOrderNatAt (curveL E) 1 : ℕ) : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (analyticOrderAt_curveL_ne_top E)).symm
  rw [han.meromorphicOrderAt_eq, hcast] at hmer
  have h2 : (((analyticOrderNatAt (curveL E) 1 : ℕ) : ℤ) : WithTop ℤ) = ((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) := hmer
  exact_mod_cast h2

/-- **The rank of an elliptic curve over `ℚ` is minus the residue of the excess of its densities**, under `WeakBSD` and nothing else:
there are tempered coefficients `c` whose excess has a continuation, and every continuation `E'` has `(s − 1) E'(s) → −rank E(ℚ)`. -/
theorem rank_density_curve_entire (E : WeierstrassCurve ℚ) [E.IsElliptic] (hBSD : RH.BsdRank.WeakBSD E.toAffine) :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-((Module.finrank ℤ E.toAffine.Point : ℕ) : ℂ))) :=
  rank_density_curve E hBSD (isLFunction_curveL E)

end RH.DensityFunctional
