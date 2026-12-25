import Vendor.Whole.Dec24.DensityFunctional.EntireL
import OAI.NumberTheory.BSD.WeakBSD

/-!
# The rank statement of Birch and Swinnerton-Dyer, proved, and the rank on the densities with no hypothesis

Tom, 2026-12-25: "now do WeakBSD", then "Keep building". `RH.BsdRank.WeakBSD` (`Vendor/Whole/Dec20/BsdRank/RankEquality.lean`) was the
named hypothesis of every rank theorem of `RH.BsdRank` and of `RH.DensityFunctional`. OpenAI proves it in Lean
(`WeierstrassCurve.Affine.Rat.weakBSD`, `OAI/NumberTheory/BSD/WeakBSD.lean`, openai/math @82134501). Its whole import cone, 14,697 modules of
`Ports/OpenaiErh`, was compiled in this tree on 2026-12-25 (the build and its repairs are recorded in
`intake/raw/plans_2026-12-20/bsd_rank/NOTES.md`), so here it is used by name.

What is used, by name:
* `WeierstrassCurve.Affine.Rat.weakBSD : NumberField.WeakBSD E` for every elliptic `E : Affine ℚ`. Its `NumberField.WeakBSD` and
  `HasseWeil.HasMeromorphicContinuation` are word for word `RH.BsdRank.WeakBSD` and `RH.BsdRank.HasMeromorphicContinuation`, on Mathlib's
  `WeierstrassCurve.LSeries`, so the join is an unfolding.
* From `EntireL.lean`: `curveL E` (the entire `L` of `E`, from OpenAI's modularity), `isLFunction_curveL`, `order_curveL_eq_rank`,
  `rank_density_curve_entire`; from `EulerLSeries.lean`: `mordellWeil_rank_density_of_isLFunction`; from `RankEquality.lean`:
  `RH.BsdRank.order_eq_rank`.

What is proved here, with no hypothesis beyond the curve being elliptic:
* **`weakBSD_rat`**: `RH.BsdRank.WeakBSD E.toAffine` for every elliptic curve `E` over `ℚ`.
* `order_curveL_eq_finrank`: the order of `curveL E` at `1` is the rank of `E(ℚ)`.
* **`rank_density_curve_unconditional`**: for every elliptic curve over `ℚ` there are tempered coefficients `c` whose excess has a
  continuation, and every continuation `E'` has `(s − 1) E'(s) → −rank E(ℚ)`.
* `order_eq_rank_unconditional`: on `y² = x³ + Ax + B`, every meromorphic continuation of Mathlib's `L`-series has order
  `RH.MordellWeil.rank A B` at `1`.
* **`mordellWeil_rank_density_unconditional`**: the same density statement with `RH.MordellWeil.rank A B`, the tree's rank built on
  Alpöge's canonical height and Stoll's Mordell–Weil theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFunctional

open Filter Topology
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-- **The rank statement of Birch and Swinnerton-Dyer for every elliptic curve over `ℚ`**: Mathlib's `L`-series has a meromorphic
continuation whose order at `1` is the Mordell–Weil rank. It is OpenAI's `WeierstrassCurve.Affine.Rat.weakBSD`; the two statements are
the same definitions word for word. -/
theorem weakBSD_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] : RH.BsdRank.WeakBSD E.toAffine := by
  obtain ⟨L, ⟨hm, hL⟩, h⟩ := WeierstrassCurve.Affine.Rat.weakBSD E.toAffine
  exact ⟨L, ⟨hm, hL⟩, h⟩

/-- **The order of the entire `L`-function at `1` is the rank of `E(ℚ)`.** -/
theorem order_curveL_eq_finrank (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    analyticOrderNatAt (curveL E) 1 = Module.finrank ℤ E.toAffine.Point :=
  order_curveL_eq_rank E (weakBSD_rat E)

/-- **The rank of an elliptic curve over `ℚ` is minus the residue of the excess of its densities**, with no hypothesis: there are
tempered coefficients `c` whose excess has a continuation, and every continuation `E'` has `(s − 1) E'(s) → −rank E(ℚ)`. -/
theorem rank_density_curve_unconditional (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-((Module.finrank ℤ E.toAffine.Point : ℕ) : ℂ))) :=
  rank_density_curve_entire E (weakBSD_rat E)

section MordellWeil

open Alpoge.Corollaries RH.MordellWeil

variable {A B : ℤ}

/-- **On `y² = x³ + Ax + B` every meromorphic continuation of the `L`-series has order `rank A B` at `1`**: `RH.BsdRank.order_eq_rank`
without its `WeakBSD` hypothesis. -/
theorem order_eq_rank_unconditional [(shortWeierstrass A B).IsElliptic] {L : ℂ → ℂ}
    (hL : RH.BsdRank.HasMeromorphicContinuation (shortWeierstrass A B) L) :
    meromorphicOrderAt L 1 = (rank A B : ℤ) :=
  RH.BsdRank.order_eq_rank (weakBSD_rat _) hL

/-- **The Mordell–Weil rank is minus the residue of the excess of the curve's densities**, for `y² = x³ + Ax + B`, with no hypothesis:
there are tempered coefficients `c` whose excess has a continuation, and every continuation `E'` has `(s − 1) E'(s) → −rank A B`. -/
theorem mordellWeil_rank_density_unconditional [(shortWeierstrass A B).IsElliptic] :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-((rank A B : ℕ) : ℂ))) :=
  mordellWeil_rank_density_of_isLFunction (weakBSD_rat _) (isLFunction_curveL _)

end MordellWeil

end RH.DensityFunctional
