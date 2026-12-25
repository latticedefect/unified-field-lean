import Vendor.Whole.Dec25.RootIILimit.ActionHeatGibbs
import Vendor.Whole.Dec24.GravityLaw.AdsHole.Action

/-!
# The rotating hole and the anti-de Sitter hole: one statement, two values of `log Z`

**Used by name.** `AdsHole.period`, `energy`, `actionLimit`, `period_eq`, `actionLimit_eq`, `entropy_of_action`, `hasDerivAt_actionLimit`, `omega_pos`
(`Vendor/Whole/Dec24/GravityLaw/AdsHole/Action.lean`); `HorizonHecke.freeEnergy_neg_iff` (`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean`); `GibbsAt`, `hole_gibbs`,
`hole_action` (`ActionHeatGibbs.lean`).

**New here.**
* **`adsHole_gibbs`**: the anti-de Sitter hole satisfies `GibbsAt` (no work term) with `log Z = −actionLimit`, the limit of the Einstein action.
* **`two_holes_gibbs`**: both holes, one statement.
* `actionLimit_neg_iff`: the action of the anti-de Sitter hole is negative exactly when `r₊ > L`. **`action_signs`**: the action of the rotating hole is positive at every
  sub-extremal hole, so it has no such point.
* **`actionLimit_eq_mass_sub`**: `I = β (M/(n + 1) − ω r₊^{n+2}/(8πG L²))`. In four dimensions (`n = 1`) this is the rotating hole's `β M/2` less a term of the cosmological
  constant, and only that term can change the sign. `tendsto_actionLimit_flat`: as `L → ∞` that term goes to `0`.

**Triviality check.** `log Z` of the anti-de Sitter hole comes from the Einstein action (`tendsto_action_sub`); that of the rotating hole is the Legendre transform of its
entropy (see `ActionHeatGibbs.lean`). `GibbsAt` holds for every family with a first law, so the common statement is the first law of each; the values of `log Z` are what
differs. `adsHole_gibbs` is the content of `hole_pair` (`GibbsHole.lean`, written the same day), here in the form with a work term. The positivity of the rotating hole's action says the hole has more action than `I = 0`; that `I = 0` is flat space is a reading, not proved here.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw
open RH.GravityLaw.Horizon (subExtremal)
open RH.GravityLaw.AdsHole (omega omega_pos actionLimit actionLimit_eq period_eq entropy_of_action hasDerivAt_actionLimit massOf)
open RH.FlipTemperature (beta)
open scoped Topology

variable {n : ℕ} {L G rp : ℝ}

theorem period_pos (n : ℕ) (hL : 0 < L) (h : 0 < rp) : 0 < AdsHole.period n L rp := by
  rw [period_eq hL h]; have := pi_pos; positivity

theorem differentiableAt_period (n : ℕ) (hL : 0 < L) (h : 0 < rp) : DifferentiableAt ℝ (AdsHole.period n L) rp := by
  have e : AdsHole.period n L =ᶠ[𝓝 rp] fun r => 4 * π * L ^ 2 * r / (n * L ^ 2 + (n + 2) * r ^ 2) := by
    filter_upwards [lt_mem_nhds h] with r hr using period_eq hL hr
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e
  exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop) (by positivity)

/-- **Gibbs' relations of the anti-de Sitter hole**: `S = β M + log Z`, `d log Z = −M dβ`, with `−log Z` the limit of its Einstein action. -/
theorem adsHole_gibbs (n : ℕ) (hL : 0 < L) (h : 0 < rp) (hG : 0 < G) :
    GibbsAt (AdsHole.period n L) (fun _ => 0) (AdsHole.energy n L G) (fun _ => 0) (fun r => omega n * r ^ (n + 1) / (4 * G))
      (fun r => -actionLimit n L G r) rp where
  diff_beta := differentiableAt_period n hL h
  diff_psi := differentiableAt_const _
  entropy := by rw [← entropy_of_action hL h hG]; ring
  deriv := by
    have h1 := (hasDerivAt_actionLimit (n := n) hL h hG (differentiableAt_period n hL h).hasDerivAt).fun_neg.hasFDerivAt
    refine h1.congr_fderiv ?_
    ext
    simp

/-- **One statement for the two holes.** The rotating hole, its numbers read off its Gowdy metric, with `log Z = −I`, `I = β M/2`; the anti-de Sitter hole with
`log Z` minus the limit of its Einstein action. -/
theorem two_holes_gibbs {κ Ω E A J μ : ℝ × ℝ → ℝ} (hR : IsHoleReading κ Ω E A J μ) {x : ℝ × ℝ} (hx : x ∈ subExtremal)
    (n : ℕ) (hL : 0 < L) (h : 0 < rp) (hG : 0 < G) :
    GibbsAt (fun y => beta (κ y)) (fun y => beta (κ y) * Ω y) μ J (fun y => A y / 4) (fun y => -(beta (κ y) * μ y / 2)) x ∧
      GibbsAt (AdsHole.period n L) (fun _ => 0) (AdsHole.energy n L G) (fun _ => 0) (fun r => omega n * r ^ (n + 1) / (4 * G))
        (fun r => -actionLimit n L G r) rp := by
  refine ⟨?_, adsHole_gibbs n hL h hG⟩
  have g := hole_gibbs hR hx
  refine ⟨g.diff_beta, g.diff_psi, ?_, g.deriv.congr_of_eventuallyEq ?_⟩
  · rw [← (hole_action hR hx).1]; exact g.entropy
  · filter_upwards [RH.GravityLaw.Horizon.subExtremal_isOpen.mem_nhds hx] with y hy
    rw [(hole_action hR hy).1]

/-- The action of the anti-de Sitter hole is negative exactly when `r₊ > L` (`hawkingPage_action` at the period of the horizon, every `n`). -/
theorem actionLimit_neg_iff (n : ℕ) (hL : 0 < L) (h : 0 < rp) (hG : 0 < G) : actionLimit n L G rp < 0 ↔ L < rp := by
  have hp := period_pos n hL h
  have ho := omega_pos n
  have hpi := pi_pos
  have h4 := RH.HorizonHecke.freeEnergy_neg_iff (d := (n : ℝ) + 2) (div_pos h hL)
  rw [one_lt_div hL] at h4
  have hc : 0 < AdsHole.period n L rp * (omega n * L ^ n / (16 * π * G)) := by positivity
  rw [← h4, actionLimit]
  exact ⟨fun h5 => by by_contra h6; exact absurd h5 (not_lt.2 (mul_nonneg hc.le (not_lt.1 h6))), fun h5 => mul_neg_of_pos_of_neg hc h5⟩

/-- **The signs.** The anti-de Sitter hole's action changes sign at `r₊ = L`; the rotating hole's is positive at every sub-extremal `(M, J)`. -/
theorem action_signs {κ Ω E A J μ : ℝ × ℝ → ℝ} (hR : IsHoleReading κ Ω E A J μ) (n : ℕ) (hL : 0 < L) (hG : 0 < G) :
    (∀ x ∈ subExtremal, 0 < holeAction κ Ω A J μ x) ∧ (∀ r, 0 < r → (actionLimit n L G r < 0 ↔ L < r)) ∧ actionLimit n L G L = 0 := by
  refine ⟨fun x hx => (hole_action hR hx).2.2, fun r hr => actionLimit_neg_iff n hL hr hG, ?_⟩
  rw [actionLimit_eq hL, show L ^ n - L ^ (n + 2) / L ^ 2 = 0 by field_simp; ring, mul_zero]

/-- **The action of the anti-de Sitter hole is the mass term less the term of the cosmological constant**: `I = β (M/(n + 1) − ω r₊^{n+2}/(8πG L²))`. For `n = 1` the first
term is `β M/2`, the rotating hole's action. -/
theorem actionLimit_eq_mass_sub (n : ℕ) (hL : 0 < L) (hG : 0 < G) (rp : ℝ) :
    actionLimit n L G rp =
      AdsHole.period n L rp * (AdsHole.energy n L G rp / (n + 1) - omega n * rp ^ (n + 2) / (8 * π * G * L ^ 2)) := by
  have hpi := pi_pos.ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [actionLimit_eq hL, AdsHole.energy, massOf]
  field_simp
  ring

/-- As `L → ∞` at a fixed horizon the action of the four-dimensional anti-de Sitter hole and `β M/2` have the same limit: the difference goes to `0`. -/
theorem tendsto_actionLimit_flat (hG : 0 < G) (h : 0 < rp) :
    Tendsto (fun L => actionLimit 1 L G rp - AdsHole.period 1 L rp * AdsHole.energy 1 L G rp / 2) atTop (𝓝 0) := by
  have hpi := pi_pos
  have h1 : Tendsto (fun L : ℝ => L ^ 2 + 3 * rp ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 := h1.const_div_atTop (-(omega 1 * rp ^ 4 / (2 * G)))
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have h3 : 0 < L ^ 2 + 3 * rp ^ 2 := by positivity
  rw [actionLimit_eq_mass_sub 1 hL hG, period_eq hL h]
  push_cast
  rw [show (1 : ℝ) * L ^ 2 + (1 + 2) * rp ^ 2 = L ^ 2 + 3 * rp ^ 2 by ring]
  field_simp
  ring

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.adsHole_gibbs
#print axioms RH.GravityLaw.RootIILimit.two_holes_gibbs
#print axioms RH.GravityLaw.RootIILimit.actionLimit_neg_iff
#print axioms RH.GravityLaw.RootIILimit.action_signs
#print axioms RH.GravityLaw.RootIILimit.actionLimit_eq_mass_sub
#print axioms RH.GravityLaw.RootIILimit.tendsto_actionLimit_flat
