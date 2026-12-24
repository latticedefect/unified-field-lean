import Vendor.Whole.Dec24.GravityLaw.Gowdy.Homogeneous
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Energy
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Example

/-!
# The T³ Gowdy space-times: a circle of points in the half-plane

* `Gowdy/Metric`, `Symbols`, `Ricci`: the metric, its curvature, and `gowdy_isVacuum_iff`.
* `Gowdy/WaveMap`: the field equations are the wave-map equation into the half-plane.
* `Gowdy/Homogeneous`: with no `θ`-dependence they are the geodesic equation of the half-plane.
* `Gowdy/Null`, `Bounds`, `Cone`, `Velocity`, `Solution`: the asymptotic velocity at every point.
* `Gowdy/Energy`: the energy law and the limit of the energy.
* `Gowdy/Example`: a vacuum solution that depends on `θ` and meets the hypotheses.

`points_decouple` puts the statements on one vacuum metric together.

On the proof path: Einstein's equations for infinitely many points of space become, toward `τ → ∞`, one free flight in the
billiard's half-plane for each point.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.TwoDim (halfPlane)
open scoped BigOperators Topology
open Filter Set

variable {P Q : Coord 2 → ℝ}

/-- For a solution with no `θ`-dependence, the asymptotic velocity squared is the constant speed squared of the geodesic. -/
theorem homogeneous_velocity_sq {p q : ℝ → ℝ} {a v θ : ℝ}
    (ha : ∀ t, deriv p t ^ 2 + Real.exp (2 * p t) * deriv q t ^ 2 = a ^ 2)
    (hv : FreeLimit (fun r => p (r 0)) (fun r => q (r 0)) v (coneF θ)) : v ^ 2 = a ^ 2 := by
  have h := ((hv.velP.pow 2).add (hv.velQ.pow 2)).comp (tendsto_center θ)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun t => ?_)
  rw [← ha t]
  simp only [Function.comp, coordPartial_time, if_true, pt_zero, exp_two]; ring

/-- **Einstein's equations for a circle of points.** Let `P`, `Q` be C³ and periodic in `θ`, and `λ` be C², on `{τ > T0}`,
and let the Gowdy metric solve the vacuum equations there. Then `(Q, e^(−P))` is a wave map into the half-plane
`(dx² + dy²)/y²`; the energy does not increase in `τ`; and there is a function `v` on the circle such that at every `θ` the
velocity tends to `(v(θ), 0)`, all terms with `θ`-derivatives tend to `0`, `λ_τ → v(θ)²`, and the energy tends to
`½ ∫ v(θ)² dθ`. -/
theorem points_decouple {lam : Coord 2 → ℝ} {T0 ℓ : ℝ} (hℓ : 0 < ℓ)
    (smP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (smQ : ∀ r ∈ late T0, ContDiffAt ℝ 3 Q r)
    (smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) (perP : ∀ t x, T0 < t → P (pt t (x + ℓ)) = P (pt t x))
    (perQ : ∀ t x, T0 < t → Q (pt t (x + ℓ)) = Q (pt t x))
    (hvac : IsVacuum (gowdy P Q lam) (base ⁻¹' late T0)) :
    IsWaveMap source (halfPlane 1) (hpMap P Q) (base3 ⁻¹' late T0) ∧
    AntitoneOn (energy P Q ℓ) (Ioi T0) ∧
    ∃ v : ℝ → ℝ, (∀ θ, FreeLimit P Q (v θ) (coneF θ)) ∧
      (∀ θ, Tendsto (coordPartial 0 lam) (coneF θ) (𝓝 (v θ ^ 2))) ∧
      Tendsto (energy P Q ℓ) atTop (𝓝 (1 / 2 * ∫ x in (0 : ℝ)..ℓ, v x ^ 2)) := by
  have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have sP : ∀ r ∈ late T0, ContDiffAt ℝ 2 P r := fun r hr => (smP r hr).of_le l23
  have sQ : ∀ r ∈ late T0, ContDiffAt ℝ 2 Q r := fun r hr => (smQ r hr).of_le l23
  obtain ⟨hF, hL⟩ := (gowdy_isVacuum_iff (isOpen_late T0) sP sQ smL).1 hvac
  have hs : IsGowdySolution P Q T0 ℓ := ⟨hℓ, smP, smQ, perP, perQ, hF⟩
  obtain ⟨v, hv, hE⟩ := energy_tendsto hs
  exact ⟨(isWaveMap_halfPlane_iff sP sQ).2 hF, energy_antitone hs, v, hv, fun θ => (lambda_asymptotic (hv θ) hL).1, hE⟩

end RH.GravityLaw.Gowdy
