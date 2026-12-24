import Vendor.Whole.Dec24.GravityLaw.Horizon.Ingoing
import Vendor.Whole.Dec24.GravityLaw.Horizon.AreaLaw

/-!
# The first law of the Kerr horizon with every quantity taken from the metric

`first_law_of_metric`: let `(M, J)` be sub-extremal and `p` a point of `r = r₊` off the axis. If `Ω` is a number for which
`∂_v + Ω ∂_φ̃` is null at `p`, and `κ` a number with `∂_μ g(χ, χ) = −2κ χ_μ` there, then the integral of the area element that the
metric induces on the horizon, as a function of `(M, J)`, has the derivative `(8π/κ) dM − (8πΩ/κ) dJ`; and
`M = κ A/(4π) + 2ΩJ` (`smarr_of_metric`). The numbers exist and are the tree's `κ₊` and `Ω₊` (`horizon_data_iff`).

On the proof path: no quantity in these two statements is a closed formula except the position `r₊` of the root of `Δ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Horizon

open Real Matrix Set RH.QueensKerr RH.KerrComplexTime RH.FabricEntropy

/-- The area of the outer horizon as the integral of the area element induced by the Kerr metric. -/
def metricArea (M a : ℝ) : ℝ := ∫ _φ in (0 : ℝ)..2 * π, ∫ θ in (0 : ℝ)..π, √(horE M a θ * horG M a θ)

/-- `Ω` and `κ` are the angular velocity and the surface gravity of the Killing horizon at the point `p`: `χ = ∂_v + Ω ∂_φ̃` is null at
`p` and `∂_μ g(χ, χ) = −2κ χ_μ` there. -/
def IsHorizonData (M a Ω κ : ℝ) (p : Coord 4) : Prop :=
  quad (kerrIn M a) p (tphi 1 Ω) = 0 ∧
    ∀ μ, coordPartial μ (fun q => quad (kerrIn M a) q (tphi 1 Ω)) p = -2 * κ * (kerrIn M a p *ᵥ tphi 1 Ω) μ

/-- `r₊² + a² = 2M r₊` for either sign of the spin. -/
theorem rp_sq_add_of_sq {M a : ℝ} (h : a ^ 2 ≤ M ^ 2) : rp M a ^ 2 + a ^ 2 = 2 * M * rp M a := by
  have h1 : D M a ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  unfold rp; linear_combination h1

/-- **The horizon's angular velocity and surface gravity are the tree's `Ω₊` and `κ₊`**, read at any one point of the horizon off the
axis, for either sign of the spin. -/
theorem horizon_data_iff {M a : ℝ} (hM : 0 < M) (h : a ^ 2 < M ^ 2) {p : Coord 4} (hp : p 1 = rp M a) (hs : sin (p 2) ≠ 0)
    (Ω κ : ℝ) : IsHorizonData M a Ω κ p ↔ Ω = omp M a ∧ κ = kp M a := by
  have hr := rp_pos hM a
  have h0 := rp_sq_add_of_sq h.le
  have hR : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have e : (2 * rp M a - 2 * M) / (2 * (rp M a ^ 2 + a ^ 2)) = kp M a := by unfold kp rm rp; congr 1; ring
  constructor
  · rintro ⟨h1, h2⟩
    have hΩ : Ω = a / (rp M a ^ 2 + a ^ 2) := by
      rw [quad_kerrIn_tphi, hp] at h1
      exact kerr_null_unique hr h0 hs h1
    refine ⟨hΩ, ?_⟩
    subst hΩ
    have h3 := (h2 1).symm.trans (gradient_root hr h0 hp 1)
    have h4 : (kerrIn M a p *ᵥ tphi 1 (a / (rp M a ^ 2 + a ^ 2))) 1 ≠ 0 := by
      rw [lower_generator hr h0 hp]
      exact div_ne_zero (Sig_pos hr a _).ne' hR
    have h5 := mul_right_cancel₀ h4 h3
    rw [e] at h5
    linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, fun μ => ?_⟩
    · rw [quad_kerrIn_tphi, hp]; exact kerr_generator_null hr h0 (p 2)
    · have := gradient_root hr h0 hp μ
      rwa [e] at this

/-- The integral is the tree's area, for either sign of the spin. -/
theorem metricArea_eq {M a : ℝ} (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) : metricArea M a = area M a :=
  area_root (rp_pos hM a) (rp_sq_add_of_sq h)

/-- **The first law of the Kerr horizon, from the metric.** -/
theorem first_law_of_metric {x : ℝ × ℝ} (hx : x ∈ subExtremal) {Ω κ : ℝ} {p : Coord 4} (hp : p 1 = rp x.1 (spin x))
    (hs : sin (p 2) ≠ 0) (hd : IsHorizonData x.1 (spin x) Ω κ p) :
    HasFDerivAt (fun y : ℝ × ℝ => metricArea y.1 (spin y))
      ((8 * π / κ) • ContinuousLinearMap.fst ℝ ℝ ℝ - (8 * π * Ω / κ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  obtain ⟨rfl, rfl⟩ := (horizon_data_iff hx.1 (spin_sq_lt hx) hp hs Ω κ).1 hd
  refine (first_law hx).congr_of_eventuallyEq ?_
  filter_upwards [subExtremal_isOpen.mem_nhds hx] with y hy using metricArea_eq hy.1 (spin_sq_lt hy).le

/-- **Smarr's formula, from the metric.** -/
theorem smarr_of_metric {x : ℝ × ℝ} (hx : x ∈ subExtremal) {Ω κ : ℝ} {p : Coord 4} (hp : p 1 = rp x.1 (spin x))
    (hs : sin (p 2) ≠ 0) (hd : IsHorizonData x.1 (spin x) Ω κ p) :
    x.1 = κ * metricArea x.1 (spin x) / (4 * π) + 2 * Ω * x.2 := by
  obtain ⟨rfl, rfl⟩ := (horizon_data_iff hx.1 (spin_sq_lt hx) hp hs Ω κ).1 hd
  rw [metricArea_eq hx.1 (spin_sq_lt hx).le]
  exact smarr hx

/-- The hypotheses of the two theorems are met: every sub-extremal `(M, J)` has such a point with such numbers, and `κ > 0`. -/
theorem exists_horizon_data {x : ℝ × ℝ} (hx : x ∈ subExtremal) :
    ∃ (p : Coord 4) (Ω κ : ℝ), p 1 = rp x.1 (spin x) ∧ sin (p 2) ≠ 0 ∧ 0 < κ ∧ IsHorizonData x.1 (spin x) Ω κ p := by
  refine ⟨![0, rp x.1 (spin x), π / 2, 0], omp x.1 (spin x), kp x.1 (spin x), rfl, by simp, ?_,
    (horizon_data_iff hx.1 (spin_sq_lt hx) rfl (by simp) _ _).2 ⟨rfl, rfl⟩⟩
  have hM : 0 < x.1 := hx.1
  have hw := Real.sqrt_pos.2 (disc_quartic hx)
  rw [kp_spin hx]; positivity

end RH.GravityLaw.Horizon
