import Vendor.Whole.Dec30.EinsteinLimit.OnlyCheck
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Energy

/-!
# All of Einstein's vacuum equations: the momentum of a state, and states without ripples

`rootIIJoint` has Einstein's equations for `P` and `P'`. The equations for the third function `λ` need in addition that the total momentum round the circle is zero (`Root.total_flux_zero`). Definitions for that condition on the lattice:

* `momQ`: the momentum of a vector of the form domain: the current along the step from each point to the next one, `Im ∑_j ⟨u, step_j · ∇_j u⟩`. The step is the tangent vector at `z_j` that points to `z_{j+1}` and has the length `d(z_j, z_{j+1})`; its components are `−½` the derivatives
  `dB j j` of the squared distance. In the units of the classical lattice the momentum is `ħ (n + 1)/L · momQ`.
* `waveE`, `pair`: the energy of a map into the half plane, and the product of two tangent vectors.
* **`FollowsVacuum`**: unit states of bounded energy follow `(P, P')`, their energy tends to that of the two waves of the metric, and their momentum tends to `0`.
* **`VacuumPair`**: some periodic `λ` makes `(P, P', λ)` a solution of Einstein's vacuum equations, all of them.

Why the energy is in the condition: states of bounded energy may carry fast ripples that the fields, which are averages, do not see. The ripples have energy and momentum of their own. That the energy tends to the energy of the waves of the metric says that there are none.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open RH.GravityLaw.Gowdy (late base gowdy)

open scoped Topology ComplexConjugate

/-- **The momentum of a vector of the form domain**: the current along the step from each point to the next. -/
def momQ {N : ℕ} (q : QN N) : ℝ := -(1 / 2) * ∑ j, (∫ z, conj ((q : GS N) none z) * ((dB j j 1 z : ℂ) * (q : GS N) (some (j, true)) z + (dB j j Complex.I z : ℂ) * (q : GS N) (some (j, false)) z) ∂muN N).im

/-- The product of two tangent vectors at `w`, in the metric of the half plane. -/
def pair (w u v : ℂ) : ℝ := (conj u * v).re / w.im ^ 2

/-- The energy of a map into the half plane at the time `t`: half the integral of `|w_t|² + e^{−2t} |w_θ|²`. -/
def waveE (L : ℝ) (w : ℝ × ℝ → ℂ) (t : ℝ) : ℝ := 1 / 2 * ∫ θ in (0 : ℝ)..L, (pair (w (t, θ)) (dt w (t, θ)) (dt w (t, θ)) + Real.exp (-2 * t) * pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ)))

section
variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ)

/-- At the time `t` the energy of the states, above the lowest one, tends to `e`, and their momentum to `m`, in the units of the classical lattice. -/
def ShapeAt (y : ∀ ħ, HN (N ħ + 1)) (t e m : ℝ) : Prop := ∃ q : ∀ ħ, QN (N ħ + 1), (∀ᶠ ħ in 𝓝[>] (0 : ℝ), embN (N ħ + 1) (q ħ) = y ħ) ∧
  Tendsto (fun ħ => ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (N ħ) t * enN T (N ħ) (eps (gRen (fun _ _ => 1) ħ) (N ħ) t) (q ħ)) (𝓝[>] 0) (𝓝 e) ∧
    Tendsto (fun ħ => ħ * (((N ħ : ℝ) + 1) / L) * momQ (q ħ)) (𝓝[>] 0) (𝓝 m)

/-- **States follow a metric without ripples and with total momentum zero.** -/
structure FollowsVacuum (x : ∀ ħ, HN (N ħ + 1)) (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop where
  follows : Follows T L f V N x P P' τ₀ τ₁
  shape : ∀ t ∈ Icc τ₀ τ₁, ShapeAt T L N (fun ħ => V ħ (N ħ) t 0 (x ħ)) t (Gowdy.energy P P' L t) 0

end

/-- **Some periodic `λ` makes `(P, P', λ)` a vacuum metric** on `S`: all of Einstein's vacuum equations. -/
def VacuumPair (L : ℝ) (P P' : Coord 2 → ℝ) (S : Set (Coord 2)) : Prop := ∃ lam : Coord 2 → ℝ, (∀ r ∈ S, ContDiffAt ℝ 2 lam r) ∧ (∀ t x, Gowdy.pt t x ∈ S → lam (Gowdy.pt t (x + L)) = lam (Gowdy.pt t x)) ∧ IsVacuum (gowdy P P' lam) (base ⁻¹' S)

end RH.GravityLaw.EinsteinLimit
