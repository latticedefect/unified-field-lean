import Vendor.Whole.Jan01.CurveSatoTate.Window
import Vendor.Whole.Dec25.WaveDoors.Moment

/-!
# CurveSatoTate.Wilson: the primes of a curve sample the one-link law of its group; the moment join with the angles in the group

For a system of Frobenius phases with OpenAI's Haar law and traces `a_p`, write `u_p = a_p/(2√p)`, the cosine of the Frobenius angle.

* **`wilson_window`**: the primes of a log window, weighted by `log p/p` and by Wilson's weight `e^{2β u_p}` (`RH.GLnGalois.wilsonWeight`
  at `cos θ_p = u_p`), sample the one-link law of the group at every coupling: `Σ f(u_p) e^{2βu_p} / Σ e^{2βu_p} → ∫_G f(re g) e^{2β re g} / ∫_G e^{2β re g}`.
  For the waves of the billiard the same is `RH.GLnGalois.wilson_of_wave`, on constantterm/gln's Sato–Tate law and Dirichlet means;
  here it is OpenAI's law, in log windows, with no hypothesis.
* **`moment_eq_satoTate`**: on a full group `∫_G (re g)² = ∫₀^π cos²θ (2/π) sin²θ dθ = 1/4`, the Sato–Tate value of `RH.WaveDoors.haar_cos_sq`.
* **`window_moment`**: the window mean of `u_p²` tends to the Haar second moment of the group that contains the phases.

What `RH.WaveDoors.WaveAngleGroup` could not ask of a wave (that `G` contain the angles, and a windowed mean) is what these systems are.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveSatoTate

open MeasureTheory Filter Topology Set Real
open scoped Quaternion
open OAI.NumberTheory.BSD.RADCOM

/-- The cosine of the Frobenius angle, `a_p/(2√p)`. -/
def cosAngle (a : Nat.Primes → ℤ) (p : Nat.Primes) : ℝ := (a p : ℝ) / (2 * Real.sqrt p.val)

/-- The window mean of `f(u_p)` with Wilson's weight `e^{2β u_p}`. -/
def wilsonMean (a : Nat.Primes → ℤ) (β : ℝ) (f : ℝ → ℝ) (n : ℝ) : ℝ :=
  (∑ p ∈ logWindow n (Ioc 0 1), pWeight p * (f (cosAngle a p) * exp (2 * β * cosAngle a p))) /
    ∑ p ∈ logWindow n (Ioc 0 1), pWeight p * exp (2 * β * cosAngle a p)

/-- The one-link law of the group `G` at coupling `β`. -/
def wilsonG (G : QGroup) (β : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ g : G, f (g : ℍ).re * exp (2 * β * (g : ℍ).re) ∂G.haar) / ∫ g : G, exp (2 * β * (g : ℍ).re) ∂G.haar

variable {B : EvalBase} {G : QGroup} {R : Rotation B G} {a : Nat.Primes → ℤ}

theorem wilsonZ_pos (G : QGroup) (β : ℝ) : 0 < ∫ g : G, exp (2 * β * (g : ℍ).re) ∂G.haar :=
  integral_exp_pos (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))

/-- **The primes of the window sample the one-link law of the group**, at every coupling. -/
theorem wilson_window (haar : R.Haar) (tr : R.Trace a) (β : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (wilsonMean a β f) atTop (𝓝 (wilsonG G β f)) :=
  (window_law haar tr (φ := fun u => f u * exp (2 * β * u)) (by fun_prop)).div
    (window_law haar tr (φ := fun u => exp (2 * β * u)) (by fun_prop)) (wilsonZ_pos G β).ne'

/-- **On a full group the second moment is the Sato–Tate value.** -/
theorem moment_eq_satoTate (hG : G.Full) :
    QGroup.moment G = ∫ θ in (0 : ℝ)..π, cos θ ^ 2 * RH.HeckeAngleLaw.haar θ := by
  rw [RH.WaveDoors.haar_cos_sq]
  exact moment_full hG

/-- **The window mean of `u_p²` is the Haar second moment of the group of the phases.** -/
theorem window_moment (haar : R.Haar) (tr : R.Trace a) :
    Tendsto (fun n : ℝ => ∑ p ∈ logWindow n (Ioc 0 1), pWeight p * cosAngle a p ^ 2) atTop (𝓝 (QGroup.moment G)) :=
  window_law haar tr (φ := fun u => u ^ 2) (by fun_prop)

end RH.CurveSatoTate
