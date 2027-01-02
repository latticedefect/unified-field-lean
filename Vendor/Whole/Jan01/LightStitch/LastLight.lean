import Vendor.Whole.Dec31.LateHorizon.LateHorizon
import Vendor.Whole.Dec25.HoleComplexTime.ComplexTime
import Vendor.Whole.Jan01.InterferenceStitch.Returns

/-!
# The factor of a wave at a prime is the last light of a hole, all its ticks together

Tom, 2027-01-01: "stitch the next unused older folders on the list", "interferences".

**What the tree had**, used by name. What is seen last of a body that falls into a Kerr hole fades and turns as `e^(−(κ + iΩ)u)` (`RH.LateHorizon.last_light`, 31 December), and light from distances that fall by one factor each time arrives in even ticks (`even_ticks`). The density of a prime is the strength of the sum of all its returns, each smaller by `p^(−σ)`
and turned by the angle of Frobenius (`RH.InterferenceStitch.density_is_fringes`, 1 January). Every ratio `Ω/κ` is that of some hole (`RH.HoleComplexTime.every_point`).

* `fade κ Ω u = e^(−(κ + iΩ)u)`. **`tick_is_return`**: after the time `σ log p/κ` the last light is one return: smaller by `p^(−σ)`, turned by `Ω σ log p/κ`.
* **`factor_is_last_light`**: for every table of eigenvalues, every prime `p` and every `σ > 0` there is a Kerr hole with this. Light from a body at the distances `ε p^(−σn)` arrives in ticks that tend to `T = σ log p/κ`; and the density of `p` at the photon's angle, the local factor times `1 − p^(−2σ)`, is `1 − p^(−2σ)` times the strength of `∑ fade(nT)`.

**What it teaches.** The local factor of a wave is an interference pattern that a hole makes: its last light, tick on tick, with Frobenius for the turn of the horizon.

**Triviality check.** The hole is chosen to fit: `Ω/κ` takes every positive value. The content is that one number of a Kerr hole carries both the size `p^(−σ)` and the turn, and that the ticks are those of a body that falls.

**What it is not.** One hole for all the primes: in four dimensions a hole has one turn (`RH.LightVortex.prime_spacetime` has many, in more dimensions). That an observer adds the ticks: the sum is of amplitudes at times `nT`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightStitch

open Real Filter Topology RH.KerrComplexTime RH.QueensKerr RH.LateHorizon RH.InterferenceStitch RH.DensityFunctional
open RH.Hammer.WeilCohnElkies (poissonK)

/-- How the last light fades and turns. -/
def fade (κ Ω u : ℝ) : ℂ := Complex.exp (-(((κ : ℂ) + Complex.I * Ω) * u))

/-- It is a clock. -/
theorem fade_pow (κ Ω u : ℝ) (n : ℕ) : fade κ Ω u ^ n = fade κ Ω (n * u) := by
  rw [fade, fade, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- **One tick of the last light is one return of the prime.** -/
theorem tick_is_return {κ : ℝ} (hκ : κ ≠ 0) (Ω σ : ℝ) {p : ℕ} (hp : p.Prime) :
    fade κ Ω (σ * log p / κ) = ret ((p : ℝ) ^ (-σ)) (-(Ω * (σ * log p / κ))) := by
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [ret, rpow_def_of_pos h0, Complex.ofReal_exp, ← Complex.exp_add, fade]
  congr 1
  have e : (κ : ℂ) * ((σ * log p / κ : ℝ) : ℂ) = ((σ * log p : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]; congr 1; field_simp
  rw [add_mul, e]; push_cast; ring

/-- **The factor of a wave at a prime is the last light of a hole.** -/
theorem factor_is_last_light (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M a : ℝ, 0 < a ∧ a < M ∧
      (∀ {ε v₀ : ℝ}, 0 < ε → ∀ {v : ℕ → ℝ}, Tendsto v atTop (𝓝 v₀) →
        Tendsto (fun n => arrival M a (v (n + 1)) (rp M a + ε * ((p : ℝ) ^ (-σ)) ^ (n + 1)) - arrival M a (v n) (rp M a + ε * ((p : ℝ) ^ (-σ)) ^ n)) atTop (𝓝 (σ * log p / kp M a))) ∧
      density lam σ p 0 = (1 - ((p : ℝ) ^ (-σ)) ^ 2) * ‖∑' n : ℕ, fade (kp M a) (omp M a) (n * (σ * log p / kp M a))‖ ^ 2 := by
  have hl : 0 < σ * log p := mul_pos hσ (log_pos (by exact_mod_cast hp.one_lt))
  have hθ : 0 < angle lam p + 2 * π := add_pos_of_nonneg_of_pos (arccos_nonneg _) two_pi_pos
  obtain ⟨M, a, ha, hM, hy⟩ := RH.HoleComplexTime.every_point (y := (angle lam p + 2 * π) / (σ * log p)) (div_pos hθ hl)
  have hk := kp_pos ha.le hM
  obtain ⟨r0, r1⟩ := radius_mem hp hσ
  have turn : omp M a * (σ * log p / kp M a) = angle lam p + 2 * π := by
    have : omp M a * (σ * log p / kp M a) = omp M a / kp M a * (σ * log p) := by ring
    rw [this, hy, div_mul_cancel₀ _ hl.ne']
  refine ⟨M, a, ha, hM, fun hε v hv => ?_, ?_⟩
  · have h := even_ticks ha.le hM hε r0 r1 hv
    have e : 1 / kp M a * log (1 / (p : ℝ) ^ (-σ)) = σ * log p / kp M a := by
      rw [one_div ((p : ℝ) ^ (-σ)), log_inv, log_rpow (by exact_mod_cast hp.pos)]; ring
    rwa [e] at h
  · have e : ∑' n : ℕ, fade (kp M a) (omp M a) (n * (σ * log p / kp M a)) = allReturns ((p : ℝ) ^ (-σ)) (-(angle lam p + 2 * π)) := by
      simp only [← fade_pow, tick_is_return hk.ne' (omp M a) σ hp, turn]; rfl
    rw [e, ← kernel_is_fringes r0.le r1, density_zero]
    unfold poissonK
    rw [cos_neg, cos_add_two_pi]

end RH.LightStitch
