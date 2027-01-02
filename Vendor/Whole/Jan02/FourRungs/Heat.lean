import Vendor.Whole.Dec31.LateHorizon.LateHorizon
import Vendor.Whole.Jan01.InterferenceStitch.Returns
import Vendor.Whole.Jan01.Pauli.Exclusion
import Vendor.Whole.Jan01.Pauli.Hole
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov

/-!
# The two kinds of heat are the bright and the dark place of one pattern, and a hole shows both

Tom, 2027-01-02: "chase all the possible ways we really are just seeing wave interferences for the physics".

**What the tree had**, used by name. The sum over every number of returns has a brightest place, where they are in step, and a darkest, half a turn away (`RH.InterferenceStitch.bright`, `dark`, join 873), and a prime's density is that pattern (`density_is_fringes`).
Identical particles are of two kinds, by what an exchange does (`RH.Pauli.Same`, `Anti`, `two_kinds`). A Kerr hole gives off massless quanta of spin 0 by Planck's law (`RH.GravityLaw.Bogoliubov.hawking_metric`) and of spin ½ by Fermi's (`RH.Pauli.hole_spin_half`). None of them used another.

A return that shrinks by `e^(−x)`, `x` the energy over the temperature:

* **`bright_is_bose`**: at the bright place the pattern is `1 + 2/(eˣ − 1)`, one and twice Planck's number. **`dark_is_fermi`**: at the dark place it is `1 − 2/(eˣ + 1)`, one less twice Fermi's. `heat_balance`: their product is 1.
* **`hole_bright_and_dark`**: so for every Kerr hole and every frequency the spin-0 quanta it gives off and the spin-½ ones are read at the two ends of one pattern.
* **`hole_reads_prime`**: where the energy over the temperature is `σ log p` the two are the largest and the smallest value of the density of the prime `p`, for every table of eigenvalues.
* **`same_is_bright`**, **`anti_is_dark`**: for two identical particles the two ways are "as they are" and "exchanged". Of the first kind they are in step at every place, four times one strength; of the second they cancel at every place. So the sign of the exchange is the place in the pattern.

**What it teaches.** Planck's law and Fermi's law are one sum over returns, in step and half a turn out of step. The half turn is the sign of the exchange.

**Triviality check.** `(1 + r)/(1 − r) = coth(x/2)` and its inverse, at `r = e^(−x)`. What is joined is the hole, the prime and the exchange, each by its own theorem.

**What it is not.** That a quantum goes round the hole: the returns are in imaginary time. Nothing of angles between the two places, which would belong to neither kind (`RH.Pauli.two_kinds`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open Real Filter Topology RH.GravityLaw RH.InterferenceStitch RH.DensityFunctional
open RH.Hammer.WeilCohnElkies (poissonK)
open RH.RadiationEntropy (fermi)
open scoped ContDiff

/-- **The bright place is Planck's law.** -/
theorem bright_is_bose {x : ℝ} (hx : 0 < x) : poissonK (exp (-x)) 0 = 1 + 2 * (1 / (exp x - 1)) := by
  have h1 : 1 < exp x := one_lt_exp_iff.2 hx
  have h2 : exp x - 1 ≠ 0 := (sub_pos.2 h1).ne'
  have h0 := (exp_pos x).ne'
  rw [bright (by rw [exp_lt_one_iff]; linarith), exp_neg]
  have h3 : 1 - (exp x)⁻¹ ≠ 0 := (sub_pos.2 (inv_lt_one_of_one_lt₀ h1)).ne'
  field_simp; ring

/-- **The dark place is Fermi's law.** -/
theorem dark_is_fermi (x : ℝ) : poissonK (exp (-x)) π = 1 - 2 * fermi x := by
  have h0 := exp_pos x
  rw [dark (exp_pos _).le, exp_neg, fermi]
  field_simp; ring

/-- **The two kinds of heat balance**: their product is 1. -/
theorem heat_balance {x : ℝ} (hx : 0 < x) : (1 + 2 * (1 / (exp x - 1))) * (1 - 2 * fermi x) = 1 := by
  have h2 : exp x - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 hx)).ne'
  have h0 := exp_pos x
  rw [fermi]; field_simp; ring

section Hole

variable {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {Ω κ : ℝ} {p : Coord 4} (hr : p 1 = RH.KerrComplexTime.rp M a) (hs : sin (p 2) ≠ 0)
  (hd : Horizon.IsHorizonData M a Ω κ p) {om m : ℝ} (hp : 0 < om - m * Ω) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0)
include ha h hr hs hd hp hφ hc h0

/-- **A hole shows both ends of one pattern**: one and twice the spin-0 quanta it gives off is the bright place, one less twice the spin-½ ones the dark place. -/
theorem hole_bright_and_dark : 0 < (om - m * Ω) / (κ / (2 * π)) ∧
    Tendsto (fun δ => 1 + 2 * Bogoliubov.occupation (Bogoliubov.toU κ (Bogoliubov.packet φ (om - m * Ω) δ))) (𝓝[>] 0) (𝓝 ((poissonK (exp (-((om - m * Ω) / (κ / (2 * π))))) 0 : ℝ) : ℂ)) ∧
    Tendsto (fun δ => 1 - 2 * RH.Pauli.spinHalfNumber κ (Bogoliubov.packet φ (om - m * Ω) δ)) (𝓝[>] 0) (𝓝 (poissonK (exp (-((om - m * Ω) / (κ / (2 * π))))) π)) := by
  have hκ : 0 < κ := by
    obtain ⟨-, e⟩ := (Horizon.horizon_data_iff (ha.trans_lt h) (by nlinarith) hr hs _ _).1 hd
    rw [e]; exact RH.LateHorizon.kp_pos ha h
  have hx : 0 < (om - m * Ω) / (κ / (2 * π)) := div_pos hp (div_pos hκ two_pi_pos)
  refine ⟨hx, ?_, ?_⟩
  · rw [bright_is_bose hx]
    have := ((Bogoliubov.hawking_metric ha h hr hs hd hp hφ hc h0).const_mul 2).const_add 1
    simpa using this
  · rw [dark_is_fermi, fermi]
    exact ((RH.Pauli.hole_spin_half ha h hr hs hd om m hφ hc h0).const_mul 2).const_sub 1

/-- **Where the energy over the temperature is `σ log p` the hole reads the prime `p`**: the two kinds of quanta give the largest and the smallest value of its density. -/
theorem hole_reads_prime (lam : ℕ → ℂ) {ℓ : ℕ} (hℓ : ℓ.Prime) {σ : ℝ} (hσ : 0 < σ) (hx : (om - m * Ω) / (κ / (2 * π)) = σ * log ℓ) :
    Tendsto (fun δ => 1 + 2 * Bogoliubov.occupation (Bogoliubov.toU κ (Bogoliubov.packet φ (om - m * Ω) δ))) (𝓝[>] 0) (𝓝 ((density lam σ ℓ (angle lam ℓ) : ℝ) : ℂ)) ∧
    Tendsto (fun δ => 1 - 2 * RH.Pauli.spinHalfNumber κ (Bogoliubov.packet φ (om - m * Ω) δ)) (𝓝[>] 0) (𝓝 (density lam σ ℓ (angle lam ℓ + π))) ∧
    ∀ θ, density lam σ ℓ (angle lam ℓ + π) ≤ density lam σ ℓ θ ∧ density lam σ ℓ θ ≤ density lam σ ℓ (angle lam ℓ) := by
  obtain ⟨-, h1, h2⟩ := hole_bright_and_dark ha h hr hs hd hp hφ hc h0
  have e : exp (-((om - m * Ω) / (κ / (2 * π)))) = (ℓ : ℝ) ^ (-σ) := by
    rw [hx, rpow_def_of_pos (by exact_mod_cast hℓ.pos)]; congr 1; ring
  obtain ⟨r0, r1⟩ := radius_mem hℓ hσ
  have d : ∀ θ, density lam σ ℓ θ = poissonK ((ℓ : ℝ) ^ (-σ)) (θ - angle lam ℓ) := fun θ => by
    rw [density_is_fringes lam hℓ hσ, kernel_is_fringes r0.le r1]
  rw [e] at h1 h2
  simp only [d, sub_self, add_sub_cancel_left]
  exact ⟨h1, h2, fun θ => between r0.le r1 _⟩

end Hole

section Exchange

variable {X : Type*} {n : ℕ} {Ψ : (Fin n → X) → ℂ}

/-- **Of the first kind the two ways are in step everywhere.** -/
theorem same_is_bright (h : RH.Pauli.Same Ψ) (i j : Fin n) (x : Fin n → X) : ‖Ψ x + Ψ (x ∘ Equiv.swap i j)‖ ^ 2 = 4 * ‖Ψ x‖ ^ 2 := by
  rw [h, ← two_mul, norm_mul, mul_pow]; norm_num

/-- **Of the second kind the two ways cancel everywhere.** -/
theorem anti_is_dark (h : RH.Pauli.Anti Ψ) {i j : Fin n} (hij : i ≠ j) (x : Fin n → X) : ‖Ψ x + Ψ (x ∘ Equiv.swap i j)‖ ^ 2 = 0 := by
  rw [h, Equiv.Perm.sign_swap hij]; simp

end Exchange

end RH.FourRungs

#print axioms RH.FourRungs.bright_is_bose
#print axioms RH.FourRungs.dark_is_fermi
#print axioms RH.FourRungs.heat_balance
#print axioms RH.FourRungs.hole_bright_and_dark
#print axioms RH.FourRungs.hole_reads_prime
#print axioms RH.FourRungs.same_is_bright
#print axioms RH.FourRungs.anti_is_dark
