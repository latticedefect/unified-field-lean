import Vendor.Whole.Dec25.RootIILimit.GibbsLattice
import Vendor.Whole.Dec24.GravityLaw.AdsHole.Action
import Vendor.Whole.Nov08.FlipTemperature

/-!
# One pair of equations for the lattice's thermal states and for the hole

`ThermalPair D β E S W`: on a set of parameters, `S = β E + W` and `dW = −E dβ`.

* `ThermalPair.dE`: then `dS = β dE` wherever `E` is differentiable.
* **`lattice_pair`**: the thermal probabilities of the lattice, with the rate `ρ` in front of the Hamiltonian: `β` the inverse temperature, `E = ρ Q`, `S` the entropy of the flips,
  `W = log thermZ`.
* **`hole_pair`**: the anti-de Sitter hole, along the radius of its horizon: `β` the period of the horizon, `E = M`, `S = A/4G`, `W = −I`, `I` the Einstein action.
  `hole_dM`: `dS = β dM`, from the pair.
* **`hole_not_thermal`**: the two equations are the same and the two bodies are not. In dimension `n + 3 ≥ 4` the mass of the family of holes is not the heat of any list of levels
  (`Levels`, two of them different) at the inverse temperature of the horizon, whatever the rate and the zero of the energy: for small holes the mass grows with the period. `hole_not_lattice`: so not that of the lattice.
* **`flip_temperature_le`**, `flip_temperature_dQ`: at the period `β = beta κ` of `FlipTemperature.lean` the bound and `dQ = T dS` have `T = temp κ`, the flip rate (`flipRate_eq_temp`).
  **This is a definition matched, not a derivation**: any number `T > 0` is `temp κ` for `κ = 2πT`. `period_eq_beta`: the period of the hole's horizon is `beta κ` for `κ = f'(r₊)/2`.

**Triviality.** The pair has two unknown functions and is satisfied by every Legendre pair: it says that `W` is the Legendre transform of `S`, nothing about what the levels are. For the
hole it is the tree's `entropy_of_action` and `hasDerivAt_actionLimit`, rewritten; no counting of states of the hole is made. `hole_not_thermal` is what the common equations do not give.

Used by name: `entropy_of_action`, `hasDerivAt_actionLimit`, `period_eq`, `energy`, `actionLimit`, `omega_pos` (`GravityLaw/AdsHole/Action.lean`), `beta`, `temp`, `flipRate_eq_temp`
(`Nov08/FlipTemperature.lean`), `thermal_dQ`, `free_energy_le` (`GibbsLattice.lean`), `gQ_strictAnti` (`GibbsSum.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit.Gibbs

open scoped Topology

/-- **The two equations**: `S = β E + W` and `dW = −E dβ` along a family with parameters in `D`. -/
structure ThermalPair (D : Set ℝ) (β E S W : ℝ → ℝ) : Prop where
  entropy : ∀ x ∈ D, S x = β x * E x + W x
  energy : ∀ x ∈ D, ∀ b, HasDerivAt β b x → HasDerivAt W (-(E x * b)) x

/-- **`dS = β dE`** from the pair. -/
theorem ThermalPair.dE {D : Set ℝ} {β E S W : ℝ → ℝ} (h : ThermalPair D β E S W) (hD : IsOpen D) {x b e : ℝ} (hx : x ∈ D) (hb : HasDerivAt β b x)
    (hE : HasDerivAt E e x) : HasDerivAt S (β x * e) x := by
  have hev : S =ᶠ[𝓝 x] fun y => β y * E y + W y := by filter_upwards [hD.mem_nhds hx] with y hy using h.entropy y hy
  exact (((hb.mul hE).add (h.energy x hx b hb)).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-! ## 1. The lattice -/

section lattice

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ} (hρ : 0 < ρ)
include hε hρ

/-- **The thermal states of the lattice**, with the rate `ρ`, as a function of the inverse temperature. -/
theorem lattice_pair : ThermalPair (Ioi 0) (fun β => β) (fun β => ρ * thermQ T n ε (ρ * β)) (fun β => thermS T n ε (ρ * β))
    (fun β => Real.log (thermZ T n ε (ρ * β))) where
  entropy β hβ := by rw [(thermal_dQ T n hε (mul_pos hρ hβ)).1]; ring
  energy β hβ b hb := by
    obtain rfl : b = 1 := hb.unique (hasDerivAt_id β)
    exact ((thermal_dQ T n hε (mul_pos hρ hβ)).2.1.comp β ((hasDerivAt_id β).const_mul ρ)).congr_deriv (by ring)

/-- At the period `beta κ₀` the bound on the entropy of the flips has the flip rate in the place of the temperature. -/
theorem flip_temperature_le {κ₀ : ℝ} (hκ : 0 < κ₀) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    1 / RH.FlipTemperature.beta κ₀ = RH.FlipTemperature.temp κ₀ ∧
    -(RH.FlipTemperature.temp κ₀ * Real.log (thermZ T n ε (ρ * RH.FlipTemperature.beta κ₀))) ≤
      ρ * enN T n ε q - RH.FlipTemperature.temp κ₀ * flipEntropy T n hε (embN (n + 1) q) := by
  have h1 := RH.FlipTemperature.flipRate_eq_temp κ₀
  have h2 : 0 < RH.FlipTemperature.temp κ₀ := div_pos hκ (by positivity)
  refine ⟨h1, ?_⟩
  have h := free_energy_le T n hε hρ h2 hq
  have e : ρ / RH.FlipTemperature.temp κ₀ = ρ * RH.FlipTemperature.beta κ₀ := by rw [← h1, div_div_eq_mul_div, div_one]
  rwa [e] at h

/-- `dQ = T dS` at the period `beta κ₀`, with `T = temp κ₀` the flip rate. -/
theorem flip_temperature_dQ {κ₀ : ℝ} (hκ : 0 < κ₀) : ∃ Q' S' : ℝ, HasDerivAt (fun β => ρ * thermQ T n ε (ρ * β)) Q' (RH.FlipTemperature.beta κ₀) ∧
    HasDerivAt (fun β => thermS T n ε (ρ * β)) S' (RH.FlipTemperature.beta κ₀) ∧ Q' = RH.FlipTemperature.temp κ₀ * S' ∧ Q' < 0 := by
  have hβ : 0 < RH.FlipTemperature.beta κ₀ := div_pos (by positivity) hκ
  obtain ⟨-, -, d, h1, -, h3⟩ := thermal_dQ T n hε (mul_pos hρ hβ)
  have hQ : HasDerivAt (fun β => ρ * thermQ T n ε (ρ * β)) (ρ * (d * ρ)) (RH.FlipTemperature.beta κ₀) :=
    ((h1.comp _ ((hasDerivAt_id _).const_mul ρ)).const_mul ρ).congr_deriv (by ring)
  refine ⟨_, _, hQ, (lattice_pair T n hε hρ).dE isOpen_Ioi hβ (hasDerivAt_id _) hQ, ?_, ?_⟩
  · rw [← RH.FlipTemperature.flipRate_eq_temp]; field_simp
  · have := mul_pos hρ hρ
    nlinarith

end lattice

/-! ## 2. The hole -/

section hole

open RH.GravityLaw.AdsHole

variable (n : ℕ) {L G : ℝ} (hL : 0 < L) (hG : 0 < G)
include hL hG

/-- **The anti-de Sitter hole**: the period of the horizon, the mass, a quarter of the area and minus the Einstein action satisfy the same two equations. -/
theorem hole_pair : ThermalPair (Ioi 0) (period n L) (energy n L G) (fun r => omega n * r ^ (n + 1) / (4 * G)) (fun r => -actionLimit n L G r) where
  entropy r hr := by rw [← entropy_of_action hL hr hG]; ring
  energy r hr _ hb := (hasDerivAt_actionLimit hL hr hG hb).neg

theorem period_differentiable {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ (period n L) r := by
  have hd : (n : ℝ) * L ^ 2 + (n + 2) * r ^ 2 ≠ 0 := by positivity
  have h : DifferentiableAt ℝ (fun r => 4 * Real.pi * L ^ 2 * r / (n * L ^ 2 + (n + 2) * r ^ 2)) r :=
    (by fun_prop : DifferentiableAt ℝ (fun r => 4 * Real.pi * L ^ 2 * r) r).div (by fun_prop) hd
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs using period_eq hL hs

theorem energy_differentiable (r : ℝ) : DifferentiableAt ℝ (energy n L G) r := by
  have : energy n L G = fun r => omega n * (n + 1) * (r ^ n * (1 + r ^ 2 / L ^ 2)) / (16 * Real.pi * G) := rfl
  rw [this]; fun_prop

/-- **`dM = T d(A/4G)`** along the family of holes, from the pair. -/
theorem hole_dM {r : ℝ} (hr : 0 < r) : HasDerivAt (fun r => omega n * r ^ (n + 1) / (4 * G)) (period n L r * deriv (energy n L G) r) r :=
  (hole_pair n hL hG).dE isOpen_Ioi hr (period_differentiable n hL hG hr).hasDerivAt (energy_differentiable n hL hG r).hasDerivAt

omit hG in
/-- The period of the horizon is `beta κ` at the surface gravity `κ = f'(r₊)/2`. -/
theorem period_eq_beta (r : ℝ) : period n L r = RH.FlipTemperature.beta (deriv (lapse n 1 (massOf n 1 L r) L) r / 2) := by
  rw [period, RH.FlipTemperature.beta, div_div_eq_mul_div]; ring

/-- For small holes the mass and the period grow together. -/
theorem small_holes (hn : 1 ≤ n) : period n L (L / 3) < period n L (2 * L / 3) ∧ energy n L G (L / 3) < energy n L G (2 * L / 3) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  constructor
  · rw [period_eq hL (by positivity), period_eq hL (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 < Real.pi * L ^ 5 * (7 * n - 4) := mul_pos (by positivity) (by linarith)
    nlinarith
  · have h1 : massOf n 1 L (L / 3) < massOf n 1 L (2 * L / 3) := by
      unfold massOf
      have h2 : (L / 3) ^ n < (2 * L / 3) ^ n := pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
      have h3 : (L / 3) ^ 2 / L ^ 2 ≤ (2 * L / 3) ^ 2 / L ^ 2 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
      exact mul_lt_mul h2 (by linarith) (by positivity) (by positivity)
    have h0 := omega_pos n
    unfold energy
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 (by positivity)) (by positivity)

/-- **The hole is not a thermal family of levels**: for `n ≥ 1` no list of levels, rate `ρ > 0` and zero of energy `c` gives the mass of every hole as the heat at the period of its
horizon. -/
theorem hole_not_thermal (hn : 1 ≤ n) {e : ℕ → ℝ} (he : Levels e) (h1 : 0 < e 1) {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ¬ ∀ r, 0 < r → energy n L G r = c + ρ * gQ e (ρ * period n L r) := fun h => by
  obtain ⟨h2, h3⟩ := small_holes n hL hG hn
  have hp : 0 < period n L (L / 3) := by rw [period_eq hL (by positivity)]; have := Real.pi_pos; positivity
  rw [h _ (by positivity), h _ (by positivity)] at h3
  have h4 := gQ_strictAnti he h1 (show _ ∈ Ioi (0 : ℝ) from mul_pos hρ hp) (show _ ∈ Ioi (0 : ℝ) from mul_pos hρ (hp.trans h2)) (mul_lt_mul_of_pos_left h2 hρ)
  nlinarith

theorem hole_not_lattice (hn : 1 ≤ n) {κ : Type*} (T : WaveSystem κ) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ¬ ∀ r, 0 < r → energy n L G r = c + ρ * thermQ T m ε (ρ * period n L r) :=
  hole_not_thermal n hL hG hn (levels_lattice T m hε) (gapN_pos T m hε) hρ c

end hole

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.ThermalPair.dE
#print axioms RH.GravityLaw.RootIILimit.lattice_pair
#print axioms RH.GravityLaw.RootIILimit.flip_temperature_le
#print axioms RH.GravityLaw.RootIILimit.flip_temperature_dQ
#print axioms RH.GravityLaw.RootIILimit.hole_pair
#print axioms RH.GravityLaw.RootIILimit.hole_dM
#print axioms RH.GravityLaw.RootIILimit.period_eq_beta
#print axioms RH.GravityLaw.RootIILimit.hole_not_thermal
#print axioms RH.GravityLaw.RootIILimit.hole_not_lattice
