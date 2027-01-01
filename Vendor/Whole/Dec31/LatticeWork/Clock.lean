import Vendor.Whole.Dec31.LatticeWork.Wires
import Vendor.Whole.Dec24.GravityLaw.HoleLattice
import Vendor.Whole.Dec24.GravityLaw.CoverClock
import Vendor.Whole.Nov01.BCPartition

/-!
# One clock: the crystal's step, gravity's light cone, the primon gas and the work

Tom, 2026-12-31: "the time crystal light cone is aligned with gravity though", "and also the primoon gas", "Prove it".

**What the tree had**, used by name. In the time `log p` the light cones of the Gowdy metric narrow by `p` and the coupling falls by `p²` (`RH.GravityLaw.HoleLattice.cone_touch`, `coupling_touch`). A cover of degree `n` is a Gowdy solution and lives `log n` later
(`RH.GravityLaw.HoleLattice.deg_isGowdySolution`). The primon gas has a state of energy `log n` for each `n`, its partition function is `bcZ`, which is `ζ` (`RH.BostConnes.bcZ_eq_zeta`). The work of the evolution: `gowdy_second_law` (joins 670, 671).

* `speed τ = e^{−τ}`: the speed of light in the Gowdy metric. `coupling_is_speed_sq`: the lattice's coupling is `(speed τ/(ħZ))²`.
* `cone_step`: in the time `log n` every light cone narrows by `n`. **`gas_weight_is_cone`**: the weight of the state `n` of the primon gas at the inverse temperature `β` is the narrowing of the cone in the time of its energy, to the power `β`.
  **`gas_is_cone`**: so the sum over `n` of the narrowings to the power `β` is the gas's partition function, `ζ(β)`, and it converges exactly for `β > 1`.
* **`work_follows_cone`**: between any two times the mean work of a thermal start has the sign of the change of the speed of light: the lattice gives up energy exactly when the cone is closing.
* **`one_clock`**: for every `n ≥ 1`, one and the same step `log n` carries every Gowdy solution to one, narrows every cone by `n`, is the energy of the gas's state `n`, divides the coupling by `n²`, and lets work only out.

**What it teaches.** The crystal, gravity and the gas keep one clock. The energy of a state of the primon gas is the time in which gravity's cone closes by that number, and `ζ` adds up the ways in which it can close. The direction of this clock is the one in which the lattice gives up energy.

**Triviality check.** `cone_step` is `e^{−log n} = 1/n`, and `gas_weight_is_cone` is that raised to a power. `work_follows_cone` has the content of `gowdy_second_law` and its companion, and uses that the coupling is a square of the speed only as a reading. New is the one statement.

**What it is not.** That the heat of the gas is the heat of the lattice: they have the clock in common, and are two systems. The step carries a solution to a cover of it, on a circle `n` times as long, not to itself (for the quantum lattice: the same evolution with `n` times Planck's constant, `RH.GravityLaw.CoverPlanck.flow_degree`). Nothing here is special to a prime, except that every step is a sum of
theirs, in one way (`closed_orbit_periods_independent`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.LatticeWork

open Set Filter RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.RootIILimit.Gibbs
open RH.GravityLaw.CircleBox (circleZ)
open RH.GravityLaw.HoleLattice (degP degQ deg_isGowdySolution)
open RH.BostConnes (bcWeight bcZ bcWeight_eq bcZ_summable_iff bcZ_eq_zeta)

/-! ## 1. The cone and the gas -/

/-- The speed of light along the circle in the Gowdy metric, `dθ/dτ = e^{−τ}`. -/
def speed (τ : ℝ) : ℝ := Real.exp (-τ)

theorem speed_step {N : ℝ} (hN : 0 < N) (τ : ℝ) : speed (τ + Real.log N) = speed τ / N := by
  rw [speed, speed, neg_add, Real.exp_add, Real.exp_neg (Real.log N), Real.exp_log hN, div_eq_mul_inv]

/-- **The coupling of the lattice is the square of the speed of light**, over `(ħZ)²`. -/
theorem coupling_is_speed_sq {Z : ℝ → ℕ → ℝ} {ħ : ℝ} {n : ℕ} (hn : 0 < ħ * Z ħ n) (τ : ℝ) : eps (gRen Z ħ) n τ = (speed τ / (ħ * Z ħ n)) ^ 2 := by
  rw [gRen_eps n hn.le, speed, div_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- In the time `log N` every light cone narrows by `N`. -/
theorem cone_step {N : ℝ} (hN : 0 < N) (τ σ : ℝ) : GowdyField.cone (τ + Real.log N) (σ + Real.log N) = GowdyField.cone τ σ / N := by
  have h : ∀ x, Real.exp (-(x + Real.log N)) = Real.exp (-x) / N := speed_step hN
  rw [GowdyField.cone, GowdyField.cone, h, h, ← sub_div, abs_div, abs_of_pos hN]

theorem cone_ne_zero {τ σ : ℝ} (h : τ ≠ σ) : GowdyField.cone τ σ ≠ 0 := by
  rw [GowdyField.cone, abs_ne_zero, sub_ne_zero]
  exact fun e => h (neg_injective (Real.exp_injective e))

/-- **The weight of a state of the primon gas is the narrowing of gravity's light cone** in the time of its energy, to the power `β`. -/
theorem gas_weight_is_cone (β : ℝ) (m : ℕ) {τ σ : ℝ} (h : τ ≠ σ) :
    (GowdyField.cone (τ + Real.log ((m : ℝ) + 1)) (σ + Real.log ((m : ℝ) + 1)) / GowdyField.cone τ σ) ^ β = bcWeight β m := by
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [cone_step hN, div_div_cancel_left' (cone_ne_zero h), bcWeight_eq, Real.inv_rpow hN.le, one_div]

/-- **The partition function of the primon gas adds up the narrowings of the cone**: the sum converges exactly for `β > 1`, and is `ζ(β)` there. -/
theorem gas_is_cone (β : ℝ) {τ σ : ℝ} (h : τ ≠ σ) :
    (Summable (fun m : ℕ => (GowdyField.cone (τ + Real.log ((m : ℝ) + 1)) (σ + Real.log ((m : ℝ) + 1)) / GowdyField.cone τ σ) ^ β) ↔ 1 < β) ∧
    (1 < β → (((∑' m : ℕ, (GowdyField.cone (τ + Real.log ((m : ℝ) + 1)) (σ + Real.log ((m : ℝ) + 1)) / GowdyField.cone τ σ) ^ β : ℝ)) : ℂ) = riemannZeta (β : ℂ)) := by
  simp only [gas_weight_is_cone β _ h]
  exact ⟨bcZ_summable_iff β, fun hβ => bcZ_eq_zeta hβ⟩

/-! ## 2. The work -/

variable {κ : Type*} (T : WaveSystem κ) {n : ℕ} {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)

/-- `W` is the mean work of the evolution from `σ` to `τ`, rate included, on levels of the time `σ` thermal at the temperature `ϑ`. -/
def IsMeanWork (L : ℝ) (Z : ℝ → ℕ → ℝ) (ħ : ℝ) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (σ τ ϑ W : ℝ) : Prop :=
  HasSum (fun p : ℕ × ℕ => thermW T n (eps (gRen Z ħ) n σ) (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) / ϑ) p.1 * jump T (eps_nonneg (gRen Z ħ) n σ) (eps_nonneg (gRen Z ħ) n τ) (V τ σ) p.1 p.2 *
    (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * lamN T (n + 1) p.2 (eps (gRen Z ħ) n τ) - ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * lamN T (n + 1) p.1 (eps (gRen Z ħ) n σ))) W

include hn hL hV

/-- **The work follows the light cone.** Between any two times the mean work of a thermal start exists and has the sign of the change of the speed of light: not positive when the cone closes, not negative when it opens. -/
theorem work_follows_cone (σ τ : ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) : ∃ W : ℝ, IsMeanWork T L Z ħ V σ τ ϑ W ∧ (speed τ ≤ speed σ → W ≤ 0) ∧ (speed σ ≤ speed τ → 0 ≤ W) := by
  have key : ∀ a b : ℝ, speed a ≤ speed b → b ≤ a := fun a b h => by
    have := Real.exp_le_exp.1 h; linarith
  rcases le_total σ τ with h | h
  · obtain ⟨W, w1, -, -, w4⟩ := gowdy_second_law T hn hL hV h hϑ
    refine ⟨W, w1, fun _ => w4, fun h' => ?_⟩
    obtain rfl : σ = τ := le_antisymm h (key _ _ h')
    obtain ⟨W', w1', -, w3', -⟩ := gowdy_second_law_back T hn hL hV (le_refl σ) hϑ
    rwa [← (show HasSum _ W' from w1').unique w1]
  · obtain ⟨W, w1, -, w3, -⟩ := gowdy_second_law_back T hn hL hV h hϑ
    refine ⟨W, w1, fun h' => ?_, fun _ => w3⟩
    obtain rfl : τ = σ := le_antisymm h (key _ _ h')
    obtain ⟨W', w1', -, -, w4'⟩ := gowdy_second_law T hn hL hV (le_refl τ) hϑ
    rwa [← (show HasSum _ W' from w1').unique w1]

/-! ## 3. One clock -/

/-- **One clock.** For every whole number `N ≥ 1` the one step of time `log N`
* carries every Gowdy solution to a Gowdy solution, its cover of degree `N`, which is the same fields read that much later;
* narrows every light cone of gravity by `N`;
* is the energy of the state `N` of the primon gas, whose weight is that narrowing to the power `β`;
* divides the coupling of the lattice, the square of the speed of light, by `N²`;
* and lets work only out of the lattice, at most `1 − 1/N²` of its mean energy. -/
theorem one_clock {N : ℕ} (hN : 0 < N) :
    (∀ {P Q : Coord 2 → ℝ} {T0 ℓ : ℝ}, Gowdy.IsGowdySolution P Q T0 ℓ → Gowdy.IsGowdySolution (degP P N 1) (degQ Q N 1 0) (T0 - Real.log N) (N * ℓ)) ∧
    (∀ τ σ, GowdyField.cone (τ + Real.log N) (σ + Real.log N) = GowdyField.cone τ σ / N) ∧
    (∀ β τ σ, τ ≠ σ → (GowdyField.cone (τ + Real.log N) (σ + Real.log N) / GowdyField.cone τ σ) ^ β = Real.exp (-β * Real.log N)) ∧
    (∀ τ, eps (gRen Z ħ) n (τ + Real.log N) = eps (gRen Z ħ) n τ / (N : ℝ) ^ 2) ∧
    (∀ σ {ϑ : ℝ}, 0 < ϑ → ∃ W : ℝ, IsMeanWork T L Z ħ V σ (σ + Real.log N) ϑ W ∧ W ≤ 0 ∧
      -((1 - 1 / (N : ℝ) ^ 2) * (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * thermE T n (eps (gRen Z ħ) n σ) (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) / ϑ))) ≤ W) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  refine ⟨fun {P Q T0 ℓ} h => ?_, cone_step hN0, fun β τ σ h => ?_, fun τ => ?_, fun σ ϑ hϑ => ?_⟩
  · have := deg_isGowdySolution h hN one_pos 0
    simpa using this
  · rw [cone_step hN0, div_div_cancel_left' (cone_ne_zero h), Real.inv_rpow hN0.le, Real.rpow_def_of_pos hN0, ← Real.exp_neg]
    congr 1; ring
  · rw [coupling_is_speed_sq hn, coupling_is_speed_sq hn, speed_step hN0]
    field_simp
  · obtain ⟨W, w1, -, w3, w4⟩ := gowdy_second_law T hn hL hV (σ := σ) (τ := σ + Real.log N) (by linarith [Real.log_nonneg hN1]) hϑ
    refine ⟨W, w1, w4, ?_⟩
    have e : Real.exp (-2 * (σ + Real.log N - σ)) = 1 / (N : ℝ) ^ 2 := by
      rw [show -2 * (σ + Real.log N - σ) = -(2 * Real.log N) by ring, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hN0, one_div, _root_.sq]
    rwa [e] at w3

end RH.LatticeWork

#print axioms RH.LatticeWork.coupling_is_speed_sq
#print axioms RH.LatticeWork.gas_weight_is_cone
#print axioms RH.LatticeWork.gas_is_cone
#print axioms RH.LatticeWork.work_follows_cone
#print axioms RH.LatticeWork.one_clock
