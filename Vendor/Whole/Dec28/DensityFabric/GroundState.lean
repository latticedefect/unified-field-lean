import Vendor.Whole.Dec28.DensityFabric.GibbsDensity

/-!
# The ground state of all the primes together is at the critical line

Tom, 2026-12-28: "prove the ground state on the critical line".

**The ground state.** Each prime's density is the unique minimiser of its grand functional, with minimum `2π log(1 − p^{−2σ})`
(`density_minimizes`). The ground-state energy of all the primes together at `σ` is the sum of these minima,
`2π totalGround σ`, `totalGround σ = Σ_p log(1 − p^{−2σ})`. Here `σ` is the variable of the wave's `L`-function in its analytic
normalisation, `L(ψ, σ) = Σ b_n n^{−σ}` (`wave_functional`), whose critical line is `σ = ½`.

* `groundEnergy σ p = log(1 − (p^{−σ})²)`; **`groundEnergy_eq_min`**: `2π groundEnergy σ p` is the minimum of the prime's functional
  for `σ > 0`, for every wave.
* **`summable_groundEnergy_iff`**: for `σ > 0` the ground-state energies of the primes are summable exactly when `σ > ½`
  (Euler: `Σ_p 1/p` diverges, `Nat.Primes.summable_rpow`). Left of the critical line the system of all the primes has no finite
  ground state.
* **`totalGround_strictMonoOn`**: on `σ > ½` the total ground-state energy increases strictly with `σ`.
* **`totalGround_tendsto_atBot`**: it tends to `−∞` as `σ → ½⁺`.
* **`exp_totalGround`**: `e^{totalGround σ} = 1/ζ(2σ)`: the total ground-state energy is `−log ζ(2σ)` (with `minima_hasProd`).
* **`ground_state_at_critical_line`**: the four together, for the densities of any wave: the sum of the minima is
  `2π totalGround σ` for `σ > ½`, not summable for `0 < σ ≤ ½`, strictly increasing on `σ > ½`, and unbounded below as `σ → ½⁺`.
  The ground state, the lowest energy the system of all the primes reaches, is at the critical line and nowhere else.

**What it teaches.** The minimum principle of each prime, added over all the primes, puts the ground state of the whole system on
the critical line `σ = ½` of the wave's `L`-function: right of it the total minimum is finite and rises with `σ`; at it the total
falls to `−∞`; left of it there is no total. The cause is Euler's divergence of `Σ_p 1/p`, the pole of `ζ(2σ)` at `σ = ½`, which is
the same pole that adds one to the rank in the product of the densities (`curve_density_product`). In Hartnoll and Yang's variable
`s = σ + ½` this is `s = 1`, where the photon's gas condenses (`RH.ChemicalPotential.photon_condenses`).

**Triviality check, and what it does not say.** The ground-state energy is the same for every wave: the minima `log(1 − p^{−2σ})`
do not depend on the Satake angles. So the statement locates the ground state of the density functional, built from `ζ(2σ)`; it
says nothing about where a wave's own `L`-function vanishes, which is the Riemann hypothesis for that wave. The content is
`summable_groundEnergy_iff` (both directions, from `−2y ≤ log(1 − y) ≤ −y` and Euler's theorem), the strict monotonicity, the
divergence at `½` (a finite set of primes already pushes the sum below any level), and the identification with `−log ζ(2σ)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Filter Topology Set
open RH.DensityFunctional (density angle)

/-! ## 1. The ground-state energy of one prime -/

/-- **The ground-state energy of the prime `p` at `σ`**, per unit mass: `log(1 − (p^{−σ})²)`. -/
def groundEnergy (σ : ℝ) (p : Nat.Primes) : ℝ := Real.log (1 - (((p : ℕ) : ℝ) ^ (-σ)) ^ 2)

/-- **The total ground-state energy of all the primes**, per unit mass. -/
def totalGround (σ : ℝ) : ℝ := ∑' p : Nat.Primes, groundEnergy σ p

/-- `2π groundEnergy σ p` is the minimum of the prime's grand functional, for every wave. -/
theorem groundEnergy_eq_min (lam : ℕ → ℂ) {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) :
    grandFunctional (((p : ℕ) : ℝ) ^ (-σ)) (angle lam (p : ℕ)) (density lam σ (p : ℕ)) = 2 * π * groundEnergy σ p :=
  (density_minimizes lam p.2 hσ).1

theorem sq_rpow_neg (p : Nat.Primes) (σ : ℝ) : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 = ((p : ℕ) : ℝ) ^ (-(2 * σ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

theorem y_mem {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) :
    0 < (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ∧ (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 < 1 := by
  obtain ⟨r0, r1⟩ := RH.DensityFunctional.radius_mem p.2 hσ
  exact ⟨by positivity, by nlinarith⟩

theorem groundEnergy_neg {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) : groundEnergy σ p < 0 := by
  obtain ⟨y0, y1⟩ := y_mem hσ p
  exact Real.log_neg (by linarith) (by linarith)

/-- `log(1 − y) ≤ −y`. -/
theorem groundEnergy_le {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) :
    groundEnergy σ p ≤ -((((p : ℕ) : ℝ) ^ (-σ)) ^ 2) := by
  obtain ⟨y0, y1⟩ := y_mem hσ p
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 by linarith)
  unfold groundEnergy
  linarith

/-- `log(1 − y) ≥ −2y` for `y ≤ ½`. -/
theorem groundEnergy_ge {σ : ℝ} (hσ : 0 < σ) (p : Nat.Primes) (hy : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 2) :
    -(2 * (((p : ℕ) : ℝ) ^ (-σ)) ^ 2) ≤ groundEnergy σ p := by
  obtain ⟨y0, y1⟩ := y_mem hσ p
  set y := (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 with hydef
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - y by linarith)
  have hy1 : 1 - y ≠ 0 := by linarith
  have hinv : (1 - y) * (1 - y)⁻¹ = 1 := mul_inv_cancel₀ hy1
  have h2 : -(2 * y) ≤ 1 - (1 - y)⁻¹ := by
    rw [show 1 - (1 - y)⁻¹ = -(y / (1 - y)) by rw [div_eq_mul_inv]; linear_combination (-1 : ℝ) * hinv]
    rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]
    nlinarith
  unfold groundEnergy
  linarith

/-! ## 2. Finite exactly right of the critical line -/

/-- **The ground-state energies are summable exactly when `σ > ½`.** -/
theorem summable_groundEnergy_iff {σ : ℝ} (hσ : 0 < σ) : Summable (groundEnergy σ) ↔ 1 / 2 < σ := by
  have hiff : Summable (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (-σ)) ^ 2) ↔ 1 / 2 < σ := by
    have e : (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (-σ)) ^ 2) = fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 * σ)) :=
      funext fun p => sq_rpow_neg p σ
    rw [e, Nat.Primes.summable_rpow]
    constructor <;> intro h <;> linarith
  rw [← hiff]
  constructor
  · intro hs
    refine Summable.of_nonneg_of_le (fun p => (y_mem hσ p).1.le) (fun p => ?_) hs.neg
    have := groundEnergy_le hσ p
    linarith
  · intro hs
    refine Summable.of_norm_bounded (hs.mul_left 2) fun p => ?_
    rw [Real.norm_eq_abs, abs_of_neg (groundEnergy_neg hσ p)]
    have hσ' : 1 / 2 < σ := hiff.1 hs
    have hy : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 2 := by
      rw [sq_rpow_neg]
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
      have h1 : ((p : ℕ) : ℝ) ^ (-(2 * σ)) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : ((p : ℕ) : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.rpow_neg_one, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have := groundEnergy_ge hσ p hy
    linarith

/-! ## 3. Rising with `σ`, and falling to `−∞` at the critical line -/

theorem groundEnergy_strictMono (p : Nat.Primes) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ < τ) : groundEnergy σ p < groundEnergy τ p := by
  have hτ : 0 < τ := hσ.trans hστ
  obtain ⟨y0, y1⟩ := y_mem hτ p
  obtain ⟨z0, z1⟩ := y_mem hσ p
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have hlt : (((p : ℕ) : ℝ) ^ (-τ)) ^ 2 < (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 := by
    rw [sq_rpow_neg, sq_rpow_neg]
    exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
  unfold groundEnergy
  exact Real.log_lt_log (by linarith) (by linarith)

/-- **The total ground-state energy increases strictly with `σ`** right of the critical line. -/
theorem totalGround_strictMonoOn : StrictMonoOn totalGround (Ioi (1 / 2)) := by
  intro σ hσ τ hτ hστ
  have hσ0 : 0 < σ := by have : (1 : ℝ) / 2 < σ := hσ; linarith
  have hτ0 : 0 < τ := by have : (1 : ℝ) / 2 < τ := hτ; linarith
  have hsσ := (summable_groundEnergy_iff hσ0).2 hσ
  have hsτ := (summable_groundEnergy_iff hτ0).2 hτ
  obtain ⟨p₀⟩ := (inferInstance : Nonempty Nat.Primes)
  exact hsσ.tsum_lt_tsum (fun p => (groundEnergy_strictMono p hσ0 hστ).le) (groundEnergy_strictMono p₀ hσ0 hστ) hsτ

/-- **The total ground-state energy falls to `−∞` at the critical line**: `totalGround σ → −∞` as `σ → ½⁺`. -/
theorem totalGround_tendsto_atBot : Tendsto totalGround (𝓝[>] (1 / 2)) atBot := by
  rw [tendsto_atBot]
  intro M
  -- a finite set of primes whose reciprocals add up past `1 − M`
  have hns : ¬ Summable (fun p : Nat.Primes => (1 / ((p : ℕ) : ℝ))) := Nat.Primes.not_summable_one_div
  obtain ⟨u, hu⟩ : ∃ u : Finset Nat.Primes, 1 - M < ∑ p ∈ u, 1 / ((p : ℕ) : ℝ) := by
    by_contra hcon
    push Not at hcon
    exact hns (summable_of_sum_le (fun p => by positivity) hcon)
  -- the finite sum at `σ = ½` is below `M − 1`
  have hval : ∑ p ∈ u, Real.log (1 - ((p : ℕ) : ℝ) ^ (-(2 * (1 / 2 : ℝ)))) < M - 1 := by
    have hle : ∀ p ∈ u, Real.log (1 - ((p : ℕ) : ℝ) ^ (-(2 * (1 / 2 : ℝ)))) ≤ -(1 / ((p : ℕ) : ℝ)) := fun p _ => by
      have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
      have e : ((p : ℕ) : ℝ) ^ (-(2 * (1 / 2 : ℝ))) = 1 / ((p : ℕ) : ℝ) := by
        rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, one_div]
      rw [e]
      have h0 : 0 < 1 - 1 / ((p : ℕ) : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]; exact hp1
      linarith [Real.log_le_sub_one_of_pos h0]
    have := Finset.sum_le_sum hle
    rw [Finset.sum_neg_distrib] at this
    linarith
  -- the finite sum is continuous in `σ` at `½`
  have hcont : ContinuousAt (fun σ : ℝ => ∑ p ∈ u, Real.log (1 - ((p : ℕ) : ℝ) ^ (-(2 * σ)))) (1 / 2) := by
    refine tendsto_finsetSum u fun p _ => ?_
    have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    have hne : 1 - ((p : ℕ) : ℝ) ^ (-(2 * (1 / 2 : ℝ))) ≠ 0 := by
      rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
      have : ((p : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      linarith
    exact ((continuousAt_const.sub ((Real.continuousAt_const_rpow hp0.ne').comp
      (continuous_const.mul continuous_id).neg.continuousAt))).log hne
  have hev := hcont.eventually (Iio_mem_nhds hval)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with σ hσ hσ'
  have hσ0 : 0 < σ := by have : (1 : ℝ) / 2 < σ := hσ'; linarith
  have hs := (summable_groundEnergy_iff hσ0).2 hσ'
  -- the total is at most the finite sum, the terms being negative
  have hle : totalGround σ ≤ ∑ p ∈ u, groundEnergy σ p := by
    have h := hs.neg.sum_le_tsum u (fun p _ => (neg_pos.2 (groundEnergy_neg hσ0 p)).le)
    rw [tsum_neg] at h
    simp only [Finset.sum_neg_distrib] at h
    unfold totalGround
    linarith
  have e : ∑ p ∈ u, groundEnergy σ p = ∑ p ∈ u, Real.log (1 - ((p : ℕ) : ℝ) ^ (-(2 * σ))) :=
    Finset.sum_congr rfl fun p _ => by unfold groundEnergy; rw [sq_rpow_neg]
  have : (fun σ : ℝ => ∑ p ∈ u, Real.log (1 - ((p : ℕ) : ℝ) ^ (-(2 * σ)))) σ < M - 1 := hσ
  simp only at this
  linarith

/-! ## 4. The total is `−log ζ(2σ)` -/

/-- **The total ground-state energy is `−log ζ(2σ)`**: `e^{totalGround σ} = 1/ζ(2σ)` for `σ > ½`. -/
theorem exp_totalGround (lam : ℕ → ℂ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ((Real.exp (totalGround σ) : ℝ) : ℂ) = (riemannZeta (2 * σ))⁻¹ := by
  have hσ0 : 0 < σ := by linarith
  have hs := (summable_groundEnergy_iff hσ0).2 hσ
  have h1 : HasProd (fun p : Nat.Primes => ((Real.exp (groundEnergy σ p) : ℝ) : ℂ)) ((Real.exp (totalGround σ) : ℝ) : ℂ) :=
    (hs.hasSum.rexp).map Complex.ofRealHom Complex.continuous_ofReal
  have h2 := minima_hasProd lam hσ
  have e : (fun p : Nat.Primes =>
      ((Real.exp (grandFunctional (((p : ℕ) : ℝ) ^ (-σ)) (angle lam (p : ℕ)) (density lam σ (p : ℕ)) / (2 * π)) : ℝ) : ℂ)) =
      fun p => ((Real.exp (groundEnergy σ p) : ℝ) : ℂ) := by
    funext p
    rw [groundEnergy_eq_min lam hσ0 p, mul_div_cancel_left₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  rw [e] at h2
  exact h1.unique h2

/-! ## 5. The ground state of all the primes is at the critical line -/

/-- **The ground state of the densities of all the primes is at the critical line.** For the densities of any wave: for `σ > ½`
the minima of the primes' grand functionals add up to `2π totalGround σ`; for `0 < σ ≤ ½` they are not summable; on `σ > ½` the
total increases strictly; and as `σ → ½⁺` it falls below every level. -/
theorem ground_state_at_critical_line (lam : ℕ → ℂ) :
    (∀ σ : ℝ, 1 / 2 < σ → HasSum (fun p : Nat.Primes =>
        grandFunctional (((p : ℕ) : ℝ) ^ (-σ)) (angle lam (p : ℕ)) (density lam σ (p : ℕ))) (2 * π * totalGround σ)) ∧
      (∀ σ : ℝ, 0 < σ → σ ≤ 1 / 2 → ¬ Summable (fun p : Nat.Primes =>
        grandFunctional (((p : ℕ) : ℝ) ^ (-σ)) (angle lam (p : ℕ)) (density lam σ (p : ℕ)))) ∧
      StrictMonoOn totalGround (Ioi (1 / 2)) ∧ Tendsto totalGround (𝓝[>] (1 / 2)) atBot := by
  have he : ∀ σ : ℝ, 0 < σ → (fun p : Nat.Primes =>
      grandFunctional (((p : ℕ) : ℝ) ^ (-σ)) (angle lam (p : ℕ)) (density lam σ (p : ℕ))) =
      fun p => 2 * π * groundEnergy σ p := fun σ hσ => funext fun p => groundEnergy_eq_min lam hσ p
  refine ⟨fun σ hσ => ?_, fun σ hσ hσ' => ?_, totalGround_strictMonoOn, totalGround_tendsto_atBot⟩
  · rw [he σ (by linarith)]
    exact ((summable_groundEnergy_iff (by linarith)).2 hσ).hasSum.mul_left (2 * π)
  · rw [he σ hσ]
    intro hs
    have hs' : Summable (groundEnergy σ) := by
      have := hs.mul_left (1 / (2 * π))
      refine this.congr fun p => ?_
      field_simp
    exact absurd ((summable_groundEnergy_iff hσ).1 hs') (not_lt.2 hσ')

end RH.DensityFabric
