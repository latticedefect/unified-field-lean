import Vendor.Whole.Dec28.DensityFabric.BoxDefect
import Vendor.Whole.Dec27.Condensation.Condensation

/-!
# The density defect is a function of the condensate fraction

Tom, 2026-12-28: "tie the density defect to the condensate fraction".

The tree's condensate (`RH.Condensation.Condensed z n ε`, 2026-12-27): in a spectral representation of `z`, one state carries at
least `1 − ε` of the weight `z n`. Then the box defect is at most `2ε` (`defect_le_of_condensed`), and a box defect `u` forces a
condensate of fraction `1 − u` (`condensed_of_defect`). There it is the open input of the Yang–Mills gap. Here it is computed for
the Bose mode of a prime at `β = 2σ` (`DoublingDefect.lean`, `BoxDefect.lean`): the condensate is the empty state and its fraction is
`c_p = 1 − p^{−2σ}` (`condFrac`). Every number of the density is a function of `c_p` alone.

* **`bose_condensed`**: the mode is `Condensed` in the tree's sense at every period `n`, uncondensed fraction `p^{−nh}`;
  `condFrac_eq_weight`: `c_p = 1/Z_p(2σ)`, the Gibbs weight of the empty state.
* **`condFrac_eq_exp_ground`**, **`min_eq_log_condFrac`**: `c_p = e^{groundEnergy}`; the minimum of the prime's grand functional is
  `2π log c_p`. The Gibbs principle's minimum per unit mass is the logarithm of the condensate fraction.
* **`purity_condFrac`**: the density's purity is `(2 − c)/c`; **`tanh_condFrac`**: `tanh(σ log p) = c/(2 − c)`.
* **`boxDefect_condFrac`**: the box defect at `2σ` is `2(1 − c)/(2 − c)`. **`tree_bound`**: the tree's
  `defect_le_of_condensed` gives `≤ 2(1 − c)`; **`defect_ratio_tendsto`**: the ratio tends to `2` as `σ → ∞`, so the tree's factor `2`
  is sharp.
* **`gap_condFrac`**: the Connes–van Suijlekom gap is `2π(1 − √(1 − c))`.
* **`density_zero_condFrac`**: `ρ_p(0) = c_p · (1 − 2p^{−σ} cos θ_p + p^{−2σ})⁻¹`: the condensate fraction times the Euler factor.
* **`hasProd_condFrac`**, **`exp_totalGround_eq`**: over all the primes the fractions multiply to `1/ζ(2σ)`, `σ > ½`.
  **`primon_condensed`**: the primon gas at the period `n` is `Condensed` with fraction `1/ζ(ns)`, its state `n = 1`.
* **`condensate_evaporates`**: `1/ζ(2σ) → 0` as `σ → ½⁺`: the condensate of all the primes evaporates at the critical line.

**What it teaches.** One number per prime, `c_p = 1 − p^{−2σ}`, the weight of the empty state of a Bose mode of energy `log p` at
`β = 2σ`, carries the defect. The Gibbs minimum is `log c`, the purity `(2 − c)/c`, the box defect `2(1 − c)/(2 − c)`, the
Connes–van Suijlekom gap `2π(1 − √(1 − c))`, and the density at the angle `0` is `c` times the Euler factor; only the Euler factor sees
the wave. At `σ → 0`, the line `Re s = ½` in Hartnoll and Yang's variable, `c → 0`: no condensate, box defect `1`, gap `0`, the density a
point mass. At large `σ`, `c → 1`, and the box defect is twice the uncondensed fraction, which is the factor of the tree's bound. Over
all the primes the condensate fraction is `∏_p c_p = 1/ζ(2σ)`, the weight of the primon gas's vacuum, and it vanishes at `σ = ½`, the
pole of `ζ(2σ)`: the ground state of all the primes sits where their condensate evaporates (`ground_state_at_critical_line`).

**What is not trivial and what is.** Each identity is algebra in `r = p^{−σ}` once the earlier files are in; `tree_bound` is the
tree's theorem applied, and `defect_ratio_tendsto` shows its constant cannot be improved here. `hasProd_condFrac` and
`condensate_evaporates` are Euler's product and `totalGround_tendsto_atBot`. The condensate fraction does not depend on the wave.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Filter Topology RH.DensityFunctional

/-! ## 1. The condensate of one prime's mode -/

/-- **The condensate fraction** of the prime's Bose mode at `β = 2σ`: the weight of its empty state, `1 − p^{−2σ}`. -/
def condFrac (p : ℕ) (σ : ℝ) : ℝ := 1 - (p : ℝ) ^ (-(2 * σ))

theorem condFrac_eq {p : ℕ} (hp : p.Prime) (σ : ℝ) : condFrac p σ = 1 - ((p : ℝ) ^ (-σ)) ^ 2 := by
  rw [condFrac, ← sq_rpow_neg ⟨p, hp⟩ σ]

theorem condFrac_mem {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) : 0 < condFrac p σ ∧ condFrac p σ < 1 := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  rw [condFrac_eq hp]
  constructor <;> nlinarith

/-- `c_p = 1/Z_p(2σ)`: the Gibbs weight of the empty state. -/
theorem condFrac_eq_weight (p : ℕ) (σ : ℝ) : condFrac p σ = (boseZ p (2 * σ))⁻¹ := by
  unfold condFrac boseZ; rw [inv_inv]

theorem hasSum_bose_pow {p : ℕ} (hp : p.Prime) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => (((p : ℝ) ^ (-h)) ^ k) ^ n) (boseZ p (n * h)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨q0, q1⟩ := radius_mem hp (mul_pos hn0 hh)
  have e : ∀ k : ℕ, (((p : ℝ) ^ (-h)) ^ k) ^ n = ((p : ℝ) ^ (-(n * h))) ^ k := by
    intro k
    rw [← pow_mul, mul_comm k n, pow_mul]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  simp only [e]
  exact hasSum_geometric_of_lt_one q0.le q1

/-- **The mode is a condensate in the tree's sense**: at the period `n` (step `h`) the empty state carries the fraction
`1 − p^{−nh}` of the weight. -/
theorem bose_condensed {p : ℕ} (hp : p.Prime) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    RH.Condensation.Condensed (fun m : ℕ => boseZ p (m * h)) n ((p : ℝ) ^ (-(n * h))) := by
  obtain ⟨h0, _⟩ := radius_mem hp hh
  refine ⟨ℕ, fun k => ((p : ℝ) ^ (-h)) ^ k, fun k => pow_nonneg h0.le k,
    fun m hm => hasSum_bose_pow hp hh (by omega), 0, ?_⟩
  simp only [pow_zero, one_pow]
  unfold boseZ
  by_cases hz : (1 : ℝ) - (p : ℝ) ^ (-((n : ℝ) * h)) = 0
  · rw [hz]; simp
  · rw [mul_inv_cancel₀ hz]

/-- **The Gibbs minimum is the logarithm of the condensate fraction**: `c_p = e^{groundEnergy}`. -/
theorem condFrac_eq_exp_ground {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    condFrac p σ = Real.exp (groundEnergy σ ⟨p, hp⟩) := by
  unfold groundEnergy
  rw [Real.exp_log (by simpa [condFrac_eq hp] using (condFrac_mem hp hσ).1), condFrac_eq hp]

/-- The minimum of the prime's grand functional is `2π log c_p`. -/
theorem min_eq_log_condFrac (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    grandFunctional ((p : ℝ) ^ (-σ)) (angle lam p) (density lam σ p) = 2 * π * Real.log (condFrac p σ) := by
  rw [condFrac_eq_exp_ground hp hσ, Real.log_exp]
  exact groundEnergy_eq_min lam hσ ⟨p, hp⟩

/-- **The density's purity is `(2 − c)/c`.** -/
theorem purity_condFrac (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    purity lam σ p = (2 - condFrac p σ) / condFrac p σ := by
  rw [purity_eq lam hp hσ, condFrac_eq hp]
  congr 1; ring

/-- `tanh(σ log p) = c/(2 − c)`. -/
theorem tanh_condFrac (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    Real.tanh (σ * Real.log p) = condFrac p σ / (2 - condFrac p σ) := by
  rw [Real.tanh_eq_sinh_div_cosh, ← inv_div, ← purity_eq_coth lam hp hσ, purity_condFrac lam hp hσ, inv_div]

/-- **The box defect is `2(1 − c)/(2 − c)`.** -/
theorem boxDefect_condFrac {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    1 - boseZ p (2 * (2 * σ)) / boseZ p (2 * σ) ^ 2 = 2 * (1 - condFrac p σ) / (2 - condFrac p σ) := by
  rw [boseBox_defect hp (by linarith), condFrac]
  congr 1 <;> ring

/-- **The tree's bound** `defect_le_of_condensed`, applied to the mode: the box defect is at most twice the uncondensed fraction. -/
theorem tree_bound {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    1 - boseZ p (2 * (2 * σ)) / boseZ p (2 * σ) ^ 2 ≤ 2 * (1 - condFrac p σ) := by
  have h2σ : 0 < ((2 : ℕ) : ℝ) * σ := by push_cast; linarith
  obtain ⟨q0, q1⟩ := radius_mem hp h2σ
  have hz : 0 < boseZ p (((2 : ℕ) : ℝ) * σ) := boseZ_pos hp h2σ
  have h := RH.Condensation.defect_le_of_condensed (z := fun m : ℕ => boseZ p (m * σ)) (n := 2) le_rfl q0.le q1.le hz
    (bose_condensed hp hσ 2)
  have e1 : (((2 * 2 : ℕ) : ℝ) * σ) = 2 * (2 * σ) := by push_cast; ring
  have e2 : (((2 : ℕ) : ℝ) * σ) = 2 * σ := by push_cast; ring
  simp only [e1, e2] at h
  rw [condFrac]
  linarith

/-- **The tree's factor `2` is sharp here**: the box defect over the uncondensed fraction tends to `2` as `σ → ∞`. -/
theorem defect_ratio_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (fun σ : ℝ => (1 - boseZ p (2 * (2 * σ)) / boseZ p (2 * σ) ^ 2) / (1 - condFrac p σ)) atTop (𝓝 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hq : Tendsto (fun σ : ℝ => (p : ℝ) ^ (-(2 * σ))) atTop (𝓝 0) := by
    have e : ∀ σ : ℝ, (p : ℝ) ^ (-(2 * σ)) = Real.exp (-(σ * (2 * Real.log p))) := fun σ => by
      rw [Real.rpow_def_of_pos hp0]; congr 1; ring
    simp only [e]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (by positivity))
  have hlim : Tendsto (fun σ : ℝ => 2 / (1 + (p : ℝ) ^ (-(2 * σ)))) atTop (𝓝 (2 / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hq) (by norm_num)
  rw [add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  obtain ⟨q0, _⟩ := radius_mem hp (by linarith : 0 < 2 * σ)
  rw [boxDefect_condFrac hp hσ, condFrac]
  set q := (p : ℝ) ^ (-(2 * σ))
  rw [show (1 : ℝ) - (1 - q) = q by ring, show (2 : ℝ) - (1 - q) = 1 + q by ring]
  have hq1 : (1 : ℝ) + q ≠ 0 := by linarith
  rw [div_div, mul_comm (1 + q) q, ← div_div, mul_div_cancel_right₀ _ q0.ne']

/-- **The Connes–van Suijlekom gap is `2π(1 − √(1 − c))`.** -/
theorem gap_condFrac {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    2 * π * (1 - (p : ℝ) ^ (-σ)) = 2 * π * (1 - Real.sqrt (1 - condFrac p σ)) := by
  obtain ⟨h0, _⟩ := radius_mem hp hσ
  rw [condFrac_eq hp, sub_sub_cancel, Real.sqrt_sq h0.le]

/-- **The density at the angle `0` is the condensate fraction times the Euler factor.** -/
theorem density_zero_condFrac (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    density lam σ p 0 = condFrac p σ *
      (1 - 2 * (p : ℝ) ^ (-σ) * Real.cos (angle lam p) + ((p : ℝ) ^ (-σ)) ^ 2)⁻¹ := by
  rw [density_zero_split lam hp hσ, min_eq_log_condFrac lam hp hσ,
    mul_div_cancel_left₀ _ (by positivity : (2 * π : ℝ) ≠ 0), Real.exp_log (condFrac_mem hp hσ).1]

/-! ## 2. All the primes: the primon gas's condensate -/

/-- `e^{totalGround σ} = 1/ζ(2σ)`, read with the real primon gas. -/
theorem exp_totalGround_eq {σ : ℝ} (hσ : 1 / 2 < σ) : Real.exp (totalGround σ) = (primonZ (2 * σ))⁻¹ := by
  have h := exp_totalGround (fun _ => 0) hσ
  rw [show (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; ring, ← primonZ_eq (by linarith)] at h
  exact_mod_cast h

/-- **Over all the primes the condensate fractions multiply to `1/ζ(2σ)`**, for `σ > ½`. -/
theorem hasProd_condFrac {σ : ℝ} (hσ : 1 / 2 < σ) :
    HasProd (fun p : Nat.Primes => condFrac (p : ℕ) σ) (primonZ (2 * σ))⁻¹ := by
  have hσ0 : 0 < σ := by linarith
  have h : HasProd (Real.exp ∘ groundEnergy σ) (Real.exp (totalGround σ)) :=
    ((summable_groundEnergy_iff hσ0).2 hσ).hasSum.rexp
  rw [exp_totalGround_eq hσ] at h
  refine h.congr_fun fun p => ?_
  simp only [Function.comp_apply]
  exact condFrac_eq_exp_ground p.2 hσ0

/-- **The primon gas is a condensate in the tree's sense**: at the period `n` its state `1` carries the fraction `1/ζ(ns)`. -/
theorem primon_condensed {s : ℝ} (hs : 1 / 2 < s) (n : ℕ) :
    RH.Condensation.Condensed (fun m : ℕ => primonZ (m * s)) n (1 - (primonZ (n * s))⁻¹) := by
  refine ⟨ℕ, fun k => 1 / (k : ℝ) ^ s, fun k => by positivity, fun m hm => ?_, 1, ?_⟩
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hgt : 1 < (m : ℝ) * s := by nlinarith
    have e : ∀ k : ℕ, (1 / (k : ℝ) ^ s) ^ m = 1 / (k : ℝ) ^ ((m : ℝ) * s) := by
      intro k
      rw [div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2; ring
    simp only [e]
    exact (Real.summable_one_div_nat_rpow.mpr hgt).hasSum
  · simp only [Nat.cast_one, Real.one_rpow, div_one, one_pow, sub_sub_cancel]
    by_cases hz : primonZ ((n : ℝ) * s) = 0
    · rw [hz]; simp
    · rw [inv_mul_cancel₀ hz]

/-- **The condensate of all the primes evaporates at the critical line**: `1/ζ(2σ) → 0` as `σ → ½⁺`. -/
theorem condensate_evaporates : Tendsto (fun σ : ℝ => (primonZ (2 * σ))⁻¹) (𝓝[>] (1 / 2)) (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp totalGround_tendsto_atBot
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact exp_totalGround_eq hσ

end RH.DensityFabric
