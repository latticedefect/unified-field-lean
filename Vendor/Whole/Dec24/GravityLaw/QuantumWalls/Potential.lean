import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Walls
import Vendor.Whole.Dec24.GravityLaw.DeWittWave.Polar

/-!
# The quantum constraint with its wall potential

The classical constraint of Bianchi IX is `dewitt(b′) + wallPot b = 0` (`BianchiNine.bianchiNine_gauge_isVacuum_iff`). Quantised with
`β = −b` it is `wdwOp Ψ = c · wallPot(−β) Ψ`, `c > 0` (`c = 4/ħ²` for `p = 2 G b′`).

* `quantum_polar`: in the coordinates `β = β(s, x, y)` it is `∂_s(s² ∂_s Ψ) + (hypLap + pot (2c) s) Ψ = 0`, with
  `pot c s z = c s² wallPot(−β(s, z))`: at each `s` a Schrödinger operator on the whole half-plane.
* `neg_le_wallPot`: `wallPot(−β(s, z)) ≥ −2 e^(−2s)` at every point of the half-plane, from
  `wallPot = ½(A₀ − A₁ − A₂)² − 2A₁A₂`, `Aᵢ = e^(−2βᵢ)`.
* `abs_pot_le`: inside the walls `|pot c s z| ≤ c ∑ βᵢ(1, z)⁻²` for all `s`.
* `pot_tendsto_zero`, `pot_tendsto_atTop`: as `s → ∞` it tends to `0` inside the walls and to `+∞` beyond one.

On the proof path: no condition is put on the wave at a wall; `QuantumWalls.Limit` derives it from this potential.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open RH.GravityLaw RH.GravityLaw.BianchiNine
open RH.GravityLaw.DeWittWave (nappe wdwOp polar_form_hypLap)
open RH.Paths.Scattering (hypLap)
open RH.WallLattice (betaVec)
open Real (exp)
open UpperHalfPlane Filter
open scoped Topology

/-! ## 1. The exponents of the walls -/

theorem beta_zero (z : ℍ) : betaOf 1 z 0 = z.re / z.im := by
  show 1 * z.re / z.im = _; ring

theorem beta_one (z : ℍ) : betaOf 1 z 1 = (1 - z.re) / z.im := by
  show 1 * (1 - z.re) / z.im = _; ring

theorem beta_two (z : ℍ) : betaOf 1 z 2 = (z.re ^ 2 - z.re + z.im ^ 2) / z.im := by
  show 1 * (z.re * (z.re - 1) + z.im ^ 2) / z.im = _; ring

theorem pair_zero_one (z : ℍ) : betaOf 1 z 0 + betaOf 1 z 1 = 1 / z.im := by
  rw [beta_zero, beta_one]; ring

theorem pair_one_two (z : ℍ) : betaOf 1 z 1 + betaOf 1 z 2 = ((z.re - 1) ^ 2 + z.im ^ 2) / z.im := by
  rw [beta_one, beta_two]; ring

theorem pair_two_zero (z : ℍ) : betaOf 1 z 2 + betaOf 1 z 0 = (z.re ^ 2 + z.im ^ 2) / z.im := by
  rw [beta_zero, beta_two]; ring

/-- One of two pairs of exponents has sum at least `1`. -/
theorem one_le_pair (z : ℍ) : 1 ≤ betaOf 1 z 1 + betaOf 1 z 2 ∨ 1 ≤ betaOf 1 z 2 + betaOf 1 z 0 := by
  have hy := z.im_pos
  rcases le_total z.re (1 / 2) with h | h
  · left
    rw [pair_one_two, le_div_iff₀ hy]
    nlinarith [sq_nonneg (1 - z.re - z.im)]
  · right
    rw [pair_two_zero, le_div_iff₀ hy]
    nlinarith [sq_nonneg (z.re - z.im)]

/-! ## 2. The potential from below -/

theorem wallPot_square (b : Fin 3 → ℝ) : wallPot b =
    1 / 2 * (exp (2 * b 0) - exp (2 * b 1) - exp (2 * b 2)) ^ 2 - 2 * exp (2 * (b 1 + b 2)) := by
  rw [wallPot_eq, exp_two_add]; ring

theorem wallPot_square' (b : Fin 3 → ℝ) : wallPot b =
    1 / 2 * (exp (2 * b 1) - exp (2 * b 2) - exp (2 * b 0)) ^ 2 - 2 * exp (2 * (b 2 + b 0)) := by
  rw [wallPot_eq, exp_two_add]; ring

/-- **The potential is bounded below on the whole half-plane**, by a quantity that vanishes toward the singularity. -/
theorem neg_le_wallPot {s : ℝ} (hs : 0 ≤ s) (z : ℍ) : -(2 * exp (-(2 * s))) ≤ wallPot (-betaOf s z) := by
  have key : ∀ i j, 1 ≤ betaOf 1 z i + betaOf 1 z j →
      exp (2 * ((-betaOf s z) i + (-betaOf s z) j)) ≤ exp (-(2 * s)) := fun i j h => by
    refine Real.exp_le_exp.2 ?_
    rw [Pi.neg_apply, Pi.neg_apply, betaOf_smul s z i, betaOf_smul s z j]
    nlinarith [mul_le_mul_of_nonneg_left h hs]
  rcases one_le_pair z with h | h
  · rw [wallPot_square]
    nlinarith [key 1 2 h, sq_nonneg (exp (2 * (-betaOf s z) 0) - exp (2 * (-betaOf s z) 1) - exp (2 * (-betaOf s z) 2))]
  · rw [wallPot_square']
    nlinarith [key 2 0 h, sq_nonneg (exp (2 * (-betaOf s z) 1) - exp (2 * (-betaOf s z) 2) - exp (2 * (-betaOf s z) 0))]

theorem abs_wallPot_le (b : Fin 3 → ℝ) : |wallPot b| ≤ exp (4 * b 0) + exp (4 * b 1) + exp (4 * b 2) := by
  rw [wallPot_eq, exp_four, exp_four, exp_four, abs_le]
  have h0 := Real.exp_pos (2 * b 0)
  have h1 := Real.exp_pos (2 * b 1)
  have h2 := Real.exp_pos (2 * b 2)
  constructor
  · nlinarith [sq_nonneg (exp (2 * b 0) - exp (2 * b 1)), sq_nonneg (exp (2 * b 1) - exp (2 * b 2)),
      sq_nonneg (exp (2 * b 2) - exp (2 * b 0)), sq_nonneg (exp (2 * b 0)), sq_nonneg (exp (2 * b 1)), sq_nonneg (exp (2 * b 2))]
  · nlinarith [mul_pos h0 h1, mul_pos h1 h2, mul_pos h2 h0, sq_nonneg (exp (2 * b 0)), sq_nonneg (exp (2 * b 1)),
      sq_nonneg (exp (2 * b 2))]

/-! ## 3. The potential of the slice -/

/-- The potential of the operator on the slice `s`: `c s² wallPot(−β(s, z))`. -/
def pot (c s : ℝ) (z : ℍ) : ℝ := c * s ^ 2 * wallPot (-betaOf s z)

theorem continuous_betaOf (s : ℝ) (i : Fin 3) : Continuous fun z : ℍ => betaOf s z i := by
  have hre : Continuous fun z : ℍ => z.re := UpperHalfPlane.continuous_re
  have him : Continuous fun z : ℍ => z.im := UpperHalfPlane.continuous_im
  have hne : ∀ z : ℍ, z.im ≠ 0 := fun z => z.im_pos.ne'
  have h : ∀ i, Continuous fun z : ℍ => betaOf 1 z i := by
    intro i
    fin_cases i
    · exact (hre.div him hne).congr fun z => (beta_zero z).symm
    · exact ((continuous_const.sub hre).div him hne).congr fun z => (beta_one z).symm
    · exact ((((hre.pow 2).sub hre).add (him.pow 2)).div him hne).congr fun z => (beta_two z).symm
  simp only [betaOf_smul s]
  exact continuous_const.mul (h i)

theorem continuous_pot (c s : ℝ) : Continuous (pot c s) := by
  have h := continuous_betaOf s
  unfold pot wallPot
  simp only [Fin.sum_univ_three, Pi.neg_apply]
  fun_prop

theorem sq_exp_tendsto {a : ℝ} (ha : 0 < a) : Tendsto (fun s : ℝ => s ^ 2 * exp (-(a * s))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop ha)
  have h2 := h.const_mul (a ^ 2)⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun s => ?_
  simp only [Function.comp_apply, id]
  field_simp

/-- For every `η > 0` the potential is at least `−η` on the whole half-plane once `s` is large. -/
theorem neg_le_pot {c η : ℝ} (hc : 0 < c) (hη : 0 < η) : ∀ᶠ s : ℝ in atTop, ∀ z, -η ≤ pot c s z := by
  have h := (sq_exp_tendsto two_pos).const_mul (2 * c)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hη), eventually_ge_atTop 0] with s h1 h2 z
  have h3 := mul_le_mul_of_nonneg_left (neg_le_wallPot h2 z) (by positivity : 0 ≤ c * s ^ 2)
  unfold pot
  nlinarith

theorem sq_mul_exp_le {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * exp (-(4 * t)) ≤ 1 := by
  have h1 : 1 + t ≤ exp t := by linarith [Real.add_one_le_exp t]
  have h2 : t ^ 2 ≤ exp t ^ 2 := by nlinarith
  have h3 : exp t ^ 2 * exp (-(4 * t)) ≤ 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by push_cast; linarith)
  exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans h3

theorem abs_pot_exp {c : ℝ} (hc : 0 < c) (s : ℝ) (z : ℍ) : |pot c s z| ≤ c *
    (s ^ 2 * exp (-(4 * betaOf 1 z 0 * s)) + s ^ 2 * exp (-(4 * betaOf 1 z 1 * s)) + s ^ 2 * exp (-(4 * betaOf 1 z 2 * s))) := by
  have h := abs_wallPot_le (-betaOf s z)
  have e : ∀ i, 4 * (-betaOf s z) i = -(4 * betaOf 1 z i * s) := fun i => by
    rw [Pi.neg_apply, betaOf_smul s z i]; ring
  rw [e, e, e] at h
  rw [pot, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * s ^ 2)]
  calc c * s ^ 2 * |wallPot (-betaOf s z)| ≤ c * s ^ 2 * _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- **Inside the walls the potential is bounded for all `s` at once** by the inverse squares of the exponents. -/
theorem abs_pot_le {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) {z : ℍ} (hz : z ∈ bigTable) : |pot c s z| ≤ c *
    ((betaOf 1 z 0 ^ 2)⁻¹ + (betaOf 1 z 1 ^ 2)⁻¹ + (betaOf 1 z 2 ^ 2)⁻¹) := by
  have hb := (mem_bigTable_iff one_pos z).1 hz
  have key : ∀ i, s ^ 2 * exp (-(4 * betaOf 1 z i * s)) ≤ (betaOf 1 z i ^ 2)⁻¹ := fun i => by
    have h := sq_mul_exp_le (mul_nonneg (hb i).le hs)
    rw [← one_div, le_div_iff₀ (pow_pos (hb i) 2)]
    calc s ^ 2 * exp (-(4 * betaOf 1 z i * s)) * betaOf 1 z i ^ 2
        = (betaOf 1 z i * s) ^ 2 * exp (-(4 * (betaOf 1 z i * s))) := by ring_nf
      _ ≤ 1 := h
  exact (abs_pot_exp hc s z).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (key 0) (key 1)) (key 2)) hc.le)

theorem pot_tendsto_zero {c : ℝ} (hc : 0 < c) {z : ℍ} (hz : z ∈ bigTable) : Tendsto (fun s => pot c s z) atTop (𝓝 0) := by
  have hb := (mem_bigTable_iff one_pos z).1 hz
  have h := fun i => sq_exp_tendsto (mul_pos four_pos (hb i))
  have h3 := (((h 0).add (h 1)).add (h 2)).const_mul c
  rw [add_zero, add_zero, mul_zero] at h3
  exact squeeze_zero_norm (fun s => abs_pot_exp hc s z) h3

theorem pot_tendsto_atTop {c : ℝ} (hc : 0 < c) {z : ℍ} {i : Fin 3} (hz : betaOf 1 z i < 0) :
    Tendsto (fun s => pot c s z) atTop atTop := by
  have h1 : Tendsto (fun s : ℝ => c * s ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc
  exact h1.atTop_mul_atTop₀ (wallPot_tendsto_atTop hz)

/-! ## 4. The quantum constraint in polar form -/

/-- **The quantised constraint of Bianchi IX**: `wdwOp Ψ = c wallPot(−β) Ψ` on the future cone of the scale factors. -/
def IsQuantum (c : ℝ) (Ψ : Coord 3 → ℂ) : Prop :=
  ∀ v ∈ nappe, wdwOp Ψ v = ((c * wallPot (-v) : ℝ) : ℂ) * Ψ v

theorem polar_alg {S D L p P : ℂ} (hS : S ≠ 0) : -(1 / 2) * S⁻¹ * (D + L) = p * P ↔ D + (L + 2 * S * p * P) = 0 := by
  constructor
  · intro e
    have e1 : D + L = -2 * S * (-(1 / 2) * S⁻¹ * (D + L)) := by field_simp
    rw [e] at e1
    linear_combination e1
  · intro e
    have e1 : D + L = -2 * S * (p * P) := by linear_combination e
    rw [e1]
    field_simp

/-- **The quantum constraint is a wave equation whose space part at the time `s` is `hypLap + pot (2c) s`** on the whole half-plane. -/
theorem quantum_polar {c : ℝ} {Ψ : Coord 3 → ℂ} (hΨ : ContDiffOn ℝ 2 Ψ nappe) :
    IsQuantum c Ψ ↔ ∀ (s : ℝ) (z : ℍ), 0 < s →
      deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv (fun w : ℝ => Ψ (betaOf w z)) u) s +
        (hypLap (fun z' => Ψ (betaVec s z'.re z'.im)) z + ((pot (2 * c) s z : ℝ) : ℂ) * Ψ (betaOf s z)) = 0 := by
  have key : ∀ (s : ℝ) (z : ℍ), 0 < s → (wdwOp Ψ (betaOf s z) = ((c * wallPot (-betaOf s z) : ℝ) : ℂ) * Ψ (betaOf s z) ↔
      deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv (fun w : ℝ => Ψ (betaOf w z)) u) s +
        (hypLap (fun z' => Ψ (betaVec s z'.re z'.im)) z + ((pot (2 * c) s z : ℝ) : ℂ) * Ψ (betaOf s z)) = 0) := fun s z hs => by
    have h := polar_form_hypLap hΨ (x := z.re) hs z.im_pos
    have hz : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = (z : ℂ) := Complex.re_add_im (z : ℂ)
    rw [hz] at h
    have hs' : (s : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hs.ne')
    show wdwOp Ψ (betaVec s z.re z.im) = _ ↔ _
    rw [h, polar_alg hs', pot]
    simp only [betaOf]
    push_cast
    constructor <;> intro e <;> linear_combination e
  constructor
  · intro H s z hs
    exact (key s z hs).1 (H _ (RH.GravityLaw.DeWittWave.betaVec_mem hs z.im_pos))
  · intro H v hv
    obtain ⟨⟨s, x, y⟩, ⟨hs, hy⟩, rfl⟩ := RH.GravityLaw.DeWittWave.polar_bijOn.surjOn hv
    exact (key s ⟨⟨x, y⟩, hy⟩ hs).2 (H s ⟨⟨x, y⟩, hy⟩ hs)

end RH.GravityLaw.QuantumWalls
