import Vendor.Whole.Dec28.RadiationEntropy.SphereGas
import Vendor.Whole.Dec25.RootIILimit.PlanckFlip
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.EisensteinBase
import Vendor.Whole.Dec26.LightCoupling.OneUnit

/-!
# The energy of the radiation on a closed universe, exactly: it is the Eisenstein series `E₄`

Tom, 2026-12-28: "Prove the radiation's entropy".

On the sphere the energy of a scalar's radiation is `√κ ∑ n³/(e^{n√κ/T} − 1)`, and that sum is the modular form `E₄` on the imaginary axis at `y = √κ/(2πT)`.

* `cub_eq_E4`: `E₄(iy) = 1 + 240 cub y`, `cub y = ∑ n³/(e^{2πny} − 1)`. **`cub_flip`**: `1 + 240 cub y = y⁻⁴ (1 + 240 cub (1/y))`, from `E₄(−1/z) = z⁴ E₄(z)`.
* **`scalar_exact`**: `U + √κ/240 = (π²/30) V T⁴ (1 + 240 ∑ n³/(e^{4π²nT/√κ} − 1))`, `V = 2π²/κ^{3/2}`. The law of Stefan and Boltzmann is the constant term `1` of `E₄` seen from the other side of
  `y ↦ 1/y`, and the lowest energy of the field, `√κ/240`, is the same `1` seen from this side: the tree's `RH.OneUnit.scalar_zero_point`, `½ ζ(−3)`.
* **`light_exact`**: for light, `2(n² − 1)` modes, the energy is `(π²/15) V T⁴ − (π²/3) T²/√κ + T − (11/120) √κ` and terms of the size `e^{−4π²T/√κ}`, with `E₂` beside `E₄`; `11/120` is
  `RH.OneUnit.light_zero_point`.

Used by name: `SPPort.E₄_S_transform`, `kos`, `kos_eq_E2`'s method, `kos_flip`, `axis_S`, `SPPort.E_k_q_expansion`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open Set Filter Topology
open RH.GravityLaw.RootIILimit.Planck RH.GravityLaw.RootIILimit.Heat
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma

/-- `∑_{n ≥ 1} n³/(e^{2πyn} − 1)`. -/
def cub (y : ℝ) : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * bose (2 * Real.pi * y * ((k : ℝ) + 1))

/-- **The energy of the gas is `E₄` on the imaginary axis.** -/
theorem cub_eq_E4 {y : ℝ} (hy : 0 < y) : SPPort.E₄ (axis y hy) = ((1 + 240 * cub y : ℝ) : ℂ) := by
  set r : ℝ := Real.exp (-(2 * Real.pi * y)) with hr
  have h1 : r < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos (mul_pos two_pos Real.pi_pos) hy; linarith)
  have h0 : 0 < r := Real.exp_pos _
  have e1 : Complex.exp (2 * Real.pi * Complex.I * (axis y hy : ℍ)) = (r : ℂ) := by
    rw [coe_axis, hr, Complex.ofReal_exp]; congr 1; push_cast
    linear_combination (2 * Real.pi * y : ℂ) * Complex.I_mul_I
  have h2 := tsum_pow_div_one_sub_eq_tsum_sigma (𝕜 := ℂ) (r := (r : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg h0.le]) 3
  have h3 := SPPort.E_k_q_expansion 4 (by norm_num) (by decide) (axis y hy)
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hc : 1 / riemannZeta ((4 : ℕ) : ℂ) * ((-2 * (Real.pi : ℂ) * Complex.I) ^ 4 / ((4 - 1).factorial : ℂ)) = 240 := by
    rw [show ((4 : ℕ) : ℂ) = 4 by norm_num, riemannZeta_four, mul_pow, Complex.I_pow_four]
    simp only [Nat.reduceSub, Nat.factorial]
    push_cast
    field_simp
    norm_num
  have h4 : ∑' n : ℕ+, (σ (4 - 1) n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (axis y hy : ℍ) * n) = ∑' n : ℕ+, (σ 3 n : ℂ) * (r : ℂ) ^ (n : ℕ) :=
    tsum_congr fun n => by rw [← e1, ← Complex.exp_nat_mul]; congr 2; ring
  rw [SPPort.E4_apply]
  refine h3.trans ?_
  rw [hc]
  rw [h4, ← h2, tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℂ) ^ 3 * (r : ℂ) ^ n / (1 - (r : ℂ) ^ n)), cub]
  push_cast
  have h5 : ∀ k : ℕ, ((k : ℂ) + 1) ^ 3 * (r : ℂ) ^ (k + 1) / (1 - (r : ℂ) ^ (k + 1)) = ((k : ℂ) + 1) ^ 3 * (bose (2 * Real.pi * y * ((k : ℝ) + 1)) : ℂ) := fun k => by
    have hk : 0 < 2 * Real.pi * y * ((k : ℝ) + 1) := by have := Real.pi_pos; positivity
    have e2 : bose (2 * Real.pi * y * ((k : ℝ) + 1)) = r ^ (k + 1) / (1 - r ^ (k + 1)) := by
      have e3 : r ^ (k + 1) = Real.exp (-(2 * Real.pi * y * ((k : ℝ) + 1))) := by rw [hr, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h3 : 1 + bose (2 * Real.pi * y * ((k : ℝ) + 1)) ≠ 0 := by have := bose_pos hk; positivity
      rw [e3, div_eq_mul_inv, ← one_add_bose hk, ← bose_ratio hk, div_mul_cancel₀ _ h3]
    rw [e2]; push_cast; ring
  simp_rw [h5]

/-- **The flip**: `1 + 240 cub y = y⁻⁴ (1 + 240 cub (1/y))`. -/
theorem cub_flip {y : ℝ} (hy : 0 < y) : 1 + 240 * cub y = (1 + 240 * cub (1 / y)) / y ^ 4 := by
  have h := SPPort.E₄_S_transform (axis y hy)
  rw [axis_S, cub_eq_E4 (one_div_pos.2 hy), cub_eq_E4 hy, coe_axis, mul_pow, Complex.I_pow_four, one_mul] at h
  have h' : 1 + 240 * cub (1 / y) = y ^ 4 * (1 + 240 * cub y) := by exact_mod_cast h
  rw [h']; field_simp

variable {κ T : ℝ}

/-- The energy of bosons with `g n² − c` modes is `√κ (g cub − c kos)` at `y = √κ/(2πT)`. -/
theorem gasEnergy_eq (g c : ℝ) (hκ : 0 < κ) (hT : 0 < T) : gasEnergy g c 0 κ T = √κ * (g * cub (√κ / (2 * Real.pi * T)) - c * kos (√κ / (2 * Real.pi * T))) := by
  have hs := Real.sqrt_pos.2 hκ
  have hh : 0 < √κ / T := div_pos hs hT
  have hp := Real.pi_pos
  have e0 : 2 * Real.pi * (√κ / (2 * Real.pi * T)) = √κ / T := by field_simp
  have z : modeSum (fermiOf heatF) 0 (0 / 4) (1 / 2) (√κ / T) = 0 := by simp [modeSum]
  have e1 : ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * heatF (√κ / T * ((k : ℝ) + 1)) = √κ / T * cub (√κ / (2 * Real.pi * T)) := by
    rw [cub, e0, ← tsum_mul_left]; exact tsum_congr fun k => by rw [heatF]; ring
  have e2 : ∑' k : ℕ, heatF (√κ / T * ((k : ℝ) + 1)) = √κ / T * kos (√κ / (2 * Real.pi * T)) := by
    rw [kos, e0, ← tsum_mul_left]; exact tsum_congr fun k => by rw [heatF]; ring
  rw [gasEnergy, z, add_zero, modeSum_eq good_heat one_pos hh, e1, e2]
  field_simp

/-- **The energy of a scalar's radiation on a closed universe, exactly.** On the left `½ ζ(−3) √κ`, the lowest energy, is added; on the right stands the law of Stefan and Boltzmann times `E₄`. -/
theorem scalar_exact (hκ : 0 < κ) (hT : 0 < T) :
    gasEnergy 1 0 0 κ T + √κ / 240 = Real.pi ^ 2 / 30 * (2 * Real.pi ^ 2 / (κ * √κ)) * T ^ 4 * (1 + 240 * cub (2 * Real.pi * T / √κ)) := by
  have hs := Real.sqrt_pos.2 hκ
  have hs2 : κ = √κ ^ 2 := (Real.sq_sqrt hκ.le).symm
  have hp := Real.pi_pos
  have h := cub_flip (show 0 < √κ / (2 * Real.pi * T) by positivity)
  rw [one_div_div] at h
  rw [gasEnergy_eq 1 0 hκ hT, zero_mul, sub_zero, one_mul]
  have e : √κ * cub (√κ / (2 * Real.pi * T)) + √κ / 240 = √κ / 240 * (1 + 240 * cub (√κ / (2 * Real.pi * T))) := by ring
  rw [e, h]
  set q := √κ with hq
  rw [hs2]
  field_simp
  ring

/-- The lowest energy in it is half of `ζ(−3)`. -/
theorem scalar_zero (κ : ℝ) : ((√κ / 240 : ℝ) : ℂ) = √κ * (riemannZeta (-3) / 2) := by
  rw [RH.OneUnit.scalar_zero_point]; push_cast; ring

/-- **The energy of light on a closed universe, exactly.** -/
theorem light_exact (hκ : 0 < κ) (hT : 0 < T) :
    gasEnergy 2 2 0 κ T + 11 / 120 * √κ = Real.pi ^ 2 / 15 * (2 * Real.pi ^ 2 / (κ * √κ)) * T ^ 4 * (1 + 240 * cub (2 * Real.pi * T / √κ)) -
      Real.pi ^ 2 / 3 * (T ^ 2 / √κ) * (1 - 24 * kos (2 * Real.pi * T / √κ)) + T := by
  have hs := Real.sqrt_pos.2 hκ
  have hs2 : κ = √κ ^ 2 := (Real.sq_sqrt hκ.le).symm
  have hp := Real.pi_pos
  have hy : 0 < √κ / (2 * Real.pi * T) := by positivity
  have h := cub_flip hy
  have k := kos_flip hy
  rw [one_div_div] at h k
  have h' : cub (√κ / (2 * Real.pi * T)) = ((1 + 240 * cub (2 * Real.pi * T / √κ)) / (√κ / (2 * Real.pi * T)) ^ 4 - 1) / 240 := by linarith
  rw [gasEnergy_eq 2 2 hκ hT, k, h']
  set q := √κ with hq
  rw [hs2]
  field_simp
  ring

/-- The lowest energy of light in it is `ζ(−3) − ζ(−1)`. -/
theorem light_zero (κ : ℝ) : ((11 / 120 * √κ : ℝ) : ℂ) = √κ * (riemannZeta (-3) - riemannZeta (-1)) := by
  rw [RH.OneUnit.light_zero_point.1]; push_cast; ring

end RH.RadiationEntropy
