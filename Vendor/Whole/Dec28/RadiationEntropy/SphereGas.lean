import Vendor.Whole.Dec28.RadiationEntropy.ModeSums
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The gas of light on a closed universe: its energy, its entropy and its first law

Tom, 2026-12-28: "Prove the radiation's entropy".

Space is a three-sphere of curvature `κ`. Radiation does not feel the size of the universe, so in conformal time its frequencies stay fixed: `n √κ`, with `g n² − c` modes for `n = 1, 2, …`, and for
fermions `ν √κ`, with `f (ν² − ¼)` modes for `ν = ½, 3/2, …` (`SphereModes.lean`: `n²` is the number of harmonics and `n` their frequency for a conformally coupled scalar; `g = c = 2` is light, `f = 2` a Weyl fermion: `ModeCounts.lean`).

* `gasEntropy g c f κ T`, `gasEnergy`, `gasLogZ`: the sums over the modes at the temperature `T`. **`gasEntropy_boltzmann`**: the entropy is the sum of `−p log p` over the Boltzmann weights of every
  mode. **`gas_trace`**: the trace of `e^{−H/T}`, the product of the partition functions, is `e^{S − U/T}`, the formula Turok and Boyle start from (arXiv:2201.07279, before eq. 2).
* **`gas_first_law`**: `dU = T dS`, exactly, at every temperature.
* **`gas_limits`**: as `h = √κ/T → 0`, `h³ S → (4π⁴/45)(g + ⅞ f)` and `h³ U/T → (π⁴/15)(g + ⅞ f)`, whatever `c` is.

Used by name: `mode_thermal`, `entr_bose'`, `weight`, `entF`, `heatF`, `logZ` (`Vendor/Whole/Dec25/RootIILimit/`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open Set Filter Topology MeasureTheory
open RH.GravityLaw.RootIILimit.Planck RH.GravityLaw.RootIILimit.Heat

/-! ## 1. Bounds -/

/-- A function of a mode that is continuous and falls like the entropy. -/
structure Good (A : ℝ) (Φ : ℝ → ℝ) : Prop where
  cont : ContinuousOn Φ (Ioi 0)
  le : ∀ x ∈ Ioi (0 : ℝ), |Φ x| ≤ A * ((1 + x⁻¹) * Real.exp (-(x / 2)))

theorem poly_exp_le {x : ℝ} (hx : 0 < x) : (x ^ 2 + x) * Real.exp (-(x / 2)) ≤ 32 * Real.exp (-(1 / 4 * x)) := by
  have h1 : x ^ 2 + x ≤ 32 * Real.exp (x / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 4 by positivity)
    nlinarith
  calc (x ^ 2 + x) * Real.exp (-(x / 2)) ≤ 32 * Real.exp (x / 4) * Real.exp (-(x / 2)) := by gcongr
    _ = 32 * Real.exp (-(1 / 4 * x)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem lin_exp_le (x : ℝ) : (1 + x) * Real.exp (-(x / 2)) ≤ 4 * Real.exp (-(1 / 4 * x)) := by
  have h1 : 1 + x ≤ 4 * Real.exp (x / 4) := by
    have := Real.add_one_le_exp (x / 4)
    nlinarith
  calc (1 + x) * Real.exp (-(x / 2)) ≤ 4 * Real.exp (x / 4) * Real.exp (-(x / 2)) := by gcongr
    _ = 4 * Real.exp (-(1 / 4 * x)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

namespace Good

variable {A : ℝ} {Φ : ℝ → ℝ} (H : Good A Φ)
include H

theorem A_nonneg : 0 ≤ A := by
  have h := (abs_nonneg _).trans (H.le 1 (mem_Ioi.2 one_pos))
  exact nonneg_of_mul_nonneg_left h (by positivity)

theorem sq_bound : ∀ x ∈ Ioi (0 : ℝ), |x ^ 2 * Φ x| ≤ 32 * A * Real.exp (-(1 / 4 * x)) := fun x hx => by
  have hx : 0 < x := hx
  rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  calc x ^ 2 * |Φ x| ≤ x ^ 2 * (A * ((1 + x⁻¹) * Real.exp (-(x / 2)))) := by gcongr; exact H.le x hx
    _ = A * ((x ^ 2 + x) * Real.exp (-(x / 2))) := by field_simp
    _ ≤ A * (32 * Real.exp (-(1 / 4 * x))) := mul_le_mul_of_nonneg_left (poly_exp_le hx) H.A_nonneg
    _ = _ := by ring

theorem lin_bound : ∀ x ∈ Ioi (0 : ℝ), |x * Φ x| ≤ 4 * A * Real.exp (-(1 / 4 * x)) := fun x hx => by
  have hx : 0 < x := hx
  rw [abs_mul, abs_of_pos hx]
  calc x * |Φ x| ≤ x * (A * ((1 + x⁻¹) * Real.exp (-(x / 2)))) := by gcongr; exact H.le x hx
    _ = A * ((1 + x) * Real.exp (-(x / 2))) := by field_simp; ring
    _ ≤ A * (4 * Real.exp (-(1 / 4 * x))) := mul_le_mul_of_nonneg_left (lin_exp_le x) H.A_nonneg
    _ = _ := by ring

end Good

theorem bose_le {x : ℝ} (hx : 0 < x) : bose x ≤ x⁻¹ * Real.exp (-(x / 2)) := planck_le hx

theorem heatF_le {x : ℝ} (hx : 0 < x) : heatF x ≤ Real.exp (-(x / 2)) := by
  calc heatF x ≤ x * (x⁻¹ * Real.exp (-(x / 2))) := mul_le_mul_of_nonneg_left (bose_le hx) hx.le
    _ = _ := by field_simp

theorem logZ_le {x : ℝ} (hx : 0 < x) : logZ x ≤ x⁻¹ * Real.exp (-(x / 2)) := by
  have h : logZ x = Real.log (1 + bose x) := by rw [one_add_bose hx, Real.log_inv, logZ]
  rw [h]
  exact ((Real.log_le_sub_one_of_pos (by have := bose_pos hx; positivity)).trans (by linarith)).trans (bose_le hx)

theorem logZ_cont : ContinuousOn logZ (Ioi 0) := fun x hx => by
  have h : ContinuousAt (fun x : ℝ => 1 - Real.exp (-x)) x := by fun_prop
  exact (h.log (one_sub_pos hx).ne').neg.continuousWithinAt

theorem good_heat : Good 1 heatF := ⟨heatF_cont, fun x hx => by
  have hx : 0 < x := hx
  rw [abs_of_pos (heatF_pos hx), one_mul]
  refine (heatF_le hx).trans ?_
  have : 0 < x⁻¹ * Real.exp (-(x / 2)) := by positivity
  linarith⟩

theorem good_logZ : Good 1 logZ := ⟨logZ_cont, fun x hx => by
  have hx : 0 < x := hx
  rw [abs_of_pos (logZ_pos hx), one_mul]
  refine (logZ_le hx).trans ?_
  have := Real.exp_pos (-(x / 2))
  linarith⟩

theorem good_ent : Good 1 entF := ⟨entF_cont, fun x hx => by
  have hx : 0 < x := hx
  have h0 : 0 < entF x := by rw [entF_eq hx]; exact add_pos (heatF_pos hx) (logZ_pos hx)
  rw [abs_of_pos h0, one_mul, entF_eq hx]
  linarith [heatF_le hx, logZ_le hx]⟩

/-- From an ordinary mode to one that holds at most one quantum. -/
def fermiOf (Φ : ℝ → ℝ) (x : ℝ) : ℝ := Φ x - Φ (2 * x)

theorem Good.fermi {A : ℝ} {Φ : ℝ → ℝ} (H : Good A Φ) : Good (2 * A) (fermiOf Φ) := by
  refine ⟨H.cont.sub (H.cont.comp (by fun_prop) fun x (hx : 0 < x) => show 0 < 2 * x from mul_pos two_pos hx), fun x hx => ?_⟩
  have hx : 0 < x := hx
  have hA := H.A_nonneg
  have h1 := H.le x hx
  have h2 := H.le (2 * x) (mul_pos two_pos hx)
  have h3 : (1 + (2 * x)⁻¹) * Real.exp (-(2 * x / 2)) ≤ (1 + x⁻¹) * Real.exp (-(x / 2)) := by
    have e1 : (2 * x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx (by linarith)
    have e2 : Real.exp (-(2 * x / 2)) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.2 (by linarith)
    gcongr
  have h4 := mul_le_mul_of_nonneg_left h3 hA
  calc |fermiOf Φ x| ≤ |Φ x| + |Φ (2 * x)| := abs_sub _ _
    _ ≤ _ := by linarith

/-! ## 2. Sums over the modes of the sphere -/

/-- The sum of `Φ` over the modes: `g ν² − c` of them at `ν = δ, δ + 1, …`, with frequency over temperature `h ν`. -/
def modeSum (Φ : ℝ → ℝ) (g c δ h : ℝ) : ℝ := ∑' k : ℕ, (g * ((k : ℝ) + δ) ^ 2 - c) * Φ (h * ((k : ℝ) + δ))

section sums

variable {A : ℝ} {Φ : ℝ → ℝ} (H : Good A Φ) {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
include H hδ hh

theorem summable_sq : Summable fun k : ℕ => ((k : ℝ) + δ) ^ 2 * Φ (h * ((k : ℝ) + δ)) :=
  ((summable_bound (by norm_num) H.sq_bound hh hδ).mul_left ((h ^ 2)⁻¹)).congr fun k => by field_simp

theorem summable_one : Summable fun k : ℕ => Φ (h * ((k : ℝ) + δ)) := by
  have s := ((summable_bound (by norm_num) H.lin_bound hh hδ).norm).mul_left ((h * δ)⁻¹)
  refine Summable.of_norm_bounded s fun k => ?_
  have hx : 0 < h * ((k : ℝ) + δ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hx, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  nlinarith

theorem summable_mode (g c : ℝ) : Summable fun k : ℕ => (g * ((k : ℝ) + δ) ^ 2 - c) * Φ (h * ((k : ℝ) + δ)) :=
  (((summable_sq H hδ hh).mul_left g).sub ((summable_one H hδ hh).mul_left c)).congr fun k => by ring

theorem modeSum_eq (g c : ℝ) : modeSum Φ g c δ h = g * ∑' k : ℕ, ((k : ℝ) + δ) ^ 2 * Φ (h * ((k : ℝ) + δ)) - c * ∑' k : ℕ, Φ (h * ((k : ℝ) + δ)) := by
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((summable_sq H hδ hh).mul_left g).tsum_sub ((summable_one H hδ hh).mul_left c)]
  exact tsum_congr fun k => by ring

end sums

/-- **The high-temperature limit**: `h³` times the sum is `g ∫₀^∞ x² Φ`; the `c` missing modes do not count. -/
theorem modeSum_limit {A : ℝ} {Φ : ℝ → ℝ} (H : Good A Φ) {δ : ℝ} (hδ : δ = 1 ∨ δ = 1 / 2) (g c : ℝ) :
    Tendsto (fun h => h ^ 3 * modeSum Φ g c δ h) (𝓝[>] 0) (𝓝 (g * ∫ x in Ioi (0 : ℝ), x ^ 2 * Φ x)) := by
  have hd : 0 < δ := by rcases hδ with rfl | rfl <;> norm_num
  have c2 : ContinuousOn (fun x => x ^ 2 * Φ x) (Ioi 0) := (continuousOn_pow 2).mul H.cont
  have c1 : ContinuousOn (fun x => x * |Φ x|) (Ioi 0) := continuousOn_id.mul H.cont.abs
  have b1 : ∀ x ∈ Ioi (0 : ℝ), |x * (|Φ x|)| ≤ 4 * A * Real.exp (-(1 / 4 * x)) := fun x hx => by
    have := H.lin_bound x hx
    rwa [abs_mul, ← abs_abs (Φ x), ← abs_mul] at this
  have q : (0 : ℝ) < 1 / 4 := by norm_num
  have l2 : Tendsto (fun h => h * ∑' k : ℕ, (h * ((k : ℝ) + δ)) ^ 2 * Φ (h * ((k : ℝ) + δ))) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), x ^ 2 * Φ x)) := by
    rcases hδ with rfl | rfl
    · exact tendsto_mesh_bound q c2 H.sq_bound
    · exact tendsto_mesh_half q c2 H.sq_bound
  have l1 : Tendsto (fun h => h * ∑' k : ℕ, h * ((k : ℝ) + δ) * |Φ (h * ((k : ℝ) + δ))|) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), x * |Φ x|)) := by
    rcases hδ with rfl | rfl
    · exact tendsto_mesh_bound q c1 b1
    · exact tendsto_mesh_half q c1 b1
  have t0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have l0 : Tendsto (fun h => h ^ 3 * ∑' k : ℕ, Φ (h * ((k : ℝ) + δ))) (𝓝[>] 0) (𝓝 0) := by
    have l3 := (t0.mul l1).mul_const δ⁻¹
    rw [zero_mul, zero_mul] at l3
    refine squeeze_zero_norm' ?_ l3
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : 0 < h := hh
    have s := summable_one H hd hh
    have s1 : Summable fun k : ℕ => h * ((k : ℝ) + δ) * |Φ (h * ((k : ℝ) + δ))| := summable_bound q b1 hh hd
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    have k1 : ‖∑' k : ℕ, Φ (h * ((k : ℝ) + δ))‖ ≤ ∑' k : ℕ, (h * δ)⁻¹ * (h * ((k : ℝ) + δ) * |Φ (h * ((k : ℝ) + δ))|) := by
      refine (norm_tsum_le_tsum_norm s.norm).trans (Summable.tsum_le_tsum (fun k => ?_) s.norm (s1.mul_left _))
      rw [Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith
    rw [tsum_mul_left] at k1
    calc h ^ 3 * ‖∑' k : ℕ, Φ (h * ((k : ℝ) + δ))‖ ≤ h ^ 3 * ((h * δ)⁻¹ * ∑' k : ℕ, h * ((k : ℝ) + δ) * |Φ (h * ((k : ℝ) + δ))|) := by gcongr
      _ = _ := by field_simp
  have l := (l2.const_mul g).sub (l0.const_mul c)
  rw [mul_zero, sub_zero] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [modeSum_eq H hd hh]
  have e : ∑' k : ℕ, (h * ((k : ℝ) + δ)) ^ 2 * Φ (h * ((k : ℝ) + δ)) = h ^ 2 * ∑' k : ℕ, ((k : ℝ) + δ) ^ 2 * Φ (h * ((k : ℝ) + δ)) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k => by ring
  rw [e]; ring

/-! ## 3. The gas -/

/-- The entropy of the radiation on the sphere of curvature `κ` at the temperature `T` (both in conformal time). -/
def gasEntropy (g c f κ T : ℝ) : ℝ := modeSum entF g c 1 (√κ / T) + modeSum (fermiOf entF) f (f / 4) (1 / 2) (√κ / T)

/-- Its energy, above the lowest state. -/
def gasEnergy (g c f κ T : ℝ) : ℝ := T * (modeSum heatF g c 1 (√κ / T) + modeSum (fermiOf heatF) f (f / 4) (1 / 2) (√κ / T))

/-- The logarithm of its partition function. -/
def gasLogZ (g c f κ T : ℝ) : ℝ := modeSum logZ g c 1 (√κ / T) + modeSum (fermiOf logZ) f (f / 4) (1 / 2) (√κ / T)

variable {g c f κ T : ℝ}

/-- The energy is `∑ (modes) · ω · (mean number of quanta)`, Planck's law. -/
theorem gasEnergy_planck (hκ : 0 < κ) (hT : 0 < T) : gasEnergy g c f κ T =
    ∑' k : ℕ, (g * ((k : ℝ) + 1) ^ 2 - c) * (√κ * ((k : ℝ) + 1) * bose (√κ * ((k : ℝ) + 1) / T)) +
    ∑' k : ℕ, (f * ((k : ℝ) + 1 / 2) ^ 2 - f / 4) * (√κ * ((k : ℝ) + 1 / 2) * fermi (√κ * ((k : ℝ) + 1 / 2) / T)) := by
  have hs := Real.sqrt_pos.2 hκ
  rw [gasEnergy, mul_add, modeSum, modeSum, ← tsum_mul_left, ← tsum_mul_left]
  congr 1 <;> refine tsum_congr fun k => ?_
  · rw [heatF, show √κ / T * ((k : ℝ) + 1) = √κ * ((k : ℝ) + 1) / T by ring]; field_simp
  · rw [fermiOf, ← heat_fermi (by positivity), show √κ / T * ((k : ℝ) + 1 / 2) = √κ * ((k : ℝ) + 1 / 2) / T by ring]; field_simp

/-- **The entropy is the sum of `−p log p` over the Boltzmann weights** of each mode of frequency `ω` at the temperature `T`: all numbers of quanta for a boson, none or one for a fermion. -/
theorem gasEntropy_boltzmann (hκ : 0 < κ) (hT : 0 < T) : gasEntropy g c f κ T =
    ∑' k : ℕ, (g * ((k : ℝ) + 1) ^ 2 - c) * ∑' j : ℕ, Real.negMulLog (weight (√κ * ((k : ℝ) + 1)) (1 / T) j) +
    ∑' k : ℕ, (f * ((k : ℝ) + 1 / 2) ^ 2 - f / 4) * Real.binEntropy (fermi (√κ * ((k : ℝ) + 1 / 2) / T)) := by
  have hs := Real.sqrt_pos.2 hκ
  rw [gasEntropy, modeSum, modeSum]
  congr 1 <;> refine tsum_congr fun k => ?_
  · rw [(mode_thermal (ω := √κ * ((k : ℝ) + 1)) (t := 1 / T) (by positivity) (by positivity)).2.2.2.tsum_eq,
      show √κ * ((k : ℝ) + 1) * (1 / T) = √κ / T * ((k : ℝ) + 1) by ring]
    rfl
  · rw [ent_fermi (by positivity), fermiOf, show √κ / T * ((k : ℝ) + 1 / 2) = √κ * ((k : ℝ) + 1 / 2) / T by ring]

/-- **`S = U/T + log Z`.** -/
theorem gasEntropy_eq (hκ : 0 < κ) (hT : 0 < T) : gasEntropy g c f κ T = gasEnergy g c f κ T / T + gasLogZ g c f κ T := by
  have hh : 0 < √κ / T := div_pos (Real.sqrt_pos.2 hκ) hT
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have e1 : modeSum entF g c 1 (√κ / T) = modeSum heatF g c 1 (√κ / T) + modeSum logZ g c 1 (√κ / T) := by
    rw [modeSum, modeSum, modeSum, ← (summable_mode good_heat one_pos hh g c).tsum_add (summable_mode good_logZ one_pos hh g c)]
    exact tsum_congr fun k => by rw [entF_eq (by positivity)]; ring
  have e2 : modeSum (fermiOf entF) f (f / 4) (1 / 2) (√κ / T) = modeSum (fermiOf heatF) f (f / 4) (1 / 2) (√κ / T) + modeSum (fermiOf logZ) f (f / 4) (1 / 2) (√κ / T) := by
    rw [modeSum, modeSum, modeSum, ← (summable_mode good_heat.fermi half hh f _).tsum_add (summable_mode good_logZ.fermi half hh f _)]
    exact tsum_congr fun k => by rw [fermiOf, fermiOf, fermiOf, entF_eq (by positivity), entF_eq (by positivity)]; ring
  rw [gasEntropy, gasEnergy, gasLogZ, e1, e2, mul_div_cancel_left₀ _ hT.ne']; ring

/-- **The trace of `e^{−H/T}` is `e^{S − U/T}`**: the product over the modes of their partition functions, `1/(1 − e^{−ω/T})` for a boson and `1 + e^{−ω/T}` for a fermion. -/
theorem gas_trace (hκ : 0 < κ) (hT : 0 < T) :
    HasProd (fun k : ℕ => (1 / (1 - Real.exp (-(√κ / T * ((k : ℝ) + 1))))) ^ (g * ((k : ℝ) + 1) ^ 2 - c) *
      (1 + Real.exp (-(√κ / T * ((k : ℝ) + 1 / 2)))) ^ (f * ((k : ℝ) + 1 / 2) ^ 2 - f / 4)) (Real.exp (gasEntropy g c f κ T - gasEnergy g c f κ T / T)) := by
  have hh : 0 < √κ / T := div_pos (Real.sqrt_pos.2 hκ) hT
  have h1 := (summable_mode good_logZ one_pos hh g c).hasSum
  have h2 := (summable_mode good_logZ.fermi (by norm_num : (0 : ℝ) < 1 / 2) hh f (f / 4)).hasSum
  have h3 := (h1.add h2).rexp
  rw [show gasEntropy g c f κ T - gasEnergy g c f κ T / T = gasLogZ g c f κ T by rw [gasEntropy_eq hκ hT]; ring]
  refine h3.congr_fun fun k => ?_
  have x1 : 0 < √κ / T * ((k : ℝ) + 1) := by positivity
  have x2 : 0 < √κ / T * ((k : ℝ) + 1 / 2) := by positivity
  simp only [Function.comp]
  rw [Real.exp_add, Real.rpow_def_of_pos (by have := one_sub_pos x1; positivity), Real.rpow_def_of_pos (by positivity), logZ_fermi x2, one_div, Real.log_inv, fermiOf]
  congr 2
  · rw [logZ]; ring
  · ring

/-- **The high-temperature limits**, as `h = √κ/T → 0`. -/
theorem gas_limits (g c f : ℝ) :
    Tendsto (fun h => h ^ 3 * (modeSum entF g c 1 h + modeSum (fermiOf entF) f (f / 4) (1 / 2) h)) (𝓝[>] 0) (𝓝 (4 * Real.pi ^ 4 / 45 * (g + 7 / 8 * f))) ∧
    Tendsto (fun h => h ^ 3 * (modeSum heatF g c 1 h + modeSum (fermiOf heatF) f (f / 4) (1 / 2) h)) (𝓝[>] 0) (𝓝 (Real.pi ^ 4 / 15 * (g + 7 / 8 * f))) := by
  constructor
  · have h1 := (modeSum_limit good_ent (Or.inl rfl) g c).add (modeSum_limit good_ent.fermi (Or.inr rfl) f (f / 4))
    have h2 := (integral_sq_fermi integral_sq_ent.1).2
    rw [integral_sq_ent.2] at h2
    simp only [fermiOf] at h1 ⊢
    rw [h2, integral_sq_ent.2] at h1
    refine (h1.congr fun h => by ring).trans (le_of_eq ?_)
    congr 1; ring
  · have h1 := (modeSum_limit good_heat (Or.inl rfl) g c).add (modeSum_limit good_heat.fermi (Or.inr rfl) f (f / 4))
    have h2 := (integral_sq_fermi integral_sq_heat.1).2
    rw [integral_sq_heat.2] at h2
    simp only [fermiOf] at h1 ⊢
    rw [h2, integral_sq_heat.2] at h1
    refine (h1.congr fun h => by ring).trans (le_of_eq ?_)
    congr 1; ring

/-! ## 4. The first law -/

/-- `x² B (1 + B)`: the heat capacity of a mode. -/
def capF (x : ℝ) : ℝ := x ^ 2 * (bose x * (1 + bose x))

theorem capF_bound {x : ℝ} (hx : 0 < x) : |capF x| ≤ 4 * Real.exp (-(1 / 4 * x)) := by
  have hB := bose_pos hx
  have h1 := heatF_le hx
  have h2 : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [abs_of_pos (by unfold capF; positivity)]
  have e : capF x = heatF x * (x + heatF x) := by unfold capF heatF; ring
  have h0 := (heatF_pos hx).le
  rw [e]
  calc heatF x * (x + heatF x) ≤ Real.exp (-(x / 2)) * (x + 1) := by gcongr; linarith
    _ = (1 + x) * Real.exp (-(x / 2)) := by ring
    _ ≤ _ := lin_exp_le x

theorem deriv_ent {x : ℝ} (hx : 0 < x) : HasDerivAt entF (-(capF x) / x) x := by
  have h := (hasDerivAt_entr_bose (ω := x) (t := 1) hx one_pos)
  rw [mul_one] at h
  refine (h.comp x (hasDerivAt_bose hx)).congr_deriv ?_
  unfold capF; field_simp

theorem deriv_heat {x : ℝ} (hx : 0 < x) : HasDerivAt heatF ((heatF x - capF x) / x) x := by
  refine ((hasDerivAt_id x).mul (hasDerivAt_bose hx)).congr_deriv ?_
  simp only [id]; unfold capF heatF; field_simp; ring

/-- The derivative of a sum over the modes in the temperature. -/
theorem modeSum_deriv {A B : ℝ} {Φ D : ℝ → ℝ} (H : Good A Φ) (hd : ∀ x, 0 < x → HasDerivAt Φ (D x / x) x) (hb : ∀ x, 0 < x → |D x| ≤ B * Real.exp (-(1 / 4 * x)))
    (g c : ℝ) {δ s T : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hT : 0 < T) :
    Summable (fun k : ℕ => (g * ((k : ℝ) + δ) ^ 2 - c) * D (s / T * ((k : ℝ) + δ))) ∧
    HasDerivAt (fun T => modeSum Φ g c δ (s / T)) (-(modeSum D g c δ (s / T)) / T) T := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb 1 one_pos)) (Real.exp_pos _)
  set ε : ℝ := s / (8 * T) with hε
  have hε0 : 0 < ε := by positivity
  have p1 : ∀ x ∈ Ioi (0 : ℝ), |x ^ 2 * Real.exp (-x)| ≤ 32 * Real.exp (-(1 / 4 * x)) := fun x hx => by
    have hx : 0 < x := hx
    rw [abs_of_pos (by positivity)]
    refine le_trans ?_ (poly_exp_le hx)
    have : Real.exp (-x) ≤ Real.exp (-(x / 2)) := Real.exp_le_exp.2 (by linarith)
    gcongr; linarith
  have p2 : ∀ x ∈ Ioi (0 : ℝ), |Real.exp (-x)| ≤ 1 * Real.exp (-(1 * x)) := fun x _ => by rw [abs_of_pos (Real.exp_pos _), one_mul, one_mul]
  have s1 : Summable fun k : ℕ => ((k : ℝ) + δ) ^ 2 * Real.exp (-(ε * ((k : ℝ) + δ))) :=
    ((summable_bound (by norm_num) p1 hε0 hδ).mul_left (ε ^ 2)⁻¹).congr fun k => by field_simp
  have s2 : Summable fun k : ℕ => Real.exp (-(ε * ((k : ℝ) + δ))) := summable_bound one_pos p2 hε0 hδ
  have hu : Summable fun k : ℕ => (|g| * ((k : ℝ) + δ) ^ 2 + |c|) * (B * Real.exp (-(ε * ((k : ℝ) + δ)))) * (2 / T) :=
    (((s1.mul_left (|g| * B)).add (s2.mul_left (|c| * B))).mul_right (2 / T)).congr fun k => by ring
  have key : ∀ (k : ℕ) (y : ℝ), y ∈ Ioo (T / 2) (2 * T) → |(g * ((k : ℝ) + δ) ^ 2 - c) * D (s / y * ((k : ℝ) + δ))| ≤ (|g| * ((k : ℝ) + δ) ^ 2 + |c|) * (B * Real.exp (-(ε * ((k : ℝ) + δ)))) := by
    intro k y hy
    have hy0 : 0 < y := lt_trans (by positivity) hy.1
    have hν : (0 : ℝ) < (k : ℝ) + δ := by positivity
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg ((k : ℝ) + δ))]
    · refine (hb _ (by positivity)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hB)
      have e1 : ε ≤ 1 / 4 * (s / y) := by
        rw [hε, div_le_iff₀ (by positivity)]
        have : 1 / 4 * (s / y) * (8 * T) = s * (2 * T / y) := by field_simp; ring
        rw [this]
        have : 1 ≤ 2 * T / y := by rw [le_div_iff₀ hy0]; linarith [hy.2]
        nlinarith
      calc ε * ((k : ℝ) + δ) ≤ 1 / 4 * (s / y) * ((k : ℝ) + δ) := by gcongr
        _ = _ := by ring
  have hTm : T ∈ Ioo (T / 2) (2 * T) := ⟨by linarith, by linarith⟩
  have hsum : Summable (fun k : ℕ => (g * ((k : ℝ) + δ) ^ 2 - c) * D (s / T * ((k : ℝ) + δ))) := by
    refine Summable.of_norm_bounded (hu.mul_right (T / 2)) fun k => ?_
    rw [Real.norm_eq_abs, mul_assoc _ (2 / T), show 2 / T * (T / 2) = 1 by field_simp, mul_one]
    exact key k T hTm
  refine ⟨hsum, ?_⟩
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) (y : ℝ) => (g * ((k : ℝ) + δ) ^ 2 - c) * Φ (s / y * ((k : ℝ) + δ)))
    (g' := fun (k : ℕ) (y : ℝ) => -((g * ((k : ℝ) + δ) ^ 2 - c) * D (s / y * ((k : ℝ) + δ))) / y) hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ hTm
    (summable_mode H hδ (div_pos hs hT) g c) hTm
  · refine h.congr_deriv ?_
    rw [tsum_div_const, tsum_neg]; rfl
  · intro k y hy
    have hy0 : 0 < y := lt_trans (by positivity) hy.1
    have hx : 0 < s / y * ((k : ℝ) + δ) := by positivity
    have h1 : HasDerivAt (fun y => s / y * ((k : ℝ) + δ)) (-(s / y ^ 2) * ((k : ℝ) + δ)) y := by
      have := ((hasDerivAt_inv hy0.ne').const_mul s).mul_const ((k : ℝ) + δ)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [div_eq_mul_inv])
      field_simp
    refine (((hd _ hx).comp y h1).const_mul (g * ((k : ℝ) + δ) ^ 2 - c)).congr_deriv ?_
    have : (k : ℝ) + δ ≠ 0 := by positivity
    field_simp
  · intro k y hy
    have hy0 : 0 < y := lt_trans (by positivity) hy.1
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hy0, div_eq_mul_inv]
    refine mul_le_mul (key k y hy) ?_ (by positivity) (by positivity)
    rw [inv_le_comm₀ hy0 (by positivity), inv_div]
    exact hy.1.le

theorem fermi_deriv {Φ D : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt Φ (D x / x) x) : ∀ x, 0 < x → HasDerivAt (fermiOf Φ) (fermiOf D x / x) x := fun x hx => by
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  refine ((hd x hx).sub ((hd (2 * x) (by positivity)).comp x h2)).congr_deriv ?_
  rw [fermiOf]; field_simp

theorem fermi_bound {B : ℝ} {D : ℝ → ℝ} (hb : ∀ x, 0 < x → |D x| ≤ B * Real.exp (-(1 / 4 * x))) : ∀ x, 0 < x → |fermiOf D x| ≤ 2 * B * Real.exp (-(1 / 4 * x)) := fun x hx => by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb 1 one_pos)) (Real.exp_pos _)
  have h1 := hb x hx
  have h2 := (hb (2 * x) (by positivity)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith : -(1 / 4 * (2 * x)) ≤ -(1 / 4 * x))) hB)
  calc |fermiOf D x| ≤ |D x| + |D (2 * x)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- **The first law of the radiation, exactly**: `dU = T dS` at every temperature, on a sphere of any size. -/
theorem gas_first_law (g c f : ℝ) (hκ : 0 < κ) (hT : 0 < T) :
    ∃ dS : ℝ, HasDerivAt (gasEntropy g c f κ) dS T ∧ HasDerivAt (gasEnergy g c f κ) (T * dS) T := by
  have hs := Real.sqrt_pos.2 hκ
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have bE : ∀ x, 0 < x → |-(capF x)| ≤ 4 * Real.exp (-(1 / 4 * x)) := fun x hx => by rw [abs_neg]; exact capF_bound hx
  have bH : ∀ x, 0 < x → |heatF x - capF x| ≤ 5 * Real.exp (-(1 / 4 * x)) := fun x hx => by
    have h1 := capF_bound hx
    have h2 : heatF x ≤ Real.exp (-(1 / 4 * x)) := (heatF_le hx).trans (Real.exp_le_exp.2 (by linarith))
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (heatF_pos hx)]; linarith
  obtain ⟨-, d1⟩ := modeSum_deriv good_ent (fun x hx => deriv_ent hx) bE g c one_pos hs hT
  obtain ⟨-, d2⟩ := modeSum_deriv good_ent.fermi (fermi_deriv fun x hx => deriv_ent hx) (fermi_bound bE) f (f / 4) half hs hT
  obtain ⟨t3, d3⟩ := modeSum_deriv good_heat (fun x hx => deriv_heat hx) bH g c one_pos hs hT
  obtain ⟨t4, d4⟩ := modeSum_deriv good_heat.fermi (fermi_deriv fun x hx => deriv_heat hx) (fermi_bound bH) f (f / 4) half hs hT
  have hh : 0 < √κ / T := div_pos hs hT
  refine ⟨_, d1.add d2, ((hasDerivAt_id T).mul (d3.add d4)).congr_deriv ?_⟩
  have e1 : -(modeSum (fun x => -(capF x)) g c 1 (√κ / T)) = modeSum heatF g c 1 (√κ / T) - modeSum (fun x => heatF x - capF x) g c 1 (√κ / T) := by
    rw [modeSum, modeSum, modeSum, ← (summable_mode good_heat one_pos hh g c).tsum_sub t3, ← tsum_neg]
    exact tsum_congr fun k => by ring
  have e2 : -(modeSum (fermiOf fun x => -(capF x)) f (f / 4) (1 / 2) (√κ / T)) =
      modeSum (fermiOf heatF) f (f / 4) (1 / 2) (√κ / T) - modeSum (fermiOf fun x => heatF x - capF x) f (f / 4) (1 / 2) (√κ / T) := by
    rw [modeSum, modeSum, modeSum, ← (summable_mode good_heat.fermi half hh f _).tsum_sub t4, ← tsum_neg]
    exact tsum_congr fun k => by simp only [fermiOf]; ring
  simp only [id, Pi.add_apply]
  rw [e1, e2]
  field_simp
  ring

end RH.RadiationEntropy
