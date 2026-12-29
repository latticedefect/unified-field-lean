import Vendor.Whole.Dec28.DensityFabric.ConnesJoin
import Vendor.Whole.Dec28.DensityFabric.GroundState
import Vendor.Whole.Dec14.GapSurvival.GapSurvival

/-!
# σ is the defect: the purity of a prime's density is a doubling defect

Tom, 2026-12-28: "thats perfect that sigma is the defect", "Prove it".

The density of a prime at `σ` is Poisson's kernel of radius `r = p^{−σ} = e^{−σ log p}`, turned to the Satake angle. Its Fourier
coefficients are `r^{|n|} e^{−inθ_p}` (`density_charge`), so its purity, the mean of its square, is `Σ_n r^{2|n|}` by Parseval. The
tree's doubling defect (`RH.GapSurvival.doublingDefect`, `p(t) = 2 log Z(t) − log Z(2t)`, the collision entropy of the Gibbs state
by `doublingDefect_eq`) is the same number for one Bose mode of energy `log p` at `β = 2σ`.

* **`integral_sq_poissonK`**: `∫₀^{2π} P_r² = 2π (1 + r²)/(1 − r²)` (the series `P_r = 1 + 2Σ rᵏ cos kθ`, `hasSum_tower`, integrated
  term by term against `P_r` by dominated convergence, with the harmonics `integral_cos_mul_poissonK`).
* `purity lam σ p = (1/2π) ∫₀^{2π} ρ_p²`; **`purity_eq`**: `(1 + p^{−2σ})/(1 − p^{−2σ})`, the same for every wave;
  **`purity_eq_coth`**: `coth(σ log p)`.
* `boseZ p β = (1 − p^{−β})⁻¹`, **`hasSum_boseZ`**: `= Σ_n e^{−β n log p}`, the partition function of one Bose mode of energy `log p`.
* **`bose_doubling`**: `2 log Z_p(2σ) − log Z_p(4σ) = log purity`. **`doublingDefect_bose_tendsto`**: the tree's
  `RH.GapSurvival.doublingDefect` of the mode with occupation numbers `0, …, N`, at `t = 2σ`, tends to `log purity` as `N → ∞`.
* **`log_purity_le`**: `0 ≤ log purity ≤ 2r²/(1 − r²)`: for large `σ` the defect is `2e^{−(log p)(2σ)}` to first order, the bound
  `doublingDefect_le` of a two-level system with gap `d = log p` at `t = 2σ`.
* **`purity_hasProd`**: `∏_p purity_p = ζ(2σ)²/ζ(4σ)` for `σ > ½`. `primonZ β = Σ_n n^{−β}` (Julia's primon gas, `primonZ_eq`:
  `= ζ(β)`); **`totalDefect_eq_doubling`**: `Σ_p log purity_p = 2 log Z(2σ) − log Z(4σ)` with `Z = primonZ`: the sum over the primes of
  the densities' defects is the doubling defect of the primon gas at `β = 2σ`.

**What it teaches.** `σ` enters the density only through `r = e^{−σ log p}`, and its purity is `coth(σ log p)`: a function of the
defect `σ log p` alone, blind to the wave. Read through the charge, it is the inverse collision probability of one Bose mode of energy
`log p` at inverse temperature `2σ`: a density sharp in the angle is a mode spread over its occupation numbers. As `σ → ∞` the mode
freezes into its ground state and the defect falls off as `2e^{−2σ log p}`, the gap bound of `GapSurvival`; as `σ → 0`, the line
`Re s = ½` in Hartnoll and Yang's variable, `coth(σ log p)` is unbounded and the density is a point mass. Over all the primes the
defects add up to the doubling defect of the primon gas, `2 log ζ(2σ) − log ζ(4σ)`, which is infinite at `σ = ½`, the pole of
`ζ(2σ)` where the ground state of all the primes sits (`ground_state_at_critical_line`). The Connes–van Suijlekom gap of the same
density is `2π(1 − e^{−σ log p})` (`class_H2`): the same `σ log p` opens the gap and sets the defect.

**What is not trivial and what is.** `purity_eq` is Parseval for Poisson's kernel, proved here by dominated convergence;
`bose_doubling` and `purity_eq_coth` are algebra once it is known; `doublingDefect_bose_tendsto` uses the tree's definition by name;
`purity_hasProd` and `totalDefect_eq_doubling` are Euler's product. The purity does not depend on the wave.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real MeasureTheory Filter Topology RH.DensityFunctional RH.PrimeLayer
open RH.Hammer.WeilCohnElkies (poissonK)

/-! ## 1. The purity of Poisson's kernel -/

theorem poissonK_le_bound {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : poissonK r θ ≤ (1 + r) / (1 - r) := by
  have hd := denom_pos h0 h1 θ
  unfold poissonK
  rw [div_le_div_iff₀ hd (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 + r)) (sub_nonneg.mpr (Real.cos_le_one θ))]

/-- **Parseval for Poisson's kernel**: `∫₀^{2π} P_r² = 2π (1 + r²)/(1 − r²)`. -/
theorem integral_sq_poissonK {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∫ θ in (0 : ℝ)..2 * π, poissonK r θ ^ 2 = 2 * π * ((1 + r ^ 2) / (1 - r ^ 2)) := by
  have hc := continuous_poissonK h0.le h1
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hn : 0 < 1 - r ^ 2 := by linarith
  have hds := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 2 * π)
    (F := fun (k : ℕ) θ => r ^ (k + 1) * Real.cos ((k + 1 : ℕ) * θ) * poissonK r θ)
    (f := fun θ => (poissonK r θ - 1) / 2 * poissonK r θ)
    (fun k _ => r ^ (k + 1) * ((1 + r) / (1 - r)))
    (fun k => (by fun_prop : Continuous fun θ => r ^ (k + 1) * Real.cos ((k + 1 : ℕ) * θ) * poissonK r θ).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun θ _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos h0 _), abs_of_pos (poissonK_pos h0.le h1 θ)]
      calc r ^ (k + 1) * |Real.cos ((k + 1 : ℕ) * θ)| * poissonK r θ ≤ r ^ (k + 1) * 1 * ((1 + r) / (1 - r)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_pos h0 _).le)
              (poissonK_le_bound h0.le h1 θ) (poissonK_pos h0.le h1 θ).le (by positivity)
        _ = r ^ (k + 1) * ((1 + r) / (1 - r)) := by ring)
    (Filter.Eventually.of_forall fun θ _ =>
      ((summable_geometric_of_lt_one h0.le h1).mul_left (r * ((1 + r) / (1 - r)))).congr fun n => by ring)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => (RH.Hammer.WeilCohnElkies.hasSum_tower h0.le h1 θ).mul_right (poissonK r θ))
  have hk : ∀ k : ℕ, ∫ θ in (0 : ℝ)..2 * π, r ^ (k + 1) * Real.cos ((k + 1 : ℕ) * θ) * poissonK r θ =
      2 * π * (r ^ 2) ^ (k + 1) := by
    intro k
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_poissonK h0 h1]
    ring
  simp only [hk] at hds
  have hg : HasSum (fun k : ℕ => 2 * π * (r ^ 2) ^ (k + 1)) (2 * π * (r ^ 2 / (1 - r ^ 2))) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hr2).mul_left (2 * π * r ^ 2)
    convert this using 1
    · funext k; ring
    · field_simp
  have hf := hds.unique hg
  have hii : IntervalIntegrable (fun θ => poissonK r θ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ => poissonK r θ ^ 2).intervalIntegrable _ _
  have e : (fun θ => (poissonK r θ - 1) / 2 * poissonK r θ) = fun θ => (poissonK r θ ^ 2 - poissonK r θ) / 2 := by
    funext θ; ring
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_sub hii (hc.intervalIntegrable _ _),
    integral_poissonK h0.le h1] at hf
  have hJ : ∫ θ in (0 : ℝ)..2 * π, poissonK r θ ^ 2 = 2 * π + 2 * (2 * π * (r ^ 2 / (1 - r ^ 2))) := by linarith
  rw [hJ]
  field_simp
  ring

/-! ## 2. The purity of a prime's density -/

/-- **The purity of the density**, the mean of its square round the circle. -/
def purity (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) : ℝ := (∫ θ in (0 : ℝ)..2 * π, density lam σ p θ ^ 2) / (2 * π)

/-- **The purity is `(1 + p^{−2σ})/(1 − p^{−2σ})`**, the same for every wave. -/
theorem purity_eq (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    purity lam σ p = (1 + ((p : ℝ) ^ (-σ)) ^ 2) / (1 - ((p : ℝ) ^ (-σ)) ^ 2) := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  have hper : Function.Periodic (fun φ => poissonK ((p : ℝ) ^ (-σ)) φ ^ 2) (2 * π) := fun φ => by
    show poissonK ((p : ℝ) ^ (-σ)) (φ + 2 * π) ^ 2 = poissonK ((p : ℝ) ^ (-σ)) φ ^ 2
    rw [periodic_poissonK]
  have hs := integral_shift hper (angle lam p)
  unfold purity density
  rw [hs, integral_sq_poissonK h0 h1]
  field_simp

/-- **The purity is `coth(σ log p)`**: a function of the defect `σ log p` alone. -/
theorem purity_eq_coth (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    purity lam σ p = Real.cosh (σ * Real.log p) / Real.sinh (σ * Real.log p) := by
  rw [purity_eq lam hp hσ]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx : 0 < σ * Real.log p := mul_pos hσ (Real.log_pos (by exact_mod_cast hp.one_lt))
  have hr : (p : ℝ) ^ (-σ) = Real.exp (-(σ * Real.log p)) := by
    rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  rw [hr, Real.cosh_eq, Real.sinh_eq]
  set x := σ * Real.log p
  have hu0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hu1 : Real.exp (-x) < 1 := by
    have := Real.exp_lt_exp.mpr (show -x < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  have hu : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hd : 1 - Real.exp (-x) ^ 2 ≠ 0 := by nlinarith
  have hs : (Real.exp x - Real.exp (-x)) / 2 ≠ 0 := by
    have : 0 < Real.exp x - Real.exp (-x) := by linarith
    positivity
  rw [div_eq_div_iff hd hs]
  linear_combination (Real.exp (-x)) * hu

theorem one_le_purity (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) : 1 ≤ purity lam σ p := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  have hn : 0 < 1 - ((p : ℝ) ^ (-σ)) ^ 2 := by nlinarith
  rw [purity_eq lam hp hσ, le_div_iff₀ hn]
  nlinarith [sq_nonneg ((p : ℝ) ^ (-σ))]

/-! ## 3. One Bose mode, and the tree's doubling defect -/

/-- **One Bose mode of energy `log p`** at inverse temperature `β`: `Z_p(β) = (1 − p^{−β})⁻¹`. -/
def boseZ (p : ℕ) (β : ℝ) : ℝ := (1 - (p : ℝ) ^ (-β))⁻¹

/-- `Z_p(β) = Σ_n e^{−β n log p}`. -/
theorem hasSum_boseZ {p : ℕ} (hp : p.Prime) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n : ℕ => Real.exp (-(β * ((n : ℝ) * Real.log p)))) (boseZ p β) := by
  obtain ⟨h0, h1⟩ := radius_mem hp hβ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e : ∀ n : ℕ, Real.exp (-(β * ((n : ℝ) * Real.log p))) = ((p : ℝ) ^ (-β)) ^ n := by
    intro n
    rw [Real.rpow_def_of_pos hp0, ← Real.exp_nat_mul]; congr 1; ring
  simp only [e]
  exact hasSum_geometric_of_lt_one h0.le h1

theorem boseZ_pos {p : ℕ} (hp : p.Prime) {β : ℝ} (hβ : 0 < β) : 0 < boseZ p β := by
  obtain ⟨_, h1⟩ := radius_mem hp hβ
  exact inv_pos.mpr (by linarith)

/-- **The purity is the doubling defect of the Bose mode at `β = 2σ`**: `2 log Z_p(2σ) − log Z_p(4σ) = log purity`. -/
theorem bose_doubling (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    2 * Real.log (boseZ p (2 * σ)) - Real.log (boseZ p (2 * (2 * σ))) = Real.log (purity lam σ p) := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  set r := (p : ℝ) ^ (-σ) with hrdef
  have h2 : (p : ℝ) ^ (-(2 * σ)) = r ^ 2 := (sq_rpow_neg ⟨p, hp⟩ σ).symm
  have h4 : (p : ℝ) ^ (-(2 * (2 * σ))) = (r ^ 2) ^ 2 := by
    rw [← h2]; exact (sq_rpow_neg ⟨p, hp⟩ (2 * σ)).symm
  have hn : 0 < 1 - r ^ 2 := by nlinarith
  rw [purity_eq lam hp hσ]
  unfold boseZ
  rw [h2, h4, Real.log_inv, Real.log_inv, Real.log_div (by positivity) hn.ne',
    show 1 - (r ^ 2) ^ 2 = (1 - r ^ 2) * (1 + r ^ 2) by ring, Real.log_mul hn.ne' (by positivity)]
  ring

/-- **The tree's doubling defect of the Bose mode tends to the log of the purity**: `RH.GapSurvival.doublingDefect` of the
energies `n log p`, `n = 0, …, N`, at `t = 2σ`, tends to `log purity` as `N → ∞`. -/
theorem doublingDefect_bose_tendsto (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => RH.GapSurvival.doublingDefect (fun n : Fin (N + 1) => ((n : ℕ) : ℝ) * Real.log p) (2 * σ))
      atTop (𝓝 (Real.log (purity lam σ p))) := by
  have hZ : ∀ β : ℝ, 0 < β → Tendsto (fun N : ℕ =>
      RH.GapSurvival.partition (fun n : Fin (N + 1) => ((n : ℕ) : ℝ) * Real.log p) β) atTop (𝓝 (boseZ p β)) := by
    intro β hβ
    have h := ((hasSum_boseZ hp hβ).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine Tendsto.congr (fun N => ?_) h
    simp only [Function.comp_apply, RH.GapSurvival.partition]
    rw [Fin.sum_univ_eq_sum_range (fun n => Real.exp (-(β * ((n : ℝ) * Real.log p)))) (N + 1)]
  rw [← bose_doubling lam hp hσ]
  unfold RH.GapSurvival.doublingDefect
  have hβ1 : 0 < 2 * σ := by linarith
  have hβ2 : 0 < 2 * (2 * σ) := by linarith
  exact (((hZ _ hβ1).log (boseZ_pos hp hβ1).ne').const_mul 2).sub ((hZ _ hβ2).log (boseZ_pos hp hβ2).ne')

/-- **The defect falls off as `2e^{−(log p)(2σ)}`**: `0 ≤ log purity ≤ 2r²/(1 − r²)`, `r² = p^{−2σ}`. -/
theorem log_purity_le (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ Real.log (purity lam σ p) ∧
      Real.log (purity lam σ p) ≤ 2 * ((p : ℝ) ^ (-σ)) ^ 2 / (1 - ((p : ℝ) ^ (-σ)) ^ 2) := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  have hn : 0 < 1 - ((p : ℝ) ^ (-σ)) ^ 2 := by nlinarith
  have h1p := one_le_purity lam hp hσ
  refine ⟨Real.log_nonneg h1p, ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < purity lam σ p)
  rw [purity_eq lam hp hσ] at this ⊢
  have e : (1 + ((p : ℝ) ^ (-σ)) ^ 2) / (1 - ((p : ℝ) ^ (-σ)) ^ 2) - 1 =
      2 * ((p : ℝ) ^ (-σ)) ^ 2 / (1 - ((p : ℝ) ^ (-σ)) ^ 2) := by
    field_simp; ring
  linarith

/-! ## 4. All the primes: the doubling defect of the primon gas -/

/-- **Over all the primes the purities multiply to `ζ(2σ)²/ζ(4σ)`**, for `σ > ½`. -/
theorem purity_hasProd (lam : ℕ → ℂ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    HasProd (fun p : Nat.Primes => ((purity lam σ p : ℝ) : ℂ)) (riemannZeta (2 * σ) ^ 2 / riemannZeta (4 * σ)) := by
  have h2 : 1 < ((2 * σ : ℝ) : ℂ).re := by simp; linarith
  have h4 : 1 < ((4 * σ : ℝ) : ℂ).re := by simp; linarith
  have hz2 := riemannZeta_eulerProduct_hasProd h2
  have hz4 := riemannZeta_eulerProduct_hasProd h4
  have hz40 : riemannZeta ((4 * σ : ℝ) : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h4.le
  have hprod := (hz2.mul hz2).mul (hz4.inv₀ hz40)
  rw [show (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; ring,
    show (4 : ℂ) * (σ : ℂ) = ((4 * σ : ℝ) : ℂ) by push_cast; ring, sq, div_eq_mul_inv]
  refine hprod.congr_fun fun p => ?_
  obtain ⟨r0, r1⟩ := radius_mem p.2 (by linarith : 0 < σ)
  rw [purity_eq lam p.2 (by linarith)]
  set x : ℝ := ((p : ℕ) : ℝ) ^ (-σ) with hxdef
  have hn : 0 < 1 - x ^ 2 := by nlinarith
  have hx2 : ((p : ℕ) : ℂ) ^ (-(((2 * σ : ℝ)) : ℂ)) = ((x ^ 2 : ℝ) : ℂ) := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast; ring_nf
  have hx4 : ((p : ℕ) : ℂ) ^ (-(((4 * σ : ℝ)) : ℂ)) = ((x ^ 4 : ℝ) : ℂ) := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast; ring_nf
  rw [hx2, hx4, inv_inv]
  have hn' : (1 : ℂ) - (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp
  ring

/-- **The primon gas**, `Z(β) = Σ_n n^{−β}`. -/
def primonZ (β : ℝ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ β

theorem primonZ_eq {β : ℝ} (hβ : 1 < β) : ((primonZ β : ℝ) : ℂ) = riemannZeta β := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hβ), primonZ, Complex.ofReal_tsum]
  congr 1
  funext n
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast; rfl

theorem primonZ_pos {β : ℝ} (hβ : 1 < β) : 0 < primonZ β := by
  have hs : Summable fun n : ℕ => 1 / (n : ℝ) ^ β := Real.summable_one_div_nat_rpow.mpr hβ
  exact hs.tsum_pos (fun n => by positivity) 1 (by simp)

/-- The sum over the primes of the logarithms of the purities. -/
def totalDefect (lam : ℕ → ℂ) (σ : ℝ) : ℝ := ∑' p : Nat.Primes, Real.log (purity lam σ p)

theorem summable_log_purity (lam : ℕ → ℂ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable fun p : Nat.Primes => Real.log (purity lam σ p) := by
  have hσ0 : 0 < σ := by linarith
  have hs : Summable fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 := by
    have e : (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (-σ)) ^ 2) = fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-(2 * σ)) :=
      funext fun p => sq_rpow_neg p σ
    rw [e, Nat.Primes.summable_rpow]
    linarith
  refine Summable.of_nonneg_of_le (fun p => (log_purity_le lam p.2 hσ0).1) (fun p => ?_) (hs.mul_left 4)
  have hle := (log_purity_le lam p.2 hσ0).2
  have hy : (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 2 := by
    rw [sq_rpow_neg]
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have h1 : ((p : ℕ) : ℝ) ^ (-(2 * σ)) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : ((p : ℕ) : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hy0 : 0 ≤ (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 := sq_nonneg _
  have hq : 2 * (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 / (1 - (((p : ℕ) : ℝ) ^ (-σ)) ^ 2) ≤ 4 * (((p : ℕ) : ℝ) ^ (-σ)) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- `e^{Σ_p log purity_p} = ζ(2σ)²/ζ(4σ)`. -/
theorem exp_totalDefect (lam : ℕ → ℂ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ((Real.exp (totalDefect lam σ) : ℝ) : ℂ) = riemannZeta (2 * σ) ^ 2 / riemannZeta (4 * σ) := by
  have hσ0 : 0 < σ := by linarith
  have h1 : HasProd (fun p : Nat.Primes => ((Real.exp (Real.log (purity lam σ p)) : ℝ) : ℂ))
      ((Real.exp (totalDefect lam σ) : ℝ) : ℂ) :=
    ((summable_log_purity lam hσ).hasSum.rexp).map Complex.ofRealHom Complex.continuous_ofReal
  have e : (fun p : Nat.Primes => ((Real.exp (Real.log (purity lam σ p)) : ℝ) : ℂ)) =
      fun p : Nat.Primes => ((purity lam σ p : ℝ) : ℂ) :=
    funext fun p => by rw [Real.exp_log (by linarith [one_le_purity lam p.2 hσ0])]
  rw [e] at h1
  exact h1.unique (purity_hasProd lam hσ)

/-- **The defects of all the primes add up to the doubling defect of the primon gas**:
`Σ_p log purity_p = 2 log Z(2σ) − log Z(4σ)`, `Z(β) = Σ_n n^{−β}`, for `σ > ½`. -/
theorem totalDefect_eq_doubling (lam : ℕ → ℂ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    totalDefect lam σ = 2 * Real.log (primonZ (2 * σ)) - Real.log (primonZ (2 * (2 * σ))) := by
  have h2 : 1 < 2 * σ := by linarith
  have h4 : 1 < 2 * (2 * σ) := by linarith
  have hZ2 := primonZ_pos h2
  have hZ4 := primonZ_pos h4
  have he := exp_totalDefect lam hσ
  rw [show (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; ring,
    show (4 : ℂ) * (σ : ℂ) = ((2 * (2 * σ) : ℝ) : ℂ) by push_cast; ring, ← primonZ_eq h2, ← primonZ_eq h4] at he
  have he' : Real.exp (totalDefect lam σ) = primonZ (2 * σ) ^ 2 / primonZ (2 * (2 * σ)) := by
    exact_mod_cast he
  rw [← Real.log_exp (totalDefect lam σ), he', Real.log_div (by positivity) hZ4.ne', Real.log_pow]
  push_cast
  ring

end RH.DensityFabric
