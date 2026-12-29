import Vendor.Whole.Dec25.RootIILimit.PlanckIntegral
import Vendor.Whole.Dec25.RootIILimit.HeatGas
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Planck's integrals in three dimensions, and sums over the modes of a sphere

Tom, 2026-12-28: "Prove the radiation's entropy".

`bose`, `logZ`, `heatF x = x/(e^x − 1)` and `entF`, the entropy of one mode, are the tree's (`Vendor/Whole/Dec25/RootIILimit/PlanckMode.lean`, `PlanckIntegral.lean`), where they are integrated over the
frequencies of a circle. The modes of a three-sphere grow as the square of the frequency.

* **`integral_sq_heat`** `∫ x² · x/(e^x − 1) = π⁴/15`, `integral_sq_logZ` `= π⁴/45`, **`integral_sq_ent`** `= 4π⁴/45`: all three from `∑ 1/n⁴ = π⁴/90`.
* A mode that holds at most one quantum: `fermi x = 1/(e^x + 1)`; its heat and its entropy are `Φ(x) − Φ(2x)` for the heat and the entropy `Φ` of an ordinary mode (`heat_fermi`, **`ent_fermi`**, the
  entropy being Mathlib's `Real.binEntropy`). `integral_sq_fermi`: the integral of `x²(Φ(x) − Φ(2x))` is `7/8` of that of `x² Φ(x)`.
* **`tendsto_mesh_bound`**: `h ∑ F(h(k + 1)) → ∫ F` for `F` continuous on `(0, ∞)` with an exponential bound, not necessarily falling; `tendsto_mesh_half` for `F(h(k + ½))`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open Set Filter Topology MeasureTheory
open RH.GravityLaw.RootIILimit.Planck RH.GravityLaw.RootIILimit.Heat

/-! ## 1. The integrals -/

theorem hasSum_fourth : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
  simpa using h

/-- Nonnegative functions with the integrals `v n`, which sum to `s > 0`: their sum has the integral `s`. -/
theorem integral_of_hasSum {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {v : ℕ → ℝ} {s : ℝ} (hs0 : 0 < s) (h0 : ∀ n, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ F n x) (hi : ∀ n, IntegrableOn (F n) (Ioi 0))
    (hv : ∀ n, ∫ x in Ioi (0 : ℝ), F n x = v n) (hvs : HasSum v s) (hs : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n => F n x) (f x)) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), f x = s := by
  have e : ∀ n, ∫ x in Ioi (0 : ℝ), ‖F n x‖ = v n := fun n => by
    rw [← hv n]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => Real.norm_of_nonneg (h0 n x hx)
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) hi (by simp_rw [e]; exact hvs.summable)
  simp_rw [hv] at h
  have k : ∫ x in Ioi (0 : ℝ), f x = s := by
    rw [← h.unique hvs]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (hs x hx).tsum_eq.symm
  refine ⟨?_, k⟩
  by_contra hn
  have := integral_undef hn
  rw [k] at this
  linarith

theorem integral_pow_exp (m n : ℕ) : IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-(((n : ℝ) + 1) * x))) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-(((n : ℝ) + 1) * x)) = m.factorial / ((n : ℝ) + 1) ^ (m + 1) := by
  have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := (n : ℝ) + 1) (by positivity) hr
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  have e : ∫ x in Ioi (0 : ℝ), x ^ m * Real.exp (-(((n : ℝ) + 1) * x)) = m.factorial / ((n : ℝ) + 1) ^ (m + 1) := by
    simp_rw [Real.rpow_natCast] at h
    rw [h, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div, inv_pow, inv_mul_eq_div]
  refine ⟨?_, e⟩
  by_contra hn
  have h2 := integral_undef hn
  rw [e] at h2
  have : (0 : ℝ) < m.factorial / ((n : ℝ) + 1) ^ (m + 1) := by have := m.factorial_pos; positivity
  linarith

/-- **`∫₀^∞ x³/(e^x − 1) dx = π⁴/15`.** -/
theorem integral_sq_heat : IntegrableOn (fun x => x ^ 2 * heatF x) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 2 * heatF x = Real.pi ^ 4 / 15 := by
  have hv : HasSum (fun n : ℕ => (6 : ℝ) / ((n : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 15) := by
    have := hasSum_fourth.mul_left 6
    rw [show 6 * (Real.pi ^ 4 / 90) = Real.pi ^ 4 / 15 by ring] at this
    exact this.congr_fun fun n => by ring
  refine integral_of_hasSum (F := fun n x => x ^ 3 * Real.exp (-(((n : ℝ) + 1) * x))) (by positivity) (fun n x hx => mul_nonneg (pow_nonneg (le_of_lt hx) 3) (Real.exp_pos _).le)
    (fun n => (integral_pow_exp 3 n).1) (fun n => ?_) hv fun x hx => ?_
  · rw [(integral_pow_exp 3 n).2]; norm_num [Nat.factorial]
  · exact ((heat_series hx).mul_left (x ^ 2)).congr_fun fun n => by ring

/-- `∫₀^∞ −x² log (1 − e^{−x}) dx = π⁴/45`. -/
theorem integral_sq_logZ : IntegrableOn (fun x => x ^ 2 * logZ x) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 2 * logZ x = Real.pi ^ 4 / 45 := by
  have hv : HasSum (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 45) := by
    have := hasSum_fourth.mul_left 2
    rw [show 2 * (Real.pi ^ 4 / 90) = Real.pi ^ 4 / 45 by ring] at this
    exact this.congr_fun fun n => by ring
  refine integral_of_hasSum (F := fun n x => x ^ 2 * Real.exp (-(((n : ℝ) + 1) * x)) / ((n : ℝ) + 1)) (by positivity) (fun n x _ => by positivity)
    (fun n => (integral_pow_exp 2 n).1.div_const _) (fun n => ?_) hv fun x hx => ?_
  · rw [integral_div, (integral_pow_exp 2 n).2]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    norm_num [Nat.factorial]; field_simp
  · exact ((logZ_series hx).mul_left (x ^ 2)).congr_fun fun n => by ring

/-- **The entropy integral in three dimensions is `4π⁴/45`.** -/
theorem integral_sq_ent : IntegrableOn (fun x => x ^ 2 * entF x) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 2 * entF x = 4 * Real.pi ^ 4 / 45 := by
  have e : EqOn (fun x => x ^ 2 * entF x) (fun x => x ^ 2 * heatF x + x ^ 2 * logZ x) (Ioi 0) := fun x hx => by
    simp only [entF_eq hx]; ring
  refine ⟨(integral_sq_heat.1.add integral_sq_logZ.1).congr_fun e.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_add integral_sq_heat.1 integral_sq_logZ.1, integral_sq_heat.2, integral_sq_logZ.2]
  ring

/-! ## 2. A mode that holds at most one quantum -/

/-- The mean number of quanta when there is at most one. -/
def fermi (x : ℝ) : ℝ := 1 / (Real.exp x + 1)

theorem fermi_eq {x : ℝ} (hx : 0 < x) : fermi x = bose x - 2 * bose (2 * x) := by
  have h1 := (exp_sub_pos hx).ne'
  have h2 : Real.exp x + 1 ≠ 0 := by positivity
  have e : Real.exp (2 * x) - 1 = (Real.exp x - 1) * (Real.exp x + 1) := by rw [two_mul, Real.exp_add]; ring
  rw [fermi, bose, bose, e]
  field_simp
  ring

/-- Its heat is `Φ(x) − Φ(2x)`. -/
theorem heat_fermi {x : ℝ} (hx : 0 < x) : x * fermi x = heatF x - heatF (2 * x) := by
  rw [fermi_eq hx, heatF, heatF]; ring

/-- `log (1 + e^{−x})`, the logarithm of its partition function `1 + e^{−x}`. -/
theorem logZ_fermi {x : ℝ} (hx : 0 < x) : Real.log (1 + Real.exp (-x)) = logZ x - logZ (2 * x) := by
  have h1 := one_sub_pos hx
  have e : 1 - Real.exp (-(2 * x)) = (1 - Real.exp (-x)) * (1 + Real.exp (-x)) := by
    rw [show -(2 * x) = -x + -x by ring, Real.exp_add]; ring
  rw [logZ, logZ, e, Real.log_mul h1.ne' (by positivity)]; ring

/-- **Its entropy is `Φ(x) − Φ(2x)`**, with the entropy `Φ = entF` of an ordinary mode. -/
theorem ent_fermi {x : ℝ} (hx : 0 < x) : Real.binEntropy (fermi x) = entF x - entF (2 * x) := by
  have h2 : 0 < Real.exp x + 1 := by positivity
  have e1 : 1 - fermi x = (1 + Real.exp (-x))⁻¹ := by
    rw [fermi, Real.exp_neg]; have := (Real.exp_pos x).ne'; field_simp; ring
  have e2 : fermi x = Real.exp (-x) * (1 + Real.exp (-x))⁻¹ := by
    rw [fermi, Real.exp_neg]; have := (Real.exp_pos x).ne'; field_simp
  have h3 : (0 : ℝ) < 1 + Real.exp (-x) := by positivity
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, e1, Real.negMulLog, Real.negMulLog, Real.log_inv]
  have e3 : Real.log (fermi x) = -x - Real.log (1 + Real.exp (-x)) := by
    rw [e2, Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero h3.ne'), Real.log_exp, Real.log_inv]; ring
  have e4 : (1 + Real.exp (-x))⁻¹ = 1 - fermi x := e1.symm
  rw [e3, e4, entF_eq hx, entF_eq (by positivity : 0 < 2 * x)]
  linear_combination heat_fermi hx + logZ_fermi hx

/-- **The factor `7/8`.** -/
theorem integral_sq_fermi {Φ : ℝ → ℝ} (h : IntegrableOn (fun x => x ^ 2 * Φ x) (Ioi 0)) :
    IntegrableOn (fun x => x ^ 2 * (Φ x - Φ (2 * x))) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), x ^ 2 * (Φ x - Φ (2 * x)) = 7 / 8 * ∫ x in Ioi (0 : ℝ), x ^ 2 * Φ x := by
  have h2 : IntegrableOn (fun x => (2 * x) ^ 2 * Φ (2 * x)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun x => x ^ 2 * Φ x) 0 (two_pos : (0 : ℝ) < 2)).2 (by rw [mul_zero]; exact h)
    exact this
  have e : (fun x => x ^ 2 * (Φ x - Φ (2 * x))) = fun x => x ^ 2 * Φ x - 1 / 4 * ((2 * x) ^ 2 * Φ (2 * x)) := funext fun x => by ring
  have h3 := integral_comp_mul_left_Ioi (fun x => x ^ 2 * Φ x) 0 (two_pos : (0 : ℝ) < 2)
  rw [mul_zero, smul_eq_mul] at h3
  rw [e]
  refine ⟨h.sub (h2.const_mul _), ?_⟩
  rw [integral_sub h (h2.const_mul _), integral_const_mul, h3]
  ring

/-! ## 3. The sums over modes -/

section mesh

variable {F : ℝ → ℝ} {C c : ℝ}

theorem mesh_tsum (hc : 0 < c) (hb : ∀ x ∈ Ioi (0 : ℝ), |F x| ≤ C * Real.exp (-(c * x))) {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun x : ℝ => F (h * ⌈x / h⌉₊)) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), F (h * ⌈x / h⌉₊) = h * ∑' k : ℕ, F (h * ((k : ℝ) + 1)) := by
  have hle : ∀ x ∈ Ioi (0 : ℝ), x ≤ h * ⌈x / h⌉₊ := fun x _ => by
    have := Nat.le_ceil (x / h)
    rw [div_le_iff₀ hh] at this; linarith
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hb 1 (mem_Ioi.2 one_pos))
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have hint : IntegrableOn (fun x : ℝ => F (h * ⌈x / h⌉₊)) (Ioi 0) := by
    have hd : IntegrableOn (fun x : ℝ => C * Real.exp (-c * x)) (Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).const_mul C
    refine hd.mono' ?_ ?_
    · have m : Measurable fun x : ℝ => F (h * ⌈x / h⌉₊) :=
        (measurable_from_top (f := fun n : ℕ => F (h * n))).comp (Nat.measurable_ceil.comp (measurable_id.div_const h))
      exact m.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h1 := hle x hx
      refine (hb _ (lt_of_lt_of_le hx h1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      nlinarith
  refine ⟨hint, ?_⟩
  have hU : (⋃ k : ℕ, Ioc (h * k) (h * ((k : ℝ) + 1))) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨k, hk, -⟩; exact lt_of_le_of_lt (by positivity) hk
    · intro hx
      have h1 : 0 < ⌈x / h⌉₊ := Nat.ceil_pos.2 (div_pos hx hh)
      refine ⟨⌈x / h⌉₊ - 1, ?_, ?_⟩
      · have h2 := Nat.ceil_lt_add_one (div_pos hx hh).le
        rw [Nat.cast_sub h1]
        have h3 : ((⌈x / h⌉₊ : ℝ) - 1) * h < x := by rw [← lt_div_iff₀ hh]; linarith
        push_cast; linarith
      · rw [Nat.cast_sub h1]; push_cast; have := hle x hx; linarith
  have hdis : Pairwise (Function.onFun Disjoint fun k : ℕ => Ioc (h * k) (h * ((k : ℝ) + 1))) := by
    have m : Monotone fun k : ℕ => h * (k : ℝ) := fun a b hab => mul_le_mul_of_nonneg_left (Nat.cast_le.2 hab) hh.le
    have := m.pairwise_disjoint_on_Ioc_succ
    simpa using this
  have h1 := integral_iUnion (μ := volume) (fun k : ℕ => measurableSet_Ioc) hdis (by rw [hU]; exact hint)
  rw [hU] at h1
  rw [h1, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : EqOn (fun x : ℝ => F (h * ⌈x / h⌉₊)) (fun _ => F (h * ((k : ℝ) + 1))) (Ioc (h * k) (h * ((k : ℝ) + 1))) := fun x hx => by
    have h2 : ⌈x / h⌉₊ = k + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hh]; have := hx.1; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; linarith
      · rw [div_le_iff₀ hh]; have := hx.2; push_cast; linarith
    simp only [h2]; push_cast; rfl
  rw [setIntegral_congr_fun measurableSet_Ioc e, setIntegral_const, Real.volume_real_Ioc_of_le (by nlinarith), smul_eq_mul]
  ring

/-- **`h ∑_{k ≥ 1} F(h k)` tends to `∫₀^∞ F`**, for `F` continuous on `(0, ∞)` below an exponential. -/
theorem tendsto_mesh_bound (hc : 0 < c) (hF : ContinuousOn F (Ioi 0)) (hb : ∀ x ∈ Ioi (0 : ℝ), |F x| ≤ C * Real.exp (-(c * x))) :
    Tendsto (fun h => h * ∑' k : ℕ, F (h * ((k : ℝ) + 1))) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), F x)) := by
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hb 1 (mem_Ioi.2 one_pos))
    exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
  have key : Tendsto (fun h : ℝ => ∫ x in Ioi (0 : ℝ), F (h * ⌈x / h⌉₊)) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), F x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * Real.exp (-c * x)) ?_ ?_ ((integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh using (mesh_tsum hc hb hh).1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh : 0 < h := hh
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h1 : x ≤ h * ⌈x / h⌉₊ := by have := Nat.le_ceil (x / h); rw [div_le_iff₀ hh] at this; linarith
      refine (hb _ (lt_of_lt_of_le hx h1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx : 0 < x := hx
      refine ((hF.continuousAt (Ioi_mem_nhds hx)).tendsto).comp ?_
      have l : Tendsto (fun h : ℝ => x + h) (𝓝[>] 0) (𝓝 x) := by
        have : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 (x + 0)) := (continuous_const.add continuous_id).tendsto 0
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hh : 0 < h := hh
        have := Nat.le_ceil (x / h); rw [div_le_iff₀ hh] at this; linarith
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hh : 0 < h := hh
        have h2 := (Nat.ceil_lt_add_one (div_pos hx hh).le).le
        have h3 := mul_le_mul_of_nonneg_left h2 hh.le
        rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_one] at h3
        exact h3
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh using (mesh_tsum hc hb hh).2

theorem summable_bound (hc : 0 < c) (hb : ∀ x ∈ Ioi (0 : ℝ), |F x| ≤ C * Real.exp (-(c * x))) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) : Summable fun k : ℕ => F (h * ((k : ℝ) + δ)) := by
  have s : Summable fun k : ℕ => C * Real.exp (-(c * h * δ)) * Real.exp (-(c * h)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by have := mul_pos hc hh; linarith))).mul_left _
  refine Summable.of_norm_bounded s fun k => ?_
  rw [Real.norm_eq_abs]
  refine (hb _ (show 0 < h * ((k : ℝ) + δ) by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **The same with the half-integers.** -/
theorem tendsto_mesh_half (hc : 0 < c) (hF : ContinuousOn F (Ioi 0)) (hb : ∀ x ∈ Ioi (0 : ℝ), |F x| ≤ C * Real.exp (-(c * x))) :
    Tendsto (fun h => h * ∑' k : ℕ, F (h * ((k : ℝ) + 1 / 2))) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), F x)) := by
  have h1 := tendsto_mesh_bound hc hF hb
  have half : Tendsto (fun h : ℝ => h / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => half_pos hh⟩
    have : Tendsto (fun h : ℝ => h / 2) (𝓝 0) (𝓝 (0 / 2)) := (continuous_id.div_const 2).tendsto 0
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := ((h1.comp half).const_mul 2).sub h1
  rw [show 2 * (∫ x in Ioi (0 : ℝ), F x) - ∫ x in Ioi (0 : ℝ), F x = ∫ x in Ioi (0 : ℝ), F x by ring] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh : 0 < h := hh
  have s := summable_bound hc hb (half_pos hh) one_pos
  have e := tsum_even_add_odd (f := fun k : ℕ => F (h / 2 * ((k : ℝ) + 1)))
    (s.comp_injective (i := fun k : ℕ => 2 * k) fun a b hab => by simpa using hab) (s.comp_injective (i := fun k : ℕ => 2 * k + 1) fun a b hab => by simpa using hab)
  have e1 : ∀ k : ℕ, F (h / 2 * (((2 * k + 1 : ℕ) : ℝ) + 1)) = F (h * ((k : ℝ) + 1)) := fun k => by congr 1; push_cast; ring
  have e2 : ∀ k : ℕ, F (h / 2 * (((2 * k : ℕ) : ℝ) + 1)) = F (h * ((k : ℝ) + 1 / 2)) := fun k => by congr 1; push_cast; ring
  simp_rw [e1, e2] at e
  simp only [Function.comp]
  rw [← e]; ring

end mesh

end RH.RadiationEntropy
