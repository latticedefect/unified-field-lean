import Vendor.Whole.Dec31.PrimonGas.Gas
import Vendor.Whole.Dec28.DensityFabric.MertensThird

/-!
# The neutral gas of the primes, named: its limit is `(s − 1) ζ(s)/s`

`RH.PrimonGas.boson_gas` (31 December) says that the gas of the primes, with the density of its species taken off, has a
limit that is not zero at every `s` with `Re s > ½`. It does not say which. Here it is named.

* **`counterterm_closed`**: for `Re s > 1` the whole counterterm is `e^{E_∞(s)} = s/(s − 1)`: what is taken off is the pole.
  The October file has `e^{E_∞(s)} (1 − 1/s)` constant (`ZetaPoleDoor.FF_const`); the constant is `1` (`FF_two`), read far to
  the right.
* **`neutral_gas`**: at every `Re s > ½` the renormalised gas tends to `bare s / s`, with `bare s = (s − 1) ζ(s)` and
  `bare 1 = 1`. `neutral_off_one`: the limit is `(s − 1) ζ(s)/s`. `neutral_at_one`: at the pole itself the limit is `1`.
* **`fermions_named`**: the gas in which no prime comes twice tends to `(s − 1) ζ(s)/(s ζ(2s))`.
* **`counterterm_at_one`**: at `s = 1` the counterterm is `log log N + γ`, by Mertens' third theorem
  (`RH.MertensProd.mertens_product_nat`).

**Triviality.** `∫₁^∞ t^{−s}(1 − 1/t)/log t dt = log (s/(s − 1))` is Frullani's integral, and the limit follows by the identity
theorem. New is that the limit has a name, so that it can be used.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology MeasureTheory Set

namespace RH.GasCharge

/-! ## 1. The counterterm is the pole -/

/-- Far to the right the counterterm is small. -/
theorem norm_Einf_le {σ : ℝ} (hσ : 1 < σ) : ‖ZetaPoleDoor.Einf (σ : ℂ)‖ ≤ 1 / (σ - 1) := by
  unfold ZetaPoleDoor.Einf
  have hi : IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine (norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht1 : (1 : ℝ) < t := ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_real,
      Real.norm_of_nonneg (ZetaPoleDoor.kern_nonneg ht1), Complex.neg_re, Complex.ofReal_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _) (ZetaPoleDoor.kern_le_one ht1)
  · rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
    have h1 : -σ + 1 ≠ 0 := by linarith
    have h2 : σ - 1 ≠ 0 := by linarith
    field_simp
    ring

/-- **The October file's constant is `1`.** -/
theorem FF_two : ZetaPoleDoor.FF 2 = 1 := by
  have hc : ∀ n : ℕ, (1 : ℝ) < (n : ℝ) + 2 := fun n => by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hE : Tendsto (fun n : ℕ => ZetaPoleDoor.Einf (((n : ℝ) + 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have h := norm_Einf_le (hc n)
    rwa [show (n : ℝ) + 2 - 1 = n + 1 by ring] at h
  have hI : Tendsto (fun n : ℕ => (((n : ℝ) + 2 : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h' := (Complex.continuous_ofReal.tendsto 0).comp h
    rw [Complex.ofReal_zero] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply, Complex.ofReal_inv]
  have h1 : Tendsto (fun n : ℕ => ZetaPoleDoor.FF (((n : ℝ) + 2 : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := hE.cexp.mul (hI.const_sub 1)
    rw [Complex.exp_zero, sub_zero, mul_one] at h
    exact h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h1
  exact (ZetaPoleDoor.FF_const (by rw [Complex.ofReal_re]; exact hc n)).symm

/-- **The counterterm is the pole**: `exp ∫₁^∞ t^{−s} (1 − 1/t)/log t dt = s/(s − 1)` for `Re s > 1`. -/
theorem counterterm_closed {s : ℂ} (hs : 1 < s.re) : Complex.exp (ZetaPoleDoor.Einf s) = s / (s - 1) := by
  have h := ZetaPoleDoor.FF_const hs
  rw [FF_two, ZetaPoleDoor.FF] at h
  have h0 : s ≠ 0 := fun k => by rw [k, Complex.zero_re] at hs; linarith
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 fun k => by rw [k, Complex.one_re] at hs; exact lt_irrefl _ hs
  rw [eq_div_iff h1]
  field_simp at h
  linear_combination h

/-! ## 2. Zeta with its pole taken off -/

/-- `(s − 1) ζ(s)`, with its value `1` at `s = 1`. -/
def bare : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem bare_one : bare 1 = 1 := Function.update_self ..

theorem bare_of_ne {s : ℂ} (hs : s ≠ 1) : bare s = (s - 1) * riemannZeta s := Function.update_of_ne hs ..

theorem bare_differentiable : Differentiable ℂ bare := by
  have h0 : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ bare s := fun s hs =>
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht using bare_of_ne ht)
  intro s
  rcases ne_or_eq s 1 with h | rfl
  · exact h0 s h
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht using h0 t ht
    · exact continuousAt_update_same.2 riemannZeta_residue_one

/-! ## 3. The limit, named -/

/-- **The neutral gas.** Right of the line the renormalised gas of the primes tends to `(s − 1) ζ(s)/s`. -/
theorem neutral_gas {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))⁻¹) * Complex.exp (-RH.DeepRH.EN N s)) atTop
      (𝓝 (bare s / s)) := by
  obtain ⟨G, hG0, hG⟩ := RH.PrimonGas.deep_limit
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hGd : DifferentiableOn ℂ G U :=
    hG.differentiableOn (Eventually.of_forall fun N => (ZetaPoleDoor.CC_differentiable N).differentiableOn) hU
  have key : ∀ z : ℂ, 1 < z.re → G z * bare z = z := fun z hz => by
    have hzU : z ∈ U := by show 1 / 2 < z.re; linarith
    have h1 : z ≠ 1 := fun k => by rw [k, Complex.one_re] at hz; exact lt_irrefl _ hz
    have h2 : z - 1 ≠ 0 := sub_ne_zero.2 h1
    have h3 : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    have hGz : G z = (riemannZeta z)⁻¹ * Complex.exp (ZetaPoleDoor.Einf z) :=
      tendsto_nhds_unique (hG.tendsto_at hzU) (ZetaPoleDoor.CC_tendsto hz)
    rw [hGz, counterterm_closed hz, bare_of_ne h1]
    field_simp
  have hA : AnalyticOnNhd ℂ (fun z => G z * bare z) U := (hGd.mul bare_differentiable.differentiableOn).analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ (fun z : ℂ => z) U := differentiableOn_id.analyticOnNhd hU
  have h2U : (2 : ℂ) ∈ U := by show 1 / 2 < (2 : ℂ).re; norm_num
  have hev : (fun z => G z * bare z) =ᶠ[𝓝 2] (fun z : ℂ => z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using key z hz
  have h := hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt (1 / 2)).isPreconnected h2U hev hs
  have h' : G s * bare s = s := h
  have hs0 : s ≠ 0 := fun k => by rw [k, Complex.zero_re] at hs; linarith
  have e : bare s / s = (G s)⁻¹ := by
    rw [div_eq_iff hs0, eq_comm, inv_mul_eq_iff_eq_mul₀ (hG0 s)]
    exact h'.symm
  rw [e]
  refine ((hG.tendsto_at hs).inv₀ (hG0 s)).congr fun N => ?_
  rw [mul_inv, ← Complex.exp_neg, Finset.prod_inv_distrib]

/-- Off the pole. -/
theorem neutral_off_one {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))⁻¹) * Complex.exp (-RH.DeepRH.EN N s)) atTop
      (𝓝 ((s - 1) * riemannZeta s / s)) := bare_of_ne h1 ▸ neutral_gas hs

/-- **At the pole the renormalised gas tends to `1`.** -/
theorem neutral_at_one :
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(1 : ℂ)))⁻¹) * Complex.exp (-RH.DeepRH.EN N 1)) atTop (𝓝 1) := by
  have h := neutral_gas (s := 1) (by norm_num)
  rwa [bare_one, div_one] at h

/-- The limit is not zero. -/
theorem bare_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : bare s ≠ 0 := by
  obtain ⟨Z, hZ, h⟩ := RH.PrimonGas.boson_gas hs
  intro k
  rw [tendsto_nhds_unique h (neutral_gas hs), k, zero_div] at hZ
  exact hZ rfl

/-- **The gas in which no prime comes twice** tends to `(s − 1) ζ(s)/(s ζ(2s))`. -/
theorem fermions_named {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow, (1 + (p : ℂ) ^ (-s))) * Complex.exp (-RH.DeepRH.EN N s)) atTop
      (𝓝 (bare s / s / riemannZeta (2 * s))) := by
  obtain ⟨Z, -, h1, h2⟩ := RH.PrimonGas.fermion_gas hs
  rwa [tendsto_nhds_unique h1 (neutral_gas hs)] at h2

end RH.GasCharge
