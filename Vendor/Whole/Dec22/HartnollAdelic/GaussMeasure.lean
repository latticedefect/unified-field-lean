import Vendor.Whole.Dec22.HartnollAdelic.CMEpochs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mayer's operator and the Gauss measure of the BKL eras

`gaussMap x = fract(1/x)` is the map from one era of `bkl` to the next, read on the fractional part of the era's first
parameter, and `mayer s` is its transfer operator: `(L_s f)(z) = ∑_{m ≥ 1} (z + m)^{−2s} f(1/(z + m))`.

* `mayer_const_zero`: `(L_s 1)(0) = ζ(2s)` for `Re s > ½`.
* `mayer_one_gauss`: the Gauss density is a fixed point, `L₁ (1/(1 + ·)) = 1/(1 + ·)` on `Re z ≥ 0`.
* `gaussMap_inv_add`: the points `1/(x + m)`, `m ≥ 1`, the arguments of `L_s` at `x`, are sent to `x` by `gaussMap` for
  `0 ≤ x < 1`.
* `gaussMeasure`: the measure `dx/((1 + x) log 2)` on `(0, 1]`.
  - `gaussMeasure_univ`: it is a probability measure.
  - `gaussMeasure_Iic`: for `0 ≤ t ≤ 1` it gives `(−∞, t]` the mass `log(1 + t)/log 2`.
* `gaussMap_measurePreserving`: **the Gauss measure is invariant under the Gauss map.** The preimage of `[0, t]` is the
  union of the intervals `[1/(m + t), 1/m]` (`gaussMap_preimage_Iic`, `gauss_pieces_disjoint`), whose masses telescope to
  `log(1 + t)/log 2` (`gauss_telescope`).
* `bkl_era_gauss`: after the era of `⌊u⌋` epochs that `bkl` runs from a non-integer `u > 1`, the fractional part of the
  parameter has moved by `gaussMap`.

Why it is here: `bkl` is Hartnoll–Zhiboedov's bounce (`bkl_kasner`), so the Gauss measure is the invariant law of the eras
of their interior, and `mayer` its transfer operator. No route uses it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set Filter Topology

/-! ## 1. Mayer's operator -/

/-- Mayer's transfer operator of the Gauss map: `(L_s f)(z) = ∑_{m ≥ 1} (z + m)^{−2s} f(1/(z + m))`. -/
noncomputable def mayer (s : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (z + (n + 1)) ^ (-(2 * s)) * f (z + (n + 1))⁻¹

/-- **`L_s` of the constant function at `0` is `ζ(2s)`** for `Re s > ½`. -/
theorem mayer_const_zero {s : ℂ} (hs : 1 / 2 < s.re) : mayer s (fun _ => 1) 0 = riemannZeta (2 * s) := by
  have h2 : 1 < (2 * s).re := by simp [Complex.mul_re]; linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2]
  unfold mayer
  congr 1
  funext n
  rw [zero_add, mul_one, Complex.cpow_neg, one_div]

/-- A telescoping series: if `a n → 0` and the differences are summable, they sum to `a 0`. -/
theorem hasSum_sub_succ {a : ℕ → ℂ} (hs : Summable fun n => a n - a (n + 1)) (ha : Tendsto a atTop (𝓝 0)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  rw [hs.hasSum_iff_tendsto_nat]
  simp_rw [Finset.sum_range_sub']
  simpa using (tendsto_const_nhds (x := a 0)).sub ha

/-- **The Gauss density is a fixed point of `L₁`**: `∑_{m ≥ 1} (z + m)^{−2} · 1/(1 + 1/(z + m)) = 1/(1 + z)` for
`Re z ≥ 0`. -/
theorem mayer_one_gauss {z : ℂ} (hz : 0 ≤ z.re) : mayer 1 (fun w => 1 / (1 + w)) z = 1 / (1 + z) := by
  set a : ℕ → ℂ := fun n => 1 / (z + (n + 1)) with ha_def
  have hre : ∀ n : ℕ, (n : ℝ) + 1 ≤ (z + (n + 1)).re := fun n => by simp; linarith
  have hnorm : ∀ n : ℕ, (n : ℝ) + 1 ≤ ‖z + (n + 1)‖ := fun n => (hre n).trans (Complex.re_le_norm _)
  have hne : ∀ n : ℕ, z + (n + 1) ≠ 0 := fun n h => by
    have := hnorm n
    rw [h, norm_zero] at this
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hterm : ∀ n : ℕ, (z + (n + 1)) ^ (-(2 * (1 : ℂ))) * (1 / (1 + (z + (n + 1))⁻¹)) = a n - a (n + 1) := by
    intro n
    have h1 := hne n
    have h2 := hne (n + 1)
    push_cast at h2
    have h3 : z + (n + 1) + 1 ≠ 0 := by convert h2 using 1; ring
    have e : (z + (n + 1)) ^ (-(2 * (1 : ℂ))) = ((z + (n + 1)) ^ 2)⁻¹ := by
      rw [mul_one, Complex.cpow_neg, Complex.cpow_two]
    rw [e]
    simp only [ha_def]
    push_cast
    field_simp
    ring
  have hsum : Summable fun n => a n - a (n + 1) := by
    have hg : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      exact_mod_cast this
    refine Summable.of_norm_bounded hg (fun n => ?_)
    have h1 := hne n
    have h2 := hne (n + 1)
    push_cast at h2
    have h3 : z + (n + 1) + 1 ≠ 0 := by convert h2 using 1; ring
    have e : a n - a (n + 1) = 1 / ((z + (n + 1)) * (z + (n + 1) + 1)) := by
      simp only [ha_def]
      push_cast
      field_simp
      ring
    have n1 := hnorm n
    have n2 := hnorm (n + 1)
    push_cast at n2
    have n2' : (n : ℝ) + 1 ≤ ‖z + (n + 1) + 1‖ := by
      have : z + ((n : ℂ) + 1 + 1) = z + (n + 1) + 1 := by ring
      rw [this] at n2
      linarith
    rw [e, norm_div, norm_one, norm_mul]
    have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul n1 n2' p.le (p.le.trans n1)]
  have hlim : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [ha_def, norm_div, norm_one]
    exact one_div_le_one_div_of_le (by positivity) (hnorm n)
  unfold mayer
  have hfun : (fun n : ℕ => (z + (n + 1)) ^ (-(2 * (1 : ℂ))) * (fun w => 1 / (1 + w)) (z + (n + 1))⁻¹) =
      fun n => a n - a (n + 1) := funext hterm
  rw [hfun, (hasSum_sub_succ hsum hlim).tsum_eq]
  simp only [ha_def]
  push_cast
  ring_nf

/-! ## 2. The Gauss map and its measure -/

/-- The Gauss map `x ↦ fract(1/x)`. -/
noncomputable def gaussMap (x : ℝ) : ℝ := Int.fract x⁻¹

theorem measurable_gaussMap : Measurable gaussMap := measurable_fract.comp measurable_inv

/-- **The arguments of `L_s` are the preimages**: for `0 ≤ x < 1` and every `m`, `gaussMap (1/(x + m + 1)) = x`. -/
theorem gaussMap_inv_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (m : ℕ) : gaussMap (x + (m + 1))⁻¹ = x := by
  rw [gaussMap, inv_inv, show x + ((m : ℝ) + 1) = x + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
    Int.fract_add_natCast, Int.fract_eq_self.2 ⟨h0, h1⟩]

/-- The Gauss density `1/((1 + x) log 2)`. -/
noncomputable def gaussDensity (x : ℝ) : ℝ := 1 / ((1 + x) * Real.log 2)

/-- Its distribution function `log(1 + x)/log 2`. -/
noncomputable def gaussCDF (x : ℝ) : ℝ := Real.log (1 + x) / Real.log 2

/-- The Gauss measure `dx/((1 + x) log 2)` on `(0, 1]`. -/
noncomputable def gaussMeasure : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity fun x => ENNReal.ofReal (gaussDensity x)

theorem gaussMeasure_apply {S : Set ℝ} (hS : MeasurableSet S) :
    gaussMeasure S = ∫⁻ x in S ∩ Ioc 0 1, ENNReal.ofReal (gaussDensity x) := by
  rw [gaussMeasure, withDensity_apply _ hS, Measure.restrict_restrict hS]

theorem gauss_log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem gaussCDF_zero : gaussCDF 0 = 0 := by simp [gaussCDF]

theorem gaussCDF_one : gaussCDF 1 = 1 := by
  rw [gaussCDF, one_add_one_eq_two, div_self gauss_log_two_pos.ne']

theorem gaussCDF_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : gaussCDF a ≤ gaussCDF b :=
  div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) gauss_log_two_pos.le

theorem continuousOn_gaussDensity {p q : ℝ} (hp : 0 ≤ p) : ContinuousOn gaussDensity (Icc p q) := by
  refine ContinuousOn.div continuousOn_const ((continuousOn_const.add continuousOn_id).mul continuousOn_const)
    (fun x hx => ?_)
  have : 0 < 1 + x := by linarith [hx.1]
  exact (mul_pos this gauss_log_two_pos).ne'

/-- `∫_p^q dx/((1 + x) log 2) = gaussCDF q − gaussCDF p` for `0 ≤ p ≤ q`. -/
theorem integral_gaussDensity {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫ x in p..q, gaussDensity x = gaussCDF q - gaussCDF p := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
  · rw [uIcc_of_le hpq] at hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h := (((hasDerivAt_id x).const_add 1).log h1).div_const (Real.log 2)
    have e : gaussDensity x = 1 / (1 + id x) / Real.log 2 := by simp only [gaussDensity, id]; rw [div_div]
    rw [e]
    exact h
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpq]
    exact (continuousOn_gaussDensity hp).integrableOn_Icc

/-- **The mass of an interval**: `∫⁻_{[p, q]} gaussDensity = gaussCDF q − gaussCDF p` for `0 ≤ p ≤ q`. -/
theorem lintegral_gaussDensity {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫⁻ x in Icc p q, ENNReal.ofReal (gaussDensity x) = ENNReal.ofReal (gaussCDF q - gaussCDF p) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Icc p q)] gaussDensity := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have : 0 < 1 + x := by linarith [hx.1]
    exact (one_div_pos.2 (mul_pos this gauss_log_two_pos)).le
  rw [← ofReal_integral_eq_lintegral_ofReal (continuousOn_gaussDensity hp).integrableOn_Icc hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq, integral_gaussDensity hp hpq]

/-- **`(−∞, t]` has mass `log(1 + t)/log 2`** for `0 ≤ t ≤ 1`. -/
theorem gaussMeasure_Iic {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : gaussMeasure (Iic t) = ENNReal.ofReal (gaussCDF t) := by
  rw [gaussMeasure_apply measurableSet_Iic]
  have e : Iic t ∩ Ioc 0 1 = Ioc 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h, h', _⟩
      exact ⟨h', h⟩
    · rintro ⟨h', h⟩
      exact ⟨h, h', h.trans h1⟩
  rw [e, setLIntegral_congr Ioc_ae_eq_Icc, lintegral_gaussDensity le_rfl h0, gaussCDF_zero, sub_zero]

/-- **The Gauss measure is a probability measure.** -/
theorem gaussMeasure_univ : gaussMeasure univ = 1 := by
  rw [gaussMeasure_apply MeasurableSet.univ, univ_inter, setLIntegral_congr Ioc_ae_eq_Icc,
    lintegral_gaussDensity le_rfl zero_le_one, gaussCDF_one, gaussCDF_zero, sub_zero, ENNReal.ofReal_one]

instance : IsProbabilityMeasure gaussMeasure := ⟨gaussMeasure_univ⟩

/-! ## 3. The invariance -/

/-- **The preimage of `[0, t]`**: for `0 ≤ t < 1`, the points of `(0, 1]` that the Gauss map sends into `(−∞, t]` are the
intervals `[1/(m + 1 + t), 1/(m + 1)]`. -/
theorem gaussMap_preimage_Iic {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    gaussMap ⁻¹' Iic t ∩ Ioc 0 1 = ⋃ m : ℕ, Icc (((m : ℝ) + 1 + t)⁻¹) (((m : ℝ) + 1)⁻¹) := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_iUnion, mem_Icc, gaussMap]
  constructor
  · rintro ⟨hG, hx0, hx1⟩
    have hy : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).2 hx1
    have hyp : 0 ≤ x⁻¹ := by linarith
    have hk1 : 1 ≤ ⌊x⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hy)
    have hfl : ((⌊x⁻¹⌋ : ℤ) : ℝ) = (⌊x⁻¹⌋₊ : ℝ) := by
      rw [← Int.natCast_floor_eq_floor hyp]
      push_cast
      ring
    have hfr : Int.fract x⁻¹ = x⁻¹ - ⌊x⁻¹⌋₊ := by rw [← Int.self_sub_floor, hfl]
    have hlo : (⌊x⁻¹⌋₊ : ℝ) ≤ x⁻¹ := Nat.floor_le hyp
    have hk : (((⌊x⁻¹⌋₊ - 1 : ℕ) : ℝ) + 1) = ⌊x⁻¹⌋₊ := by
      rw [Nat.cast_sub hk1]
      push_cast
      ring
    refine ⟨⌊x⁻¹⌋₊ - 1, ?_, ?_⟩
    · rw [hk, inv_le_comm₀ (by positivity) hx0]
      linarith [hfr ▸ hG]
    · rw [hk, le_inv_comm₀ hx0 (by positivity)]
      exact hlo
  · rintro ⟨m, hlo, hhi⟩
    have hpos : 0 < x := lt_of_lt_of_le (by positivity) hlo
    have hm1 : (1 : ℝ) ≤ m + 1 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    refine ⟨?_, hpos, hhi.trans (inv_le_one_of_one_le₀ hm1)⟩
    have hx1 : (m : ℝ) + 1 ≤ x⁻¹ := (le_inv_comm₀ hpos (by positivity)).1 hhi
    have hx2 : x⁻¹ ≤ m + 1 + t := (inv_le_comm₀ (by positivity) hpos).1 hlo
    have hfl : ⌊x⁻¹⌋ = ((m + 1 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [← Int.self_sub_floor, hfl]
    push_cast
    linarith

/-- The intervals `[1/(m + 1 + t), 1/(m + 1)]` are disjoint for `0 ≤ t < 1`. -/
theorem gauss_pieces_disjoint {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    Pairwise (Function.onFun Disjoint fun m : ℕ => Icc (((m : ℝ) + 1 + t)⁻¹) (((m : ℝ) + 1)⁻¹)) := by
  have key : ∀ i j : ℕ, i < j →
      Disjoint (Icc (((i : ℝ) + 1 + t)⁻¹) (((i : ℝ) + 1)⁻¹)) (Icc (((j : ℝ) + 1 + t)⁻¹) (((j : ℝ) + 1)⁻¹)) := by
    intro i j h
    rw [Set.disjoint_left]
    rintro x ⟨hi1, _⟩ ⟨_, hj2⟩
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have : ((j : ℝ) + 1)⁻¹ < ((i : ℝ) + 1 + t)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- **The masses telescope**: `∑_{m ≥ 0} (gaussCDF (1/(m + 1)) − gaussCDF (1/(m + 1 + t))) = gaussCDF t` for `t ≥ 0`. -/
theorem gauss_telescope {t : ℝ} (h0 : 0 ≤ t) :
    HasSum (fun m : ℕ => gaussCDF (((m : ℝ) + 1)⁻¹) - gaussCDF (((m : ℝ) + 1 + t)⁻¹)) (gaussCDF t) := by
  set b : ℕ → ℝ := fun m => (Real.log ((m : ℝ) + 1 + t) - Real.log ((m : ℝ) + 1)) / Real.log 2 with hb_def
  have hb : ∀ m : ℕ, gaussCDF (((m : ℝ) + 1)⁻¹) - gaussCDF (((m : ℝ) + 1 + t)⁻¹) = b m - b (m + 1) := by
    intro m
    have p1 : (0 : ℝ) < m + 1 := by positivity
    have p2 : (0 : ℝ) < m + 1 + t := by positivity
    have e1 : 1 + ((m : ℝ) + 1)⁻¹ = (m + 1 + 1) / (m + 1) := by field_simp
    have e2 : 1 + ((m : ℝ) + 1 + t)⁻¹ = (m + 1 + t + 1) / (m + 1 + t) := by field_simp
    simp only [gaussCDF, hb_def]
    rw [e1, e2, Real.log_div (by positivity) p1.ne', Real.log_div (by positivity) p2.ne']
    push_cast
    ring_nf
  have hnn : ∀ m : ℕ, 0 ≤ gaussCDF (((m : ℝ) + 1)⁻¹) - gaussCDF (((m : ℝ) + 1 + t)⁻¹) := fun m =>
    sub_nonneg.2 (gaussCDF_mono (by positivity) (inv_anti₀ (by positivity) (by linarith)))
  have hlim : Tendsto b atTop (𝓝 0) := by
    have e : ∀ m : ℕ, b m = Real.log (1 + t / ((m : ℝ) + 1)) / Real.log 2 := fun m => by
      simp only [hb_def]
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 2
      field_simp
    have hfun : b = fun m : ℕ => Real.log (1 + t / ((m : ℝ) + 1)) / Real.log 2 := funext e
    rw [hfun]
    have h1 : Tendsto (fun m : ℕ => 1 + t / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add this
      simp only [add_zero] at h2
      refine h2.congr (fun m => ?_)
      simp
    have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).div_const (Real.log 2)
    simpa using this
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : (fun N : ℕ => ∑ i ∈ Finset.range N, (gaussCDF (((i : ℝ) + 1)⁻¹) - gaussCDF (((i : ℝ) + 1 + t)⁻¹))) =
      fun N => b 0 - b N := by
    funext N
    simp_rw [hb]
    exact Finset.sum_range_sub' b N
  rw [hpart]
  have hb0 : b 0 = gaussCDF t := by
    simp only [hb_def, gaussCDF, Nat.cast_zero, zero_add, Real.log_one, sub_zero]
  rw [← hb0]
  simpa using (tendsto_const_nhds (x := b 0)).sub hlim

/-- **The Gauss measure is invariant under the Gauss map.** -/
theorem gaussMap_measurePreserving : MeasurePreserving gaussMap gaussMeasure gaussMeasure := by
  refine ⟨measurable_gaussMap, Measure.ext_of_Iic _ _ fun t => ?_⟩
  rw [Measure.map_apply measurable_gaussMap measurableSet_Iic, gaussMeasure_apply (measurable_gaussMap measurableSet_Iic),
    gaussMeasure_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht | ht
  · have e1 : gaussMap ⁻¹' Iic t ∩ Ioc 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and, gaussMap]
      intro h
      exact absurd (Int.fract_nonneg x⁻¹) (by linarith)
    have e2 : Iic t ∩ Ioc 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro h h'
      linarith
    rw [e1, e2]
  rcases lt_or_ge t 1 with ht1 | ht1
  · rw [gaussMap_preimage_Iic ht ht1, lintegral_iUnion (fun _ => measurableSet_Icc) (gauss_pieces_disjoint ht ht1)]
    have hp : ∀ m : ℕ, ∫⁻ x in Icc (((m : ℝ) + 1 + t)⁻¹) (((m : ℝ) + 1)⁻¹), ENNReal.ofReal (gaussDensity x) =
        ENNReal.ofReal (gaussCDF (((m : ℝ) + 1)⁻¹) - gaussCDF (((m : ℝ) + 1 + t)⁻¹)) := fun m =>
      lintegral_gaussDensity (by positivity) (inv_anti₀ (by positivity) (by linarith))
    simp_rw [hp]
    have hnn : ∀ m : ℕ, 0 ≤ gaussCDF (((m : ℝ) + 1)⁻¹) - gaussCDF (((m : ℝ) + 1 + t)⁻¹) := fun m =>
      sub_nonneg.2 (gaussCDF_mono (by positivity) (inv_anti₀ (by positivity) (by linarith)))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (gauss_telescope ht).summable, (gauss_telescope ht).tsum_eq,
      ← gaussMeasure_Iic ht ht1.le, gaussMeasure_apply measurableSet_Iic]
  · have e1 : gaussMap ⁻¹' Iic t ∩ Ioc 0 1 = Ioc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, gaussMap, and_iff_right_iff_imp]
      intro _
      exact (Int.fract_lt_one _).le.trans ht1
    have e2 : Iic t ∩ Ioc 0 1 = Ioc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
      rintro ⟨_, h⟩
      linarith
    rw [e1, e2]

/-! ## 4. The eras -/

/-- **The eras move by the Gauss map**: from a non-integer `u > 1`, `bkl` runs an era of `⌊u⌋` epochs, and the fractional
part of the parameter at its end is `gaussMap` of the fractional part of `u`. -/
theorem bkl_era_gauss {u : ℝ} (hu : 1 < u) (hfr : Int.fract u ≠ 0) :
    Int.fract (bkl^[⌊u⌋₊] u) = gaussMap (Int.fract u) := by
  have hu0 : 0 ≤ u := by linarith
  have hfl : ((⌊u⌋ : ℤ) : ℝ) = (⌊u⌋₊ : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hu0]
    push_cast
    ring
  have hk1 : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu.le)
  have hlo : (⌊u⌋₊ : ℝ) < u := by
    rcases (Nat.floor_le hu0).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hfr
      rw [← Int.self_sub_floor, hfl, h, sub_self]
  have hhi : u < ⌊u⌋₊ + 1 := Nat.lt_floor_add_one u
  rw [bkl_era hk1 hlo hhi, gaussMap, ← Int.self_sub_floor u, hfl]

end RH.BilliardBound
