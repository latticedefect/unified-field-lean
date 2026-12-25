import Vendor.Whole.Dec25.NoEscape.Bootstrap
import Vendor.Whole.Dec22.HartnollAdelic.ShimuraIntegral

/-!
# The mass of a Hecke wave in the cusp

For an odd Hecke wave `ψ` (`RH.BilliardBound.HeckeWave`) and `Y ≥ 1`:

  `∫_{tile, y > Y} |ψ|² dμ ≤ 2³² Y^{−1/4} ∫_{tile} |ψ|² dμ`  (`cusp_le`).

This is Soundararajan's Proposition 2 (Annals 172, 2010, §2), with the rate of `arith_bound`. The proof is his reduction, with no
estimate on Bessel functions at all:
* by Parseval on each line (`two_mul_lintegral_half`), the mass above `Y` is `∫_{y > Y} ∑_{n ≥ 1} |a_n(y)|² dy/y²`;
* `a_n(y) = b(n) a_1(ny)/√n` (from `HeckeWave.euler`: `a_n(y) = C₁ b(n) √y K(2πny)`), so with `t = ny` it is
  `∫_{t > 0} H(t) W(t/Y) dt`, `H(t) = |a_1(t)|²/t² ≥ 0`, `W(u) = ∑_{1 ≤ n < u} |b(n)|²` (`mass_eq`);
* `W(t/Y) ≤ 2³² Y^{−1/4} W(t)` is `arith_bound`; and `∫ H(t) W(t) dt` is the mass above `1`, at most the mass of the tile.

Used by name: `HeckeWave`, `HeckeWave.euler`, `HeckeWave.continuous_upper`, `HeckeWave.smooth`, `HeckeWave.inv`,
`HeckeWave.odd`, `wave_coeff_odd` (`WaveEuler.lean`, `WaveCoeff.lean`); `coeffLine` (`HeckeCoeff.lean`); `prof`, `freq`
(`WaveL.lean`); `fc_eq_integral`, `slice`, `contDiff_slice`, `slice_periodic`, `hasDerivAt_coef`, `hasDerivAt_dI`,
`contDiffOn_dI` (`Whittaker.lean`); `halfStrip`, `halfStripR`, `measurableSet_halfStripR`, `lintegral_halfStrip_coord`,
`lintegral_halfStripR`, `two_mul_lintegral_half`, `slice_odd` (`ShimuraIntegral.lean`); `tile`, `mem_upper`
(`Vendor/Whole/Dec21/BilliardBound`); `arith_bound`, `A`, `box` (this folder).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.NoEscapeProof

open MeasureTheory Set Finset RH.BilliardBound UpperHalfPlane RH.Bessel.ArchBessel

open scoped ENNReal MatrixGroups ContDiff

/-! ## 1. A change of variables -/

theorem lintegral_Ioi_mul {c : ℝ} (hc : 0 < c) (H : ℝ → ℝ≥0∞) (Y : ℝ) :
    ∫⁻ y in Ioi Y, H (c * y) = ENNReal.ofReal c⁻¹ * ∫⁻ t in Ioi (c * Y), H t := by
  set e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv with hedef
  have he : ∀ y, e y = c * y := fun y => rfl
  have hmap : Measure.map e volume = ENNReal.ofReal c⁻¹ • volume := by
    have : (e : ℝ → ℝ) = (c * ·) := funext he
    rw [this, Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.2 hc)]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have hind : (Ioi Y).indicator (fun y => H (c * y)) = fun y => (Ioi (c * Y)).indicator H (e y) := by
    funext y
    rw [he]
    by_cases hy : Y < y
    · rw [indicator_of_mem (show y ∈ Ioi Y from hy),
        indicator_of_mem (show c * y ∈ Ioi (c * Y) from mul_lt_mul_of_pos_left hy hc)]
    · rw [indicator_of_notMem (show y ∉ Ioi Y from hy), indicator_of_notMem]
      intro h
      exact hy (lt_of_mul_lt_mul_left h hc.le)
  rw [hind, ← lintegral_map_equiv, hmap, lintegral_smul_measure]
  rfl

/-! ## 2. The mass above `Y` in terms of the coefficients -/

/-- `W(u) = ∑_{1 ≤ n < u} |b n|²`, in `ℝ≥0∞`. -/
def Wsum (b : ℕ → ℂ) (u : ℝ) : ℝ≥0∞ := ∑' n : ℕ, if 1 ≤ n ∧ (n : ℝ) < u then ‖b n‖ₑ ^ 2 else 0

/-- `H(t) = |a_1(t)|²/t²`. -/
def Hk (ψ : ℂ → ℂ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ 2)⁻¹ * ‖coeffLine ψ 1 t‖ₑ ^ 2

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

theorem continuousOn_coeffLine (h : HeckeWave ψ s lam) (n : ℤ) :
    ContinuousOn (fun y => coeffLine ψ n y) (Ioi 0) := by
  have h' : ContDiffOn ℝ ∞ ψ upper := contDiffOn_infty.2 h.smooth
  have hc : ContinuousOn ψ upper := h'.continuousOn
  have hcd : ContinuousOn (dI ψ) upper := (contDiffOn_dI h').continuousOn
  intro y hy
  exact (hasDerivAt_coef hc hcd (fun x y hy => hasDerivAt_dI h' x hy) n hy).continuousAt.continuousWithinAt

theorem aemeasurable_Hk (h : HeckeWave ψ s lam) : AEMeasurable (Hk ψ) (volume.restrict (Ioi 0)) := by
  refine (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).inv)).aemeasurable.mul ?_
  exact ((ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn
    (continuousOn_coeffLine h 1))).aemeasurable measurableSet_Ioi

/-- The mass above `Y` in coordinates: `∫_{halfStrip, y > Y} |ψ|² dμ = ∫_{y > Y} y^{−2} ∫_0^{1/2} |ψ(x + iy)|² dx dy`. -/
theorem lintegral_above (h : HeckeWave ψ s lam) {Y : ℝ} (hY : 0 ≤ Y) :
    ∫⁻ z in halfStrip ∩ {z : ℍ | Y < z.im}, ‖ψ z‖ₑ ^ 2 =
      ∫⁻ y in Ioi Y, ENNReal.ofReal (y ^ 2)⁻¹ * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ 2 := by
  set G : ℂ → ℝ≥0∞ := {w : ℂ | Y < w.im}.indicator (fun w => ‖ψ w‖ₑ ^ 2) with hG
  have hset : MeasurableSet {z : ℍ | Y < z.im} := measurableSet_lt measurable_const UpperHalfPlane.continuous_im.measurable
  have hGz : (fun z : ℍ => G z) = {z : ℍ | Y < z.im}.indicator (fun z : ℍ => ‖ψ z‖ₑ ^ 2) := by
    funext z
    by_cases hz : Y < z.im
    · rw [indicator_of_mem (show z ∈ {z : ℍ | Y < z.im} from hz), hG,
        indicator_of_mem (show (z : ℂ) ∈ {w : ℂ | Y < w.im} from hz)]
    · rw [indicator_of_notMem (show z ∉ {z : ℍ | Y < z.im} from hz), hG,
        indicator_of_notMem (show (z : ℂ) ∉ {w : ℂ | Y < w.im} from hz)]
  have hGm : Measurable fun z : ℍ => G z := by
    rw [hGz]
    exact (((ENNReal.continuous_pow 2).comp (continuous_enorm.comp h.continuous_upper)).measurable).indicator hset
  have e1 : ∫⁻ z in halfStrip ∩ {z : ℍ | Y < z.im}, ‖ψ z‖ₑ ^ 2 = ∫⁻ z in halfStrip, G z := by
    rw [hGz, setLIntegral_indicator hset, Set.inter_comm]
  rw [e1, lintegral_halfStrip_coord hGm]
  have hpt : ∀ p : ℝ × ℝ, G ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
      {q : ℝ × ℝ | Y < q.2}.indicator (fun q => ‖ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ₑ ^ 2) p := by
    intro p
    simp only [hG, indicator, mem_ofPred_eq]
    simp
  simp_rw [hpt]
  have hcont : ContinuousOn (fun q : ℝ × ℝ => ‖ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ₑ ^ 2) halfStripR := by
    have hc : ContinuousOn ψ upper := (h.smooth 0).continuousOn
    have hl : Continuous fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by fun_prop
    exact (ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn
      (hc.comp hl.continuousOn fun q hq => mem_upper hq.2.2))
  rw [lintegral_halfStripR]
  · have hy : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (y ^ 2)⁻¹ *
          {q : ℝ × ℝ | Y < q.2}.indicator (fun q => ‖ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ₑ ^ 2) (x, y) =
        (Ioi Y).indicator (fun y => ENNReal.ofReal (y ^ 2)⁻¹ *
          ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ 2) y := by
      intro y _
      by_cases hYy : Y < y
      · rw [indicator_of_mem (show y ∈ Ioi Y from hYy), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [indicator_of_mem (show (x, y) ∈ {q : ℝ × ℝ | Y < q.2} from hYy)]
      · rw [indicator_of_notMem (show y ∉ Ioi Y from hYy)]
        have : ∀ x : ℝ, ENNReal.ofReal (y ^ 2)⁻¹ *
            {q : ℝ × ℝ | Y < q.2}.indicator (fun q => ‖ψ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ₑ ^ 2) (x, y) = 0 :=
          fun x => by rw [indicator_of_notMem (show (x, y) ∉ {q : ℝ × ℝ | Y < q.2} from hYy), mul_zero]
        simp only [this, lintegral_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hy, setLIntegral_indicator measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left hY]
  · refine (ENNReal.measurable_ofReal.comp ((measurable_snd.pow_const 2).inv)).aemeasurable.mul ?_
    exact (hcont.aemeasurable measurableSet_halfStripR).indicator (measurableSet_lt measurable_const measurable_snd)

/-- Parseval on a line, over `n ≥ 0`: `∫_0^{1/2} |ψ(x + iy)|² dx = ∑_{n ≥ 0} |a_n(y)|²`. -/
theorem lintegral_line (h : HeckeWave ψ s lam) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ 2 = ∑' n : ℕ, ‖coeffLine ψ n y‖ₑ ^ 2 := by
  have hslice : Continuous (slice ψ y) := (contDiff_slice h.smooth hy).continuous
  have hev : ∀ x, ‖slice ψ y (-x)‖ = ‖slice ψ y x‖ := fun x => by rw [slice_odd h.odd hy, norm_neg]
  have hpar := two_mul_lintegral_half hslice (slice_periodic h.inv hy) hev
  have hfc : ∀ m : ℤ, fc (slice ψ y) m = coeffLine ψ m y := fun m => by rw [fc_eq_integral]; rfl
  simp only [hfc] at hpar
  set c : ℤ → ℝ≥0∞ := fun n => ‖coeffLine ψ n y‖ₑ ^ 2 with hc
  have hodd : ∀ n : ℤ, c (-n) = c n := fun n => by
    simp only [hc]; rw [wave_coeff_odd h.smooth h.inv h.odd hy n, enorm_neg]
  have h0 : c 0 = 0 := by
    have := wave_coeff_odd h.smooth h.inv h.odd hy 0
    rw [neg_zero] at this
    have hz : coeffLine ψ 0 y = 0 := by linear_combination this / 2
    simp [hc, hz]
  have hsplit : ∑' n : ℤ, c n = ∑' n : ℕ, c n + ∑' n : ℕ, c (-((n : ℤ) + 1)) :=
    (ENNReal.summable.hasSum.of_nat_of_neg_add_one ENNReal.summable.hasSum).tsum_eq
  have hshift : ∑' n : ℕ, c (-((n : ℤ) + 1)) = ∑' n : ℕ, c n := by
    rw [tsum_eq_zero_add' (f := fun n : ℕ => c n) ENNReal.summable]
    simp only [Nat.cast_zero, h0, zero_add]
    refine tsum_congr fun n => ?_
    have := hodd ((n : ℤ) + 1)
    rw [this, Nat.cast_succ]
  have : (2 : ℝ≥0∞) * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ 2 =
      2 * ∑' n : ℕ, c n := by
    calc _ = ∑' n : ℤ, c n := hpar
      _ = _ := by rw [hsplit, hshift, two_mul]
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 this

/-- `|a_n(y)|² = |b n|² n⁻¹ |a_1(ny)|²`. -/
theorem coeff_sq {C₁ : ℂ} {b : ℕ → ℂ} (hco : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y →
      coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) (hb1 : b 1 = 1)
    {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    ‖coeffLine ψ n y‖ₑ ^ 2 = ‖b n‖ₑ ^ 2 * (ENNReal.ofReal (n : ℝ)⁻¹ * ‖coeffLine ψ 1 (n * y)‖ₑ ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 := hco n hn y hy
  have e2 := hco 1 one_pos (n * y) (mul_pos hn0 hy)
  rw [hb1, mul_one] at e2
  push_cast at e2
  have hK : besselKernel (s - 1 / 2) (freq (n : ℤ) * y) = besselKernel (s - 1 / 2) (freq 1 * (n * y)) := by
    congr 1
    simp only [freq, Int.cast_natCast, Int.cast_one, abs_one, abs_of_nonneg hn0.le]
    ring
  have hreal : ‖coeffLine ψ n y‖ ^ 2 = ‖b n‖ ^ 2 * ((n : ℝ)⁻¹ * ‖coeffLine ψ 1 (n * y)‖ ^ 2) := by
    rw [e1, e2, prof, prof, hK, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : √y ^ 2 = y := Real.sq_sqrt hy.le
    have h2 : √(n * y) ^ 2 = n * y := Real.sq_sqrt (by positivity)
    simp only [mul_pow, h1, h2]
    field_simp
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), hreal]

/-- **The mass above `Y`**: `∫_{halfStrip, y > Y} |ψ|² dμ = ∫_{t > 0} W(t/Y) H(t) dt`. -/
theorem mass_eq (h : HeckeWave ψ s lam) {C₁ : ℂ} {b : ℕ → ℂ}
    (hco : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) (hb1 : b 1 = 1)
    {Y : ℝ} (hY : 0 < Y) :
    ∫⁻ z in halfStrip ∩ {z : ℍ | Y < z.im}, ‖ψ z‖ₑ ^ 2 = ∫⁻ t in Ioi 0, Wsum b (t / Y) * Hk ψ t := by
  rw [lintegral_above h hY.le]
  set β : ℕ → ℝ≥0∞ := fun n => if 1 ≤ n then ‖b n‖ₑ ^ 2 else 0 with hβ
  -- the integrand as a series
  have hpt : ∀ y ∈ Ioi Y, ENNReal.ofReal (y ^ 2)⁻¹ *
      ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ 2 =
      ∑' n : ℕ, β n * (ENNReal.ofReal n * Hk ψ (n * y)) := by
    intro y hy
    have hy0 : 0 < y := lt_trans hY hy
    rw [lintegral_line h hy0, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := wave_coeff_odd h.smooth h.inv h.odd hy0 0
      rw [neg_zero] at this
      have hz : coeffLine ψ 0 y = 0 := by linear_combination this / 2
      simp [hβ, hz]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [coeff_sq hco hb1 hn hy0, hβ]
      simp only [if_pos (Nat.one_le_iff_ne_zero.2 hn.ne'), Hk]
      have e : ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (n : ℝ)⁻¹ =
          ENNReal.ofReal n * ENNReal.ofReal (((n : ℝ) * y) ^ 2)⁻¹ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      calc ENNReal.ofReal (y ^ 2)⁻¹ * (‖b n‖ₑ ^ 2 * (ENNReal.ofReal (n : ℝ)⁻¹ * ‖coeffLine ψ 1 (n * y)‖ₑ ^ 2))
          = ‖b n‖ₑ ^ 2 * ((ENNReal.ofReal (y ^ 2)⁻¹ * ENNReal.ofReal (n : ℝ)⁻¹) * ‖coeffLine ψ 1 (n * y)‖ₑ ^ 2) := by ring
        _ = _ := by rw [e]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
  -- exchange, substitute
  have hmeas : ∀ n : ℕ, AEMeasurable (fun y : ℝ => β n * (ENNReal.ofReal n * Hk ψ (n * y))) (volume.restrict (Ioi Y)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hβ]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      refine AEMeasurable.const_mul (AEMeasurable.const_mul ?_ _) _
      have hc : ContinuousOn (fun y : ℝ => coeffLine ψ 1 (n * y)) (Ioi Y) :=
        (continuousOn_coeffLine h 1).comp (by fun_prop : Continuous fun y : ℝ => (n : ℝ) * y).continuousOn
          fun y hy => mul_pos hn0 (lt_trans hY hy)
      show AEMeasurable (fun y : ℝ => ENNReal.ofReal (((n : ℝ) * y) ^ 2)⁻¹ * ‖coeffLine ψ 1 (n * y)‖ₑ ^ 2) _
      exact (ENNReal.measurable_ofReal.comp (((measurable_const.mul measurable_id).pow_const 2).inv)).aemeasurable.mul
        (((ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn hc)).aemeasurable
          measurableSet_Ioi)
  rw [lintegral_tsum hmeas]
  have hterm : ∀ n : ℕ, ∫⁻ y in Ioi Y, β n * (ENNReal.ofReal n * Hk ψ (n * y)) =
      ∫⁻ t in Ioi 0, (if 1 ≤ n ∧ (n : ℝ) < t / Y then ‖b n‖ₑ ^ 2 else 0) * Hk ψ t := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hβ]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn.ne'
      rw [lintegral_const_mul' _ _ (by simp [hβ, hn1]), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioi_mul hn0, ← mul_assoc (ENNReal.ofReal n), ← ENNReal.ofReal_mul hn0.le, mul_inv_cancel₀ hn0.ne',
        ENNReal.ofReal_one, one_mul]
      have hind : ∀ t : ℝ, (if 1 ≤ n ∧ (n : ℝ) < t / Y then ‖b n‖ₑ ^ 2 else 0) * Hk ψ t =
          (Ioi (n * Y)).indicator (fun t => ‖b n‖ₑ ^ 2 * Hk ψ t) t := by
        intro t
        by_cases ht : (n : ℝ) * Y < t
        · rw [indicator_of_mem (show t ∈ Ioi ((n : ℝ) * Y) from ht), if_pos ⟨hn1, (lt_div_iff₀ hY).2 ht⟩]
        · rw [indicator_of_notMem (show t ∉ Ioi ((n : ℝ) * Y) from ht), if_neg fun h' => ht ((lt_div_iff₀ hY).1 h'.2),
            zero_mul]
      simp_rw [hind]
      rw [setLIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left (by positivity),
        lintegral_const_mul' _ _ (by simp [hβ, hn1])]
      simp [hβ, hn1]
  simp_rw [hterm]
  rw [← lintegral_tsum]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Wsum, ENNReal.tsum_mul_right]
  · intro n
    refine AEMeasurable.mul ?_ (aemeasurable_Hk h)
    refine Measurable.aemeasurable (Measurable.ite ?_ measurable_const measurable_const)
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_id.div_const Y))

/-! ## 3. The arithmetic theorem at strict sums -/

theorem Wsum_eq (b : ℕ → ℂ) {u : ℝ} : Wsum b u = ENNReal.ofReal (A b ((⌈u⌉₊ - 1 : ℕ) : ℝ)) := by
  have hbox : box ((⌈u⌉₊ - 1 : ℕ) : ℝ) = (range ⌈u⌉₊).filter (fun n : ℕ => 1 ≤ n ∧ (n : ℝ) < u) := by
    ext n
    rw [mem_box, mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : n ≤ ⌈u⌉₊ - 1 := by exact_mod_cast h2
      have h4 : n < ⌈u⌉₊ := by omega
      exact ⟨h4, h1, Nat.lt_ceil.1 h4⟩
    · rintro ⟨h4, h1, -⟩
      exact ⟨h1, by exact_mod_cast (by omega : n ≤ ⌈u⌉₊ - 1)⟩
  rw [Wsum, A, hbox, sum_filter, ENNReal.ofReal_sum_of_nonneg (fun n _ => by split_ifs <;> positivity)]
  rw [tsum_eq_sum (s := range ⌈u⌉₊)]
  · refine sum_congr rfl fun n _ => ?_
    split_ifs
    · rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    · simp
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [if_neg]
    rintro ⟨-, h⟩
    exact absurd (Nat.lt_ceil.2 h) (not_lt.2 hn)

/-- **`W(t/Y) ≤ 2³² Y^{−1/4} W(t)`** for `Y ≥ 1`. -/
theorem Wsum_le {b : ℕ → ℂ} (hb : HeckeRec b) {Y : ℝ} (hY : 1 ≤ Y) (t : ℝ) :
    Wsum b (t / Y) ≤ ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * Wsum b t := by
  have hY0 : 0 < Y := by linarith
  rw [Wsum_eq b, Wsum_eq b, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set m : ℕ := ⌈t / Y⌉₊ - 1 with hm
  have h1 := arith_bound hb ((m : ℝ) * Y) hY
  rw [mul_div_assoc, div_self hY0.ne', mul_one] at h1
  have hsub : A b ((m : ℝ) * Y) ≤ A b ((⌈t⌉₊ - 1 : ℕ) : ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity
    rw [mem_box] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hm1 : 1 ≤ m := by
      by_contra h0
      push Not at h0
      have h00 : m = 0 := by omega
      have := hn.2
      rw [h00] at this
      push_cast at this
      linarith
    have hc1 : 2 ≤ ⌈t / Y⌉₊ := by omega
    have htY : 0 < t / Y := Nat.ceil_pos.1 (by omega)
    have hmt : (m : ℝ) < t / Y := by
      have h2 : (⌈t / Y⌉₊ : ℝ) < t / Y + 1 := Nat.ceil_lt_add_one htY.le
      have h3 : ((⌈t / Y⌉₊ - 1 : ℕ) : ℝ) = (⌈t / Y⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hm, h3]; linarith
    have hnt : (n : ℝ) < t := by
      have := (lt_div_iff₀ hY0).1 hmt
      linarith [hn.2]
    have : n < ⌈t⌉₊ := Nat.lt_ceil.2 hnt
    exact_mod_cast (by omega : n ≤ ⌈t⌉₊ - 1)
  calc A b (m : ℝ) ≤ 2 ^ 32 * Y ^ (-(1 / 4 : ℝ)) * A b ((m : ℝ) * Y) := h1
    _ ≤ 2 ^ 32 * Y ^ (-(1 / 4 : ℝ)) * A b ((⌈t⌉₊ - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)

/-! ## 4. The cusp bound -/

theorem tile_inter_eq {Y : ℝ} (hY : 1 ≤ Y) : tile ∩ {z : ℍ | Y < z.im} = halfStrip ∩ {z : ℍ | Y < z.im} := by
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, tile, halfStrip]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩; exact ⟨⟨h1, h2⟩, h4⟩
  · rintro ⟨⟨h1, h2⟩, h4⟩
    refine ⟨⟨h1, h2, ?_⟩, h4⟩
    rw [Complex.normSq_apply]
    have : 1 < z.im := lt_of_le_of_lt hY h4
    have hi : (z : ℂ).im = z.im := rfl
    rw [hi]
    nlinarith [mul_self_nonneg (z : ℂ).re]

/-- **No escape of mass for one wave (Soundararajan's Proposition 2)**: for an odd Hecke wave and `Y ≥ 1`,
`∫_{tile, y > Y} |ψ|² dμ ≤ 2³² Y^{−1/4} ∫_{tile} |ψ|² dμ`. -/
theorem cusp_le (h : HeckeWave ψ s lam) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖ψ z‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 := by
  obtain ⟨C₁, b, -, hHR, -, hco, -⟩ := h.euler
  have hY0 : 0 < Y := by linarith
  rw [tile_inter_eq hY, mass_eq h hco hHR.one hY0]
  have h1 : ∫⁻ z in halfStrip ∩ {z : ℍ | 1 < z.im}, ‖ψ z‖ₑ ^ 2 ≤ ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 := by
    rw [← tile_inter_eq le_rfl]
    exact lintegral_mono_set inter_subset_left
  rw [mass_eq h hco hHR.one one_pos] at h1
  simp only [div_one] at h1
  calc ∫⁻ t in Ioi 0, Wsum b (t / Y) * Hk ψ t
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * (Wsum b t * Hk ψ t) := by
        refine lintegral_mono fun t => ?_
        rw [← mul_assoc]
        gcongr
        exact Wsum_le hHR hY t
    _ = ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ t in Ioi 0, Wsum b t * Hk ψ t :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by gcongr

end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.lintegral_Ioi_mul
#print axioms RH.GravityLaw.NoEscapeProof.mass_eq
#print axioms RH.GravityLaw.NoEscapeProof.Wsum_le
#print axioms RH.GravityLaw.NoEscapeProof.cusp_le
