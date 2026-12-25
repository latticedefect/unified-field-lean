import Vendor.Whole.Dec25.NoEscape.Cusp
import Vendor.Whole.Dec25.LimitsAreArea.Weyl

/-!
# No escape of mass for the even waves

The tree's `NoEscape` (`Join.lean`, `cusp_le` in `Cusp.lean`) is for the odd Hecke waves (`RH.BilliardBound.HeckeWave` has
oddness as a field). Soundararajan's arithmetic theorem (`arith_bound`) has no parity. Of the wave half, `Cusp.lean` uses the
oddness in exactly three places: `|ψ(−x + iy)| = |ψ(x + iy)|` (Parseval on half a period), `|a_{−n}(y)| = |a_n(y)|`, and
`a_0(y) = 0`. Here they are the fields of `SymWave`, and the cusp bound is proved for every `SymWave` with an Euler product
(`cusp_le_gen`). Both parities are instances: `HeckeWave.symWave` (odd) and `EvenWave.symWave` (even: `ψ(−z̄) = ψ(z)` gives the
first two, the field `cusp`, zero constant term, gives the third).

**The even Euler product.** For an even wave (`RH.GravityLaw.LimitsAreAreaProof.EvenWave`, `Vendor/Whole/Dec25/LimitsAreArea/
Weyl.lean`), the Fourier coefficients are numbers times the profile `√y K_{r−½}(2π|n|y)` with Hecke's recursion, and
`C₁ ≠ 0`, `b(n) = C_n/C₁` has `HeckeRec` (`EvenWave.coeff_numbers`, `EvenWave.euler_data`), **provided the coefficients are
square-integrable beyond `y = 1`** (`EvenCoeffL2`): that is what discards the growing Whittaker solution in `coeff_eq_prof`.
`EvenWave` has no field that gives it: it has no finite energy, no `L²` condition and no growth condition. For the odd waves it
comes from the field `finite_energy` through the Dirichlet walls (`integrable_coeff_sq`, `WaveCoeff.lean`), which an even wave
does not have. So **the missing structure field is `EvenCoeffL2 u`** (implied by moderate growth, which every Maaß cusp form has),
and `even_cusp_le` is proved from it, with nothing else assumed.

Used by name: `Wsum`, `Hk`, `coeff_sq`, `Wsum_le`, `tile_inter_eq`, `lintegral_Ioi_mul`, `cusp_le` (`Cusp.lean`); `arith_bound`
through `Wsum_le`; `HeckeWave`, `wave_coeff_odd`, `wave_hasSum`, `HeckeRec` (`WaveEuler.lean`, `WaveCoeff.lean`); `EvenWave`
(`Weyl.lean`); `coeffLine`, `coeffLine_hecke`, `per_of_inv` (`HeckeCoeff.lean`); `fc`, `fc_eq_integral`, `slice`,
`contDiff_slice`, `slice_periodic`, `coef_whittaker`, `hasDerivAt_coef`, `hasDerivAt_dI`, `contDiffOn_dI`, `dI`
(`Whittaker.lean`); `prof`, `freq`, `coeff_eq_prof`, `scalar_hecke`, `WhitSol` (`WaveL.lean`); `halfStrip`, `halfStripR`,
`lintegral_halfStrip_coord`, `lintegral_halfStripR`, `two_mul_lintegral_half`, `slice_odd` (`ShimuraIntegral.lean`).

New: `SymWave`, `HeckeWave.symWave`, `fc_neg_of_even`, `slice_even`, `coeffLine_neg_of_even`, `coeffLine_zero_of_cusp`,
`EvenWave.symWave`, the `_gen` versions of `continuousOn_coeffLine`, `aemeasurable_Hk`, `lintegral_above`, `lintegral_line`,
`mass_eq` (proofs of `Cusp.lean` with the three uses of oddness replaced by the fields of `SymWave`), `cusp_le_gen`,
`EvenCoeffL2` (the named field), `EvenWave.coeff_numbers`, `EvenWave.euler_data` (proofs of `HeckeWave.coeff_numbers` and
`HeckeWave.euler` with the even symmetry and `EvenCoeffL2`), `even_cusp_le`, and `odd_cusp_le_gen` (the odd case again, a check).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.NoEscapeProof

open MeasureTheory Set Finset RH.BilliardBound UpperHalfPlane RH.Bessel.ArchBessel
open RH.GravityLaw.LimitsAreAreaProof

open scoped ENNReal MatrixGroups ContDiff

/-! ## 1. Symmetric waves -/

/-- **A symmetric wave**: smooth, `SL₂(ℤ)`-invariant, `|ψ(−x + iy)| = |ψ(x + iy)|`, `|a_{−n}(y)| = |a_n(y)|` and `a_0(y) = 0`.
The three properties of an odd wave that `Cusp.lean` uses, and which an even cusp form has as well. -/
structure SymWave (ψ : ℂ → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiffOn ℝ n ψ upper
  inv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z
  sym_slice : ∀ {y : ℝ}, 0 < y → ∀ x : ℝ, ‖slice ψ y (-x)‖ = ‖slice ψ y x‖
  sym_coeff : ∀ {y : ℝ}, 0 < y → ∀ n : ℤ, ‖coeffLine ψ (-n) y‖ = ‖coeffLine ψ n y‖
  zero : ∀ {y : ℝ}, 0 < y → coeffLine ψ 0 y = 0

variable {ψ : ℂ → ℂ} {s : ℂ}

theorem SymWave.continuous_upper' (h : SymWave ψ) : Continuous fun z : ℍ => ψ z :=
  (h.smooth 0).continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos

/-- An odd Hecke wave is a symmetric wave. -/
theorem HeckeWave.symWave {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) : SymWave ψ where
  smooth := h.smooth
  inv := h.inv
  sym_slice hy x := by rw [slice_odd h.odd hy, norm_neg]
  sym_coeff hy n := by rw [wave_coeff_odd h.smooth h.inv h.odd hy n, norm_neg]
  zero hy := by
    have := wave_coeff_odd h.smooth h.inv h.odd hy 0
    rw [neg_zero] at this
    linear_combination this / 2

/-- **Reflection**: if `f(−x) = f(x)`, then `fc f (−n) = fc f n`. -/
theorem fc_neg_of_even {f : ℝ → ℂ} (hper : Function.Periodic f 1) (hev : ∀ x, f (-x) = f x) (n : ℤ) :
    fc f (-n) = fc f n := by
  rw [fc_eq_integral, fc_eq_integral]
  set g : ℝ → ℂ := fun x => Complex.exp (-(2 * Real.pi * Complex.I * n * x)) * f x with hg
  have hgper : Function.Periodic g 1 := by
    intro x
    simp only [hg, hper x]
    congr 1
    rw [show -(2 * Real.pi * Complex.I * n * ((x + 1 : ℝ) : ℂ)) =
        -(2 * Real.pi * Complex.I * n * x) + (-n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have e1 : (fun x : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * x)) * f x) = fun x => g (-x) := by
    funext x
    simp only [hg, hev]
    push_cast
    ring_nf
  rw [e1, intervalIntegral.integral_comp_neg]
  have := hgper.intervalIntegral_add_eq (-1) 0
  simp only [neg_add_cancel, zero_add] at this
  rw [neg_zero, this]

/-- On a horizontal line an even function `ψ(−z̄) = ψ(z)` is even in `x`. -/
theorem slice_even {ψ : ℂ → ℂ} (hev : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = ψ z) {y : ℝ} (hy0 : 0 < y) (x : ℝ) :
    slice ψ y (-x) = slice ψ y x := by
  have hz : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy0]
  have h : ψ (-(starRingEnd ℂ) ((x : ℂ) + (y : ℂ) * Complex.I)) = ψ ((x : ℂ) + (y : ℂ) * Complex.I) :=
    hev ⟨_, hz⟩
  simp only [RH.BilliardBound.slice]
  rw [← h]; congr 1; apply Complex.ext <;> simp

/-- The coefficients of an even invariant function are even in `n`. -/
theorem coeffLine_neg_of_even (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hev : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = ψ z) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    coeffLine ψ (-n) y = coeffLine ψ n y := by
  have hfc : ∀ m : ℤ, fc (slice ψ y) m = coeffLine ψ m y := fun m => by rw [fc_eq_integral]; rfl
  rw [← hfc, ← hfc]
  exact fc_neg_of_even (slice_periodic hinv hy) (slice_even hev hy) n

/-- The zeroth coefficient is the constant term. -/
theorem coeffLine_zero_of_cusp (hcusp : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, ψ ((x : ℂ) + (y : ℂ) * Complex.I) = 0)
    {y : ℝ} (hy : 0 < y) : coeffLine ψ 0 y = 0 := by
  rw [coeffLine]
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  exact hcusp y hy

/-- An even Hecke–Maaß cusp form is a symmetric wave. -/
theorem EvenWave.symWave {u : ℂ → ℂ} {r : ℂ} {mu : ℕ → ℂ} (h : EvenWave u r mu) : SymWave u where
  smooth := h.smooth
  inv := h.inv
  sym_slice hy x := by rw [slice_even h.even hy]
  sym_coeff hy n := by rw [coeffLine_neg_of_even h.inv h.even hy n]
  zero hy := coeffLine_zero_of_cusp h.cusp hy

/-! ## 2. The mass above `Y`, for a symmetric wave -/


theorem continuousOn_coeffLine_gen (h : SymWave ψ) (n : ℤ) :
    ContinuousOn (fun y => coeffLine ψ n y) (Ioi 0) := by
  have h' : ContDiffOn ℝ ∞ ψ upper := contDiffOn_infty.2 h.smooth
  have hc : ContinuousOn ψ upper := h'.continuousOn
  have hcd : ContinuousOn (dI ψ) upper := (contDiffOn_dI h').continuousOn
  intro y hy
  exact (hasDerivAt_coef hc hcd (fun x y hy => hasDerivAt_dI h' x hy) n hy).continuousAt.continuousWithinAt

theorem aemeasurable_Hk_gen (h : SymWave ψ) : AEMeasurable (Hk ψ) (volume.restrict (Ioi 0)) := by
  refine (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).inv)).aemeasurable.mul ?_
  exact ((ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn
    (continuousOn_coeffLine_gen h 1))).aemeasurable measurableSet_Ioi

/-- The mass above `Y` in coordinates: `∫_{halfStrip, y > Y} |ψ|² dμ = ∫_{y > Y} y^{−2} ∫_0^{1/2} |ψ(x + iy)|² dx dy`. -/
theorem lintegral_above_gen (h : SymWave ψ) {Y : ℝ} (hY : 0 ≤ Y) :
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
    exact (((ENNReal.continuous_pow 2).comp (continuous_enorm.comp h.continuous_upper')).measurable).indicator hset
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
theorem lintegral_line_gen (h : SymWave ψ) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ 2 = ∑' n : ℕ, ‖coeffLine ψ n y‖ₑ ^ 2 := by
  have hslice : Continuous (slice ψ y) := (contDiff_slice h.smooth hy).continuous
  have hev : ∀ x, ‖slice ψ y (-x)‖ = ‖slice ψ y x‖ := h.sym_slice hy
  have hpar := two_mul_lintegral_half hslice (slice_periodic h.inv hy) hev
  have hfc : ∀ m : ℤ, fc (slice ψ y) m = coeffLine ψ m y := fun m => by rw [fc_eq_integral]; rfl
  simp only [hfc] at hpar
  set c : ℤ → ℝ≥0∞ := fun n => ‖coeffLine ψ n y‖ₑ ^ 2 with hc
  have hodd : ∀ n : ℤ, c (-n) = c n := fun n => by
    simp only [hc]; rw [← ofReal_norm, ← ofReal_norm, h.sym_coeff hy n]
  have h0 : c 0 = 0 := by
    have hz : coeffLine ψ 0 y = 0 := h.zero hy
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

/-- **The mass above `Y`**: `∫_{halfStrip, y > Y} |ψ|² dμ = ∫_{t > 0} W(t/Y) H(t) dt`. -/
theorem mass_eq_gen (h : SymWave ψ) {C₁ : ℂ} {b : ℕ → ℂ}
    (hco : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) (hb1 : b 1 = 1)
    {Y : ℝ} (hY : 0 < Y) :
    ∫⁻ z in halfStrip ∩ {z : ℍ | Y < z.im}, ‖ψ z‖ₑ ^ 2 = ∫⁻ t in Ioi 0, Wsum b (t / Y) * Hk ψ t := by
  rw [lintegral_above_gen h hY.le]
  set β : ℕ → ℝ≥0∞ := fun n => if 1 ≤ n then ‖b n‖ₑ ^ 2 else 0 with hβ
  -- the integrand as a series
  have hpt : ∀ y ∈ Ioi Y, ENNReal.ofReal (y ^ 2)⁻¹ *
      ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ 2 =
      ∑' n : ℕ, β n * (ENNReal.ofReal n * Hk ψ (n * y)) := by
    intro y hy
    have hy0 : 0 < y := lt_trans hY hy
    rw [lintegral_line_gen h hy0, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hz : coeffLine ψ 0 y = 0 := h.zero hy0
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
        (continuousOn_coeffLine_gen h 1).comp (by fun_prop : Continuous fun y : ℝ => (n : ℝ) * y).continuousOn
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
    refine AEMeasurable.mul ?_ (aemeasurable_Hk_gen h)
    refine Measurable.aemeasurable (Measurable.ite ?_ measurable_const measurable_const)
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_id.div_const Y))

/-! ## 3. The cusp bound -/

/-- **No escape of mass for one symmetric wave with an Euler product** (Soundararajan's Proposition 2): for `Y ≥ 1`,
`∫_{tile, y > Y} |ψ|² dμ ≤ 2³² Y^{−1/4} ∫_{tile} |ψ|² dμ`. -/
theorem cusp_le_gen (h : SymWave ψ) {C₁ : ℂ} {b : ℕ → ℂ} (hHR : HeckeRec b)
    (hco : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖ψ z‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 := by
  have hY0 : 0 < Y := by linarith
  rw [tile_inter_eq hY, mass_eq_gen h hco hHR.one hY0]
  have h1 : ∫⁻ z in halfStrip ∩ {z : ℍ | 1 < z.im}, ‖ψ z‖ₑ ^ 2 ≤ ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 := by
    rw [← tile_inter_eq le_rfl]
    exact lintegral_mono_set inter_subset_left
  rw [mass_eq_gen h hco hHR.one one_pos] at h1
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


/-- No escape of mass for an odd Hecke wave, through `SymWave` (the same statement as `cusp_le`: a check of the generalisation). -/
theorem odd_cusp_le_gen {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖ψ z‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 := by
  obtain ⟨C₁, b, -, hHR, -, hco, -⟩ := h.euler
  exact cusp_le_gen (HeckeWave.symWave h) hHR hco hY

/-- **No escape of mass for an even cusp form with an Euler product**: if the coefficients of an even wave are
`a_n(y) = C₁ b(n) √y K_{r−½}(2πny)` with `HeckeRec b`, the mass above `Y ≥ 1` is at most `2³² Y^{−1/4}` times the mass of the
tile. -/
theorem even_cusp_le_of_coeff {u : ℂ → ℂ} {r : ℂ} {mu : ℕ → ℂ} (hw : EvenWave u r mu) {C₁ : ℂ} {b : ℕ → ℂ}
    (hHR : HeckeRec b)
    (hco : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine u n y = C₁ * b n * prof (r - 1 / 2) (freq n) y)
    {Y : ℝ} (hY : 1 ≤ Y) :
    ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖u z‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖u z‖ₑ ^ 2 :=
  cusp_le_gen (EvenWave.symWave hw) hHR hco hY

end RH.GravityLaw.NoEscapeProof

namespace RH.GravityLaw.NoEscapeProof

open Complex Real Set Filter MeasureTheory intervalIntegral RH.BilliardBound RH.GravityLaw.LimitsAreAreaProof
open scoped MatrixGroups ContDiff ENNReal

/-! ## 4. The even Euler product -/

/-- **The missing field** (named Prop): the Fourier coefficients of `u` and of its `y`-derivative are square-integrable on
`y > 1`. For an odd wave it follows from the field `finite_energy` (`integrable_coeff_sq`); `EvenWave` has no field that
gives it. -/
def EvenCoeffL2 (u : ℂ → ℂ) : Prop :=
  ∀ n : ℤ, IntegrableOn (fun y => ‖coeffLine u n y‖ ^ 2 + ‖coeffLine (dI u) n y‖ ^ 2) (Ioi 1)

/-- **The coefficients of an even wave are numbers with Hecke's recursion** (given `EvenCoeffL2`): `a_n(y) = C_n √y K(2π|n|y)`
for `n ≠ 0` and `μ_p C_n = √p (C_{np} + [p ∣ n] C_{n/p})`. The proof of `HeckeWave.coeff_numbers`. -/
theorem EvenWave.coeff_numbers {u : ℂ → ℂ} {r : ℂ} {mu : ℕ → ℂ} (hw : EvenWave u r mu) (hL : EvenCoeffL2 u) :
    ∃ C : ℤ → ℂ,
      (∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine u n y = C n * prof (r - 1 / 2) (freq n) y) ∧
      ∀ p : ℕ, p.Prime → ∀ n : ℤ, n ≠ 0 →
        mu p * C n = (√(p : ℝ) : ℂ) * (C (n * p) + if (p : ℤ) ∣ n then C (n / p) else 0) := by
  have hsm := hw.smooth
  have hinv := hw.inv
  have hlap := hw.lap
  have hp := hw.hecke
  have h : ContDiffOn ℝ ∞ u upper := contDiffOn_infty.2 hsm
  have hc : ContinuousOn u upper := h.continuousOn
  have hcd : ContinuousOn (dI u) upper := (contDiffOn_dI h).continuousOn
  have hlap' : ∀ (x : ℝ) {y : ℝ}, 0 < y →
      RH.Paths.Scattering.hypLap u ((x : ℂ) + (y : ℂ) * I) = RH.SelbergHalf.lap 2 r * u ((x : ℂ) + (y : ℂ) * I) :=
    fun x y hy => hlap ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩
  have hW : ∀ n : ℤ, n ≠ 0 →
      WhitSol (1 / 4 - (r - 1 / 2) ^ 2) (freq n) (fun y => coeffLine u n y) (fun y => coeffLine (dI u) n y) := by
    intro n hn
    obtain ⟨A1, A2, hA⟩ := coef_whittaker h (fun y hy => slice_periodic hinv hy) hlap' hn
    have hfc : ∀ t : ℝ, fc (slice u t) n = coeffLine u n t := fun t => by
      rw [fc_eq_integral]
      rfl
    have hD : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => coeffLine u n y) (coeffLine (dI u) n y) y :=
      fun y hy => hasDerivAt_coef hc hcd (fun x y hy => hasDerivAt_dI h x hy) n hy
    intro y hy
    obtain ⟨hA1, hA2, hA3⟩ := hA y hy
    simp only [hfc] at hA1 hA3
    have e1 : ∀ t : ℝ, 0 < t → A1 t = coeffLine (dI u) n t := fun t ht => by
      have := (hA t ht).1
      simp only [hfc] at this
      exact this.unique (hD t ht)
    have hev : A1 =ᶠ[nhds y] fun t => coeffLine (dI u) n t := by
      filter_upwards [lt_mem_nhds hy] with t ht
      exact e1 t ht
    refine ⟨hD y hy, A2 y, hA2.congr_of_eventuallyEq hev.symm, ?_⟩
    have hlapS : RH.SelbergHalf.lap 2 r = 1 / 4 - (r - 1 / 2) ^ 2 := by
      unfold RH.SelbergHalf.lap
      push_cast
      ring
    have hR : (freq n) ^ 2 = 4 * π ^ 2 * (n : ℝ) ^ 2 := by
      unfold freq
      rw [mul_pow, sq_abs]
      ring
    have hfreq : ((freq n : ℝ) : ℂ) ^ 2 = 4 * π ^ 2 * (n : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, hR]
      push_cast
      ring
    rw [hlapS] at hA3
    rw [hfreq]
    linear_combination hA3
  have hC : ∀ n : ℤ, ∃ c : ℂ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine u n y = c * prof (r - 1 / 2) (freq n) y := by
    intro n
    by_cases hn : n = 0
    · exact ⟨0, fun h0 => absurd hn h0⟩
    · have hf1 : 1 ≤ freq n := by
        have h1 : 1 ≤ |(n : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hn
        unfold freq
        nlinarith [Real.pi_gt_three]
      have hW' := hW n hn
      obtain ⟨c, hc'⟩ := coeff_eq_prof (r - 1 / 2) hf1 hW' (hL n)
      exact ⟨c, fun _ => hc'⟩
  choose C hCn using hC
  refine ⟨C, fun n hn => hCn n hn, fun p hpr n hn => ?_⟩
  exact scalar_hecke hpr.pos (fun m hm y hy => hCn m hm y hy)
    (fun m y hy => coeffLine_hecke hc (per_of_inv hinv) hpr.pos (hp p hpr) m hy) hn

/-- **The Euler product of an even wave** (given `EvenCoeffL2`): `C₁ ≠ 0` and `b(n) = C_n/C₁` with Hecke's recursion and
`a_n(y) = C₁ b(n) √y K_{r−½}(2πny)` for `n ≥ 1`. The proof of `HeckeWave.euler`, with the even symmetry and the zero constant
term in place of the oddness. -/
theorem EvenWave.euler_data {u : ℂ → ℂ} {r : ℂ} {mu : ℕ → ℂ} (hw : EvenWave u r mu) (hL : EvenCoeffL2 u) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧
      ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine u n y = C₁ * b n * prof (r - 1 / 2) (freq n) y := by
  obtain ⟨C, hcoef, hrec⟩ := EvenWave.coeff_numbers hw hL
  have hsm := hw.smooth
  have hinv := hw.inv
  have hrecN : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
      mu p * C m = (√(p : ℝ) : ℂ) * (C ((p * m : ℕ) : ℤ) + if p ∣ m then C ((m / p : ℕ) : ℤ) else 0) := by
    intro p hp m hm
    have h := hrec p hp m (by exact_mod_cast hm.ne')
    have e1 : ((m : ℤ) * (p : ℤ)) = ((p * m : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at h
    by_cases hd : p ∣ m
    · rw [if_pos (Int.natCast_dvd_natCast.2 hd), ← Int.natCast_div] at h
      rw [if_pos hd]
      exact h
    · rw [if_neg (fun h' => hd (Int.natCast_dvd_natCast.1 h'))] at h
      rw [if_neg hd]
      exact h
  have hsp : ∀ p : ℕ, p.Prime → (√(p : ℝ) : ℂ) ≠ 0 := fun p hp => by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.pos : (0 : ℝ) < p)).ne'
  have hC1 : C 1 ≠ 0 := by
    intro h0
    have hall : ∀ n : ℕ, 0 < n → C n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        rcases Nat.lt_or_ge n 2 with h | h
        · have : n = 1 := by omega
          subst this
          exact_mod_cast h0
        · set p := n.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          obtain ⟨m, hm⟩ := Nat.minFac_dvd n
          have hm0 : 0 < m := by
            rcases Nat.eq_zero_or_pos m with h' | h'
            · rw [h', mul_zero] at hm
              omega
            · exact h'
          have hlt : m < n := by
            have := hp.two_le
            rw [hm]
            nlinarith
          have h1 := hrecN p hp m hm0
          rw [ih m hlt hm0, mul_zero, ← hm] at h1
          have h2 : (if p ∣ m then C ((m / p : ℕ) : ℤ) else 0) = 0 := by
            split_ifs with hd
            · have hq : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm0 hd) hp.pos
              exact ih (m / p) (lt_of_le_of_lt (Nat.div_le_self m p) hlt) hq
            · rfl
          rw [h2, add_zero] at h1
          exact (mul_eq_zero.1 h1.symm).resolve_left (hsp p hp)
    obtain ⟨z, hz⟩ := hw.ne
    have hq2 : 0 < (z : ℂ).im := z.im_pos
    apply hz
    have hzero : ∀ n : ℤ, coeffLine u n (z : ℂ).im = 0 := by
      intro n
      rcases lt_trichotomy n 0 with hn | hn | hn
      · have hn' : 0 < -n := by omega
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn'.le
        have hk0 : 0 < k := by omega
        have := coeffLine_neg_of_even hinv hw.even hq2 (-n)
        rw [neg_neg] at this
        rw [this, hk, hcoef _ (by exact_mod_cast hk0.ne') _ hq2, hall k hk0, zero_mul]
      · subst hn
        exact coeffLine_zero_of_cusp hw.cusp hq2
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn.le
        have hk0 : 0 < k := by omega
        rw [hk, hcoef _ (by exact_mod_cast hk0.ne') _ hq2, hall k hk0, zero_mul]
    have hs := wave_hasSum hsm hinv hq2 (z : ℂ).re
    simp only [hzero, zero_mul] at hs
    rw [Complex.re_add_im] at hs
    exact hs.unique hasSum_zero
  set b : ℕ → ℂ := fun n => if n = 0 then 0 else C n / C 1 with hbdef
  have hb1 : b 1 = 1 := by simp [hbdef, div_self hC1]
  have hbn : ∀ n : ℕ, 0 < n → b n = C n / C 1 := fun n hn => by simp [hbdef, hn.ne']
  have hbp : ∀ p : ℕ, p.Prime → b p = mu p / (√(p : ℝ) : ℂ) := by
    intro p hp
    have h := hrecN p hp 1 one_pos
    rw [if_neg (Nat.Prime.not_dvd_one hp), add_zero, Nat.mul_one, Nat.cast_one] at h
    rw [hbn p hp.pos, div_eq_div_iff hC1 (hsp p hp)]
    linear_combination (-1 : ℂ) * h
  have hHR : HeckeRec b := by
    refine ⟨hb1, fun p hp n hn => ?_⟩
    have h := hrecN p hp n hn
    rw [hbp p hp, hbn n hn, hbn (p * n) (Nat.mul_pos hp.pos hn)]
    split_ifs at h ⊢ with hd
    · rw [hbn (n / p) (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)]
      field_simp [hsp p hp]
      linear_combination h
    · field_simp [hsp p hp]
      linear_combination h
  refine ⟨C 1, b, hC1, hHR, fun n hn y hy => ?_⟩
  rw [hcoef n (by exact_mod_cast hn.ne') y hy, hbn n hn]
  field_simp

/-- **No escape of mass for an even Hecke–Maaß cusp form** (given the named field `EvenCoeffL2`): for `Y ≥ 1`,
`∫_{tile, y > Y} |u|² dμ ≤ 2³² Y^{−1/4} ∫_{tile} |u|² dμ`. -/
theorem even_cusp_le {u : ℂ → ℂ} {r : ℂ} {mu : ℕ → ℂ} (hw : EvenWave u r mu) (hL : EvenCoeffL2 u) {Y : ℝ}
    (hY : 1 ≤ Y) :
    ∫⁻ z in tile ∩ {z : UpperHalfPlane | Y < z.im}, ‖u z‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖u z‖ₑ ^ 2 := by
  obtain ⟨C₁, b, -, hHR, hco⟩ := EvenWave.euler_data hw hL
  exact even_cusp_le_of_coeff hw hHR hco hY

end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.HeckeWave.symWave
#print axioms RH.GravityLaw.NoEscapeProof.EvenWave.symWave
#print axioms RH.GravityLaw.NoEscapeProof.mass_eq_gen
#print axioms RH.GravityLaw.NoEscapeProof.cusp_le_gen
#print axioms RH.GravityLaw.NoEscapeProof.odd_cusp_le_gen
#print axioms RH.GravityLaw.NoEscapeProof.even_cusp_le_of_coeff
#print axioms RH.GravityLaw.NoEscapeProof.EvenWave.coeff_numbers
#print axioms RH.GravityLaw.NoEscapeProof.EvenWave.euler_data
#print axioms RH.GravityLaw.NoEscapeProof.even_cusp_le
