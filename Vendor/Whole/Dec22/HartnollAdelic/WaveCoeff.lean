import Vendor.Whole.Dec22.HartnollAdelic.WaveL
import Vendor.Whole.Dec22.HartnollAdelic.TowerBound

/-!
# Hartnoll–Yang's wave has Fourier coefficients `C_n` with Hecke's recursion

For the wave `ψ` of `exists_hecke_wave`, with `s = ½ + iε`:

* `norm_coeffLine_sq_le`: `|a_n(y)|² ≤ ∫₀¹ |G(x + iy)|² dx` (Cauchy–Schwarz on a period).
* `integral_sym`: a function symmetric about `x = ½` has `∫₀¹ = 2 ∫₀^{1/2}`; the wave and its `y`-derivative are, up to
  sign (`wave_sym`, `dI_sym`).
* `integrableOn_normSq_table`: `|ψ|²` is integrable on the table (`mass_bound` and the finite energy).
* `integrable_coeff_sq`: `|a_n(y)|² + |a_n'(y)|²` is integrable on `y > 1`: the table contains `(0, ½) × (1, ∞)`, and Fubini.
* `wave_coeff_numbers`: there are numbers `C_n` with `a_n(y) = C_n √y K_{s−½}(2π|n|y)` for every `n ≠ 0`, `y > 0`
  (`coeff_eq_prof`), and `λ_p C_n = √p (C_{np} + [p ∣ n] C_{n/p})` at every prime (`scalar_hecke`, `coeffLine_hecke`).

On the proof path: these are the Dirichlet coefficients of the wave's `L`-function, `b(n) = C_n/C_1`, with
`b(p) b(n) = b(pn) + b(n/p)` and `b(p) = λ_p/√p`: the Euler product that glues the local characters of Hartnoll–Yang's
eq. 117 into one global object.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped MatrixGroups ContDiff

/-! ## 1. Cauchy–Schwarz on a period -/

theorem norm_exp_coeff (n : ℤ) (x : ℝ) : ‖cexp (-(2 * π * I * n * x))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- **Cauchy–Schwarz on a period**: `|a_n(y)|² ≤ ∫₀¹ |G(x + iy)|² dx`. -/
theorem norm_coeffLine_sq_le {G : ℂ → ℂ} (hc : ContinuousOn G upper) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    ‖coeffLine G n y‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖G ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
  set g : ℝ → ℝ := fun x => ‖G ((x : ℂ) + (y : ℂ) * I)‖ with hg
  have hgc : Continuous g := (continuous_line hc hy).norm
  set m := ∫ x in (0 : ℝ)..1, g x with hm
  have h1 : ‖coeffLine G n y‖ ≤ m := by
    rw [coeffLine]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
    congr 1
    funext x
    rw [norm_mul, norm_exp_coeff, one_mul]
  have h0 : 0 ≤ ‖coeffLine G n y‖ := norm_nonneg _
  have hsq : 0 ≤ ∫ x in (0 : ℝ)..1, (g x - m) ^ 2 :=
    integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hexp : ∫ x in (0 : ℝ)..1, (g x - m) ^ 2 = (∫ x in (0 : ℝ)..1, g x ^ 2) - m ^ 2 := by
    have e : ∀ x, (g x - m) ^ 2 = (g x ^ 2 - 2 * m * g x) + m ^ 2 := fun x => by ring
    simp_rw [e]
    have i1 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun x => 2 * m * g x) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    rw [← hm]
    ring
  have : m ^ 2 ≤ ∫ x in (0 : ℝ)..1, g x ^ 2 := by linarith
  calc ‖coeffLine G n y‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := this

/-! ## 2. Symmetry about `x = ½` -/

/-- **A function symmetric about `½`** has `∫₀¹ g = 2 ∫₀^{1/2} g`. -/
theorem integral_sym {g : ℝ → ℝ} (hg : Continuous g) (hs : ∀ x, g (1 - x) = g x) :
    ∫ x in (0 : ℝ)..1, g x = 2 * ∫ x in (0 : ℝ)..(1 / 2), g x := by
  rw [← integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1 / 2)) (hg.intervalIntegrable (1 / 2) 1)]
  have h2 : ∫ x in (1 / 2 : ℝ)..1, g x = ∫ x in (0 : ℝ)..(1 / 2), g x := by
    have := integral_comp_sub_left (fun x => g x) (1 : ℝ) (a := 0) (b := 1 / 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at this
    rw [← this]
    exact integral_congr fun x _ => hs x
  rw [h2]
  ring

/-- The wave is odd about `x = ½`: `ψ(1 − x + iy) = −ψ(x + iy)`. -/
theorem wave_sym {ψ : ℂ → ℂ}
    (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z)
    (hodd : ∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ψ (((1 - x : ℝ) : ℂ) + (y : ℂ) * I) = -ψ ((x : ℂ) + (y : ℂ) * I) := by
  have hper := per_of_inv hinv
  have hz : 0 < ((-x : ℝ) + (y : ℂ) * I).im := by simpa using hy
  have e1 : ((1 - x : ℝ) : ℂ) + (y : ℂ) * I = (((-x : ℝ) : ℂ) + (y : ℂ) * I) + 1 := by
    push_cast
    ring
  rw [e1, hper _ hz]
  have h := hodd ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩
  change ψ (-(starRingEnd ℂ) ((x : ℂ) + (y : ℂ) * I)) = -ψ ((x : ℂ) + (y : ℂ) * I) at h
  have e2 : -(starRingEnd ℂ) ((x : ℂ) + (y : ℂ) * I) = ((-x : ℝ) : ℂ) + (y : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e2] at h
  exact h

/-- The `y`-derivative is odd about `x = ½` too. -/
theorem dI_sym {ψ : ℂ → ℂ} (h : ContDiffOn ℝ ∞ ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z)
    (hodd : ∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    dI ψ (((1 - x : ℝ) : ℂ) + (y : ℂ) * I) = -dI ψ ((x : ℂ) + (y : ℂ) * I) := by
  have h1 := hasDerivAt_dI h (1 - x) hy
  have h2 := (hasDerivAt_dI h x hy).neg
  have hev : (fun t : ℝ => ψ (((1 - x : ℝ) : ℂ) + (t : ℂ) * I)) =ᶠ[nhds y] fun t => -ψ ((x : ℂ) + (t : ℂ) * I) := by
    filter_upwards [lt_mem_nhds hy] with t ht
    exact wave_sym hinv hodd x ht
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-! ## 3. Square-integrability of the coefficients -/

/-- **`|ψ|²` is integrable on the table.** -/
theorem integrableOn_normSq_table {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ)
    (hE : IntegrableOn (energy ψ) table) :
    IntegrableOn (fun p : ℝ × ℝ => ‖ψ (p.1 + p.2 * I)‖ ^ 2) table := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => 4 * π ^ 2 * ‖ψ (p.1 + p.2 * I)‖ ^ 2) (volume.restrict table) :=
    (((continuousOn_normSq h).const_mul _).mono table_subset_upper).aestronglyMeasurable measurableSet_table
  have h4 : IntegrableOn (fun p : ℝ × ℝ => 4 * π ^ 2 * ‖ψ (p.1 + p.2 * I)‖ ^ 2) table := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by positivity)]
    have hfin := hE.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by unfold energy; positivity)] at hfin
    calc ∫⁻ p in table, ENNReal.ofReal (4 * π ^ 2 * ‖ψ (p.1 + p.2 * I)‖ ^ 2)
        ≤ ∫⁻ p in table, ENNReal.ofReal (‖px ψ p‖ ^ 2) := mass_bound h hw
      _ ≤ ∫⁻ p in table, ENNReal.ofReal (energy ψ p) := by
          refine lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_
          unfold energy
          nlinarith [sq_nonneg ‖py ψ p‖]
      _ < ⊤ := hfin
  have hpi : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  refine IntegrableOn.congr_fun (h4.const_mul (1 / (4 * π ^ 2))) (fun p _ => ?_) measurableSet_table
  field_simp

/-- `|∂_y ψ|²` is integrable on the table. -/
theorem integrableOn_pySq_table {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 1 ψ upper) (hE : IntegrableOn (energy ψ) table) :
    IntegrableOn (fun p : ℝ × ℝ => ‖py ψ p‖ ^ 2) table := by
  refine Integrable.mono' hE ((((continuousOn_py h).norm.pow 2).mono table_subset_upper).aestronglyMeasurable
    measurableSet_table) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  unfold energy
  nlinarith [sq_nonneg ‖px ψ p‖]

theorem strip_subset_table : Ioo (0 : ℝ) (1 / 2) ×ˢ Ioi (1 : ℝ) ⊆ table := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_Ioo, mem_Ioi] at hx hy
  refine ⟨hx.1, hx.2, by linarith, ?_⟩
  nlinarith

theorem dI_eq_py {ψ : ℂ → ℂ} (h : ContDiffOn ℝ 1 ψ upper) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    dI ψ ((x : ℂ) + (y : ℂ) * I) = py ψ (x, y) := by
  rw [py_eq h (p := (x, y)) hy]
  rfl

/-- **The coefficients are square-integrable beyond `y = 1`**: `|a_n(y)|² + |a_n'(y)|²` is integrable on `y > 1`, with
`a_n(y) = coeffLine ψ n y` and `a_n'(y) = coeffLine (dI ψ) n y`. -/
theorem integrable_coeff_sq {ψ : ℂ → ℂ} (h : ContDiffOn ℝ ∞ ψ upper) (hw : Walls ψ)
    (hE : IntegrableOn (energy ψ) table)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z)
    (hodd : ∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) (n : ℤ) :
    IntegrableOn (fun y => ‖coeffLine ψ n y‖ ^ 2 + ‖coeffLine (dI ψ) n y‖ ^ 2) (Ioi 1) := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by simp)
  have hc : ContinuousOn ψ upper := h.continuousOn
  have hcd : ContinuousOn (dI ψ) upper := (contDiffOn_dI h).continuousOn
  set F : ℝ × ℝ → ℝ := fun p => ‖ψ (p.1 + p.2 * I)‖ ^ 2 + ‖py ψ p‖ ^ 2 with hF
  have hFt : IntegrableOn F table := (integrableOn_normSq_table h1 hw hE).add (integrableOn_pySq_table h1 hE)
  have hFs : Integrable F ((volume.restrict (Ioo (0 : ℝ) (1 / 2))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hFt.mono_set strip_subset_table
  have hH : IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) (1 / 2), F (x, y)) (Ioi 1) := hFs.integral_prod_right
  -- the coefficients are continuous in `y`
  have hcont : ContinuousOn (fun y => ‖coeffLine ψ n y‖ ^ 2 + ‖coeffLine (dI ψ) n y‖ ^ 2) (Ioi 1) := by
    have hd1 : ∀ y ∈ Ioi (1 : ℝ), ContinuousAt (fun y => coeffLine ψ n y) y := fun y hy =>
      (hasDerivAt_coef hc hcd (fun x y hy => hasDerivAt_dI h x hy) n (lt_trans one_pos hy)).continuousAt
    have hd2 : ∀ y ∈ Ioi (1 : ℝ), ContinuousAt (fun y => coeffLine (dI ψ) n y) y := fun y hy =>
      (hasDerivAt_coef hcd (contDiffOn_dI (contDiffOn_dI h)).continuousOn
        (fun x y hy => hasDerivAt_dI (contDiffOn_dI h) x hy) n (lt_trans one_pos hy)).continuousAt
    exact fun y hy => (((hd1 y hy).norm.pow 2).add ((hd2 y hy).norm.pow 2)).continuousWithinAt
  refine Integrable.mono' (hH.const_mul 2) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
  have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs1 := norm_coeffLine_sq_le hc n hy0
  have hs2 := norm_coeffLine_sq_le hcd n hy0
  have hsym1 : ∫ x in (0 : ℝ)..1, ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * ∫ x in (0 : ℝ)..(1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 :=
    integral_sym ((continuous_line hc hy0).norm.pow 2) fun x => by rw [wave_sym hinv hodd x hy0, norm_neg]
  have hsym2 : ∫ x in (0 : ℝ)..1, ‖dI ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * ∫ x in (0 : ℝ)..(1 / 2), ‖dI ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 :=
    integral_sym ((continuous_line hcd hy0).norm.pow 2) fun x => by rw [dI_sym h hinv hodd x hy0, norm_neg]
  have hl1 : Continuous fun x : ℝ => ψ ((x : ℂ) + (y : ℂ) * I) := continuous_line hc hy0
  have hl2 : Continuous fun x : ℝ => dI ψ ((x : ℂ) + (y : ℂ) * I) := continuous_line hcd hy0
  have i1 : IntervalIntegrable (fun x : ℝ => ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) volume 0 (1 / 2) :=
    (hl1.norm.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x : ℝ => ‖dI ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) volume 0 (1 / 2) :=
    (hl2.norm.pow 2).intervalIntegrable _ _
  have hsum : ∫ x in Ioo (0 : ℝ) (1 / 2), F (x, y) =
      (∫ x in (0 : ℝ)..(1 / 2), ‖ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2) +
        ∫ x in (0 : ℝ)..(1 / 2), ‖dI ψ ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [← intervalIntegral.integral_add i1 i2, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    simp only [hF, dI_eq_py h1 x hy0]
  rw [hsum]
  linarith

/-! ## 4. Odd Hecke waves -/

/-- **An odd Hecke wave on Hartnoll–Yang's table**: a smooth function on the upper half plane, invariant under `SL₂(ℤ)` and
odd under `z ↦ −z̄`, of finite energy on the table and not identically zero there, with `−y²Δψ = s(1 − s)ψ` and
`ψ(pz) + ∑_{j<p} ψ((z + j)/p) = λ_p ψ(z)` at every prime: the odd level-one Maaß Hecke eigenforms of finite energy, Hartnoll–
Yang's Wheeler–DeWitt waves with their Dirichlet walls. -/
structure HeckeWave (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiffOn ℝ n ψ upper
  finite_energy : IntegrableOn (energy ψ) table
  ne : ∃ p ∈ table, ψ (p.1 + p.2 * I) ≠ 0
  inv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z
  odd : ∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z
  lap : ∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z
  hecke : ∀ p : ℕ, p.Prime → ∀ z : UpperHalfPlane, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z

namespace HeckeWave

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
include h

theorem continuous_upper : Continuous fun z : UpperHalfPlane => ψ z :=
  (h.smooth 0).continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos

/-- The wave is odd under the reflection group of the table. -/
theorem oddW : Odd fun z : UpperHalfPlane => ψ z := by
  intro g z
  show ψ ↑(g • z) = (chi g : ℂ) * ψ ↑z
  obtain ⟨σ, hg | hg⟩ := W_cases g
  · rw [hg.2, hg.1, h.inv]
    simp
  · rw [hg.2, hg.1, UpperHalfPlane.coe_J_smul, h.odd, h.inv]
    simp

/-- It vanishes on the walls. -/
theorem walls : Walls ψ := odd_walls h.oddW

/-- **`Re s = ½`** (`wave_on_half_line`). -/
theorem half : s.re = 1 / 2 :=
  (wave_on_half_line (by exact_mod_cast h.smooth 2) h.walls h.finite_energy h.ne
    (fun q hq => h.lap ⟨q.1 + q.2 * I, mem_upper hq.2.2.1⟩)).1

/-- The Hecke relation in operator form, `T_p ψ = λ_p ψ` (`heckeOp`): the form `lintegral_hecke_sq_le` and `Hop` take. -/
theorem heckeOp_eq (p : ℕ) [Fact p.Prime] (z : UpperHalfPlane) :
    heckeOp p (fun z : UpperHalfPlane => ψ z) z = lam p * ψ z := by
  have := h.hecke p Fact.out z
  simp only [heckeOp, RH.HeckeTau.coe_up, RH.HeckeTau.coe_down, Int.cast_natCast]
  exact this

/-- The wave's mass on the tile is positive: `ψ ≠ 0` on an open subset of the tile. -/
theorem lintegral_tile_ne_zero : ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 ≠ 0 := by
  have hFc := h.continuous_upper
  have hGm : Measurable fun z : UpperHalfPlane => ‖ψ z‖ₑ ^ 2 := (hFc.measurable.enorm).pow_const 2
  apply ne_of_gt
  rw [setLIntegral_pos_iff hGm]
  obtain ⟨q, hq, hψq⟩ := h.ne
  let z₀ : UpperHalfPlane := ⟨q.1 + q.2 * I, mem_upper hq.2.2.1⟩
  have hz₀ : z₀ ∈ tile := by
    show 0 < ((q.1 : ℂ) + q.2 * I).re ∧ ((q.1 : ℂ) + q.2 * I).re < 1 / 2 ∧
      1 < Complex.normSq ((q.1 : ℂ) + q.2 * I)
    have h4 := hq.2.2.2
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    refine ⟨by linarith [hq.1], by linarith [hq.2.1], by nlinarith⟩
  have hGc : Continuous fun z : UpperHalfPlane => ‖ψ z‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp (continuous_enorm.comp hFc)
  have hopen : IsOpen (Function.support (fun z : UpperHalfPlane => ‖ψ z‖ₑ ^ 2) ∩ tile) :=
    (isOpen_ne_fun hGc continuous_const).inter isOpen_tile
  refine hopen.measure_pos volume ⟨z₀, ?_, hz₀⟩
  simpa [z₀] using hψq

/-- The wave's mass on the tile is finite (`mass_bound`, through `integrableOn_normSq_table`). -/
theorem lintegral_tile_ne_top : ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 ≠ ⊤ := by
  have hGm : Measurable fun z : UpperHalfPlane => ‖ψ z‖ₑ ^ 2 := (h.continuous_upper.measurable.enorm).pow_const 2
  have h1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast h.smooth 1
  have hint := (integrableOn_normSq_table h1 h.walls h.finite_energy).hasFiniteIntegral
  rw [HasFiniteIntegral] at hint
  have e := lintegral_tile (G := fun z : ℂ => ‖ψ z‖ₑ ^ 2) hGm
  show ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 ≠ ⊤
  rw [e]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (4 / 3) * ∫⁻ q in table, ‖ψ (q.1 + q.2 * I)‖ₑ ^ 2) ?_ ?_
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hint.ne (le_of_eq ?_))
    refine lintegral_congr fun q => ?_
    rw [enorm_pow, enorm_norm]
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_table fun q hq => ?_
    gcongr
    have h34 := table_height hq
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith

/-- **Hecke's trivial bound**: `|λ_p| ≤ p + 1`, from `‖T_p F‖ ≤ (p + 1)‖F‖` on `L²` of the tile (`lintegral_hecke_sq_le`). -/
theorem lam_le {p : ℕ} (hp : p.Prime) : ‖lam p‖ ≤ p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hFm : Measurable fun z : UpperHalfPlane => ψ z := h.continuous_upper.measurable
  have hsq := lintegral_hecke_sq_le p h.oddW hFm
  simp_rw [h.heckeOp_eq p, enorm_mul, mul_pow] at hsq
  rw [lintegral_const_mul _ ((hFm.enorm).pow_const 2)] at hsq
  have hle := (ENNReal.mul_le_mul_iff_left h.lintegral_tile_ne_zero h.lintegral_tile_ne_top).1 hsq
  have h2 : ‖lam p‖ₑ ≤ ((p + 1 : ℕ) : ENNReal) := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hle
  rw [← ofReal_norm, ← ENNReal.ofReal_natCast] at h2
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  exact_mod_cast this

/-- **The Hecke eigenvalues are real**: `ψ` restricted to the tile is a nonzero vector of `L²` of the tile with
`T_p ψ = λ_p ψ`, and `T_p` is symmetric there (`Hop_isSymmetric`). -/
theorem lam_real {p : ℕ} (hp : p.Prime) : (lam p).im = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hFc := h.continuous_upper
  have hmem : MemLp (fun z : UpperHalfPlane => ψ z) 2 ((volume : Measure UpperHalfPlane).restrict tile) := by
    refine ⟨hFc.aestronglyMeasurable, lt_top_iff_ne_top.2 fun htop => h.lintegral_tile_ne_top ?_⟩
    have e := eLpNorm_sq (fun z : UpperHalfPlane => ψ z) ((volume : Measure UpperHalfPlane).restrict tile)
    rw [htop, ENNReal.top_pow two_ne_zero] at e
    exact e.symm
  set v : H := hmem.toLp _ with hvdef
  have hv : (v : UpperHalfPlane → ℂ) =ᵐ[(volume : Measure UpperHalfPlane).restrict tile] fun z => ψ z :=
    hmem.coeFn_toLp
  have hEv : E v =ᵐ[volume] fun z : UpperHalfPlane => ψ z := E_ae h.oddW hv
  have hHv : Hop p v = lam p • v := by
    refine Lp.ext ?_
    filter_upwards [Hop_ae p v, ae_restrict_of_ae (heckeOp_ae p hEv), Lp.coeFn_smul (lam p) v, hv]
      with z a b c d
    rw [a, b, h.heckeOp_eq p z, c, Pi.smul_apply, d, smul_eq_mul]
  have hv0 : v ≠ 0 := by
    intro hv0
    rw [hv0] at hv
    apply h.lintegral_tile_ne_zero
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hv, Lp.coeFn_zero ℂ 2 ((volume : Measure UpperHalfPlane).restrict tile)] with z a b
    have h0 : ψ z = 0 := by rw [← a, b]; rfl
    simp [h0]
  have hev : Module.End.HasEigenvalue (Hop p : Module.End ℂ H) (lam p) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hHv, hv0⟩
  exact Complex.conj_eq_iff_im.1 ((Hop_isSymmetric p).conj_eigenvalue_eq_self hev)

/-- **The wave's Fourier coefficients are numbers with Hecke's recursion**: there are `C_n` with
`a_n(y) = C_n √y K_{s−½}(2π|n|y)` for every `n ≠ 0`, `y > 0`, and `λ_p C_n = √p (C_{np} + [p ∣ n] C_{n/p})` at every prime. -/
theorem coeff_numbers : ∃ C : ℤ → ℂ,
    (∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C n * prof (s - 1 / 2) (freq n) y) ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℤ, n ≠ 0 →
      lam p * C n = (√(p : ℝ) : ℂ) * (C (n * p) + if (p : ℤ) ∣ n then C (n / p) else 0) := by
  have hsm := h.smooth
  have hw := h.walls
  have hE := h.finite_energy
  have hinv := h.inv
  have hodd := h.odd
  have hlap := h.lap
  have hp := h.hecke
  have h : ContDiffOn ℝ ∞ ψ upper := contDiffOn_infty.2 hsm
  have hc : ContinuousOn ψ upper := h.continuousOn
  have hcd : ContinuousOn (dI ψ) upper := (contDiffOn_dI h).continuousOn
  have hlap' : ∀ (x : ℝ) {y : ℝ}, 0 < y →
      RH.Paths.Scattering.hypLap ψ ((x : ℂ) + (y : ℂ) * I) = RH.SelbergHalf.lap 2 s * ψ ((x : ℂ) + (y : ℂ) * I) :=
    fun x y hy => hlap ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩
  -- each coefficient solves the Whittaker equation, with derivative `coeffLine (dI ψ) n`
  have hW : ∀ n : ℤ, n ≠ 0 →
      WhitSol (1 / 4 - (s - 1 / 2) ^ 2) (freq n) (fun y => coeffLine ψ n y) (fun y => coeffLine (dI ψ) n y) := by
    intro n hn
    obtain ⟨A1, A2, hA⟩ := coef_whittaker h (fun y hy => slice_periodic hinv hy) hlap' hn
    have hfc : ∀ t : ℝ, fc (slice ψ t) n = coeffLine ψ n t := fun t => by
      rw [fc_eq_integral]
      rfl
    have hD : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => coeffLine ψ n y) (coeffLine (dI ψ) n y) y :=
      fun y hy => hasDerivAt_coef hc hcd (fun x y hy => hasDerivAt_dI h x hy) n hy
    intro y hy
    obtain ⟨hA1, hA2, hA3⟩ := hA y hy
    simp only [hfc] at hA1 hA3
    have e1 : ∀ t : ℝ, 0 < t → A1 t = coeffLine (dI ψ) n t := fun t ht => by
      have := (hA t ht).1
      simp only [hfc] at this
      exact this.unique (hD t ht)
    have hev : A1 =ᶠ[nhds y] fun t => coeffLine (dI ψ) n t := by
      filter_upwards [lt_mem_nhds hy] with t ht
      exact e1 t ht
    refine ⟨hD y hy, A2 y, hA2.congr_of_eventuallyEq hev.symm, ?_⟩
    have hlapS : RH.SelbergHalf.lap 2 s = 1 / 4 - (s - 1 / 2) ^ 2 := by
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
  -- each coefficient is a number times the profile
  have hC : ∀ n : ℤ, ∃ c : ℂ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine ψ n y = c * prof (s - 1 / 2) (freq n) y := by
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
      rw [show (1 / 4 - (s - 1 / 2) ^ 2 : ℂ) = 1 / 4 - (s - 1 / 2) ^ 2 from rfl] at hW'
      obtain ⟨c, hc'⟩ := coeff_eq_prof (s - 1 / 2) hf1 hW' (integrable_coeff_sq h hw hE hinv hodd n)
      exact ⟨c, fun _ => hc'⟩
  choose C hCn using hC
  refine ⟨C, fun n hn => hCn n hn, fun p hpr n hn => ?_⟩
  exact scalar_hecke hpr.pos (fun m hm y hy => hCn m hm y hy)
    (fun m y hy => coeffLine_hecke hc (per_of_inv hinv) hpr.pos (hp p hpr) m hy) hn

end HeckeWave

/-- The wave of `exists_hecke_wave_bound` is an odd Hecke wave. -/
theorem exists_heckeWave : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam ∧ ∀ p : ℕ, p.Prime → (lam p).im = 0 := by
  obtain ⟨ψ, s, lam, hsm, -, hE, hne, hinv, hodd, hlap, -, -, hp, hreal, -⟩ := exists_hecke_wave_bound
  exact ⟨ψ, s, lam, ⟨hsm, hE, hne, hinv, hodd, hlap, hp⟩, hreal⟩

/-- **The wave's Fourier coefficients are numbers with Hecke's recursion**, for the wave of `exists_hecke_wave`
(`HeckeWave.coeff_numbers`). -/
theorem wave_coeff_numbers : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (C : ℤ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ (∃ p ∈ table, ψ (p.1 + p.2 * I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) ∧
    (∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) ∧
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧
    s.re = 1 / 2 ∧ (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧ (∀ p : ℕ, p.Prime → ‖lam p‖ ≤ p + 1) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C n * prof (s - 1 / 2) (freq n) y) ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℤ, n ≠ 0 →
      lam p * C n = (√(p : ℝ) : ℂ) * (C (n * p) + if (p : ℤ) ∣ n then C (n / p) else 0) := by
  obtain ⟨ψ, s, lam, h, hreal⟩ := exists_heckeWave
  obtain ⟨C, hC1, hC2⟩ := h.coeff_numbers
  exact ⟨ψ, s, lam, C, h.smooth, h.ne, h.inv, h.odd, h.lap, h.half, hreal, fun p hp => h.lam_le hp, hC1, hC2⟩

end RH.BilliardBound
