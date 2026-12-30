import Vendor.Whole.Dec30.WaveSystem.TrackC2.GreenNeumann

/-!
# The cusp terms of Maass–Selberg: the boundary flux at height `Y` and the Wronskian of the constant terms

Track C2 of the wave system, layer L2b.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `TrackC2/GreenNeumann.lean` | `Neu`, `neu_of_sym`, `fv`, `vY`, `ftc_Ioo`, `integrableOn_top` | Green's second identity and its densities |
| `TrackC2/Symmetry.lean` | `Sym`, `integral_half` | `∫₀^{½} = ½ ∫₀¹` for a `W`-invariant function |
| `Vendor/Whole/Dec21/BilliardBound/Table.lean` | `py`, `hasDerivAt_py`, `continuousOn_py`, `continuousOn_pt` | `∂ᵧ` at `x + iy` |

**Here.** `Wave F λ a a'`: `F` is `C²`, `W`-invariant, `−y²ΔₑF = λF`, has constant term `a(y)` (with `a'' = −λ a/y²`),
decays like `√y e^{−2πy}` after removing `a`, and its `∂ᵧ` minus `a'` grows at most polynomially.
* `integral_fv_half`, `integral_py_half`: `∫₀^{½} F(x + iy) dx = a(y)/2` and `∫₀^{½} ∂ᵧF(x + iy) dx = a'(y)/2`
  (differentiation under the integral sign).
* `wr a a' b b' y = a'(y) b̄(y) − a(y) b̄'(y)`, the Wronskian of the two constant terms.
* **`bdry_split`**: the flux of Green's identity at height `Y` is `½ wr(Y)` plus the flux `fluxW` of the parts with zero
  constant term.
* **`integral_ab`**: `(λ − μ̄) ∫_T^Y y⁻² a b̄ dy = wr(T) − wr(Y)`, because `wr′ = −(λ − μ̄) y⁻² a b̄`.
* **`tendsto_fluxW`**: `fluxW(Y) → 0`, from the decay and the polynomial growth.

**What is not here.** The assembly (`MSAbstract.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC2

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate Real Interval
open RH.BilliardBound (px py pxx pyy upper mem_upper hasDerivAt_py continuousOn_py continuousOn_pt)

/-- A `W`-invariant Laplace eigenfunction with constant term `a`, decaying at the cusp after `a` is removed. -/
structure Wave (F : ℂ → ℂ) (lam : ℂ) (a a' : ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ 2 F upper
  sym : Sym F
  eigen : ∀ p : ℝ × ℝ, 0 < p.2 → pxx F p + pyy F p = -(lam / ((p.2 : ℂ) ^ 2)) * fv F p
  ct : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, F (x + y * I) = a y
  deriv_a : ∀ y : ℝ, 0 < y → HasDerivAt a (a' y) y
  deriv_a' : ∀ y : ℝ, 0 < y → HasDerivAt a' (-(lam / ((y : ℂ) ^ 2)) * a y) y
  meas : Measurable a
  decay : ∃ C : ℝ, ∀ x y : ℝ, 1 ≤ y → ‖F (x + y * I) - a y‖ ≤ C * Real.sqrt y * Real.exp (-(2 * π) * y)
  growth : ∃ C k Y₀ : ℝ, ∀ x y : ℝ, Y₀ ≤ y → ‖py F (x, y) - a' y‖ ≤ C * y ^ k

variable {F G : ℂ → ℂ} {lam mu : ℂ} {a a' b b' : ℝ → ℂ}

theorem Wave.c1 (h : Wave F lam a a') : ContDiffOn ℝ 1 F upper := h.smooth.of_le (by norm_num)

theorem Wave.cont (h : Wave F lam a a') : ContinuousOn F upper := h.smooth.continuousOn

theorem Wave.neu (h : Wave F lam a a') : Neu F := neu_of_sym h.c1 h.sym

theorem Wave.continuousAt_a (h : Wave F lam a a') {y : ℝ} (hy : 0 < y) : ContinuousAt a y :=
  (h.deriv_a y hy).continuousAt

theorem Wave.continuousOn_a (h : Wave F lam a a') : ContinuousOn a (Ioi 0) :=
  fun _ hy => (h.continuousAt_a hy).continuousWithinAt

theorem Wave.continuousOn_a' (h : Wave F lam a a') : ContinuousOn a' (Ioi 0) :=
  fun _ hy => (h.deriv_a' _ hy).continuousAt.continuousWithinAt

theorem ioo_half (f : ℝ → ℂ) : ∫ x in Ioo (0 : ℝ) (1 / 2), f x = ∫ x in (0 : ℝ)..1 / 2, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

/-! ## 1. Half a period of `F` and of `∂ᵧF` -/

theorem integral_fv_half (hF : Wave F lam a a') {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioo (0 : ℝ) (1 / 2), fv F (x, y) = a y / 2 := by
  rw [ioo_half]
  show ∫ x in (0 : ℝ)..1 / 2, F (x + y * I) = a y / 2
  rw [integral_half hF.sym hF.cont hy, hF.ct y hy]
  ring

theorem integral_py_half (hF : Wave F lam a a') {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∫ x in Ioo (0 : ℝ) (1 / 2), py F (x, y₀) = a' y₀ / 2 := by
  have hF1 := hF.c1
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 2) ×ˢ Icc (y₀ / 2) (2 * y₀) with hKdef
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKpos : K ⊆ {p | 0 < p.2} := fun p hp => by
    have := hp.2.1
    show 0 < p.2
    linarith
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuousOn_py hF1).mono hKpos)
  have hs : Ioo (y₀ / 2) (2 * y₀) ∈ 𝓝 y₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hcont : ∀ y : ℝ, 0 < y → Continuous fun x : ℝ => F (x + y * I) := fun y hy => by
    rw [← continuousOn_univ]
    exact hF.cont.comp (by fun_prop) fun x _ => mem_upper hy
  have hcont' : Continuous fun x : ℝ => py F (x, y₀) := by
    rw [← continuousOn_univ]
    exact (continuousOn_py hF1).comp (by fun_prop) fun x _ => hy₀
  have hI : Ι (0 : ℝ) (1 / 2) = Ioc 0 (1 / 2) := uIoc_of_le (by norm_num)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1 / 2)
    (𝕜 := ℝ) (F := fun (y : ℝ) (x : ℝ) => F (x + y * I)) (F' := fun (y : ℝ) (x : ℝ) => py F (x, y)) (x₀ := y₀)
    (bound := fun _ => M) hs
    (by filter_upwards [lt_mem_nhds hy₀] with y hy using (hcont y hy).aestronglyMeasurable)
    ((hcont y₀ hy₀).intervalIntegrable _ _) hcont'.aestronglyMeasurable
    (ae_of_all _ fun t ht y hy => by
      rw [hI] at ht
      exact hM (t, y) ⟨⟨ht.1.le, ht.2⟩, ⟨hy.1.le, hy.2.le⟩⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t _ y hy => hasDerivAt_py hF1 (lt_trans (by linarith) hy.1) t)
  have heq : (fun y => ∫ x in (0 : ℝ)..1 / 2, F (x + y * I)) =ᶠ[𝓝 y₀] fun y => a y / 2 := by
    filter_upwards [lt_mem_nhds hy₀] with y hy
    rw [integral_half hF.sym hF.cont hy, hF.ct y hy]
    ring
  have h2 : HasDerivAt (fun y => a y / 2) (a' y₀ / 2) y₀ := (hF.deriv_a y₀ hy₀).div_const 2
  have := key.2.unique (h2.congr_of_eventuallyEq heq)
  rw [ioo_half]
  exact this

/-! ## 2. The flux at height `Y` -/

/-- The Wronskian `a′ b̄ − a b̄′` of the constant terms. -/
def wr (a a' b b' : ℝ → ℂ) (y : ℝ) : ℂ := a' y * conj (b y) - a y * conj (b' y)

/-- The flux at height `Y` of the parts with zero constant term. -/
def fluxW (F G : ℂ → ℂ) (a a' b b' : ℝ → ℂ) (Y : ℝ) : ℂ :=
  ∫ x in Ioo (0 : ℝ) (1 / 2),
    ((py F (x, Y) - a' Y) * conj (fv G (x, Y) - b Y) - (fv F (x, Y) - a Y) * conj (py G (x, Y) - b' Y))

theorem integrable_top {V : ℝ × ℝ → ℂ} (hV : ContinuousOn V {p | 0 < p.2}) {Y : ℝ} (hY : 0 < Y) :
    Integrable (fun x : ℝ => V (x, Y)) (volume.restrict (Ioo 0 (1 / 2))) := integrableOn_top hV hY

theorem integrable_top_conj {V : ℝ × ℝ → ℂ} (hV : ContinuousOn V {p | 0 < p.2}) {Y : ℝ} (hY : 0 < Y) :
    Integrable (fun x : ℝ => conj (V (x, Y))) (volume.restrict (Ioo 0 (1 / 2))) :=
  integrableOn_top (V := fun p => conj (V p)) (Complex.continuous_conj.comp_continuousOn hV) hY

/-- **The flux of Green's identity at height `Y`** is half the Wronskian of the constant terms plus the flux of the
remainders. -/
theorem bdry_split (hF : Wave F lam a a') (hG : Wave G mu b b') {Y : ℝ} (hY : 0 < Y) :
    ∫ x in Ioo (0 : ℝ) (1 / 2), vY F G (x, Y) = (1 / 2) * wr a a' b b' Y + fluxW F G a a' b b' Y := by
  have iP := integrable_top (continuousOn_py hF.c1) hY
  have iR := integrable_top (continuousOn_fv hF.cont) hY
  have iQ := integrable_top_conj (continuousOn_fv hG.cont) hY
  have iS := integrable_top_conj (continuousOn_py hG.c1) hY
  have iV : Integrable (fun x : ℝ => vY F G (x, Y)) (volume.restrict (Ioo 0 (1 / 2))) :=
    integrable_top (continuousOn_vY hF.c1 hG.c1) hY
  set c1 := conj (b Y)
  set c2 := conj (b' Y)
  have i1 : Integrable (fun x : ℝ => c1 * py F (x, Y) + a' Y * conj (fv G (x, Y)))
      (volume.restrict (Ioo 0 (1 / 2))) := (iP.const_mul c1).add (iQ.const_mul (a' Y))
  have i2 : Integrable (fun x : ℝ => c1 * py F (x, Y) + a' Y * conj (fv G (x, Y)) - c2 * fv F (x, Y))
      (volume.restrict (Ioo 0 (1 / 2))) := i1.sub (iR.const_mul c2)
  have iL : Integrable (fun x : ℝ => c1 * py F (x, Y) + a' Y * conj (fv G (x, Y)) - c2 * fv F (x, Y) -
      a Y * conj (py G (x, Y))) (volume.restrict (Ioo 0 (1 / 2))) := i2.sub (iS.const_mul (a Y))
  have hsum : ∫ x in Ioo (0 : ℝ) (1 / 2), (c1 * py F (x, Y) + a' Y * conj (fv G (x, Y)) - c2 * fv F (x, Y) -
      a Y * conj (py G (x, Y))) = c1 * (a' Y / 2) + a' Y * (c1 / 2) - c2 * (a Y / 2) - a Y * (c2 / 2) := by
    rw [integral_sub i2 (iS.const_mul (a Y)), integral_sub i1 (iR.const_mul c2),
      integral_add (iP.const_mul c1) (iQ.const_mul (a' Y)), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_conj, integral_conj, integral_py_half hF hY,
      integral_fv_half hG hY, integral_fv_half hF hY, integral_py_half hG hY, map_div₀, map_div₀, map_ofNat]
  have hconst : ∫ _ in Ioo (0 : ℝ) (1 / 2), wr a a' b b' Y = (1 / 2) * wr a a' b b' Y := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), Complex.real_smul]
    norm_num
  have hfl : fluxW F G a a' b b' Y = ∫ x in Ioo (0 : ℝ) (1 / 2), (vY F G (x, Y) -
      ((c1 * py F (x, Y) + a' Y * conj (fv G (x, Y)) - c2 * fv F (x, Y) - a Y * conj (py G (x, Y))) -
        wr a a' b b' Y)) := by
    unfold fluxW
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    simp only [vY, wr, map_sub, c1, c2]
    ring
  have i3 : Integrable (fun x : ℝ => (c1 * py F (x, Y) + a' Y * conj (fv G (x, Y)) - c2 * fv F (x, Y) -
      a Y * conj (py G (x, Y))) - wr a a' b b' Y) (volume.restrict (Ioo 0 (1 / 2))) := iL.sub (integrable_const _)
  rw [hfl, integral_sub iV i3, integral_sub iL (integrable_const _), hsum, hconst]
  simp only [wr, c1, c2]
  ring

/-! ## 3. The Wronskian -/

theorem conj_sq_ofReal (y : ℝ) : conj ((y : ℂ) ^ 2) = (y : ℂ) ^ 2 := by
  rw [map_pow, Complex.conj_ofReal]

theorem hasDerivAt_wr (hF : Wave F lam a a') (hG : Wave G mu b b') {y : ℝ} (hy : 0 < y) :
    HasDerivAt (wr a a' b b') (-(lam - conj mu) * (((y ^ 2)⁻¹ : ℝ) : ℂ) * (a y * conj (b y))) y := by
  have h := ((hF.deriv_a' y hy).mul (hG.deriv_a y hy).star).sub ((hF.deriv_a y hy).mul (hG.deriv_a' y hy).star)
  refine h.congr_deriv ?_
  have hy2 : (y : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hy.ne')
  change _ * conj _ + _ * conj _ - (_ * conj _ + _ * conj _) = _
  rw [map_mul, map_neg, map_div₀, conj_sq_ofReal]
  push_cast
  field_simp
  ring

/-- **`(λ − μ̄) ∫_T^Y y⁻² a b̄ dy = wr(T) − wr(Y)`.** -/
theorem integral_ab (hF : Wave F lam a a') (hG : Wave G mu b b') {T Y : ℝ} (hT : 0 < T) (hTY : T ≤ Y) :
    (lam - conj mu) * ∫ y in Ioo T Y, ((y ^ 2)⁻¹ : ℝ) • (a y * conj (b y)) = wr a a' b b' T - wr a a' b b' Y := by
  have hpos : ∀ y ∈ Icc T Y, 0 < y := fun y hy => lt_of_lt_of_le hT hy.1
  have hcont : ContinuousOn (fun y : ℝ => -(lam - conj mu) * (((y ^ 2)⁻¹ : ℝ) : ℂ) * (a y * conj (b y))) (Icc T Y) := by
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.inv₀ (by fun_prop) fun y hy => pow_ne_zero 2 (hpos y hy).ne')
    · exact (hF.continuousOn_a.mono fun y hy => hpos y hy).mul
        (Complex.continuous_conj.comp_continuousOn (hG.continuousOn_a.mono fun y hy => hpos y hy))
  have h := ftc_Ioo hTY (fun y hy => hasDerivAt_wr hF hG (hpos y hy)) hcont
  have h' : ∫ y in Ioo T Y, -(lam - conj mu) * ((((y ^ 2)⁻¹ : ℝ) : ℂ) * (a y * conj (b y))) =
      wr a a' b b' Y - wr a a' b b' T := by simpa only [mul_assoc] using h
  rw [integral_const_mul] at h'
  simp_rw [Complex.real_smul]
  linear_combination -h'

/-! ## 4. The flux of the remainders vanishes at the top -/

/-- **The flux of the remainders tends to `0`.** -/
theorem tendsto_fluxW (hF : Wave F lam a a') (hG : Wave G mu b b') :
    Tendsto (fluxW F G a a' b b') atTop (𝓝 0) := by
  obtain ⟨C1, hC1⟩ := hF.decay
  obtain ⟨C2, hC2⟩ := hG.decay
  obtain ⟨D1, k1, Y1, hD1⟩ := hF.growth
  obtain ⟨D2, k2, Y2, hD2⟩ := hG.growth
  set k := max k1 k2
  set B : ℝ → ℝ := fun y => (|D1| * |C2| + |C1| * |D2|) * (y ^ (k + 1 / 2) * Real.exp (-(2 * π) * y))
  have hB : Tendsto B atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k + 1 / 2) (2 * π) (by positivity)).const_mul
      (|D1| * |C2| + |C1| * |D2|)
    simpa [B] using this
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_ge_atTop (max 1 (max Y1 Y2))] with Y hY
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
  have hYa : Y1 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hYb : Y2 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  have hY0 : 0 < Y := by linarith
  have hk1 : Y ^ k1 ≤ Y ^ k := Real.rpow_le_rpow_of_exponent_le hY1 (le_max_left _ _)
  have hk2 : Y ^ k2 ≤ Y ^ k := Real.rpow_le_rpow_of_exponent_le hY1 (le_max_right _ _)
  have hpow : Y ^ k * Real.sqrt Y = Y ^ (k + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
  have hpt : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), ‖(py F (x, Y) - a' Y) * conj (fv G (x, Y) - b Y) -
      (fv F (x, Y) - a Y) * conj (py G (x, Y) - b' Y)‖ ≤ 2 * B Y := by
    intro x _
    have e1 := hD1 x Y hYa
    have e2 := hC2 x Y hY1
    have e3 := hC1 x Y hY1
    have e4 := hD2 x Y hYb
    have hs := Real.sqrt_nonneg Y
    have he := (Real.exp_pos (-(2 * π) * Y)).le
    have hYk := Real.rpow_nonneg hY0.le k
    calc _ ≤ ‖py F (x, Y) - a' Y‖ * ‖fv G (x, Y) - b Y‖ + ‖fv F (x, Y) - a Y‖ * ‖py G (x, Y) - b' Y‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      _ ≤ (|D1| * Y ^ k) * (|C2| * Real.sqrt Y * Real.exp (-(2 * π) * Y)) +
          (|C1| * Real.sqrt Y * Real.exp (-(2 * π) * Y)) * (|D2| * Y ^ k) := by
          gcongr
          · exact e1.trans (mul_le_mul (le_abs_self _) hk1 (Real.rpow_nonneg hY0.le _) (abs_nonneg _))
          · exact e2.trans (by gcongr; exact le_abs_self _)
          · exact e3.trans (by gcongr; exact le_abs_self _)
          · exact e4.trans (mul_le_mul (le_abs_self _) hk2 (Real.rpow_nonneg hY0.le _) (abs_nonneg _))
      _ = B Y := by
          simp only [B]
          rw [← hpow]
          ring
      _ ≤ 2 * B Y := by
          have : 0 ≤ B Y := by
            simp only [B]
            have := Real.rpow_nonneg hY0.le (k + 1 / 2)
            positivity
          linarith
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) (1 / 2))
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hpt
  rw [Real.volume_real_Ioo_of_le (by norm_num)] at this
  unfold fluxW
  linarith

end RH.WaveSystem.TrackC2
