import Vendor.Whole.Dec31.DeepLine.QuarterEdges
import Vendor.Whole.Dec31.DeepLine.Perron
import Vendor.Whole.Dec26.CurveExplicit.CurvePrimeSum

/-!
# DeepCentre.InputQuarter: the sharp truncated explicit formula for any `ExplicitInput`, and for every elliptic curve

`RH.CurveExplicit.ExplicitInput g a` (Dec26) lists what an explicit formula needs of an `L`-function in the normalisation with the
critical line at `Re u = ½`; every elliptic curve over `ℚ` is an instance with no hypothesis (`explicitInput_curve`:
`g = curveF E = L(E, u + ½)`, `a = curveC E = Λ_E(n)/√n`). The tree had the Riesz form (`InputRiesz.riesz_error`); here is the sharp one,
as `RH.DeepLine.explicitFormulaQuarter` is for Dirichlet characters:

* **`explicitFormula_input`**: for `|a(n)| ≤ 2 Λ(n)` and `2 ≤ T ≤ x`,
  `‖Σ_{n ≤ x} a(n) + Σ_{|γ| ≤ T} m_ρ x^ρ/ρ‖ ≤ C (x log² x/T + x^{1/4} log² x)`, the zeros those of `g` in `0 < Re ρ < 1`, all on
  `Re ρ = ½` (`ExplicitInput.onLine`), the central zero of an elliptic curve (`u = ½`, `s = 1`, of order the rank) among them.
* **`norm_curveC_le_vonMangoldt`**: `|Λ_E(n)/√n| ≤ 2 Λ(n)` (Hasse).
* **`explicitFormula_curve`**: the formula for every elliptic curve over `ℚ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepCentre

open RH.CurveExplicit RH.NFExplicit

open Complex RH.DeepLine RH.DeepLine.QE
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral verticalEdge horizontalEdge)

/-- `‖a(n)‖ ≤ 2 Λ(n)` makes `Σ a(n) n^{−s}` absolutely convergent on `Re s > 1`. -/
theorem lseriesSummable_of_two_vm {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable a s := by
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).smul (2 : ℂ)
  refine Summable.of_norm_bounded h2.norm fun n => LSeries.norm_term_le s ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  simpa using ha n

/-- **`L(a, s) = −g′/g(s)` on all of `Re s > 1`**, by the identity theorem from `Re s > 3/2`. -/
theorem LSeries_eq_neg_logDeriv {g : ℂ → ℂ} {a : ℕ → ℂ} (hI : ExplicitInput g a)
    (ha : ∀ n, ‖a n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n) :
    ∀ s : ℂ, 1 < s.re → LSeries a s = -logDeriv g s := by
  have habs : LSeries.abscissaOfAbsConv a ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      lseriesSummable_of_two_vm ha (by simpa using hy)
  set U : Set ℂ := {u : ℂ | (1 : ℝ) < u.re} with hU
  have hf : AnalyticOnNhd ℂ (LSeries a) U :=
    (LSeries_analyticOnNhd a).mono fun u hu => lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.2 hu)
  have hg : AnalyticOnNhd ℂ (fun s => -logDeriv g s) U := by
    intro z hz
    have hgz : g z ≠ 0 := by
      intro h0
      have hz' : (1 : ℝ) < z.re := hz
      have := hI.onLine z (by linarith) h0
      linarith
    show AnalyticAt ℂ (fun s => -(deriv g s / g s)) z
    exact (((hI.diff.analyticAt z).deriv).div (hI.diff.analyticAt z) hgz).neg
  have hev : LSeries a =ᶠ[nhds (2 : ℂ)] fun s => -logDeriv g s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (3 / 2 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [hI.logDeriv_eq z hz, neg_neg]
  have hEq := hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 1).isPreconnected
    (show (2 : ℂ) ∈ U by simp [hU]) hev
  intro s hs
  exact hEq hs

/-- **`g′/g` on the line `Re u = ¼`**: `g(¼ + it) ≠ 0`, `‖g′/g(¼ + it)‖ ≤ C log(|t| + 2)` (as `logDeriv_left_line` at `−⅛`). -/
theorem logDeriv_quarter_line {g : ℂ → ℂ} {a : ℕ → ℂ} (hI : ExplicitInput g a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
    g (((1 / 4 : ℝ) : ℂ) + t * I) ≠ 0 ∧ ‖logDeriv g (((1 / 4 : ℝ) : ℂ) + t * I)‖ ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hd⟩ := hI.disc_data
  refine ⟨5 * C, by positivity, fun t => ?_⟩
  obtain ⟨Z, hZ0, -, hZc, hZe⟩ := hd t
  set s : ℂ := ((1 / 4 : ℝ) : ℂ) + t * I with hs
  have hsre : s.re = 1 / 4 := by simp [hs]
  have hgs : g s ≠ 0 := by
    intro h0
    have := hI.onLine s (by rw [hsre]; norm_num) h0
    rw [hsre] at this; norm_num at this
  have hdist : ‖s - (2 + t * I)‖ ≤ 83 / 100 * (257 / 100) := by
    have e : s - (2 + t * I) = ((-7 / 4 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hfar : ∀ ρ ∈ Z, (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
    intro ρ hρ
    have hre := hI.onLine ρ (ExplicitInput.re_gt_half_of_mem (hZ0 ρ hρ).2) (hZ0 ρ hρ).1
    have h1 := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hsre, hre] at h1
    refine le_trans ?_ h1
    norm_num
  refine ⟨hgs, ?_⟩
  have h1 := hZe s hdist hgs
  have h2 := RH.NFExplicit.norm_sum_div_le (g := g) (by norm_num : (0 : ℝ) < 1 / 4) hfar
  calc ‖logDeriv g s‖
      ≤ ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ C * Real.log (|t| + 2) + (C * Real.log (|t| + 2)) / (1 / 4) := by
        refine add_le_add h1 (h2.trans ?_)
        exact div_le_div_of_nonneg_right hZc (by norm_num)
    _ = 5 * C * Real.log (|t| + 2) := by ring

/-- Perron for `‖a‖ ≤ 2Λ`: `perron_sharp` applied to `a/2`. -/
theorem perron_two : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n) →
    ∀ u T : ℝ, 2 ≤ u → 2 ≤ T →
      ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) - perronInt a u (1 + 1 / Real.log u) T‖ ≤
        C * (u * Real.log u ^ 2 / T + Real.log u) := by
  obtain ⟨C, hC, hP⟩ := perron_sharp
  refine ⟨2 * C, by positivity, fun a ha u T hu hT => ?_⟩
  set b : ℕ → ℂ := (2⁻¹ : ℂ) • a with hb
  have hbn : ∀ n, ‖b n‖ ≤ ArithmeticFunction.vonMangoldt n := by
    intro n
    rw [hb, Pi.smul_apply, smul_eq_mul, norm_mul]
    have : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by simp
    rw [this]; linarith [ha n]
  have h := hP b hbn u T hu hT
  have hS : ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, b n = 2⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n := by
    rw [Finset.mul_sum]; rfl
  have hV : perronInt b u (1 + 1 / Real.log u) T = 2⁻¹ * perronInt a u (1 + 1 / Real.log u) T := by
    unfold perronInt
    have : ∀ t : ℝ, LSeries b (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) *
        (u : ℂ) ^ (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) / (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) =
        2⁻¹ * (LSeries a (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) *
        (u : ℂ) ^ (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) / (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I)) := by
      intro t; rw [hb, LSeries_smul]; ring
    simp_rw [this, intervalIntegral.integral_const_mul]
    ring
  rw [hS, hV, ← mul_sub, norm_mul] at h
  have : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by simp
  rw [this] at h
  linarith

/-- `log(T + 3) ≤ 2 log x`, `log(8x + 9) ≤ 4 log x`, for `T ≤ x`, `x ≥ e`. -/
theorem input_log_facts {x T : ℝ} (hT : 2 ≤ T) (hTx : T ≤ x) (hx : Real.exp 1 ≤ x) :
    Real.log (T + 3) ≤ 2 * Real.log x ∧ Real.log (8 * x + 9) ≤ 4 * Real.log x := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hx27 : (2.7 : ℝ) ≤ x := he.trans hx
  have hx0 : 0 < x := by linarith
  constructor
  · rw [← Real.log_rpow hx0, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Real.log_le_log (by linarith) (by nlinarith)
  · rw [← Real.log_rpow hx0, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine Real.log_le_log (by linarith) ?_
    have h2 : 7.29 ≤ x ^ 2 := by nlinarith
    have h3 : 7.29 * x ≤ x ^ 3 := by nlinarith
    have h4 : 19.68 * x ≤ x ^ 4 := by nlinarith
    nlinarith

set_option maxHeartbeats 1600000 in
/-- **The main case `x ≥ e`**: the rectangle `[¼, c] × [−T', T']`, `c = 1 + 1/log x`. -/
theorem input_main {g : ℂ → ℂ} {a : ℕ → ℂ} (hI : ExplicitInput g a)
    (ha : ∀ n, ‖a n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ x T : ℝ, 2 ≤ T → T ≤ x → Real.exp 1 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) + ∑ ρ ∈ (zerosBox_finite_of g hI.entireOne T).toFinset,
          (analyticOrderNatAt g ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        K₁ * (x * Real.log x ^ 2 / T) + K₂ * (x ^ (1 / 4 : ℝ) * Real.log x ^ 2) := by
  obtain ⟨Cp, hCp, hperron⟩ := perron_two
  obtain ⟨Cl, hCl, hleft⟩ := logDeriv_quarter_line hI
  obtain ⟨Cg, hCg, hgood⟩ := hI.good_height
  obtain ⟨A, hA0, hA⟩ := hI.zero_density
  refine ⟨4 * Cp + 24 * Cg + 4 * A, 8 * Cl, by positivity, by positivity, fun u T hT hTu hue => ?_⟩
  obtain ⟨hL3, hL8⟩ := input_log_facts hT hTu hue
  set L := Real.log u with hLdef
  have hT0 : 0 < T := by linarith
  have hu2 : 2 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hL1 : 1 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hu0]; exact hue
  have hL0 : 0 < L := by linarith
  set X := u * L ^ 2 / T with hX
  set Y := u ^ (1 / 4 : ℝ) * L ^ 2 with hY
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hLX : L ^ 2 ≤ X := by
    rw [hX, le_div_iff₀ hT0]; nlinarith [sq_nonneg L]
  have hX0 : 0 ≤ X := by positivity
  obtain ⟨T', hT'1, hT'2, hgoodT⟩ := hgood T hT
  have hT'0 : 0 < T' := by linarith
  set c : ℝ := 1 + 1 / L with hc
  have hc1 : 1 < c := by rw [hc]; have := one_div_pos.mpr hL0; linarith
  have hc2 : c ≤ 2 := by
    rw [hc]; have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
    linarith
  have huc : u ^ c = u * Real.exp 1 := by
    rw [hc, Real.rpow_add hu0, Real.rpow_one, Real.rpow_def_of_pos hu0]
    congr 2; field_simp; exact hLdef.symm
  have hg := hI.entireOne
  have hz : ∀ z, g z = 0 → 0 < z.re → z.re = 1 / 2 := fun z h0 hre => hI.onLine z (by linarith) h0
  have hLS := LSeries_eq_neg_logDeriv hI ha
  have hrect := q_rect hg hz 0 hu0 hc1 hT'0 (fun σ h1 h2 =>
    ⟨(hgoodT σ (by linarith) (h2.trans hc2)).1.1, (hgoodT σ (by linarith) (h2.trans hc2)).2.1⟩)
  have hright := q_right_edge (g := g) 0 a hc1 (fun s hs => by rw [hLS s hs, zero_div, zero_sub]) u T'
  rw [boundaryIntegral, hright] at hrect
  have hP := hperron a ha u T' hu2 (by linarith)
  rw [← hLdef, ← hc] at hP
  set S := ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n with hS
  set Vc := perronInt a u c T' with hVc
  set V₁ := verticalEdge (qKernel g 0 u) (1 / 4) (-T') T' with hV₁
  set H := horizontalEdge (qKernel g 0 u) (-T') (1 / 4) c - horizontalEdge (qKernel g 0 u) T' (1 / 4) c with hH
  set Z' := ∑ ρ ∈ (zerosBox_finite_of g hg T').toFinset, (analyticOrderNatAt g ρ : ℂ) * pk u ρ with hZ'
  set Z := ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (analyticOrderNatAt g ρ : ℂ) * pk u ρ with hZ
  have hid : S + ∑ ρ ∈ (zerosBox_finite_of g hI.entireOne T).toFinset,
      (analyticOrderNatAt g ρ : ℂ) * ((u : ℂ) ^ ρ / ρ) = (S - Vc) + V₁ - H - (Z' - Z) := by
    change S + Z = _
    linear_combination hrect
  -- Perron
  have hPb : ‖S - Vc‖ ≤ 2 * Cp * X := by
    have h1 : u * L ^ 2 / T' ≤ X := by
      rw [hX]; gcongr
    have h2 : L ≤ X := hL2.trans hLX
    calc ‖S - Vc‖ ≤ Cp * (u * L ^ 2 / T' + L) := hP
      _ ≤ Cp * (X + X) := by gcongr
      _ = 2 * Cp * X := by ring
  -- the horizontal edges
  have hHb : ‖H‖ ≤ 24 * Cg * X := by
    set B := Cg * Real.log (T + 3) ^ 2 with hB
    have hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ c →
        ‖0 / ((σ + T' * I) - 1) - logDeriv g (σ + T' * I)‖ ≤ B ∧
        ‖0 / ((σ - T' * I) - 1) - logDeriv g (σ - T' * I)‖ ≤ B := by
      intro σ h1 h2
      obtain ⟨⟨-, a1⟩, ⟨-, b1⟩⟩ := hgoodT σ (by linarith) (h2.trans hc2)
      rw [zero_div, zero_sub, norm_neg, zero_div, zero_sub, norm_neg]
      exact ⟨a1, b1⟩
    have h := q_horizontal g 0 hu1 hc1.le hT'0 hb
    have hl0 : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    have hB0 : B ≤ 4 * Cg * L ^ 2 := by
      have : Real.log (T + 3) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      rw [hB]; nlinarith
    have hBn : 0 ≤ B := by positivity
    calc ‖H‖ ≤ B * c * u ^ c / T' := h
      _ ≤ (4 * Cg * L ^ 2) * 2 * (3 * u) / T := by
          rw [huc]
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have : B * c * (u * Real.exp 1) ≤ (4 * Cg * L ^ 2) * 2 * (3 * u) := by
            have h1 : B * c ≤ (4 * Cg * L ^ 2) * 2 := mul_le_mul hB0 hc2 (by linarith) (by positivity)
            have h2 : u * Real.exp 1 ≤ 3 * u := by nlinarith
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          calc B * c * (u * Real.exp 1) / T' ≤ (4 * Cg * L ^ 2) * 2 * (3 * u) / T' := by gcongr
            _ ≤ _ := by gcongr
      _ = 24 * Cg * X := by rw [hX]; ring
  -- the left edge
  have hV₁b : ‖V₁‖ ≤ 8 * Cl * Y := by
    set B := Cl * (2 * L) with hB
    have hb : ∀ t : ℝ, |t| ≤ T' →
        ‖0 / (((1 / 4 : ℝ) : ℂ) + t * I - 1) - logDeriv g (((1 / 4 : ℝ) : ℂ) + t * I)‖ ≤ B := by
      intro t ht
      rw [zero_div, zero_sub, norm_neg]
      refine ((hleft t).2).trans (mul_le_mul_of_nonneg_left ?_ hCl)
      exact (Real.log_le_log (by positivity) (by linarith)).trans hL3
    have h := q_left_edge g 0 hu0 hT'0.le hb
    have harc : Real.arsinh (4 * T') ≤ 4 * L :=
      (arsinh_le_log (by linarith)).trans ((Real.log_le_log (by linarith) (by linarith)).trans hL8)
    have hBn : 0 ≤ B := by positivity
    have hq4 : 0 ≤ u ^ (1 / 4 : ℝ) := by positivity
    calc ‖V₁‖ ≤ B * u ^ (1 / 4 : ℝ) * Real.arsinh (4 * T') := h
      _ ≤ B * u ^ (1 / 4 : ℝ) * (4 * L) := by gcongr
      _ = 8 * Cl * Y := by rw [hY, hB]; ring
  -- the zeros between `T` and `T'`
  have hZb : ‖Z' - Z‖ ≤ 4 * A * X := by
    have h := box_diff g hg hz hu0 hT0 hT'1 hT'2
    have hc1' := hA (T + 1 / 2)
    have hc2' := hA (-(T + 1 / 2))
    rw [abs_neg] at hc2'
    rw [abs_of_pos (by linarith)] at hc1' hc2'
    have hw : Real.log (T + 1 / 2 + 2) ≤ 2 * L := (Real.log_le_log (by linarith) (by linarith)).trans hL3
    have hcnt : countNear g (T + 1 / 2) + countNear g (-(T + 1 / 2)) ≤ 4 * A * L := by
      have := mul_le_mul_of_nonneg_left hw hA0
      linarith
    have hsq : Real.sqrt u / T ≤ u / T := by
      gcongr
      calc Real.sqrt u ≤ Real.sqrt u * Real.sqrt u := le_mul_of_one_le_left (Real.sqrt_nonneg _)
            (Real.one_le_sqrt.mpr hu1)
        _ = u := Real.mul_self_sqrt hu0.le
    have hc0 : 0 ≤ countNear g (T + 1 / 2) + countNear g (-(T + 1 / 2)) :=
      add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Nat.cast_nonneg _)
        (finsum_nonneg fun _ => finsum_nonneg fun _ => Nat.cast_nonneg _)
    calc ‖Z' - Z‖ ≤ (countNear g (T + 1 / 2) + countNear g (-(T + 1 / 2))) * (Real.sqrt u / T) := h
      _ ≤ (4 * A * L) * (u / T) := mul_le_mul hcnt hsq (by positivity) (by positivity)
      _ ≤ (4 * A * L ^ 2) * (u / T) := by gcongr
      _ = 4 * A * X := by rw [hX]; ring
  rw [hid]
  have hY0 : 0 ≤ Y := by positivity
  calc ‖(S - Vc) + V₁ - H - (Z' - Z)‖ ≤ ‖S - Vc‖ + ‖V₁‖ + ‖H‖ + ‖Z' - Z‖ := by
        have e1 := norm_sub_le ((S - Vc) + V₁ - H) (Z' - Z)
        have e2 := norm_sub_le ((S - Vc) + V₁) H
        have e3 := norm_add_le (S - Vc) V₁
        linarith
    _ ≤ 2 * Cp * X + 8 * Cl * Y + 24 * Cg * X + 4 * A * X := by linarith
    _ ≤ (4 * Cp + 24 * Cg + 4 * A) * X + 8 * Cl * Y := by nlinarith

/-- **The small case `x < e`**: `T ≤ x < e < 3`, the zeros of the fixed box at height `3`. -/
theorem input_small {g : ℂ → ℂ} {a : ℕ → ℂ} (hI : ExplicitInput g a)
    (ha : ∀ n, ‖a n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x T : ℝ, 2 ≤ T → T ≤ x → x < Real.exp 1 →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) + ∑ ρ ∈ (zerosBox_finite_of g hI.entireOne T).toFinset,
          (analyticOrderNatAt g ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        K * (x ^ (1 / 4 : ℝ) * Real.log x ^ 2) := by
  have hg := hI.entireOne
  set M := ∑ ρ ∈ (zerosBox_finite_of g hg 3).toFinset, (analyticOrderNatAt g ρ : ℝ) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨3 * (6 + 4 * M), by positivity, fun x T hT hTx hxe => ?_⟩
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlx : Real.log x < 1 := by rw [Real.log_lt_iff_lt_exp hx0]; exact hxe
  -- the prime sum
  have hS : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤ 6 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (2 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => (ha n).trans ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
          have hnu : (n : ℝ) ≤ x := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith))
          have := ArithmeticFunction.vonMangoldt_le_log.trans
            ((Real.log_le_log (by linarith) hnu).trans hlx.le)
          linarith
      _ = 2 * ⌊x⌋₊ := by simp [mul_comm]
      _ ≤ 2 * x := by have := Nat.floor_le hx0.le; linarith
      _ ≤ 6 := by linarith
  -- the zeros
  have hZ : ‖∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (analyticOrderNatAt g ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      4 * M := by
    have hsub : (zerosBox_finite_of g hg T).toFinset ⊆ (zerosBox_finite_of g hg 3).toFinset := by
      intro ρ hρ
      simp only [Set.Finite.mem_toFinset] at hρ ⊢
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.trans (by linarith)⟩
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, ‖(analyticOrderNatAt g ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
        ≤ ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (analyticOrderNatAt g ρ : ℝ) * 4 := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [Set.Finite.mem_toFinset] at hρ
          have hre := hI.onLine ρ (by linarith [hρ.2.1]) hρ.1
          rw [norm_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h := norm_pk hx0 ρ
          unfold pk at h
          rw [h, hre]
          have hρn : 1 / 2 ≤ ‖ρ‖ := by
            have := Complex.abs_re_le_norm ρ; rw [hre] at this; norm_num at this ⊢; linarith
          have hxs : x ^ (1 / 2 : ℝ) ≤ 2 := by
            rw [← Real.sqrt_eq_rpow]
            rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by linarith)
          rw [div_le_iff₀ (by linarith)]
          nlinarith
      _ = 4 * ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (analyticOrderNatAt g ρ : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * M := by
          gcongr
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  -- the right side is at least `log² 2 ≥ 0.47`
  have hl2 : 0.69 ≤ Real.log x := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hq : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hY : (0.47 : ℝ) ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ 2 := by nlinarith
  calc _ ≤ ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ + ‖∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset,
        (analyticOrderNatAt g ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ := norm_add_le _ _
    _ ≤ 6 + 4 * M := add_le_add hS hZ
    _ ≤ 3 * (6 + 4 * M) * (x ^ (1 / 4 : ℝ) * Real.log x ^ 2) := by nlinarith

theorem explicitFormula_input {g : ℂ → ℂ} {a : ℕ → ℂ} (hI : ExplicitInput g a)
    (ha : ∀ n, ‖a n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n) :
    ∃ C : ℝ, ∀ x T : ℝ, 2 ≤ T → T ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) + ∑ ρ ∈ (zerosBox_finite_of g hI.entireOne T).toFinset,
          (analyticOrderNatAt g ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * (x * Real.log x ^ 2 / T + x ^ (1 / 4 : ℝ) * Real.log x ^ 2) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hmain⟩ := input_main hI ha
  obtain ⟨K, hK, hsmall⟩ := input_small hI ha
  refine ⟨K₁ + K₂ + K, fun x T hT hTx => ?_⟩
  have hX : 0 ≤ x * Real.log x ^ 2 / T := by
    have : 0 < T := by linarith
    have : 0 < x := by linarith
    positivity
  have hY : 0 ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ 2 := by
    have : 0 < x := by linarith
    positivity
  rcases le_or_gt (Real.exp 1) x with hxe | hxe
  · refine (hmain x T hT hTx hxe).trans ?_
    nlinarith
  · refine (hsmall x T hT hTx hxe).trans ?_
    nlinarith

theorem norm_curveC_le_vonMangoldt (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) :
    ‖curveC E n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hs : 0 < √(((p ^ k : ℕ) : ℝ)) := Real.sqrt_pos.2 (by exact_mod_cast pow_pos hp.pos k)
    rw [curveC, curveVM_prime_pow E hp hk, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      div_le_iff₀ hs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_natCast_nonneg p)]
    have h := norm_powerSum_le E hp k
    rw [← Nat.cast_pow] at h
    have := Real.log_natCast_nonneg p
    nlinarith
  · rw [curveC, curveVM_of_not E hpp, zero_div, norm_zero]
    have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    linarith

theorem explicitFormula_curve (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ C : ℝ, ∀ x T : ℝ, 2 ≤ T → T ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, curveC E n) + ∑ ρ ∈ (zerosBox_finite_of (curveF E) (explicitInput_curve E).entireOne T).toFinset,
          (analyticOrderNatAt (curveF E) ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        C * (x * Real.log x ^ 2 / T + x ^ (1 / 4 : ℝ) * Real.log x ^ 2) :=
  explicitFormula_input (explicitInput_curve E) (norm_curveC_le_vonMangoldt E)

end RH.DeepCentre
