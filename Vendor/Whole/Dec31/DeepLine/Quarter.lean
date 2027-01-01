import Vendor.Whole.Dec31.DeepLine.QuarterEdges

/-!
# DeepLine.Quarter: the truncated explicit formula, contour at `Re s = ¼`

**`explicitFormulaQuarter`**: one `C` for every primitive `χ` mod `q` and every `2 ≤ T ≤ u`,
`‖ψ₀(χ, u) + Σ_{|γ| ≤ T} m_ρ u^ρ/ρ‖ ≤ C (u log²(quT)/T + u^{1/4} log²(quT))`.

Alpöge's `explicit_formula_closed` (`RH.DeepLine.ExplicitFormulaClosed`) moves the contour to the far left, which needs
`L′/L` on the left half-plane; here it stops at `Re s = ¼`, where the tree bounds `L′/L` (`logDeriv_left_line_L`), and the
left edge costs `u^{1/4} log²`. Every use in this folder tolerates that term.

The proof: `perron_sharp` on `Re s = c = 1 + 1/log u` with `a = χΛ`, `L(χΛ, s) = −L′/L(s, χ)`; OpenAI's
`Rectangle.residues` on `[¼, c] × [−T', T']` at a good height `T' ∈ [T, T + 1]` (`good_height_L`); residues `−m_ρ u^ρ/ρ` at
the zeros, all on `Re s = ½` (GRH), and `u` at `s = 1` for `q = 1` (`ζ`, through `RH.NFExplicit` at `K = ℚ`); the zeros with
`T < |γ| ≤ T'` cost at most `count · √u/T` (`zeroCount_holds`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepLine

open GlobalTheory.Mem.An

/-- The truncated explicit formula with the contour at `Re s = ¼`. -/
def ExplicitFormulaQuarter : Prop :=
  ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ u T : ℝ, 2 ≤ T → T ≤ u →
    ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
      C * (u * Real.log (q * u * T) ^ 2 / T + u ^ (1 / 4 : ℝ) * Real.log (q * u * T) ^ 2)

open Complex RH.NFExplicit RH.DeepLine.QE
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral verticalEdge horizontalEdge)

open Classical in
/-- The residue of `−L′/L` at `1`: `1` for `χ = 1`, else `0`. -/
def eχ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then 1 else 0

theorem norm_eχ_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ‖eχ χ‖ ≤ 1 := by
  unfold eχ; split_ifs <;> simp

/-- The zeros of `Gχ` with `Re > 0` are on `Re = ½` (GRH in the strip, nonvanishing on `Re ≥ 1`). -/
theorem G_zero_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∀ z, Gχ χ z = 0 → 0 < z.re → z.re = 1 / 2 := by
  intro z hz h0
  have hz1 : z ≠ 1 := fun h => (entireOne_G χ).2 (h ▸ hz)
  have hL := (G_eq_zero_iff χ hz1).mp hz
  by_cases h1 : z.re < 1
  · exact grhChi χ hχ z h0 h1 hL
  · exact absurd hL (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hz1) (not_lt.mp h1))

/-- `L(χΛ, s) = eχ/(s − 1) − G′/G(s)` on `Re s > 1`. -/
theorem LSeries_chiLam_G {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (RH.PrimesInAP.chiLam χ) s = eχ χ / (s - 1) - logDeriv (Gχ χ) s := by
  rw [RH.PrimesInAP.LSeries_chiLam_eq χ hs]
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hL0 : DirichletCharacter.LFunction χ s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hs.le
  have hG : logDeriv (Gχ χ) s = logDeriv (fun z => Eχ χ z * DirichletCharacter.LFunction χ z) s := by
    rw [logDeriv_apply, logDeriv_apply, (G_eventually χ hs1).deriv_eq, (G_eventually χ hs1).self_of_nhds]
  rw [hG, logDeriv_mul s (E_ne_zero χ hs1) hL0 (analyticAt_E χ s).differentiableAt
    (analyticAt_L χ hs1).differentiableAt]
  by_cases h : χ = 1
  · have hE : Eχ χ = fun z => z - 1 := by funext z; simp [Eχ, h]
    have he : eχ χ = 1 := by simp [eχ, h]
    have hl : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by rw [logDeriv_apply]; simp
    rw [hE, he, hl]
    ring
  · have hE : Eχ χ = fun _ => 1 := by funext z; simp [Eχ, h]
    have he : eχ χ = 0 := by simp [eχ, h]
    have hl : logDeriv (fun _ : ℂ => (1 : ℂ)) s = 0 := by rw [logDeriv_apply]; simp
    rw [hE, he, hl]
    simp

/-- The bounds on `G′/G` on the line `Re s = ¼` and at good heights, one pair of constants for every primitive `χ`. -/
theorem quarter_bounds : ∃ Cl Cg : ℝ, 0 ≤ Cl ∧ 0 ≤ Cg ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive →
    (∀ t : ℝ, ‖logDeriv (Gχ χ) (((1 / 4 : ℝ) : ℂ) + t * I)‖ ≤ Cl * Real.log ((q + 1) * (|t| + 2))) ∧
    (∀ Y : ℝ, 2 ≤ Y → ∃ T : ℝ, Y ≤ T ∧ T ≤ Y + 1 ∧ ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 →
      (Gχ χ (σ + T * I) ≠ 0 ∧ ‖logDeriv (Gχ χ) (σ + T * I)‖ ≤ Cg * Real.log ((q + 1) * (Y + 3)) ^ 2) ∧
      (Gχ χ (σ - T * I) ≠ 0 ∧ ‖logDeriv (Gχ χ) (σ - T * I)‖ ≤ Cg * Real.log ((q + 1) * (Y + 3)) ^ 2)) := by
  obtain ⟨C₁, hC₁, hl1⟩ := logDeriv_left_line ℚ _ isContinuation_trivChar₁_one
  obtain ⟨C₂, hC₂, hg1⟩ := good_height ℚ _ isContinuation_trivChar₁_one
  obtain ⟨C₃, hC₃, hl3⟩ := RH.PrimesInAP.logDeriv_left_line_L
  obtain ⟨C₄, hC₄, hg4⟩ := RH.PrimesInAP.good_height_L
  refine ⟨C₁ + C₃, C₂ + C₄, by positivity, by positivity, fun q _ χ hχ => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  by_cases h1 : χ = 1
  · have hq := modulus_one_of_primitive_one' hχ h1
    subst hq
    subst h1
    simp only [Gχ, if_true, Nat.cast_one]
    refine ⟨fun t => ?_, fun Y hY => ?_⟩
    · have hlt : Real.log (|t| + 2) ≤ Real.log ((1 + 1) * (|t| + 2)) :=
        Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
      have h0 : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
      have := mul_le_mul_of_nonneg_left hlt hC₁
      have := mul_nonneg hC₃ (h0.trans hlt)
      exact ((hl1 t).2).trans (by nlinarith)
    · obtain ⟨T, h1, h2, hb⟩ := hg1 Y hY
      have hlt : Real.log (Y + 2) ≤ Real.log ((1 + 1) * (Y + 3)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have h0 : 0 ≤ Real.log (Y + 2) := Real.log_nonneg (by linarith)
      have hsq : Real.log (Y + 2) ^ 2 ≤ Real.log ((1 + 1) * (Y + 3)) ^ 2 := pow_le_pow_left₀ h0 hlt 2
      have hsq0 : 0 ≤ Real.log ((1 + 1) * (Y + 3)) ^ 2 := sq_nonneg _
      refine ⟨T, h1, h2, fun σ hσ1 hσ2 => ?_⟩
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hb σ hσ1 hσ2
      refine ⟨⟨a1, ?_⟩, ⟨b1, ?_⟩⟩ <;> nlinarith
  · simp only [Gχ, h1, if_false]
    refine ⟨fun t => ?_, fun Y hY => ?_⟩
    · have := (hl3 q χ h1 t).2
      have h0 : 0 ≤ Real.log ((q + 1) * (|t| + 2)) := Real.log_nonneg (by nlinarith [abs_nonneg t])
      nlinarith
    · obtain ⟨T, h1', h2, hb⟩ := hg4 q χ h1 Y hY
      have hsq0 : 0 ≤ Real.log ((q + 1) * (Y + 3)) ^ 2 := sq_nonneg _
      refine ⟨T, h1', h2, fun σ hσ1 hσ2 => ?_⟩
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hb σ hσ1 hσ2
      refine ⟨⟨a1, ?_⟩, ⟨b1, ?_⟩⟩ <;> nlinarith

theorem zsum_eq_box {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (f : ℂ → ℂ) :
    zsum χ 0 T f = ∑ ρ ∈ (zerosBox_finite_of _ (entireOne_G χ) T).toFinset,
      (analyticOrderNatAt (Gχ χ) ρ : ℂ) * f ρ := by
  unfold GlobalTheory.Mem.An.zsum
  rw [zerosIn_eq_box, finsum_mem_eq_finite_toFinset_sum _ (zerosBox_finite_of _ (entireOne_G χ) T)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Set.Finite.mem_toFinset] at hρ
  rw [order_G χ (ne_one_of_re hρ.2.2.1)]

theorem psi0_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) :
    Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u =
      (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, RH.PrimesInAP.chiLam χ n) - eχ χ * u := by
  unfold Formalism.MainNotions.GlobalTheoryTheory.psi0
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [RH.PrimesInAP.chiLam_apply, mul_comm]
  · by_cases h : χ = 1 <;> simp [eχ, h]

theorem norm_chiLam_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖RH.PrimesInAP.chiLam χ n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rw [RH.PrimesInAP.chiLam_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)

theorem countNear_nonneg' (g : ℂ → ℂ) (t : ℝ) : 0 ≤ countNear g t :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Nat.cast_nonneg _

/-- `log(quT) ≥ 1` and the logarithms of the edges below `log(quT)`, for `q ≥ 1`, `2 ≤ T ≤ u`, `u ≥ e`. -/
theorem log_facts {q u T : ℝ} (hq : 1 ≤ q) (hT : 2 ≤ T) (hTu : T ≤ u) (hu : Real.exp 1 ≤ u) :
    1 ≤ Real.log (q * u * T) ∧ Real.log u ≤ Real.log (q * u * T) ∧
    Real.log ((q + 1) * (T + 3)) ≤ 2 * Real.log (q * u * T) ∧
    Real.log (8 * T + 9) ≤ 2 * Real.log (q * u * T) ∧
    Real.log (q * (T + 1 / 2 + 2)) ≤ Real.log (q * u * T) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hu27 : (2.7 : ℝ) ≤ u := he.trans hu
  have hX : 4 ≤ q * u * T := by nlinarith [mul_le_mul hq hu27 (by norm_num) (by linarith)]
  have hX0 : 0 < q * u * T := by linarith
  have hsq : Real.log ((q * u * T) ^ 2) = 2 * Real.log (q * u * T) := by rw [Real.log_pow]; norm_num
  have hqT : q * T ≥ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hX0]; linarith [Real.exp_one_lt_d9]
  · exact Real.log_le_log (by linarith) (by nlinarith)
  · rw [← hsq]
    refine Real.log_le_log (by positivity) ?_
    have h1 : (q + 1) * (T + 3) ≤ 5 * (q * T) := by nlinarith
    have h2 : 5 * (q * T) ≤ (q * u * T) * 4 := by nlinarith
    nlinarith
  · rw [← hsq]
    refine Real.log_le_log (by positivity) ?_
    have h1 : q * u * T ≥ 2.7 * T := by nlinarith
    nlinarith
  · refine Real.log_le_log (by positivity) ?_
    have : T + 1 / 2 + 2 ≤ u * T := by nlinarith
    nlinarith

set_option maxHeartbeats 1600000 in
/-- **The main case `u ≥ e`**: there `c = 1 + 1/log u ≤ 2` and the rectangle `[¼, c] × [−T', T']` applies. -/
theorem quarter_main : ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ u T : ℝ, 2 ≤ T → T ≤ u → Real.exp 1 ≤ u →
    ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
      K₁ * (u * Real.log (q * u * T) ^ 2 / T) + K₂ * (u ^ (1 / 4 : ℝ) * Real.log (q * u * T) ^ 2) := by
  obtain ⟨Cp, hCp, hperron⟩ := perron_sharp
  obtain ⟨Cl, Cg, hCl, hCg, hbd⟩ := quarter_bounds
  obtain ⟨A, hA0, hA⟩ := countNear_G_le
  refine ⟨2 * Cp + 6 * (4 * Cg + 1) + 2 * A, 4 * Cl + 4, by positivity, by positivity,
    fun q _ χ hχ u T hT hTu hue => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨hL1, hLu, hLqT, hL8, hLw⟩ := log_facts hq1 hT hTu hue
  set L := Real.log (q * u * T) with hLdef
  have hT0 : 0 < T := by linarith
  have hu2 : 2 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlu1 : 1 ≤ Real.log u := by rw [Real.le_log_iff_exp_le hu0]; exact hue
  have hlu0 : 0 < Real.log u := by linarith
  set X := u * L ^ 2 / T with hX
  set Y := u ^ (1 / 4 : ℝ) * L ^ 2 with hY
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hLX : L ^ 2 ≤ X := by
    rw [hX, le_div_iff₀ hT0]; nlinarith [sq_nonneg L]
  have hX0 : 0 ≤ X := by positivity
  have hleft := (hbd q χ hχ).1
  obtain ⟨T', hT'1, hT'2, hgood⟩ := (hbd q χ hχ).2 T hT
  have hT'0 : 0 < T' := by linarith
  set c : ℝ := 1 + 1 / Real.log u with hc
  have hc1 : 1 < c := by rw [hc]; have := one_div_pos.mpr hlu0; linarith
  have hc2 : c ≤ 2 := by
    rw [hc]; have : 1 / Real.log u ≤ 1 := by rw [div_le_one hlu0]; exact hlu1
    linarith
  have huc : u ^ c = u * Real.exp 1 := by
    rw [hc, Real.rpow_add hu0, Real.rpow_one, Real.rpow_def_of_pos hu0]
    congr 2; field_simp
  set g := Gχ χ with hgdef
  have hg := entireOne_G χ
  have hz := G_zero_re χ hχ
  set e := eχ χ with he
  have he1 := norm_eχ_le χ
  -- the rectangle
  have hrect := q_rect hg hz e hu0 hc1 hT'0 (fun σ h1 h2 =>
    ⟨(hgood σ h1 (h2.trans hc2)).1.1, (hgood σ h1 (h2.trans hc2)).2.1⟩)
  have hright := q_right_edge (g := g) e (RH.PrimesInAP.chiLam χ) hc1 (fun s hs => LSeries_chiLam_G χ hs) u T'
  rw [boundaryIntegral, hright] at hrect
  have hP := hperron (RH.PrimesInAP.chiLam χ) (norm_chiLam_le χ) u T' hu2 (by linarith)
  rw [← hc] at hP
  have hzs := zsum_eq_box χ T (fun ρ => (u : ℂ) ^ ρ / ρ)
  change _ = ∑ ρ ∈ _, (analyticOrderNatAt g ρ : ℂ) * pk u ρ at hzs
  set S := ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, RH.PrimesInAP.chiLam χ n with hS
  set Vc := perronInt (RH.PrimesInAP.chiLam χ) u c T' with hVc
  set V₁ := verticalEdge (qKernel g e u) (1 / 4) (-T') T' with hV₁
  set H := horizontalEdge (qKernel g e u) (-T') (1 / 4) c - horizontalEdge (qKernel g e u) T' (1 / 4) c with hH
  set Z' := ∑ ρ ∈ (zerosBox_finite_of g hg T').toFinset, (analyticOrderNatAt g ρ : ℂ) * pk u ρ with hZ'
  set Z := ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (analyticOrderNatAt g ρ : ℂ) * pk u ρ with hZ
  have hid : Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ) =
      (S - Vc) + V₁ - H - (Z' - Z) := by
    rw [psi0_eq, hzs]
    linear_combination hrect
  -- Perron
  have hPb : ‖S - Vc‖ ≤ 2 * Cp * X := by
    have h1 : u * Real.log u ^ 2 / T' ≤ X := by
      rw [hX]
      have : Real.log u ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlu0.le hLu 2
      calc u * Real.log u ^ 2 / T' ≤ u * L ^ 2 / T' := by gcongr
        _ ≤ u * L ^ 2 / T := by gcongr
    have h2 : Real.log u ≤ X := hLu.trans (hL2.trans hLX)
    calc ‖S - Vc‖ ≤ Cp * (u * Real.log u ^ 2 / T' + Real.log u) := hP
      _ ≤ Cp * (X + X) := by gcongr
      _ = 2 * Cp * X := by ring
  -- the horizontal edges
  have hHb : ‖H‖ ≤ 6 * (4 * Cg + 1) * X := by
    set B := Cg * Real.log ((q + 1) * (T + 3)) ^ 2 + 1 with hB
    have hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ c →
        ‖e / ((σ + T' * I) - 1) - logDeriv g (σ + T' * I)‖ ≤ B ∧
        ‖e / ((σ - T' * I) - 1) - logDeriv g (σ - T' * I)‖ ≤ B := by
      intro σ h1 h2
      obtain ⟨⟨-, a⟩, ⟨-, b⟩⟩ := hgood σ h1 (h2.trans hc2)
      have hone : ∀ w : ℂ, |w.im| = T' → ‖e / (w - 1)‖ ≤ 1 := by
        intro w hw
        have : T' ≤ ‖w - 1‖ := by
          have := Complex.abs_im_le_norm (w - 1); simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
          linarith
        rw [norm_div, div_le_one (by linarith)]; linarith
      constructor
      · refine (norm_sub_le _ _).trans ?_
        have := hone (σ + T' * I) (by simp; linarith)
        rw [hB]; linarith
      · refine (norm_sub_le _ _).trans ?_
        have := hone (σ - T' * I) (by simp; linarith)
        rw [hB]; linarith
    have h := q_horizontal g e hu1 hc1.le hT'0 hb
    have hB0 : B ≤ (4 * Cg + 1) * L ^ 2 := by
      have : Real.log ((q + 1) * (T + 3)) ^ 2 ≤ 4 * L ^ 2 := by
        have h0 : 0 ≤ Real.log ((q + 1) * (T + 3)) := Real.log_nonneg (by nlinarith)
        nlinarith
      rw [hB]; nlinarith
    have hBn : 0 ≤ B := by positivity
    calc ‖H‖ ≤ B * c * u ^ c / T' := h
      _ ≤ ((4 * Cg + 1) * L ^ 2) * 2 * (3 * u) / T := by
          rw [huc]
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have : B * c * (u * Real.exp 1) ≤ ((4 * Cg + 1) * L ^ 2) * 2 * (3 * u) := by
            have h1 : B * c ≤ ((4 * Cg + 1) * L ^ 2) * 2 := mul_le_mul hB0 hc2 (by linarith) (by positivity)
            have h2 : u * Real.exp 1 ≤ 3 * u := by nlinarith
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          calc B * c * (u * Real.exp 1) / T' ≤ ((4 * Cg + 1) * L ^ 2) * 2 * (3 * u) / T' := by gcongr
            _ ≤ _ := by gcongr
      _ = 6 * (4 * Cg + 1) * X := by rw [hX]; ring
  -- the left edge
  have hV₁b : ‖V₁‖ ≤ (4 * Cl + 4) * Y := by
    set B := Cl * (2 * L) + 2 with hB
    have hb : ∀ t : ℝ, |t| ≤ T' →
        ‖e / (((1 / 4 : ℝ) : ℂ) + t * I - 1) - logDeriv g (((1 / 4 : ℝ) : ℂ) + t * I)‖ ≤ B := by
      intro t ht
      have h1 : ‖e / (((1 / 4 : ℝ) : ℂ) + t * I - 1)‖ ≤ 2 := by
        have : (3 / 4 : ℝ) ≤ ‖((1 / 4 : ℝ) : ℂ) + t * I - 1‖ := by
          have h := Complex.abs_re_le_norm (((1 / 4 : ℝ) : ℂ) + t * I - 1)
          have hre : ((((1 / 4 : ℝ) : ℂ) + t * I - 1)).re = -(3 / 4) := by simp; norm_num
          rw [hre, abs_neg, abs_of_pos (by norm_num)] at h
          exact h
        rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith
      have h2 : ‖logDeriv g (((1 / 4 : ℝ) : ℂ) + t * I)‖ ≤ Cl * (2 * L) := by
        refine (hleft t).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hLqT) hCl)
        exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      refine (norm_sub_le _ _).trans ?_
      rw [hB]; linarith
    have h := q_left_edge g e hu0 hT'0.le hb
    have harc : Real.arsinh (4 * T') ≤ 2 * L :=
      (arsinh_le_log (by linarith)).trans ((Real.log_le_log (by linarith) (by linarith)).trans hL8)
    have hB0 : B ≤ (2 * Cl + 2) * L := by rw [hB]; nlinarith
    have hBn : 0 ≤ B := by positivity
    have hq4 : 0 ≤ u ^ (1 / 4 : ℝ) := by positivity
    calc ‖V₁‖ ≤ B * u ^ (1 / 4 : ℝ) * Real.arsinh (4 * T') := h
      _ ≤ ((2 * Cl + 2) * L) * u ^ (1 / 4 : ℝ) * (2 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hB0 hq4) harc
            (Real.arsinh_nonneg_iff.mpr (by linarith)) (by positivity)
      _ = (4 * Cl + 4) * Y := by rw [hY]; ring
  -- the zeros between `T` and `T'`
  have hZb : ‖Z' - Z‖ ≤ 2 * A * X := by
    have h := box_diff g hg hz hu0 hT0 hT'1 hT'2
    have hc1' := hA q χ hχ (T + 1 / 2)
    have hc2' := hA q χ hχ (-(T + 1 / 2))
    rw [abs_neg] at hc2'
    rw [abs_of_pos (by linarith)] at hc1' hc2'
    have hcnt : countNear g (T + 1 / 2) + countNear g (-(T + 1 / 2)) ≤ 2 * A * L := by
      have := mul_le_mul_of_nonneg_left hLw hA0
      linarith
    have hsq : Real.sqrt u / T ≤ u / T := by
      gcongr
      calc Real.sqrt u ≤ Real.sqrt u * Real.sqrt u := le_mul_of_one_le_left (Real.sqrt_nonneg _)
            (Real.one_le_sqrt.mpr hu1)
        _ = u := Real.mul_self_sqrt hu0.le
    calc ‖Z' - Z‖ ≤ (countNear g (T + 1 / 2) + countNear g (-(T + 1 / 2))) * (Real.sqrt u / T) := h
      _ ≤ (2 * A * L) * (u / T) := by
          gcongr
      _ ≤ (2 * A * L ^ 2) * (u / T) := by gcongr
      _ = 2 * A * X := by rw [hX]; ring
  rw [hid]
  have hY0 : 0 ≤ Y := by positivity
  calc ‖(S - Vc) + V₁ - H - (Z' - Z)‖ ≤ ‖S - Vc‖ + ‖V₁‖ + ‖H‖ + ‖Z' - Z‖ := by
        have e1 := norm_sub_le ((S - Vc) + V₁ - H) (Z' - Z)
        have e2 := norm_sub_le ((S - Vc) + V₁) H
        have e3 := norm_add_le (S - Vc) V₁
        linarith
    _ ≤ 2 * Cp * X + (4 * Cl + 4) * Y + 6 * (4 * Cg + 1) * X + 2 * A * X := by linarith
    _ = (2 * Cp + 6 * (4 * Cg + 1) + 2 * A) * X + (4 * Cl + 4) * Y := by ring

/-- `‖Σ_{n ≤ u} χΛ(n)‖ ≤ u` for `u < e`: each `Λ(n) ≤ log n ≤ log u < 1`. -/
theorem norm_S_small {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {u : ℝ} (hu1 : 1 ≤ u)
    (hue : u < Real.exp 1) : ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, RH.PrimesInAP.chiLam χ n‖ ≤ u := by
  have hlu : Real.log u < 1 := by rw [Real.log_lt_iff_lt_exp (by linarith)]; exact hue
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ‖RH.PrimesInAP.chiLam χ n‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => (norm_chiLam_le χ n).trans ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
        have hnu : (n : ℝ) ≤ u := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith))
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (by linarith) hnu).trans hlu.le)
    _ = ⌊u⌋₊ := by simp
    _ ≤ u := Nat.floor_le (by linarith)

set_option maxHeartbeats 1600000 in
/-- **The small case `u < e`**: `|ψ₀| ≤ 2u` and `|Σ_{|γ| ≤ T} u^ρ/ρ| ≤ √u Σ 1/|ρ|`, with `recip_main` uniform in `q`. -/
theorem quarter_small : ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ u T : ℝ, 2 ≤ T → T ≤ u → u < Real.exp 1 →
    ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
      K * (u ^ (1 / 4 : ℝ) * Real.log (q * u * T) ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := countNear_G_le
  refine ⟨6 + 28 * A, by positivity, fun q _ χ hχ u T hT hTu hue => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT0 : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hX : 4 ≤ q * u * T := by nlinarith [mul_le_mul hq1 (by linarith : (2 : ℝ) ≤ u) (by norm_num) (by linarith)]
  set L := Real.log (q * u * T) with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le (by linarith)]; linarith
  have huT : q * 4 ≤ q * u * T := by
    have h4 : 4 ≤ u * T := by nlinarith
    have := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ q)
    linarith [mul_assoc (q : ℝ) u T]
  have hLq : Real.log q ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hL2q : Real.log (q * 2) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlT : Real.log T ≤ 1 := by
    rw [Real.log_le_iff_le_exp hT0]; linarith
  have hlT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlT3 : Real.log (T + 3) ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  set Y := u ^ (1 / 4 : ℝ) * L ^ 2 with hY
  have hq4 : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hY1 : L ^ 2 ≤ Y := by rw [hY]; nlinarith [sq_nonneg L]
  -- `ψ₀`
  have hpsi : ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ ≤ 6 := by
    rw [psi0_eq]
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_S_small χ hu1 hue
    have h2 : ‖eχ χ * (u : ℂ)‖ ≤ u := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
      exact mul_le_of_le_one_left hu0.le (norm_eχ_le χ)
    linarith
  -- the zeros
  set g := Gχ χ with hgdef
  have hg := entireOne_G χ
  have hz := G_zero_re χ hχ
  have hzs := zsum_eq_box χ T (fun ρ => (u : ℂ) ^ ρ / ρ)
  change _ = ∑ ρ ∈ _, (analyticOrderNatAt g ρ : ℂ) * pk u ρ at hzs
  have hZ1 : ‖zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
      Real.sqrt u * RH.NFExplicit.zsumR g T (fun ρ => 1 / ‖ρ‖) := by
    rw [hzs, zsumR_eq_of g hg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
    rw [Set.Finite.mem_toFinset] at hρ
    have hre := hz ρ hρ.1 hρ.2.1
    rw [norm_mul, Complex.norm_natCast, norm_pk hu0, hre, ← Real.sqrt_eq_rpow]
    apply le_of_eq; ring
  have hcount : ∀ t : ℝ, countNear g t ≤ A * Real.log q + A * Real.log (|t| + 2) := by
    intro t
    have := hA q χ hχ t
    rw [Real.log_mul (by positivity) (by positivity)] at this
    linarith
  have hm := recip_main g hg (mul_nonneg hA0 hlq0) hA0 hcount T hT
  have h1 : RH.NFExplicit.zsumR g 1 (fun ρ => 1 / ‖ρ‖) ≤ 2 * (A * L) := by
    rw [← zsumR_eq_box]
    refine (recip_one_le χ hχ).trans ?_
    rw [zsumR_one_eq_countNear]
    have := hA q χ hχ 0
    rw [abs_zero, zero_add] at this
    have := mul_le_mul_of_nonneg_left hL2q hA0
    linarith
  have hR : RH.NFExplicit.zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ 14 * A * L := by
    have h2 : 2 * (A * Real.log q + A * Real.log (T + 3)) * (1 + Real.log T) ≤ 2 * (A * L + A * 2) * 2 := by
      have := mul_le_mul_of_nonneg_left hLq hA0
      have := mul_le_mul_of_nonneg_left hlT3 hA0
      have hb0 : 0 ≤ A * Real.log q + A * Real.log (T + 3) :=
        add_nonneg (mul_nonneg hA0 hlq0) (mul_nonneg hA0 (Real.log_nonneg (by linarith)))
      nlinarith
    nlinarith
  have hsq : Real.sqrt u ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hR0 : 0 ≤ RH.NFExplicit.zsumR g T (fun ρ => 1 / ‖ρ‖) := by
    rw [zsumR_eq_of g hg]; exact Finset.sum_nonneg fun ρ _ => by positivity
  have hZ : ‖zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤ 28 * A * Y := by
    refine hZ1.trans ?_
    calc Real.sqrt u * RH.NFExplicit.zsumR g T (fun ρ => 1 / ‖ρ‖) ≤ 2 * (14 * A * L) :=
          mul_le_mul hsq hR hR0 (by norm_num)
      _ ≤ 28 * A * Y := by nlinarith [mul_le_mul_of_nonneg_left (hL2.trans hY1) hA0]
  calc _ ≤ ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ + ‖zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ :=
        norm_add_le _ _
    _ ≤ 6 * Y + 28 * A * Y := by nlinarith
    _ = (6 + 28 * A) * Y := by ring

theorem explicitFormulaQuarter : ExplicitFormulaQuarter := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hmain⟩ := quarter_main
  obtain ⟨K, hK, hsmall⟩ := quarter_small
  refine ⟨K₁ + K₂ + K, fun q _ χ hχ u T hT hTu => ?_⟩
  have hX : 0 ≤ u * Real.log (q * u * T) ^ 2 / T := by
    have : 0 < T := by linarith
    have : 0 < u := by linarith
    positivity
  have hY : 0 ≤ u ^ (1 / 4 : ℝ) * Real.log (q * u * T) ^ 2 := by
    have : 0 < u := by linarith
    positivity
  rcases le_or_gt (Real.exp 1) u with hue | hue
  · refine (hmain q χ hχ u T hT hTu hue).trans ?_
    nlinarith
  · refine (hsmall q χ hχ u T hT hTu hue).trans ?_
    nlinarith

end RH.DeepLine
