import Vendor.Whole.Dec27.SyntheticRR.ArtinLegs

/-!
# The trace formula on the χ- and χ̄-blocks, for every primitive Dirichlet character (2026-12-27)

Tom, 2026-12-27: "do the complex characters too".

For a complex character the functional equation pairs `χ` with `χ̄ = χ⁻¹`: `Λ(1 − s, χ) = N^{s−½} ε_χ Λ(s, χ⁻¹)`
(Mathlib's `IsPrimitive.completedLFunction_one_sub`). Applying it twice gives `ε_χ ε_{χ⁻¹} = 1` (`rootNumber_mul_inv`), so
the pair `F(s) = N^{s} Λ(s, χ) Λ(s, χ⁻¹)` is symmetric, `F(1 − s) = F(s)` (`Fpair_one_sub`), has its zeros in the strip and
order-one growth; `Ξ = F/(2F(0))` has the tree's `ZeroData` (`zeroData_pair`). Its logarithmic derivative on `Re s > 1` is
two archimedean factors and the comb `Λ(n)(χ(n) + χ̄(n)) = 2 Λ(n) Re χ(n)` (`logDeriv_Ξpair`). The tree's explicit formula
runs through `RightLine`, one archimedean factor; its zero side (`zeroLine_collapse`, `logDeriv_xi_eq_add_tsum`) needs only
`ZeroData`, so the right-line evaluation is redone with the factor `2` (`driver_eq_rightLine₂`, `driver_split_zeroLine₂`), and
**`2 · weilFormL a (½ log N) (Λ Re χ) = Σ_ρ m_ρ Re Z_g(ρ)` over the zeros of the pair** (`explicit_formula₂`).

**The blocks.** The zeros of the pair are those of `L(χ, s)` and `L(χ̄, s)` in the strip (`Ξpair_eq_zero_iff`), and its
divisor is the sum of their orders (`analyticOrderAt_Ξpair`), which are OpenAI's multiplicities at `χ` and at `χ̄`
(`xiDivisor_pair`, through `order_galRep`). Every zero is on the line (`dirichletCriticalLine`), so every term `m Re Z_g` is
`≥ 0`, the sum splits, and each half is a sum over one block (`pair_part_eq_block`). So **for every primitive `χ ≠ 1`, twice
χ's Weil form is the sum over the χ-block plus the sum over the χ̄-block of OpenAI's Artin operator of `ℚ(ζ_N)`**
(`weilFormL_eq_chiBlocks`). For a real `χ` the two blocks are one, and this is `ArtinLegs.weilFormL_eq_chiBlock` twice.
-/

open Complex MeasureTheory Filter Topology
open RH.Thesis RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.FieldWeilLevels.GuinandWeil RH.FieldWeilLevels.Assembly RH.FieldWeilLevels.Formula RH.FieldWeilLevels.LChi
open scoped ArithmeticFunction

namespace RH.SyntheticRR.ArtinPair

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-! ## The functional equation of the pair -/

theorem isPrimitive_inv (hp : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive at *
  rw [DirichletCharacter.conductor_inv]
  exact hp

theorem Fχ_one_sub_gen (hp : χ.IsPrimitive) (s : ℂ) :
    Fχ χ (1 - s) = DirichletCharacter.rootNumber χ * Fχ χ⁻¹ s := by
  have h : Complex.exp (halfLog N * (1 - s)) * Complex.exp (((Real.log N : ℝ) : ℂ) * (s - 1 / 2)) =
      Complex.exp (halfLog N * s) := by
    rw [← Complex.exp_add]; congr 1; unfold halfLog; push_cast; ring
  unfold Fχ
  rw [hp.completedLFunction_one_sub s, natCast_cpow_eq_exp, ← h]
  ring

theorem inv_ne_one' (hχ : χ ≠ 1) : χ⁻¹ ≠ 1 := fun h => hχ (by simpa using congrArg (·⁻¹) h)

/-- **`ε_χ ε_{χ⁻¹} = 1`**: the functional equation applied twice, at `s = 2`. -/
theorem rootNumber_mul_inv (hp : χ.IsPrimitive) (hχ : χ ≠ 1) :
    DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹ = 1 := by
  have e1 : Fχ χ⁻¹ 2 = DirichletCharacter.rootNumber χ⁻¹ * Fχ χ (-1) := by
    have h := Fχ_one_sub_gen (isPrimitive_inv hp) (-1)
    rw [inv_inv] at h
    norm_num at h
    exact h
  have e2 : Fχ χ (-1) = DirichletCharacter.rootNumber χ * Fχ χ⁻¹ 2 := by
    have h := Fχ_one_sub_gen hp 2
    norm_num at h
    exact h
  have hne : Fχ χ⁻¹ 2 ≠ 0 := fun h =>
    completedL_ne_zero_of_one_le_re (inv_ne_one' hχ) (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) ((Fχ_eq_zero_iff _).1 h)
  rw [e2] at e1
  have : (1 - DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹) * Fχ χ⁻¹ 2 = 0 := by
    linear_combination e1
  rcases mul_eq_zero.mp this with h | h
  · linear_combination -h
  · exact absurd h hne

/-- The pair `F(s) = N^{s} Λ(s, χ) Λ(s, χ⁻¹)`. -/
noncomputable def Fpair (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := Fχ χ s * Fχ χ⁻¹ s

theorem Fpair_one_sub (hp : χ.IsPrimitive) (hχ : χ ≠ 1) (s : ℂ) : Fpair χ (1 - s) = Fpair χ s := by
  unfold Fpair
  rw [Fχ_one_sub_gen hp, Fχ_one_sub_gen (isPrimitive_inv hp), inv_inv]
  linear_combination (Fχ χ s * Fχ χ⁻¹ s) * rootNumber_mul_inv hp hχ

theorem differentiable_Fχ_gen (hχ : χ ≠ 1) : Differentiable ℂ (Fχ χ) := by
  unfold Fχ
  exact ((differentiable_id.const_mul _).cexp).mul (DirichletCharacter.differentiable_completedLFunction hχ)

theorem differentiable_Fpair (hχ : χ ≠ 1) : Differentiable ℂ (Fpair χ) :=
  (differentiable_Fχ_gen hχ).mul (differentiable_Fχ_gen (inv_ne_one' hχ))

theorem Fpair_eq_zero_iff (s : ℂ) :
    Fpair χ s = 0 ↔ DirichletCharacter.completedLFunction χ s = 0 ∨
      DirichletCharacter.completedLFunction χ⁻¹ s = 0 := by
  unfold Fpair
  rw [mul_eq_zero, Fχ_eq_zero_iff, Fχ_eq_zero_iff]

theorem Fpair_ne_zero_of_one_le_re (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) : Fpair χ s ≠ 0 := by
  rw [Ne, Fpair_eq_zero_iff, not_or]
  exact ⟨completedL_ne_zero_of_one_le_re hχ hs, completedL_ne_zero_of_one_le_re (inv_ne_one' hχ) hs⟩

theorem Fpair_strip (hp : χ.IsPrimitive) (hχ : χ ≠ 1) (ρ : ℂ) (h : Fpair χ ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · by_contra hc
    have h1 : 1 ≤ (1 - ρ).re := by simp; linarith
    exact Fpair_ne_zero_of_one_le_re hχ h1 (by rw [Fpair_one_sub hp hχ]; exact h)
  · by_contra hc
    exact Fpair_ne_zero_of_one_le_re hχ (not_lt.1 hc) h

theorem Fpair_zero_ne (hp : χ.IsPrimitive) (hχ : χ ≠ 1) : Fpair χ 0 ≠ 0 := by
  have h := Fpair_one_sub hp hχ 0
  rw [sub_zero] at h
  rw [← h]
  exact Fpair_ne_zero_of_one_le_re hχ (by simp)

/-! ## Growth -/

/-- Growth of `F_χ` on `Re s ≥ 2`, for any `χ ≠ 1` (the tree's `Fχ_growth_right`, with `χ ≠ 1` in place of `RealPrim`). -/
theorem Fχ_growth_right_gen (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ s.re → ‖Fχ χ s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) := by
  obtain ⟨a, ha, hγ⟩ := gammaFactor_shift χ
  have ha0 : 0 ≤ a := by rcases ha with h | h <;> simp [h]
  have ha1 : a ≤ 1 := by rcases ha with h | h <;> simp [h]
  set c : ℝ := Real.log N / 2 with hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨9 + |c| / Real.log 2, by positivity, fun s hs => ?_⟩
  set r := ‖s‖ with hr
  have hσr : s.re ≤ r := Complex.re_le_norm s
  have hr2 : 2 ≤ r := le_trans hs hσr
  have hlogr : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr2
  have hrlogr := two_log_two_le hr2
  have hs0 : 0 < s.re := by linarith
  have hΛ : DirichletCharacter.completedLFunction χ s = χ.gammaFactor s * DirichletCharacter.LFunction χ s := by
    have hγne : χ.gammaFactor s ≠ 0 := by
      rw [hγ s]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr (level_ne_one χ hχ))]
    field_simp
  have hwre : (s + (a:ℂ)).re = s.re + a := by simp
  have hG := norm_Gammaℝ_le (s + (a:ℂ)) (by rw [hwre]; linarith)
  rw [hwre] at hG
  have hL := norm_LFunction_le χ s hs
  have hexp : ‖Complex.exp (halfLog N * s)‖ = Real.exp (c * s.re) := by
    rw [Complex.norm_exp]
    congr 1
    unfold halfLog
    rw [← hc]
    simp
  have hlogσ : Real.log (s.re + a) ≤ 2 * Real.log r := by
    have h1 : Real.log (s.re + a) ≤ Real.log (2 * r) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * r) = Real.log 2 + Real.log r := Real.log_mul (by norm_num) (by linarith)
    linarith
  have hlogσ0 : 0 ≤ Real.log (s.re + a) := Real.log_nonneg (by linarith)
  have hcs : c * s.re ≤ |c| / Real.log 2 * r * Real.log r := by
    have h1 : c * s.re ≤ |c| * r := by
      calc c * s.re ≤ |c * s.re| := le_abs_self _
        _ = |c| * s.re := by rw [abs_mul, abs_of_pos hs0]
        _ ≤ |c| * r := mul_le_mul_of_nonneg_left hσr (abs_nonneg _)
    have h2 : |c| * r ≤ |c| / Real.log 2 * r * Real.log r := by
      rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hl2]
      have : r * Real.log 2 ≤ r * Real.log r := mul_le_mul_of_nonneg_left hlogr (by linarith)
      nlinarith [abs_nonneg c]
    linarith
  have hG2 : 2 * (s.re + a) * Real.log (s.re + a) ≤ 8 * r * Real.log r := by
    have h1 : s.re + a ≤ 2 * r := by linarith
    have hlr0 : 0 ≤ Real.log r := by linarith
    calc 2 * (s.re + a) * Real.log (s.re + a) ≤ 2 * (2 * r) * (2 * Real.log r) := by
          apply mul_le_mul (by linarith) hlogσ hlogσ0 (by positivity)
      _ = 8 * r * Real.log r := by ring
  have h2le : (2:ℝ) ≤ Real.exp (r * Real.log r) := by
    have := Real.add_one_le_exp (r * Real.log r)
    have h9 := Real.log_two_gt_d9
    nlinarith
  calc ‖Fχ χ s‖ = Real.exp (c * s.re) * (‖Gammaℝ (s + a)‖ * ‖DirichletCharacter.LFunction χ s‖) := by
        unfold Fχ
        rw [norm_mul, hexp, hΛ, norm_mul, hγ s]
    _ ≤ Real.exp (|c| / Real.log 2 * r * Real.log r)
          * (Real.exp (8 * r * Real.log r) * Real.exp (r * Real.log r)) := by
        apply mul_le_mul (Real.exp_le_exp.mpr hcs) _ (by positivity) (by positivity)
        exact mul_le_mul (hG.trans (Real.exp_le_exp.mpr hG2)) (hL.trans h2le) (norm_nonneg _) (by positivity)
    _ = Real.exp ((9 + |c| / Real.log 2) * r * Real.log r) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- `F_χ` is bounded on the strip `−1 ≤ Re s ≤ 2` by `exp K`. -/
theorem Fχ_bounded_strip (hχ : χ ≠ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖Fχ χ s‖ ≤ Real.exp K := by
  obtain ⟨M, hM0, hM⟩ := completedL_bounded_strip χ hχ (-1) 2
  set c : ℝ := Real.log N / 2 with hc
  refine ⟨2 * |c| + Real.log (M + 1), by have := Real.log_nonneg (show (1:ℝ) ≤ M + 1 by linarith); positivity,
    fun s h1 h2 => ?_⟩
  have hexp : ‖Complex.exp (halfLog N * s)‖ ≤ Real.exp (2 * |c|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (halfLog N * s).re = c * s.re := by unfold halfLog; rw [← hc]; simp
    rw [this]
    have habs : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, h2⟩
    calc c * s.re ≤ |c * s.re| := le_abs_self _
      _ = |c| * |s.re| := abs_mul _ _
      _ ≤ |c| * 2 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = 2 * |c| := by ring
  have hMle : M ≤ Real.exp (Real.log (M + 1)) := by
    rw [Real.exp_log (by linarith)]; linarith
  calc ‖Fχ χ s‖ = ‖Complex.exp (halfLog N * s)‖ * ‖DirichletCharacter.completedLFunction χ s‖ := by
        unfold Fχ; rw [norm_mul]
    _ ≤ Real.exp (2 * |c|) * Real.exp (Real.log (M + 1)) :=
        mul_le_mul hexp ((hM s h1 h2).trans hMle) (norm_nonneg _) (by positivity)
    _ = Real.exp (2 * |c| + Real.log (M + 1)) := by rw [← Real.exp_add]

/-- **Order-one growth from the right half and the strip, by the symmetry `F(1 − s) = F(s)`.** -/
theorem growth_of_symm {F : ℂ → ℂ} (hsym : ∀ s, F (1 - s) = F s) {CA : ℝ} (hCA : 0 < CA)
    (hA : ∀ s : ℂ, 2 ≤ s.re → ‖F s‖ ≤ Real.exp (CA * ‖s‖ * Real.log ‖s‖)) {K : ℝ} (hK0 : 0 ≤ K)
    (hB : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖F s‖ ≤ Real.exp K) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖F s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * CA + K / (2 * Real.log 2) + 1, by positivity, fun s hs => ?_⟩
  set r := ‖s‖ with hr
  have hrlogr0 : 0 ≤ r * Real.log r := by
    have := two_log_two_le hs; linarith
  have hmono : ∀ C' : ℝ, C' ≤ 4 * CA + K / (2 * Real.log 2) + 1 →
      Real.exp (C' * r * Real.log r) ≤ Real.exp ((4 * CA + K / (2 * Real.log 2) + 1) * r * Real.log r) := by
    intro C' hC'
    apply Real.exp_le_exp.mpr
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC' hrlogr0
  rcases le_or_gt 2 s.re with h2 | h2
  · refine (hA s h2).trans (hmono CA ?_)
    have : 0 ≤ K / (2 * Real.log 2) := by positivity
    linarith
  rcases le_or_gt (-1) s.re with h1 | h1
  · calc ‖F s‖ ≤ Real.exp K := hB s h1 h2.le
      _ ≤ Real.exp (K / (2 * Real.log 2) * r * Real.log r) := Real.exp_le_exp.mpr (const_le_rlogr hK0 hs)
      _ ≤ _ := hmono _ (by have : 0 ≤ CA := hCA.le; linarith)
  · have hre : 2 ≤ (1 - s).re := by simp; linarith
    have hb := hA (1 - s) hre
    rw [hsym] at hb
    set r' := ‖1 - s‖ with hr'
    have hr'2 : 2 ≤ r' := le_trans hre (Complex.re_le_norm _)
    have hr'le : r' ≤ 2 * r := by
      have := norm_sub_le (1:ℂ) s
      simp at this
      rw [hr']
      linarith
    have hlogr' : Real.log r' ≤ 2 * Real.log r := by
      have h1 : Real.log r' ≤ Real.log (2 * r) := Real.log_le_log (by linarith) hr'le
      have h2 : Real.log (2 * r) = Real.log 2 + Real.log r := Real.log_mul (by norm_num) (by linarith)
      have h3 : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hs
      linarith
    have hlogr'0 : 0 ≤ Real.log r' := Real.log_nonneg (by linarith)
    have hkey : CA * r' * Real.log r' ≤ (4 * CA) * r * Real.log r := by
      have : r' * Real.log r' ≤ (2 * r) * (2 * Real.log r) :=
        mul_le_mul hr'le hlogr' hlogr'0 (by linarith)
      nlinarith
    calc ‖F s‖ ≤ Real.exp (CA * r' * Real.log r') := hb
      _ ≤ Real.exp ((4 * CA) * r * Real.log r) := Real.exp_le_exp.mpr hkey
      _ ≤ _ := hmono _ (by have : 0 ≤ K / (2 * Real.log 2) := by positivity
                           linarith)

theorem Fpair_growth (hp : χ.IsPrimitive) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖Fpair χ s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) := by
  obtain ⟨C1, hC1, h1⟩ := Fχ_growth_right_gen hχ
  obtain ⟨C2, hC2, h2⟩ := Fχ_growth_right_gen (inv_ne_one' hχ)
  obtain ⟨K1, hK1, k1⟩ := Fχ_bounded_strip hχ
  obtain ⟨K2, hK2, k2⟩ := Fχ_bounded_strip (inv_ne_one' hχ)
  refine growth_of_symm (Fpair_one_sub hp hχ) (CA := C1 + C2) (by positivity) (fun s hs => ?_)
    (K := K1 + K2) (by positivity) (fun s hs1 hs2 => ?_)
  · unfold Fpair
    rw [norm_mul, add_mul, add_mul, Real.exp_add]
    exact mul_le_mul (h1 s hs) (h2 s hs) (norm_nonneg _) (by positivity)
  · unfold Fpair
    rw [norm_mul, Real.exp_add]
    exact mul_le_mul (k1 s hs1 hs2) (k2 s hs1 hs2) (norm_nonneg _) (by positivity)

/-- The normalised pair `Ξ = F/(2F(0))`. -/
noncomputable def Ξpair (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := Fpair χ s / (2 * Fpair χ 0)

/-- **The pair has the shape of `ξ`.** -/
theorem zeroData_pair (hp : χ.IsPrimitive) (hχ : χ ≠ 1) : ZeroData (Ξpair χ) where
  differentiable := (differentiable_Fpair hχ).div_const _
  zero_eq := by
    unfold Ξpair
    have h := Fpair_zero_ne hp hχ
    field_simp
  one_sub := fun s => by unfold Ξpair; rw [Fpair_one_sub hp hχ]
  strip := fun s hs => by
    have h0 := Fpair_zero_ne hp hχ
    unfold Ξpair at hs
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero h0)] at hs
    exact Fpair_strip hp hχ s hs
  growth := by
    obtain ⟨C, hC, hF⟩ := Fpair_growth hp hχ
    set D : ℝ := ‖2 * Fpair χ 0‖ with hD
    have hD0 : 0 < D := norm_pos_iff.mpr (mul_ne_zero two_ne_zero (Fpair_zero_ne hp hχ))
    set K : ℝ := |Real.log D| with hK
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨C + K / (2 * Real.log 2), by positivity, fun s hs => ?_⟩
    have hb := hF s hs
    have hK' := const_le_rlogr (abs_nonneg (Real.log D)) hs
    calc ‖Ξpair χ s‖ = ‖Fpair χ s‖ / D := by unfold Ξpair; rw [norm_div]
      _ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) / D := div_le_div_of_nonneg_right hb hD0.le
      _ = Real.exp (C * ‖s‖ * Real.log ‖s‖ - Real.log D) := by
          rw [Real.exp_sub, Real.exp_log hD0]
      _ ≤ Real.exp ((C + K / (2 * Real.log 2)) * ‖s‖ * Real.log ‖s‖) := by
          apply Real.exp_le_exp.mpr
          have : -Real.log D ≤ K := by rw [hK]; exact neg_le_abs _
          nlinarith

/-! ## The logarithmic derivative of the pair -/

theorem even_inv (h : χ.Even) : χ⁻¹.Even := by
  unfold DirichletCharacter.Even at *
  rw [← MulChar.star_apply', h, star_one]

theorem odd_inv (h : χ.Odd) : χ⁻¹.Odd := by
  unfold DirichletCharacter.Odd at *
  rw [← MulChar.star_apply', h, star_neg, star_one]

/-- `χ⁻¹` has the gamma factor of `χ`. -/
theorem gammaFactor_inv : χ⁻¹.gammaFactor = χ.gammaFactor := by
  funext s
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def, (even_inv h).gammaFactor_def]
  · rw [h.gammaFactor_def, (odd_inv h).gammaFactor_def]

/-- **`F_χ′/F_χ = ½ log N + Γℝ′/Γℝ(s + a) − Σ Λ(n) χ(n) n^{−s}`** on `Re s > 1`, for any `χ ≠ 1` of parity `a`. -/
theorem logDeriv_Fχ_gen (hχ : χ ≠ 1) {a : ℝ} (ha0 : 0 ≤ a) (hγ : ∀ s : ℂ, χ.gammaFactor s = Gammaℝ (s + a))
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (Fχ χ) s = halfLog N + logDeriv Gammaℝ (s + a) -
      LSeries ((fun n : ℕ => χ (n : ZMod N)) * fun n : ℕ => ((Λ n : ℝ) : ℂ)) s := by
  have hN1 := level_ne_one χ hχ
  have hs0 : 0 < s.re := by linarith
  have hΛne : DirichletCharacter.completedLFunction χ s ≠ 0 := completedL_ne_zero_of_one_le_re hχ hs.le
  have hF : Fχ χ = fun z => Complex.exp (halfLog N * z) * DirichletCharacter.completedLFunction χ z := rfl
  rw [hF, logDeriv_mul (f := fun z => Complex.exp (halfLog N * z))
    (g := DirichletCharacter.completedLFunction χ) s (Complex.exp_ne_zero _) hΛne (by fun_prop)
    ((DirichletCharacter.differentiable_completedLFunction hχ) s),
    RH.FieldWeilLevels.Xi.logDeriv_exp_mul]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGne : ∀ z : ℂ, 0 < z.re → Gammaℝ (z + a) ≠ 0 := fun z hz =>
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have heq : DirichletCharacter.completedLFunction χ =ᶠ[nhds s]
      fun z => Gammaℝ (z + a) * DirichletCharacter.LFunction χ z := by
    filter_upwards [hopen.mem_nhds hs0] with z hz
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN1), hγ z]
    field_simp [hGne z hz]
  rw [logDeriv_eventuallyEq heq]
  have hGdiff : DifferentiableAt ℂ (fun z : ℂ => Gammaℝ (z + a)) s :=
    (RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ (by simp; linarith)).comp s
      (differentiableAt_id.add_const _)
  have hLne : DirichletCharacter.LFunction χ s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
  rw [logDeriv_mul (f := fun z : ℂ => Gammaℝ (z + a)) (g := DirichletCharacter.LFunction χ) s (hGne s hs0) hLne
    hGdiff (DirichletCharacter.differentiableAt_LFunction χ s (Or.inr hχ))]
  have hcomp : logDeriv (fun z : ℂ => Gammaℝ (z + a)) s = logDeriv Gammaℝ (s + a) := by
    have h := logDeriv_comp (f := Gammaℝ) (g := fun z : ℂ => z + a) (x := s)
      (RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ (by simp; linarith))
      (differentiableAt_id.add_const _)
    rw [show (Gammaℝ ∘ fun z : ℂ => z + a) = fun z => Gammaℝ (z + a) from rfl] at h
    rw [h, deriv_add_const, deriv_id'', mul_one]
  rw [hcomp]
  have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLS : DirichletCharacter.LFunction χ =ᶠ[nhds s] LSeries (fun n => χ n) := by
    filter_upwards [hopen1.mem_nhds hs] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  rw [logDeriv_eventuallyEq hLS, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
    logDeriv_apply (LSeries fun n => χ n) s]
  ring

/-- **The comb of the pair**: `Σ Λ(n) χ(n) n^{−s} + Σ Λ(n) χ̄(n) n^{−s} = 2 Σ Λ(n) Re χ(n) n^{−s}`. -/
theorem LSeries_pair {s : ℂ} (hs : 1 < s.re) :
    LSeries ((fun n : ℕ => χ (n : ZMod N)) * fun n : ℕ => ((Λ n : ℝ) : ℂ)) s +
      LSeries ((fun n : ℕ => χ⁻¹ (n : ZMod N)) * fun n : ℕ => ((Λ n : ℝ) : ℂ)) s =
      2 * ∑' n : ℕ, (cχ χ n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold LSeries
  rw [← (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).tsum_add
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ⁻¹ hs), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cχ]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    simp only [Pi.mul_apply]
    rw [← MulChar.star_apply' χ, cχ, Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv]
    have hre : χ (n : ZMod N) + star (χ (n : ZMod N)) = 2 * ((χ (n : ZMod N)).re : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    push_cast
    linear_combination ((Λ n : ℂ) * ((n : ℂ) ^ s)⁻¹) * hre

/-- **The right line of the pair**: on `Re s > 1`, `Ξ′/Ξ = 2 (½ log N + Γℝ′/Γℝ(s + a) − Σ Λ(n) Re χ(n) n^{−s})`. -/
theorem logDeriv_Ξpair (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {a : ℝ} (ha0 : 0 ≤ a)
    (hγ : ∀ s : ℂ, χ.gammaFactor s = Gammaℝ (s + a)) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (Ξpair χ) s = 2 * (archFun a (Real.log N / 2) s - ∑' n : ℕ, (cχ χ n : ℂ) * (n : ℂ) ^ (-s)) := by
  have hγ' : ∀ s : ℂ, χ⁻¹.gammaFactor s = Gammaℝ (s + a) := fun s => by rw [gammaFactor_inv]; exact hγ s
  have hΞ : Ξpair χ = fun z => (2 * Fpair χ 0)⁻¹ * Fpair χ z := by
    funext z; unfold Ξpair; rw [div_eq_inv_mul]
  rw [hΞ, logDeriv_const_mul s _ (inv_ne_zero (mul_ne_zero two_ne_zero (Fpair_zero_ne hp hχ)))]
  have h1 : Fχ χ s ≠ 0 := fun h => completedL_ne_zero_of_one_le_re hχ hs.le ((Fχ_eq_zero_iff _).1 h)
  have h2 : Fχ χ⁻¹ s ≠ 0 := fun h =>
    completedL_ne_zero_of_one_le_re (inv_ne_one' hχ) hs.le ((Fχ_eq_zero_iff _).1 h)
  have hFp : Fpair χ = fun z => Fχ χ z * Fχ χ⁻¹ z := rfl
  rw [hFp, logDeriv_mul (f := Fχ χ) (g := Fχ χ⁻¹) s h1 h2 (differentiable_Fχ_gen hχ s)
    (differentiable_Fχ_gen (inv_ne_one' hχ) s), logDeriv_Fχ_gen hχ ha0 hγ hs,
    logDeriv_Fχ_gen (inv_ne_one' hχ) ha0 hγ' hs]
  have hc := LSeries_pair (χ := χ) hs
  unfold archFun halfLog
  push_cast
  linear_combination -hc

/-! ## The explicit formula with two archimedean factors -/

/-- **The right-line evaluation with the factor `2`**: `driver(1 + ε) = 2 (archLineA − 2π · combC)`. -/
theorem driver_eq_rightLine₂ (Ξ : ℂ → ℂ) {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ Λ n)
    (hsplit : ∀ s : ℂ, 1 < s.re →
      logDeriv Ξ s = 2 * (archFun a κ s - ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-s)))
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) :
    driver Ξ g (1+ε) = 2 * (archLineA a κ g ε - 2 * (Real.pi:ℂ) * ((combC c x g : ℝ) : ℂ)) := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  have hcast : ((1+ε:ℝ):ℂ) = (1+ε:ℂ) := by push_cast; ring
  obtain ⟨h3, h4⟩ := RH.FieldWeilLevels.Formula.driver_pieces_integrable ha κ c hc x hx g hg (1+ε) hσ1
  have hline : ∀ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        * logDeriv Ξ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      = 2 * (zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) * archFun a κ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        - zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I))) := by
    intro τ
    have hre : ((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I).re = 1+ε := by simp
    rw [hsplit _ (by rw [hre]; exact hσ1)]
    ring
  have hdriver : driver Ξ g (1+ε)
      = 2 * ((∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * archFun a κ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I))) := by
    unfold driver
    rw [← MeasureTheory.integral_sub h3 h4, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hline)
  have harch : (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * archFun a κ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) = archLineA a κ g ε := by
    unfold archLineA
    simp only [hcast]
  have hcomb := rightLine_eq_combC c hc (x := x^2) hx2 (autocorr g) hgW ε hε
  simp only [mellinWindow_autocorr_eq, ← hcast] at hcomb
  have hcombval : (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)))
      = 2 * (Real.pi:ℂ) * ((combC c x g : ℝ) : ℂ) := by
    rw [hcomb, comb_tsum_eq_combC c hc x hx g hg ε]
  rw [hdriver, harch, hcombval]

/-- The driver's integrand is integrable on `Re = σ > 1`. -/
theorem driver_integrable₂ (Ξ : ℂ → ℂ) {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ Λ n)
    (hsplit : ∀ s : ℂ, 1 < s.re →
      logDeriv Ξ s = 2 * (archFun a κ s - ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-s)))
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ : ℝ) (hσ : 1 < σ) :
    Integrable (fun τ : ℝ => zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
      * logDeriv Ξ ((σ:ℂ)+(τ:ℂ)*Complex.I)) := by
  obtain ⟨h3, h4⟩ := RH.FieldWeilLevels.Formula.driver_pieces_integrable ha κ c hc x hx g hg σ hσ
  refine ((h3.sub h4).const_mul 2).congr ?_
  filter_upwards with τ
  have hre : ((σ:ℂ)+(τ:ℂ)*Complex.I).re = σ := by simp
  simp only [Pi.sub_apply]
  rw [hsplit _ (by rw [hre]; exact hσ)]
  ring

/-- **The zero-side split**, as in the tree's `driver_split_zeroLine`, with the pair's integrability. -/
theorem driver_split_zeroLine₂ (Ξ : ℂ → ℂ) [ZeroData Ξ] {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, |c n| ≤ Λ n)
    (hsplit : ∀ s : ℂ, 1 < s.re →
      logDeriv Ξ s = 2 * (archFun a κ s - ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-s)))
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) (B : ℂ)
    (hBS4 : ∀ s : ℂ, Ξ s ≠ 0 →
      logDeriv Ξ s = B + ∑' u : XiZeros Ξ,
        ((xiDivisor Ξ u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    driver Ξ g (1+ε)
      = B * lineMass g (1+ε)
        + ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg (1+ε)
  have hAcont := zeroTransform_line_continuous x hx g hg (1+ε)
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hAint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hAcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ C / (1 + τ ^ 2) := le_trans (hC τ) (hquart τ)
      _ = C * (1 + τ ^ 2)⁻¹ := div_eq_mul_inv C _
  have hDint := driver_integrable₂ Ξ ha κ c hc hsplit x hx g hg (1+ε) hσ1
  have hxine : ∀ τ : ℝ, Ξ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) ≠ 0 := by
    intro τ h0
    have h' := xi_strip Ξ _ h0
    have hre : ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re = 1+ε := by simp
    rw [hre] at h'
    linarith [h'.2]
  have hsub : ∀ τ : ℝ,
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv Ξ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        = B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros Ξ, ((xiDivisor Ξ u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val)) := by
    intro τ
    rw [hBS4 _ (hxine τ)]
    ring
  have htsum_int : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        * ∑' u : XiZeros Ξ, ((xiDivisor Ξ u.val : ℂ)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val))) := by
    refine ((hDint.sub (hAint.const_mul B)).congr ?_)
    filter_upwards with τ
    simp only [Pi.sub_apply]
    rw [hsub τ]
    ring
  have hswap := mellinWindow_zero_tsum_swap Ξ (x^2) hx2 (autocorr g) hgW (1+ε) hσ1
  simp only [mellinWindow_autocorr_eq] at hswap
  calc driver Ξ g (1+ε)
      = ∫ τ : ℝ, (B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros Ξ, ((xiDivisor Ξ u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val))) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsub)
    _ = (∫ τ : ℝ, B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros Ξ, ((xiDivisor Ξ u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val)) :=
        MeasureTheory.integral_add (hAint.const_mul B) htsum_int
    _ = B * lineMass g (1+ε)
        + ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val := by
        rw [MeasureTheory.integral_const_mul, hswap]
        rfl

/-- **The explicit formula with two archimedean factors.** If `Ξ′/Ξ = 2 (archFun a κ − Σ c(n) n^{−s})` on `Re s > 1`
with `|c| ≤ Λ`, then on every window `2 · weilFormL a κ c x g = Σ_ρ m_ρ Re Z_g(ρ)` over the zeros of `Ξ`. -/
theorem explicit_formula₂ (Ξ : ℂ → ℂ) [ZeroData Ξ] {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, |c n| ≤ Λ n)
    (hsplit : ∀ s : ℂ, 1 < s.re →
      logDeriv Ξ s = 2 * (archFun a κ s - ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-s)))
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    2 * weilFormL a κ c x g = ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hA := driver_eq_rightLine₂ Ξ ha κ c hc hsplit x hx g hg 1 one_pos
  obtain ⟨B, hBS4⟩ := logDeriv_xi_eq_add_tsum Ξ
  have hB : driver Ξ g (1+1)
      = (Real.pi:ℂ) * ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * zeroTransform g ρ.val := by
    rw [driver_split_zeroLine₂ Ξ ha κ c hc hsplit x hx g hg 1 one_pos B hBS4]
    exact zeroLine_collapse Ξ x hx g hg 1 one_pos B hBS4
  have harch := archLineA_eq ha κ x hx g hg 1 one_pos
  have key : (Real.pi:ℂ) * ((2 * weilFormL a κ c x g : ℝ):ℂ)
      = (Real.pi:ℂ) * ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * zeroTransform g ρ.val := by
    have hw : ((weilFormL a κ c x g : ℝ):ℂ)
        = (1 / (Real.pi:ℂ)) * ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
            * (2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re) : ℝ):ℂ)
          - 2 * ((combC c x g : ℝ):ℂ) := by
      unfold weilFormL
      push_cast
      ring
    rw [← hB, hA, harch]
    set A : ℂ := ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
            * (2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re) : ℝ) : ℂ) with hAdef
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hw]
    have h1 : (Real.pi:ℂ) * (1 / (Real.pi:ℂ)) = 1 := mul_one_div_cancel hπ
    linear_combination (2 * A) * h1
  have hval := mul_left_cancel₀ hπ key
  have hre := congrArg Complex.re hval
  rw [Complex.ofReal_re, Complex.re_tsum (zeroSum_summable_complex Ξ x hx g hg)] at hre
  rw [hre]
  apply tsum_congr
  intro ρ
  rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]

/-! ## The trace formula on the χ- and χ̄-blocks -/

section Blocks

open RH.OpenAIERH.Join (Kc)
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

theorem cχ_bound (n : ℕ) : |cχ χ n| ≤ Λ n := by
  unfold cχ
  rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have h1 : |(χ n).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have h0 := @ArithmeticFunction.vonMangoldt_nonneg n
  nlinarith [abs_nonneg (χ n).re]

/-- `F_χ = e^{(½ log N) s} γ_χ(s) L(χ, s)` near any `s` with `Re s > 0`, the first two factors analytic and nonzero. -/
theorem analyticOrderAt_Fχ (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    analyticOrderAt (Fχ χ) s = analyticOrderAt (DirichletCharacter.LFunction χ) s := by
  set u : ℂ → ℂ := fun t => Complex.exp (halfLog N * t) * DirichletCharacter.gammaFactor χ t with hu
  have hU : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hloc : Fχ χ =ᶠ[𝓝 s] u * DirichletCharacter.LFunction χ := by
    filter_upwards [hU.mem_nhds hs] with t ht
    have hγ := RH.SyntheticRR.DirichletF.gammaFactor_ne_zero χ (s := t) ht
    have h3 : DirichletCharacter.completedLFunction χ t =
        DirichletCharacter.gammaFactor χ t * DirichletCharacter.LFunction χ t := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ t (.inr (level_ne_one χ hχ))]
      field_simp
    rw [Pi.mul_apply, Fχ, h3]
    simp only [hu]
    ring
  have huan : AnalyticAt ℂ u s := by
    refine DifferentiableOn.analyticAt (fun t ht => ?_) (hU.mem_nhds hs)
    exact (((differentiableAt_id.const_mul _).cexp).mul
      (RH.SyntheticRR.ArtinLegs.differentiableAt_gammaFactor ht)).differentiableWithinAt
  have hune : u s ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (RH.SyntheticRR.DirichletF.gammaFactor_ne_zero χ hs)
  have hLan : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  rw [analyticOrderAt_congr hloc, analyticOrderAt_mul huan hLan, huan.analyticOrderAt_eq_zero.mpr hune, zero_add]

/-- **The order of the pair is the sum of the orders of `L(χ, ·)` and `L(χ̄, ·)`** on `Re s > 0`. -/
theorem analyticOrderAt_Ξpair (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    analyticOrderAt (Ξpair χ) s = analyticOrderAt (DirichletCharacter.LFunction χ) s +
      analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) s := by
  set k : ℂ := (2 * Fpair χ 0)⁻¹
  have hk : k ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero (Fpair_zero_ne hp hχ))
  have hΞ : Ξpair χ = (fun _ => k) * (Fχ χ * Fχ χ⁻¹) := by
    funext z; simp only [Pi.mul_apply, Ξpair, Fpair, k]; rw [div_eq_inv_mul]
  have hkan : AnalyticAt ℂ (fun _ : ℂ => k) s := analyticAt_const
  have h1 : AnalyticAt ℂ (Fχ χ) s := (differentiable_Fχ_gen hχ).analyticAt s
  have h2 : AnalyticAt ℂ (Fχ χ⁻¹) s := (differentiable_Fχ_gen (inv_ne_one' hχ)).analyticAt s
  rw [hΞ, analyticOrderAt_mul hkan (h1.mul h2), hkan.analyticOrderAt_eq_zero.mpr hk, zero_add,
    analyticOrderAt_mul h1 h2, analyticOrderAt_Fχ hχ hs, analyticOrderAt_Fχ (inv_ne_one' hχ) hs]

/-- **The divisor of the pair is OpenAI's multiplicity at `χ` plus that at `χ̄`**, in the strip. -/
theorem xiDivisor_pair (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {w : Weights} (hF : Spectral.Formula w (Kc N)) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    letI := zeroData_pair hp hχ
    xiDivisor (Ξpair χ) s = (Spectral.mult (ArtinBridge.chiChar N χ) s : ℤ) +
      (Spectral.mult (ArtinBridge.chiChar N χ⁻¹) s : ℤ) := by
  letI := zeroData_pair hp hχ
  have han : AnalyticAt ℂ (Ξpair χ) s := (xi_differentiable (Ξpair χ)).analyticAt s
  have hmero : MeromorphicOn (Ξpair χ) (Set.univ : Set ℂ) :=
    fun t _ => ((xi_differentiable (Ξpair χ)).analyticAt t).meromorphicAt
  have hord : analyticOrderAt (Ξpair χ) s = ((Spectral.mult (ArtinBridge.chiChar N χ) s +
      Spectral.mult (ArtinBridge.chiChar N χ⁻¹) s : ℕ) : ℕ∞) := by
    rw [analyticOrderAt_Ξpair hp hχ hs0, ← ArtinBridge.order_galRep N χ hχ hs0 hs1,
      ← ArtinBridge.order_galRep N χ⁻¹ (inv_ne_one' hχ) hs0 hs1, ArtinBridge.mult_chiChar N χ hF,
      ArtinBridge.mult_chiChar N χ⁻¹ hF]
    push_cast
    rfl
  rw [xiDivisor, MeromorphicOn.divisor_apply hmero (Set.mem_univ s), han.meromorphicOrderAt_eq, hord]
  push_cast
  rfl

theorem Ξpair_eq_zero_iff (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Ξpair χ s = 0 ↔ DirichletCharacter.LFunction χ s = 0 ∨ DirichletCharacter.LFunction χ⁻¹ s = 0 := by
  have hγ := RH.SyntheticRR.DirichletF.gammaFactor_ne_zero χ hs
  have hγ' := RH.SyntheticRR.DirichletF.gammaFactor_ne_zero χ⁻¹ hs
  unfold Ξpair
  rw [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero (Fpair_zero_ne hp hχ)), Fpair_eq_zero_iff,
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inr (level_ne_one χ hχ)),
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (.inr (level_ne_one χ hχ)),
    div_eq_zero_iff, div_eq_zero_iff, or_iff_left hγ, or_iff_left hγ']

/-- The zeros of the pair at which `L(ψ, s)` vanishes are the zeros of `L(ψ, s)` in the strip, `ψ = χ` or `χ⁻¹`. -/
noncomputable def pairZerosEquiv (hp : χ.IsPrimitive) (hχ : χ ≠ 1) (ψ : DirichletCharacter ℂ N)
    (hψ : ψ = χ ∨ ψ = χ⁻¹) :
    letI := zeroData_pair hp hχ
    {ρ : XiZeros (Ξpair χ) // DirichletCharacter.LFunction ψ ρ.val = 0} ≃
      RH.SyntheticRR.DirichletF.zerosChi ψ := by
  letI := zeroData_pair hp hχ
  exact
  { toFun := fun ρ => ⟨ρ.1.1, ρ.2, xi_strip (Ξpair χ) _ ρ.1.2⟩
    invFun := fun s => ⟨⟨s.1, (Ξpair_eq_zero_iff hp hχ s.2.2.1).mpr (by
        rcases hψ with rfl | rfl
        · exact Or.inl s.2.1
        · exact Or.inr s.2.1)⟩, s.2.1⟩
    left_inv := fun ρ => rfl
    right_inv := fun s => rfl }

/-- The `ψ`-part of the pair's zero sum is the sum over the `ψ`-block of OpenAI's Artin operator. -/
theorem pair_part_eq_block (hp : χ.IsPrimitive) (hχ : χ ≠ 1) (ψ : DirichletCharacter ℂ N) (hψ : ψ = χ ∨ ψ = χ⁻¹)
    {w : Weights} (hF : Spectral.Formula w (Kc N)) (M : ∀ φ : Spectral.Character (Kc N), Spectral.Model φ)
    (g : ℝ → ℝ) :
    letI := zeroData_pair hp hχ
    ∑' ρ : XiZeros (Ξpair χ), (Spectral.mult (ArtinBridge.chiChar N ψ) ρ.val : ℝ) * (zeroTransform g ρ.val).re =
      ∑' y : ArtinBridge.chiBlock N ψ M,
        (Spectral.mult (ArtinBridge.chiChar N ψ) (Spectral.critical (artinOrd M y.1)) : ℝ) *
          (zeroTransform g (Spectral.critical (artinOrd M y.1))).re := by
  letI := zeroData_pair hp hχ
  have hψ1 : ψ ≠ 1 := by rcases hψ with rfl | rfl; exacts [hχ, inv_ne_one' hχ]
  -- off the zeros of `L(ψ, s)` the term vanishes
  have hsupp : Function.support (fun ρ : XiZeros (Ξpair χ) =>
      (Spectral.mult (ArtinBridge.chiChar N ψ) ρ.val : ℝ) * (zeroTransform g ρ.val).re) ⊆
      {ρ | DirichletCharacter.LFunction ψ ρ.val = 0} := by
    intro ρ hρ
    by_contra hL
    apply hρ
    obtain ⟨h0, h1⟩ := xi_strip (Ξpair χ) _ ρ.2
    have hm : Spectral.mult (ArtinBridge.chiChar N ψ) ρ.val = 0 := by
      have h := ArtinBridge.order_galRep N ψ hψ1 h0 h1
      rw [← ArtinBridge.mult_chiChar N ψ hF,
        ((DirichletCharacter.differentiable_LFunction hψ1).analyticAt _).analyticOrderAt_eq_zero.mpr hL] at h
      exact_mod_cast h
    simp [hm]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  obtain ⟨e, he⟩ := ArtinBridge.chiBlock_equiv N ψ hF hψ1 M
  let E : {ρ : XiZeros (Ξpair χ) // DirichletCharacter.LFunction ψ ρ.val = 0} ≃ ArtinBridge.chiBlock N ψ M :=
    (pairZerosEquiv hp hχ ψ hψ).trans e.symm
  let E' : (↑{ρ : XiZeros (Ξpair χ) | DirichletCharacter.LFunction ψ ρ.val = 0}) ≃ ArtinBridge.chiBlock N ψ M := E
  refine (E'.symm.tsum_eq _).symm.trans (tsum_congr fun y => ?_)
  have hval : (E'.symm y).1.1 = Spectral.critical (artinOrd M y.1) := by
    show (e y).1 = _
    rw [RH.SyntheticRR.DirichletF.zerosChi_line ψ (e y), he y]
    simp only [Spectral.critical]
    ring
  rw [hval]

/-- **The trace formula on the χ- and χ̄-blocks, for every primitive `χ ≠ 1`.** On every window `g` at every level
`x > 1`: twice the Weil form with comb `Λ(n) Re χ(n)` and two archimedean factors of parity `a` is the sum over the χ-block
plus the sum over the χ̄-block of OpenAI's Artin operator of `ℚ(ζ_N)`, each index weighted by OpenAI's multiplicity times
`Re Z_g` at its ordinate. -/
theorem weilFormL_eq_chiBlocks (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {a : ℝ} (ha0 : 0 ≤ a)
    (hγ : ∀ s : ℂ, χ.gammaFactor s = Gammaℝ (s + a))
    (M : ∀ φ : Spectral.Character (Kc N), Spectral.Model φ) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    2 * weilFormL a (Real.log N / 2) (cχ χ) x g =
      (∑' y : ArtinBridge.chiBlock N χ M,
        (Spectral.mult (ArtinBridge.chiChar N χ) (Spectral.critical (artinOrd M y.1)) : ℝ) *
          (zeroTransform g (Spectral.critical (artinOrd M y.1))).re) +
      ∑' y : ArtinBridge.chiBlock N χ⁻¹ M,
        (Spectral.mult (ArtinBridge.chiChar N χ⁻¹) (Spectral.critical (artinOrd M y.1)) : ℝ) *
          (zeroTransform g (Spectral.critical (artinOrd M y.1))).re := by
  letI := zeroData_pair hp hχ
  obtain ⟨wt, A, hA⟩ := OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.result
  have hF := hA.energy (Kc N)
  rw [explicit_formula₂ (Ξpair χ) ha0 (Real.log N / 2) (cχ χ) cχ_bound
    (fun s hs => logDeriv_Ξpair hp hχ ha0 hγ hs) x hx g hg,
    ← pair_part_eq_block hp hχ χ (Or.inl rfl) hF M g, ← pair_part_eq_block hp hχ χ⁻¹ (Or.inr rfl) hF M g]
  -- split the zero sum: every term is nonnegative, the zeros being on the line
  have hline : ∀ ρ : XiZeros (Ξpair χ), ρ.val.re = 1 / 2 := by
    intro ρ
    obtain ⟨h0, h1⟩ := xi_strip (Ξpair χ) _ ρ.2
    rcases (Ξpair_eq_zero_iff hp hχ h0).mp ρ.2 with hL | hL
    · exact RH.AlpogePortTargets.dirichletCriticalLine N χ _ h0 h1 hL
    · exact RH.AlpogePortTargets.dirichletCriticalLine N χ⁻¹ _ h0 h1 hL
  have hZ : ∀ ρ : XiZeros (Ξpair χ), 0 ≤ (zeroTransform g ρ.val).re := fun ρ =>
    zeroTransform_re_nonneg_of_line hg (hline ρ)
  have hdiv : ∀ ρ : XiZeros (Ξpair χ), (xiDivisor (Ξpair χ) ρ.val : ℝ) =
      (Spectral.mult (ArtinBridge.chiChar N χ) ρ.val : ℝ) + (Spectral.mult (ArtinBridge.chiChar N χ⁻¹) ρ.val : ℝ) := by
    intro ρ
    obtain ⟨h0, h1⟩ := xi_strip (Ξpair χ) _ ρ.2
    rw [xiDivisor_pair hp hχ hF h0 h1]
    push_cast
    ring
  have htot := zeroSum_summable (Ξpair χ) x hx g hg
  simp_rw [hdiv] at htot
  have hs1 : Summable (fun ρ : XiZeros (Ξpair χ) =>
      (Spectral.mult (ArtinBridge.chiChar N χ) ρ.val : ℝ) * (zeroTransform g ρ.val).re) :=
    htot.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) (hZ ρ))
      (fun ρ => mul_le_mul_of_nonneg_right (by simp) (hZ ρ))
  have hs2 : Summable (fun ρ : XiZeros (Ξpair χ) =>
      (Spectral.mult (ArtinBridge.chiChar N χ⁻¹) ρ.val : ℝ) * (zeroTransform g ρ.val).re) :=
    htot.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) (hZ ρ))
      (fun ρ => mul_le_mul_of_nonneg_right (by simp) (hZ ρ))
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun ρ => ?_
  rw [hdiv ρ]
  ring

end Blocks

end RH.SyntheticRR.ArtinPair
