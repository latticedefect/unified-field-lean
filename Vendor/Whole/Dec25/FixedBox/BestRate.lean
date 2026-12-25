import Vendor.Whole.Dec24.FlatConnections.FlatConnections
import Vendor.Whole.Dec25.FixedBox.OneStepSmall
import Vendor.Whole.Dec25.WeakCoupling.MoveRate

/-!
# What `MoveRateAbove` asks, as one inequality on the rates of the blocked weights

* `ratio_same`, `bestRatio_attained`, **`hasRatio_iff`**: a symmetric operator with some ratio below `1` has a least ratio `bestRatio T`, it is
  attained, and `HasRatio T r ↔ bestRatio T ≤ r` for `r ≥ 0`.
* **`exists_spin`**: a weight that is not constant has a nonzero coefficient at some spin `n/2`, `n ≥ 1` (the characters separate class weights from
  constants). So every blocked weight `mkIter i (wilson 2 β)`, `β > 0`, has one (`spin_iter`).
* `volRate ω L = -log (bestRatio (transferW ω L))`, the rate on the side `L`; **`hasRatio_exp_iff`**: `HasRatio (transferW ω L) e^{-δ} ↔ δ ≤ volRate ω L`.
* **`moveRateAt_iff_rate`**: the clause for all `δ > 0` is the clause at the best ratio: `f · volRate (mkStep ω) m ≤ 2 · volRate ω (2m)`.
* **`moveRateAbove_iff_rates`**: so `MoveRateAbove β₀` is that inequality along the flow, with factors `f j` shared by all couplings with `j` steps
  left and with products bounded below.
* **`floor_of_moveRate`**: it bounds the rate of every weight `k` steps before the entry by `κ 2^{-k}` times the rate at the entry.

`MoveRateAbove` is not proved here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

/-! ## The best ratio of an operator -/

section best

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {T : H →L[ℝ] H}

/-- The least ratio. -/
def bestRatio (T : H →L[ℝ] H) : ℝ := sInf {r | 0 ≤ r ∧ HasRatio T r}

/-- Any ratio is a ratio with the top eigenvector one already has. -/
theorem ratio_same (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {l₀ r₀ : ℝ} {Ω₀ : H} (hl₀ : 0 < l₀) (hr₀ : r₀ < 1) (hΩ₀ : ‖Ω₀‖ = 1)
    (hT₀ : T Ω₀ = l₀ • Ω₀) (hf₀ : ∀ f, inner ℝ Ω₀ f = 0 → ‖T f‖ ≤ r₀ * l₀ * ‖f‖) {r : ℝ} (h : HasRatio T r) (f : H)
    (hf : inner ℝ Ω₀ f = 0) : ‖T f‖ ≤ r * l₀ * ‖f‖ := by
  rcases le_or_gt 1 r with hr | hr
  · refine (hf₀ f hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl₀.le) (norm_nonneg f))
  · obtain ⟨l, Ω, hl, hΩ, hT, hfr⟩ := h
    have e : l₀ = l := by
      have h1 := norm_le_of_ratio hs hl hr.le hΩ hT hfr Ω₀
      have h2 := norm_le_of_ratio hs hl₀ hr₀.le hΩ₀ hT₀ hf₀ Ω
      rw [hT₀, norm_smul, hΩ₀, Real.norm_eq_abs, abs_of_pos hl₀] at h1
      rw [hT, norm_smul, hΩ, Real.norm_eq_abs, abs_of_pos hl] at h2
      linarith
    subst e
    set a := inner ℝ Ω Ω₀ with ha
    set g := Ω₀ - a • Ω with hg
    have hg0 : inner ℝ Ω g = 0 := by
      rw [hg, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ, ← ha]; ring
    have hTg : T g = l₀ • g := by rw [hg, map_sub, map_smul, hT₀, hT, smul_sub, smul_comm]
    have h3 := hfr g hg0
    rw [hTg, norm_smul, Real.norm_eq_abs, abs_of_pos hl₀] at h3
    have h4 : ‖g‖ = 0 := by
      have h5 : 0 < l₀ * (1 - r) := mul_pos hl₀ (by linarith)
      nlinarith [norm_nonneg g]
    have h6 : Ω₀ = a • Ω := sub_eq_zero.1 (norm_eq_zero.1 h4)
    have ha0 : a ≠ 0 := fun h0 => by
      rw [h6, h0, zero_smul, norm_zero] at hΩ₀
      exact zero_ne_one hΩ₀
    refine hfr f ?_
    rw [h6, inner_smul_left] at hf
    simpa [ha0] using hf

/-- **The least ratio is attained.** -/
theorem bestRatio_attained (hs : (T : H →ₗ[ℝ] H).IsSymmetric) (hap : ∃ r₀, 0 ≤ r₀ ∧ r₀ < 1 ∧ HasRatio T r₀) : HasRatio T (bestRatio T) := by
  obtain ⟨r₀, h0, hr₀, h⟩ := hap
  have hne : {r | 0 ≤ r ∧ HasRatio T r}.Nonempty := ⟨r₀, h0, h⟩
  obtain ⟨l₀, Ω₀, hl₀, hΩ₀, hT₀, hf₀⟩ := h
  refine ⟨l₀, Ω₀, hl₀, hΩ₀, hT₀, fun f hf => ?_⟩
  rcases (norm_nonneg f).eq_or_lt with hn | hn
  · have : f = 0 := norm_eq_zero.1 hn.symm
    simp [this]
  · have h1 : 0 < l₀ * ‖f‖ := mul_pos hl₀ hn
    have h2 : ‖T f‖ / (l₀ * ‖f‖) ≤ bestRatio T := le_csInf hne fun r hr => by
      rw [div_le_iff₀ h1, ← mul_assoc]
      exact ratio_same hs hl₀ hr₀ hΩ₀ hT₀ hf₀ hr.2 f hf
    rw [div_le_iff₀ h1, ← mul_assoc] at h2
    exact h2

theorem bestRatio_nonneg (T : H →L[ℝ] H) : 0 ≤ bestRatio T := Real.sInf_nonneg fun _ h => h.1

/-- **The ratios are exactly the numbers from the least one on.** -/
theorem hasRatio_iff (hs : (T : H →ₗ[ℝ] H).IsSymmetric) (hap : ∃ r₀, 0 ≤ r₀ ∧ r₀ < 1 ∧ HasRatio T r₀) {r : ℝ} (hr : 0 ≤ r) :
    HasRatio T r ↔ bestRatio T ≤ r :=
  ⟨fun h => csInf_le (s := {r | 0 ≤ r ∧ HasRatio T r}) ⟨0, fun _ h => h.1⟩ ⟨hr, h⟩, fun h => (bestRatio_attained hs hap).mono h⟩

theorem bestRatio_lt_one (hap : ∃ r₀, 0 ≤ r₀ ∧ r₀ < 1 ∧ HasRatio T r₀) : bestRatio T < 1 := by
  obtain ⟨r₀, h0, hr₀, h⟩ := hap
  exact (csInf_le (s := {r | 0 ≤ r ∧ HasRatio T r}) ⟨0, fun _ h => h.1⟩ ⟨h0, h⟩).trans_lt hr₀

end best

/-! ## A weight that is not constant has a nonzero coefficient -/

section spin

/-- The weight has a nonzero coefficient at some spin `n/2`, `n ≥ 1`. -/
def HasSpin (ω : PlaqWeight 2) : Prop := ∃ n : ℕ, 1 ≤ n ∧ cf ω.w n ≠ 0

variable {φ : SUN 2 → ℝ} (hφ : Continuous φ) (hc : ∀ g U, φ (g * U * g⁻¹) = φ U) (h0 : ∀ n : ℕ, ∫ Z, φ Z * chiK n Z ∂sunHaar 2 = 0)

include hφ hc h0

theorem int_pow_char (y : SUN 2) (k : ℕ) : ∀ n : ℕ, ∫ Z, φ Z * (halfReTr (Z * y) ^ k * chiK n (Z * y)) ∂sunHaar 2 = 0 := by
  have hh : Continuous fun Z : SUN 2 => halfReTr (Z * y) := RH.SpectralWeight.cont_x y
  have hx : ∀ n, Continuous fun Z : SUN 2 => chiK n (Z * y) := fun n => (continuous_chiK n).comp (by fun_prop)
  induction k with
  | zero =>
    intro n
    simp only [pow_zero, one_mul]
    rw [conv_chiK hφ hc, h0]; simp
  | succ k ih =>
    intro n
    cases n with
    | zero =>
      have e : ∀ Z, φ Z * (halfReTr (Z * y) ^ (k + 1) * chiK 0 (Z * y)) = 1 / 2 * (φ Z * (halfReTr (Z * y) ^ k * chiK 1 (Z * y))) := fun Z => by
        rw [chiK_zero, halfReTr_eq_chi]; ring
      simp only [e]
      rw [integral_const_mul, ih 1, mul_zero]
    | succ n =>
      have e : ∀ Z, φ Z * (halfReTr (Z * y) ^ (k + 1) * chiK (n + 1) (Z * y)) =
          1 / 2 * (φ Z * (halfReTr (Z * y) ^ k * chiK (n + 2) (Z * y))) + 1 / 2 * (φ Z * (halfReTr (Z * y) ^ k * chiK n (Z * y))) := fun Z => by
        have := two_halfReTr_mul_chiK n (Z * y)
        rw [pow_succ]
        linear_combination (φ Z * halfReTr (Z * y) ^ k / 2) * this
      simp only [e]
      rw [integral_add, integral_const_mul, integral_const_mul, ih, ih]
      · ring
      · exact int_c (continuous_const.mul (hφ.mul ((hh.pow k).mul (hx _))))
      · exact int_c (continuous_const.mul (hφ.mul ((hh.pow k).mul (hx _))))

theorem int_poly (y : SUN 2) (p : Polynomial ℝ) : ∫ Z, φ Z * p.eval (halfReTr (Z * y)) ∂sunHaar 2 = 0 := by
  have hh : Continuous fun Z : SUN 2 => halfReTr (Z * y) := RH.SpectralWeight.cont_x y
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, mul_add]
    refine (integral_add (f := fun Z => φ Z * p.eval (halfReTr (Z * y))) (g := fun Z => φ Z * q.eval (halfReTr (Z * y)))
      (int_c (hφ.mul (p.continuous.comp hh))) (int_c (hφ.mul (q.continuous.comp hh)))).trans ?_
    rw [hp, hq, add_zero]
  | monomial n a =>
    have h := int_pow_char hφ hc h0 y n 0
    have e : ∀ Z, φ Z * (Polynomial.monomial n a).eval (halfReTr (Z * y)) = a * (φ Z * (halfReTr (Z * y) ^ n * chiK 0 (Z * y))) := fun Z => by
      rw [Polynomial.eval_monomial, chiK_zero]; ring
    simp only [e]
    rw [integral_const_mul, h, mul_zero]

/-- **A continuous class function orthogonal to every character is not positive anywhere.** -/
theorem nonpos_of_orth (x : SUN 2) : φ x ≤ 0 := by
  by_contra hx
  push Not at hx
  set y := x⁻¹ with hy
  have hh : Continuous fun Z : SUN 2 => halfReTr (Z * y) := RH.SpectralWeight.cont_x y
  -- where `φ ≤ 0` the trace of `Z x⁻¹` stays below one
  have hcl : IsCompact {Z : SUN 2 | φ Z ≤ 0} := (isClosed_le hφ continuous_const).isCompact
  obtain ⟨t, ht1, ht⟩ : ∃ t < (1 : ℝ), ∀ Z, φ Z ≤ 0 → halfReTr (Z * y) ≤ t := by
    rcases Set.eq_empty_or_nonempty {Z : SUN 2 | φ Z ≤ 0} with he | hne
    · exact ⟨0, by norm_num, fun Z hZ => absurd (show Z ∈ {Z : SUN 2 | φ Z ≤ 0} from hZ) (by rw [he]; simp)⟩
    · obtain ⟨Z₀, hZ₀, hm⟩ := hcl.exists_isMaxOn hne hh.continuousOn
      refine ⟨halfReTr (Z₀ * y), RH.FlatConnections.halfReTr_lt_one fun h1 => ?_, fun Z hZ => hm hZ⟩
      have : Z₀ = x := by rw [hy] at h1; exact mul_inv_eq_one.1 h1
      exact absurd hZ₀ (by rw [this]; exact not_le.2 hx)
  set F : ℝ → ℝ := fun s => max (s - t) 0 with hF
  have hFc : Continuous F := by fun_prop
  have hpos : 0 < ∫ Z, φ Z * F (halfReTr (Z * y)) ∂sunHaar 2 := by
    refine (hφ.mul (hFc.comp hh)).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun Z => ?_) (x := x) ?_
    · rcases le_or_gt (φ Z) 0 with h | h
      · have : F (halfReTr (Z * y)) = 0 := max_eq_right (by linarith [ht Z h])
        show 0 ≤ φ Z * F (halfReTr (Z * y))
        rw [this, mul_zero]
      · exact mul_nonneg h.le (le_max_right _ _)
    · have h1 : halfReTr (x * y) = 1 := by rw [hy, mul_inv_cancel]; simp [YMCentre.Compactified.halfReTr]
      show φ x * F (halfReTr (x * y)) ≠ 0
      rw [h1]
      exact (mul_pos hx (lt_max_of_lt_left (by linarith))).ne'
  obtain ⟨B, hB⟩ : ∃ B, ∀ Z, |φ Z| ≤ B := by
    obtain ⟨Z₀, -, hm⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := SUN 2)) hφ.abs.continuousOn
    exact ⟨|φ Z₀|, fun Z => hm (Set.mem_univ Z)⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  set I := ∫ Z, φ Z * F (halfReTr (Z * y)) ∂sunHaar 2 with hI
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 F hFc.continuousOn (I / (2 * (B + 1))) (by positivity)
  have h2 : I = ∫ Z, φ Z * (F (halfReTr (Z * y)) - p.eval (halfReTr (Z * y))) ∂sunHaar 2 := by
    have e : ∀ Z, φ Z * (F (halfReTr (Z * y)) - p.eval (halfReTr (Z * y))) =
        φ Z * F (halfReTr (Z * y)) - φ Z * p.eval (halfReTr (Z * y)) := fun Z => by ring
    simp only [e]
    refine Eq.symm ((integral_sub (f := fun Z => φ Z * F (halfReTr (Z * y))) (g := fun Z => φ Z * p.eval (halfReTr (Z * y)))
      (int_c (hφ.mul (hFc.comp hh))) (int_c (hφ.mul (p.continuous.comp hh)))).trans ?_)
    rw [int_poly hφ hc h0 y p, sub_zero]
  have h3 : |I| ≤ B * (I / (2 * (B + 1))) := by
    rw [h2]
    refine (abs_integral_le_integral_abs).trans ?_
    calc _ ≤ ∫ _Z : SUN 2, B * (I / (2 * (B + 1))) ∂sunHaar 2 := by
          refine integral_mono (int_c (hφ.mul ((hFc.comp hh).sub (p.continuous.comp hh))).abs) (integrable_const _) fun Z => ?_
          show |φ Z * (F (halfReTr (Z * y)) - p.eval (halfReTr (Z * y)))| ≤ _
          rw [abs_mul]
          refine mul_le_mul (hB Z) ?_ (abs_nonneg _) hB0
          rw [abs_sub_comm]
          exact (hp _ (abs_le.1 (abs_halfReTr_le _))).le
      _ = _ := by rw [integral_const, probReal_univ, one_smul, ← h2]
  rw [abs_of_pos hpos] at h3
  have h4 : B * (I / (2 * (B + 1))) ≤ I / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end spin

/-- **A weight that is not constant has a nonzero coefficient at some spin `n/2`, `n ≥ 1`.** -/
theorem exists_spin {ω : PlaqWeight 2} (h : ¬ ∀ x y, ω.w x = ω.w y) : HasSpin ω := by
  by_contra hcon
  refine h ?_
  have hz : ∀ n : ℕ, 1 ≤ n → ∫ Z, ω.w Z * chiK n Z ∂sunHaar 2 = 0 := fun n hn => by
    by_contra h1
    exact hcon ⟨n, hn, div_ne_zero h1 (by positivity)⟩
  set a := ∫ Z, ω.w Z ∂sunHaar 2 with ha
  have hφ : Continuous fun Z => ω.w Z - a := ω.cont.sub continuous_const
  have horth : ∀ n : ℕ, ∫ Z, (ω.w Z - a) * chiK n Z ∂sunHaar 2 = 0 := fun n => by
    have e : ∀ Z, (ω.w Z - a) * chiK n Z = ω.w Z * chiK n Z - a * (chiK n Z * chiK 0 Z) := fun Z => by rw [chiK_zero]; ring
    simp only [e]
    refine (integral_sub (f := fun Z => ω.w Z * chiK n Z) (g := fun Z => a * (chiK n Z * chiK 0 Z)) (int_c (ω.cont.mul (continuous_chiK n)))
      (int_c (continuous_const.mul ((continuous_chiK n).mul (continuous_chiK 0))))).trans ?_
    rw [integral_const_mul, char_orthonormal openSU2CharacterStatements]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [chiK_zero, ha]
    · rw [hz n hn, if_neg (by omega)]; ring
  have h1 : ∀ x, ω.w x - a ≤ 0 := nonpos_of_orth hφ (fun g U => by rw [ω.conj]) horth
  have h2 : ∀ x, -(ω.w x - a) ≤ 0 := nonpos_of_orth (φ := fun Z => -(ω.w Z - a)) hφ.neg (fun g U => by rw [ω.conj]) fun n => by
    simp only [neg_mul, integral_neg, horth n, neg_zero]
  intro x y
  linarith [h1 x, h2 x, h1 y, h2 y]

/-- Every blocked weight has a nonzero coefficient. -/
theorem spin_iter {β : ℝ} (hβ : 0 < β) (i : ℕ) : HasSpin (mkIter i (wilson 2 hβ.le)) := exists_spin (mkIter_not_const hβ i)

/-! ## The rate on one side -/

local instance factTwo : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

theorem transferW_symm (ω : PlaqWeight 2) (L : ℕ) [NeZero L] :
    ((transferW ω L : L2 (sliceHaar 2 L) →L[ℝ] L2 (sliceHaar 2 L)) : L2 (sliceHaar 2 L) →ₗ[ℝ] L2 (sliceHaar 2 L)).IsSymmetric :=
  kerOp_symm (RH.TransferOperator.sliceHaar 2 L) (kernelW_symm (L := L) ω)

theorem transferW_some (ω : PlaqWeight 2) (L : ℕ) [NeZero L] : ∃ r₀, 0 ≤ r₀ ∧ r₀ < 1 ∧ HasRatio (transferW ω L) r₀ := by
  obtain ⟨c, hc, hKc⟩ := kernelW_ge ω L
  exact exists_hasRatio_symm (RH.TransferOperator.sliceHaar 2 L) (kernelW_symm ω) hc hKc

/-- **The rate on the side `L`**: minus the logarithm of the best ratio of the transfer operator (`0` for `L = 0`). -/
def volRate (ω : PlaqWeight 2) (L : ℕ) : ℝ :=
  if h : L = 0 then 0 else haveI : NeZero L := ⟨h⟩; -Real.log (bestRatio (transferW ω L))

theorem volRate_eq (ω : PlaqWeight 2) (L : ℕ) [NeZero L] : volRate ω L = -Real.log (bestRatio (transferW ω L)) := by
  unfold volRate; rw [dif_neg (NeZero.ne L)]

theorem bestRatio_pos {ω : PlaqWeight 2} (hω : HasSpin ω) {L : ℕ} [NeZero L] (hL : 2 ≤ L) : 0 < bestRatio (transferW ω L) := by
  obtain ⟨n, hn, hcf⟩ := hω
  exact (rhoLow_pos ω hcf).trans_le (ratio_ge ω hL hn hcf (bestRatio_attained (transferW_symm ω L) (transferW_some ω L)))

/-- **A ratio `e^{-δ}` is a rate up to `volRate`.** -/
theorem hasRatio_exp_iff {ω : PlaqWeight 2} (hω : HasSpin ω) {L : ℕ} [NeZero L] (hL : 2 ≤ L) (δ : ℝ) :
    HasRatio (transferW ω L) (Real.exp (-δ)) ↔ δ ≤ volRate ω L := by
  rw [hasRatio_iff (transferW_symm ω L) (transferW_some ω L) (Real.exp_pos _).le, volRate_eq,
    ← Real.log_le_log_iff (bestRatio_pos hω hL) (Real.exp_pos _), Real.log_exp]
  constructor <;> intro h <;> linarith

theorem volRate_pos {ω : PlaqWeight 2} (hω : HasSpin ω) {L : ℕ} (hL : 2 ≤ L) : 0 < volRate ω L := by
  have : NeZero L := ⟨by omega⟩
  rw [volRate_eq]
  exact neg_pos.2 (Real.log_neg (bestRatio_pos hω hL) (bestRatio_lt_one (transferW_some ω L)))

/-- The rate is bounded in the volume. -/
theorem volRate_le {ω : PlaqWeight 2} {n : ℕ} (hn : 1 ≤ n) (hcf : cf ω.w n ≠ 0) {L : ℕ} (hL : 2 ≤ L) :
    volRate ω L ≤ -Real.log (rhoLow ω n) := by
  have : NeZero L := ⟨by omega⟩
  exact delta_le ω hL hn hcf ((hasRatio_exp_iff ⟨n, hn, hcf⟩ hL _).2 le_rfl)

/-- A uniform gap is a lower bound of the rates at all large sides. -/
theorem uniformGapW_iff_rate {ω : PlaqWeight 2} (hω : HasSpin ω) :
    UniformGapW ω ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → δ ≤ volRate ω L := by
  constructor
  · rintro ⟨δ, hδ, L₀, h⟩
    refine ⟨δ, hδ, L₀ + 2, fun L hL => ?_⟩
    have : NeZero L := ⟨by omega⟩
    exact (hasRatio_exp_iff hω (by omega) δ).1 (h L (by omega))
  · rintro ⟨δ, hδ, L₀, h⟩
    exact ⟨δ, hδ, L₀ + 2, fun L _ hL => (hasRatio_exp_iff hω (by omega) δ).2 (h L (by omega))⟩

/-! ## One clause at the best ratio -/

/-- **One doubling, for all `δ > 0`, is one inequality between the two rates.** -/
theorem doublesEven_iff_rate {ω ω' : PlaqWeight 2} (hω : HasSpin ω) (hω' : HasSpin ω') {f : ℝ} (hf : 0 ≤ f) {N : ℕ} (hN : 2 ≤ N) :
    DoublesEven ω ω' f N ↔ ∀ m, N ≤ m → f * volRate ω' m ≤ 2 * volRate ω (2 * m) := by
  constructor
  · intro h m hm
    have : NeZero m := ⟨by omega⟩
    have : NeZero (2 * m) := ⟨by omega⟩
    have h1 := h m hm (volRate ω' m) (volRate_pos hω' (by omega)) ((hasRatio_exp_iff hω' (by omega) _).2 le_rfl)
    have h2 := (hasRatio_exp_iff hω (by omega : 2 ≤ 2 * m) _).1 h1
    linarith
  · intro h m _ _ hm δ _ hr
    have h1 := (hasRatio_exp_iff hω' (by omega) δ).1 hr
    refine (hasRatio_exp_iff hω (by omega : 2 ≤ 2 * m) _).2 ?_
    have h2 := mul_le_mul_of_nonneg_left h1 hf
    linarith [h m hm]

/-- **The clause of `MoveRateAbove` at the best ratio.** -/
theorem moveRateAt_iff_rate {ω : PlaqWeight 2} (hω : HasSpin ω) (hω' : HasSpin (mkStep ω)) {f : ℝ} (hf : 0 ≤ f) :
    (∃ N, MoveRateAt ω f N) ↔ ∃ N, ∀ m, N ≤ m → f * volRate (mkStep ω) m ≤ 2 * volRate ω (2 * m) := by
  constructor
  · rintro ⟨N, h⟩
    rw [moveRateAt_iff] at h
    have h' : DoublesEven ω (mkStep ω) f (N + 2) := fun m _ _ hm => h m (by omega)
    exact ⟨N + 2, (doublesEven_iff_rate hω hω' hf (by omega)).1 h'⟩
  · rintro ⟨N, h⟩
    exact ⟨N + 2, (moveRateAt_iff _ _ _).2 ((doublesEven_iff_rate hω hω' hf (by omega)).2 fun m hm => h m (by omega))⟩

/-- **`MoveRateAbove` as inequalities between the rates of successive blocked weights.** -/
theorem moveRateAbove_iff_rates (β₀ : ℝ) : MoveRateAbove β₀ ↔
    ∃ (f : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, 0 < f j) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, f j) ∧
      ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ i, i < blockSteps hβ → ∃ N : ℕ, ∀ m, N ≤ m →
        f (blockSteps hβ - 1 - i) * volRate (mkIter (i + 1) (wilson 2 hβ)) m ≤ 2 * volRate (mkIter i (wilson 2 hβ)) (2 * m) := by
  have key : ∀ (β : ℝ) (hβ : 0 ≤ β) (i : ℕ), i < blockSteps hβ → ∀ f : ℝ, 0 < f →
      ((∃ N, MoveRateAt (mkIter i (wilson 2 hβ)) f N) ↔
        ∃ N : ℕ, ∀ m, N ≤ m → f * volRate (mkIter (i + 1) (wilson 2 hβ)) m ≤ 2 * volRate (mkIter i (wilson 2 hβ)) (2 * m)) := by
    intro β hβ i hi f hf
    have hβ0 : 0 < β := by
      by_contra hcon
      exact oneStep_vacuous hβ (by linarith) i hi
    have h2 := spin_iter hβ0 (i + 1)
    rw [mkIter_succ] at h2 ⊢
    exact moveRateAt_iff_rate (spin_iter hβ0 i) h2 hf.le
  constructor
  · rintro ⟨η, κ, hκ, hη, hp, h⟩
    refine ⟨fun j => 1 - η j, κ, hκ, fun j => by linarith [hη j], hp, fun β hβ hβ₀ i hi => ?_⟩
    exact (key β hβ i hi _ (by linarith [hη (blockSteps hβ - 1 - i)])).1 (h β hβ hβ₀ i hi)
  · rintro ⟨f, κ, hκ, hf, hp, h⟩
    refine ⟨fun j => 1 - f j, κ, hκ, fun j => by linarith [hf j], fun k => by simpa using hp k, fun β hβ hβ₀ i hi => ?_⟩
    have h1 := (key β hβ i hi _ (hf (blockSteps hβ - 1 - i))).2 (h β hβ hβ₀ i hi)
    simpa using h1

/-! ## What the whole flow gives -/

/-- **The rate of every weight `k` steps before the entry is at least `κ 2^{-k}` times the rate at the entry** (a hypothesis, not proved): with
`k = blockSteps` it is a lower bound for Wilson's rate at `β` on the sides `2^k m`. -/
def RateFloor (β₀ : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ k, k ≤ blockSteps hβ → ∃ N : ℕ, ∀ m, N ≤ m →
    κ * volRate (mkIter (blockSteps hβ) (wilson 2 hβ)) m ≤ 2 ^ k * volRate (mkIter (blockSteps hβ - k) (wilson 2 hβ)) (2 ^ k * m)

theorem volRate_nonneg (ω : PlaqWeight 2) (L : ℕ) : 0 ≤ volRate ω L := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [volRate]
  · have : NeZero L := ⟨by omega⟩
    rw [volRate_eq]
    exact neg_nonneg.2 (Real.log_nonpos (bestRatio_nonneg _) (bestRatio_lt_one (transferW_some ω L)).le)

/-- **`MoveRateAbove` gives the floor for every intermediate weight.** -/
theorem floor_of_moveRate {β₀ : ℝ} (h : MoveRateAbove β₀) : RateFloor β₀ := by
  obtain ⟨f, κ, hκ, hf, hp, h⟩ := (moveRateAbove_iff_rates β₀).1 h
  refine ⟨κ, hκ, fun β hβ hβ₀ k hk => ?_⟩
  set K := blockSteps hβ with hK
  have main : ∀ k, k ≤ K → ∃ N : ℕ, ∀ m, N ≤ m → (∏ j ∈ Finset.range k, f j) * volRate (mkIter K (wilson 2 hβ)) m ≤
      2 ^ k * volRate (mkIter (K - k) (wilson 2 hβ)) (2 ^ k * m) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, fun m _ => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨N, hN⟩ := ih (by omega)
      obtain ⟨N', hN'⟩ := h β hβ hβ₀ (K - (k + 1)) (by omega)
      refine ⟨N + N', fun m hm => ?_⟩
      have h1 := hN m (by omega)
      have h2 := hN' (2 ^ k * m) ((by omega : N' ≤ m).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      rw [← hK, show K - 1 - (K - (k + 1)) = k by omega, show K - (k + 1) + 1 = K - k by omega, ← mul_assoc, ← pow_succ'] at h2
      rw [Finset.prod_range_succ]
      calc _ = f k * ((∏ j ∈ Finset.range k, f j) * volRate (mkIter K (wilson 2 hβ)) m) := by ring
        _ ≤ f k * (2 ^ k * volRate (mkIter (K - k) (wilson 2 hβ)) (2 ^ k * m)) := mul_le_mul_of_nonneg_left h1 (hf k).le
        _ = 2 ^ k * (f k * volRate (mkIter (K - k) (wilson 2 hβ)) (2 ^ k * m)) := by ring
        _ ≤ 2 ^ k * (2 * volRate (mkIter (K - (k + 1)) (wilson 2 hβ)) (2 ^ (k + 1) * m)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
  obtain ⟨N, hN⟩ := main k hk
  exact ⟨N, fun m hm => (mul_le_mul_of_nonneg_right (hp k) (volRate_nonneg _ _)).trans (hN m hm)⟩

end RH.FixedBox

#print axioms RH.FixedBox.hasRatio_iff
#print axioms RH.FixedBox.exists_spin
#print axioms RH.FixedBox.spin_iter
#print axioms RH.FixedBox.hasRatio_exp_iff
#print axioms RH.FixedBox.moveRateAt_iff_rate
#print axioms RH.FixedBox.moveRateAbove_iff_rates
#print axioms RH.FixedBox.floor_of_moveRate
