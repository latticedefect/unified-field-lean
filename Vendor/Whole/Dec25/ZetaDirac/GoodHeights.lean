import Vendor.P2M.Theorems.Thm_Zeta23_WeilEF_zeta_logDeriv_partial_fraction
import Vendor.Whole.Dec24.PrimeErrors.InvZeta
import Vendor.Nov01.XiConj

/-!
# Good heights for `1/ζ` on the Riemann hypothesis (2026-12-26)

Tom: "Build Perron for 1/ζ and the good heights", "the reize mean".

**`inv_zeta_good_heights`**: for every `ε > 0` there is `C` such that every window `[j, j + 1]`, `j ≥ 8`, holds a height `T`,
the ordinate of no zero, with `‖ζ(σ + iT)⁻¹‖ ≤ C (T + 6)^ε` for all `½ ≤ σ ≤ 2` (Titchmarsh 14.16).

The proof joins three things in the tree:
* `RH.PrimeErrors.inv_zeta_bound`, `1/ζ = O(|t|^ε)` on `Re s ≥ ½ + δ`, from `RH.riemann_hypothesis`;
* Zeta23's partial fraction `ζ′/ζ(s) = ∑_{|ρ − (2+it)| ≤ 1.6} m_ρ/(s − ρ) + O(log t)` with `∑ m_ρ = O(log t)`
  (`Zeta23.WeilEF.zeta_logDeriv_partial_fraction`);
* `RH.riemann_hypothesis` again: every zero in the window is `½ + iγ`.

From `½ + δ` down to `σ` along the height `T` (`zeta_horizontal_exp`: `ζ(σ + iT) = ζ(σ₁ + iT) exp ∫_{σ₁}^{σ} ζ′/ζ`), each zero
costs at most `½ log(1 + δ²/(T − γ)²)` and the remainder `δ · O(log T)`. A zero's cost has integral at most `2(2 + π)δ` over
any `T`-interval (`integral_logBump_le`, from the antiderivative `logBumpPrim`), so the average over the window of the total
cost is `O(δ log j)`, and some `T` costs no more than the average (`exists_notMem_null_le_average`, the zero ordinates a null
set). With `δ` small against `ε` that is `T^ε`.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set

noncomputable section

/-! ### One zero's cost, integrated over the height -/

/-- `log(1 + y) ≤ 2√y` for `y ≥ 0`. -/
theorem log_one_add_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ 2 * Real.sqrt y := by
  have hs := Real.sqrt_nonneg y
  have h1 : 1 + y ≤ (1 + Real.sqrt y) ^ 2 := by nlinarith [Real.sq_sqrt hy]
  calc Real.log (1 + y) ≤ Real.log ((1 + Real.sqrt y) ^ 2) := Real.log_le_log (by linarith) h1
    _ = 2 * Real.log (1 + Real.sqrt y) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * Real.sqrt y := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt y by linarith)
        linarith

/-- The antiderivative of `v ↦ log(1 + δ²/v²)`, continuous on all of `ℝ`: `v log(v² + δ²) − 2 v log v + 2δ arctan(v/δ)`. -/
def logBumpPrim (δ v : ℝ) : ℝ :=
  v * Real.log (v ^ 2 + δ ^ 2) - 2 * (v * Real.log v) + 2 * δ * Real.arctan (v / δ)

theorem continuous_logBumpPrim {δ : ℝ} (hδ : 0 < δ) : Continuous (logBumpPrim δ) := by
  unfold logBumpPrim
  have h1 : Continuous fun v : ℝ => Real.log (v ^ 2 + δ ^ 2) :=
    Continuous.log (by fun_prop) (fun v => (by positivity : (0 : ℝ) < v ^ 2 + δ ^ 2).ne')
  exact ((continuous_id.mul h1).sub (continuous_const.mul Real.continuous_mul_log)).add
    (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const δ)))

theorem log_one_add_div_sq {δ v : ℝ} (hδ : 0 < δ) (hv : v ≠ 0) :
    Real.log (1 + δ ^ 2 / v ^ 2) = Real.log (v ^ 2 + δ ^ 2) - 2 * Real.log v := by
  have hq : 0 < v ^ 2 + δ ^ 2 := by positivity
  rw [show 1 + δ ^ 2 / v ^ 2 = (v ^ 2 + δ ^ 2) / v ^ 2 by field_simp,
    Real.log_div hq.ne' (pow_ne_zero 2 hv), Real.log_pow]
  norm_num

theorem hasDerivAt_logBumpPrim {δ v : ℝ} (hδ : 0 < δ) (hv : v ≠ 0) :
    HasDerivAt (logBumpPrim δ) (Real.log (1 + δ ^ 2 / v ^ 2)) v := by
  have hq : 0 < v ^ 2 + δ ^ 2 := by positivity
  have h1 : HasDerivAt (fun v : ℝ => v ^ 2 + δ ^ 2) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).add_const (δ ^ 2)
  have h2 := (hasDerivAt_id v).mul (h1.log hq.ne')
  have h3 := (Real.hasDerivAt_mul_log hv).const_mul 2
  have h4 : HasDerivAt (fun v : ℝ => Real.arctan (v / δ)) (1 / (1 + (v / δ) ^ 2) * (1 / δ)) v :=
    ((hasDerivAt_id v).div_const δ).arctan
  have h5 := (h2.sub h3).add (h4.const_mul (2 * δ))
  refine h5.congr_deriv ?_
  rw [log_one_add_div_sq hδ hv]
  simp only [id]
  field_simp
  ring

theorem abs_logBumpPrim_le {δ : ℝ} (hδ : 0 < δ) (v : ℝ) : |logBumpPrim δ v| ≤ (2 + Real.pi) * δ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [logBumpPrim, zero_mul, mul_zero, sub_zero, zero_div, Real.arctan_zero, add_zero, abs_zero]
    positivity
  have e : logBumpPrim δ v = v * Real.log (1 + δ ^ 2 / v ^ 2) + 2 * δ * Real.arctan (v / δ) := by
    unfold logBumpPrim
    rw [log_one_add_div_sq hδ hv]
    ring
  rw [e]
  have hy : 0 ≤ δ ^ 2 / v ^ 2 := by positivity
  have hl := log_one_add_le_two_sqrt hy
  have hl0 : 0 ≤ Real.log (1 + δ ^ 2 / v ^ 2) := Real.log_nonneg (by linarith)
  have hav : 0 < |v| := abs_pos.mpr hv
  have hsq : Real.sqrt (δ ^ 2 / v ^ 2) = δ / |v| := by
    rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ v ^ 2), Real.sqrt_sq hδ.le, Real.sqrt_sq_eq_abs]
  have h1 : |v * Real.log (1 + δ ^ 2 / v ^ 2)| ≤ 2 * δ := by
    rw [abs_mul, abs_of_nonneg hl0]
    calc |v| * Real.log (1 + δ ^ 2 / v ^ 2) ≤ |v| * (2 * (δ / |v|)) := by
          rw [← hsq]; exact mul_le_mul_of_nonneg_left hl hav.le
      _ = 2 * δ := by field_simp
  have h2 : |2 * δ * Real.arctan (v / δ)| ≤ Real.pi * δ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]
    have ha : |Real.arctan (v / δ)| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    nlinarith
  calc |v * Real.log (1 + δ ^ 2 / v ^ 2) + 2 * δ * Real.arctan (v / δ)|
      ≤ |v * Real.log (1 + δ ^ 2 / v ^ 2)| + |2 * δ * Real.arctan (v / δ)| := abs_add_le _ _
    _ ≤ (2 + Real.pi) * δ := by linarith

/-- `T ↦ log(1 + δ²/(T − γ)²)` is integrable on every interval, with integral `F(b − γ) − F(a − γ)`. -/
theorem integral_logBump {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun T => Real.log (1 + δ ^ 2 / (T - γ) ^ 2)) volume a b ∧
      ∫ T in a..b, Real.log (1 + δ ^ 2 / (T - γ) ^ 2) = logBumpPrim δ (b - γ) - logBumpPrim δ (a - γ) := by
  have hGc : Continuous fun T : ℝ => logBumpPrim δ (T - γ) :=
    (continuous_logBumpPrim hδ).comp (continuous_id.sub continuous_const)
  have hGd : ∀ T, T ≠ γ → HasDerivAt (fun T : ℝ => logBumpPrim δ (T - γ))
      (Real.log (1 + δ ^ 2 / (T - γ) ^ 2)) T := fun T hT =>
    (hasDerivAt_logBumpPrim hδ (sub_ne_zero.mpr hT)).comp_sub_const T γ
  have hnn : ∀ T : ℝ, 0 ≤ Real.log (1 + δ ^ 2 / (T - γ) ^ 2) := fun T =>
    Real.log_nonneg (by have : 0 ≤ δ ^ 2 / (T - γ) ^ 2 := by positivity
                        linarith)
  have piece : ∀ p q : ℝ, p ≤ q → (∀ T ∈ Ioo p q, T ≠ γ) →
      IntervalIntegrable (fun T => Real.log (1 + δ ^ 2 / (T - γ) ^ 2)) volume p q ∧
      ∫ T in p..q, Real.log (1 + δ ^ 2 / (T - γ) ^ 2) = logBumpPrim δ (q - γ) - logBumpPrim δ (p - γ) := by
    intro p q hpq hav
    have hi : IntervalIntegrable (fun T => Real.log (1 + δ ^ 2 / (T - γ) ^ 2)) volume p q :=
      intervalIntegral.intervalIntegrable_deriv_of_nonneg hGc.continuousOn
        (fun T hT => hGd T (hav T (by rwa [min_eq_left hpq, max_eq_right hpq] at hT)))
        (fun T _ => hnn T)
    exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hGc.continuousOn
      (fun T hT => hGd T (hav T hT)) hi⟩
  by_cases hin : γ ∈ Ioo a b
  · obtain ⟨h1, e1⟩ := piece a γ hin.1.le (fun T hT => hT.2.ne)
    obtain ⟨h2, e2⟩ := piece γ b hin.2.le (fun T hT => hT.1.ne')
    refine ⟨h1.trans h2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, e1, e2]
    ring
  · exact piece a b hab (fun T hT hTγ => hin (hTγ ▸ hT))

/-- **One zero's cost over any interval of heights is at most `2(2 + π)δ`.** -/
theorem integral_logBump_le {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ T in a..b, Real.log (1 + δ ^ 2 / (T - γ) ^ 2) ≤ 2 * (2 + Real.pi) * δ := by
  rw [(integral_logBump hδ γ hab).2]
  have h1 := abs_le.mp (abs_logBumpPrim_le hδ (b - γ))
  have h2 := abs_le.mp (abs_logBumpPrim_le hδ (a - γ))
  linarith [h1.2, h2.1]

/-! ### Along a horizontal line: `ζ` is the exponential of the integral of `ζ′/ζ` -/

theorem continuous_logDeriv_horizontal {T : ℝ} (hT : T ≠ 0) (hz : ∀ u : ℝ, riemannZeta (u + T * I) ≠ 0) :
    Continuous fun u : ℝ => logDeriv riemannZeta (u + T * I) := by
  have hne1 : ∀ u : ℝ, (u : ℂ) + T * I ≠ 1 := fun u h => hT (by simpa using congrArg Complex.im h)
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hpath : Continuous fun u : ℝ => (u : ℂ) + T * I := by fun_prop
  have hdiff : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have han : AnalyticAt ℂ riemannZeta ((u : ℂ) + T * I) :=
    hdiff.analyticAt (isOpen_compl_singleton.mem_nhds (hne1 u))
  have hd : ContinuousAt (deriv riemannZeta) ((u : ℂ) + T * I) := han.deriv.continuousAt
  have hzc : ContinuousAt riemannZeta ((u : ℂ) + T * I) := han.continuousAt
  have h1 := ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + T * I) (x := u) hd hpath.continuousAt
  have h2 := ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + T * I) (x := u) hzc hpath.continuousAt
  exact (h1.div h2 (hz u) : _)

/-- **`ζ(σ + iT) = ζ(σ₁ + iT) · exp ∫_{σ₁}^{σ} ζ′/ζ(u + iT) du`** on a line `Im s = T ≠ 0` free of zeros. -/
theorem zeta_horizontal_exp {T : ℝ} (hT : T ≠ 0) (hz : ∀ u : ℝ, riemannZeta (u + T * I) ≠ 0) (σ σ₁ : ℝ) :
    riemannZeta (σ + T * I) =
      riemannZeta (σ₁ + T * I) * cexp (∫ u in σ₁..σ, logDeriv riemannZeta (u + T * I)) := by
  have hne1 : ∀ u : ℝ, (u : ℂ) + T * I ≠ 1 := fun u h => hT (by simpa using congrArg Complex.im h)
  have hLc := continuous_logDeriv_horizontal hT hz
  set L : ℝ → ℂ := fun u => logDeriv riemannZeta (u + T * I) with hL
  set Φ : ℝ → ℂ := fun u => ∫ v in σ₁..u, L v with hΦ
  have hΦd : ∀ u, HasDerivAt Φ (L u) u := fun u => (hLc.integral_hasStrictDerivAt σ₁ u).hasDerivAt
  have hzd : ∀ u : ℝ, HasDerivAt (fun v : ℝ => riemannZeta (v + T * I)) (deriv riemannZeta (u + T * I)) u := by
    intro u
    have he : HasDerivAt (fun w : ℂ => riemannZeta (w + T * I)) (deriv riemannZeta (u + T * I)) u :=
      (differentiableAt_riemannZeta (hne1 u)).hasDerivAt.comp_add_const _ _
    exact he.comp_ofReal
  set h : ℝ → ℂ := fun u => riemannZeta (u + T * I) * cexp (-Φ u) with hh
  have hhd : ∀ u, HasDerivAt h 0 u := by
    intro u
    have := (hzd u).mul ((hΦd u).neg.cexp)
    refine this.congr_deriv ?_
    have hL' : L u * riemannZeta (u + T * I) = deriv riemannZeta (u + T * I) := by
      simp only [hL, logDeriv_apply]
      field_simp [hz u]
    linear_combination (-(cexp ((-Φ) u))) * hL'
  have hconst : ∀ x y, h x = h y := is_const_of_deriv_eq_zero
    (fun u => (hhd u).differentiableAt) (fun u => (hhd u).deriv)
  have e := hconst σ σ₁
  simp only [hh, hΦ, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at e
  rw [← e, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### Good heights -/

/-- The sum over a union of finite sets of nonnegative terms is at most the sum of the sums (as in
`RH.MagneticPath.sum_biUnion_le'`). -/
theorem sum_biUnion_le_of_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ)
    {f : κ → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

set_option maxHeartbeats 1000000 in
/-- **Good heights for `1/ζ`** (Titchmarsh 14.16, on `RH.riemann_hypothesis`): for every `ε > 0` there is `C` such that every
window `[j, j+1]`, `j ≥ 8`, holds a height `T`, the ordinate of no zero, with `‖ζ(σ + iT)⁻¹‖ ≤ C (T + 6)^ε` on `½ ≤ σ ≤ 2`. -/
theorem inv_zeta_good_heights {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 8 ≤ j → ∃ T : ℝ, (j : ℝ) ≤ T ∧ T ≤ j + 1 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T) ∧
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ C * (T + 6) ^ ε := by
  obtain ⟨C0, hC0, hpf⟩ := Zeta23.WeilEF.zeta_logDeriv_partial_fraction
  choose! Zf hZset hZsum hZpf using hpf
  set K : ℝ := C0 * (11 * (2 + Real.pi) + 1) with hK
  have hKpos : 0 < K := by positivity
  set δ : ℝ := min (1 / 2) (ε / (2 * K)) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ12 : δ ≤ 1 / 2 := min_le_left _ _
  have hδK : δ * K ≤ ε / 2 := by
    have := min_le_right (1 / 2 : ℝ) (ε / (2 * K))
    calc δ * K ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_right this hKpos.le
      _ = ε / 2 := by field_simp
  obtain ⟨C1, hC1, hinv⟩ := RH.PrimeErrors.inv_zeta_bound (δ := δ) (ε := ε / 2) hδ (by linarith) (by linarith)
  refine ⟨C1, hC1, fun j hj => ?_⟩
  have hj8 : (8 : ℝ) ≤ j := by exact_mod_cast hj
  -- the zeros of the window lie on the line
  have hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.im → ρ.re = 1 / 2 := by
    intro ρ hρ him
    refine RH.riemann_hypothesis ρ hρ ?_ ?_
    · rintro ⟨n, rfl⟩; simp at him
    · rintro rfl; simp at him
  -- eleven balls cover the window
  set t : ℕ → ℝ := fun k => (j : ℝ) - 2 + k / 2 with ht
  have ht6 : ∀ k, 6 ≤ |t k| := fun k => by
    have : (0 : ℝ) ≤ k / 2 := by positivity
    rw [abs_of_nonneg (by simp only [ht]; linarith)]
    simp only [ht]; linarith
  set m : ℂ → ℝ := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ) with hm
  have hm0 : ∀ ρ, 0 ≤ m ρ := fun ρ => by simp only [hm]; positivity
  set W : Finset ℂ := (Finset.range 11).biUnion fun k => Zf (t k) with hW
  have hWsum : ∑ ρ ∈ W, m ρ ≤ 11 * (C0 * Real.log (j + 6)) := by
    calc ∑ ρ ∈ W, m ρ ≤ ∑ k ∈ Finset.range 11, ∑ ρ ∈ Zf (t k), m ρ :=
          sum_biUnion_le_of_nonneg _ _ hm0
      _ ≤ ∑ _k ∈ Finset.range 11, C0 * Real.log (j + 6) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk11 : (k : ℝ) ≤ 10 := by
            have := Finset.mem_range.mp hk; exact_mod_cast Nat.lt_succ_iff.mp this
          refine (hZsum (t k) (ht6 k)).trans ?_
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hC0.le
          rw [abs_of_nonneg (by simp only [ht]; have : (0 : ℝ) ≤ k / 2 := by positivity
                                linarith)]
          simp only [ht]; linarith
      _ = 11 * (C0 * Real.log (j + 6)) := by simp
  have hcover : ∀ T : ℝ, (j : ℝ) ≤ T → T ≤ j + 1 → Zf T ⊆ W := by
    intro T hT1 hT2 ρ hρ
    have h6 : 6 ≤ |T| := by rw [abs_of_nonneg (by linarith)]; linarith
    have hρs : ρ ∈ (↑(Zf T) : Set ℂ) := hρ
    rw [hZset T h6] at hρs
    obtain ⟨hball, hzero⟩ := hρs
    rw [Metric.mem_closedBall, Complex.dist_eq] at hball
    have himT : |ρ.im - T| ≤ 22 / 25 * (91 / 50) := by
      have := Complex.abs_im_le_norm (ρ - (2 + T * I))
      simp at this; linarith
    have hpos : 0 < ρ.im := by have := abs_le.mp himT; linarith
    have hre := hRH ρ hzero hpos
    have himT' : (ρ.im - T) ^ 2 ≤ 81 / 250 := by
      have hsq : ‖ρ - (2 + T * I)‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - T) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      rw [hre] at hsq
      nlinarith [norm_nonneg (ρ - (2 + T * I))]
    set k : ℕ := ⌊2 * (ρ.im - j + 2) + 1 / 2⌋₊ with hk
    have hk0 : 0 ≤ 2 * (ρ.im - j + 2) + 1 / 2 := by nlinarith
    have hk1 := Nat.floor_le hk0
    have hk2 := Nat.lt_floor_add_one (2 * (ρ.im - j + 2) + 1 / 2)
    rw [← hk] at hk1 hk2
    have hsq9 : (ρ.im - T) ^ 2 ≤ 81 / 250 := himT'
    have hdT : |ρ.im - T| ≤ 9 / 10 := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((ρ.im - T) ^ 2) ≤ Real.sqrt (81 / 100) := Real.sqrt_le_sqrt (by linarith)
        _ = 9 / 10 := by rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hd := abs_le.mp hdT
    have hk11 : k < 11 := by
      have : (k : ℝ) < 11 := by linarith
      exact_mod_cast this
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk11, ?_⟩
    have h6k := ht6 k
    have hmem : ρ ∈ (↑(Zf (t k)) : Set ℂ) := by
      rw [hZset (t k) h6k]
      refine ⟨?_, hzero⟩
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hsq : ‖ρ - (2 + (t k : ℂ) * I)‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - t k) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      rw [hre] at hsq
      have hdk : |ρ.im - t k| ≤ 1 / 4 := by
        simp only [ht]; rw [abs_le]; constructor <;> linarith
      have hdk2 : (ρ.im - t k) ^ 2 ≤ 1 / 16 := by
        have := abs_le.mp hdk; nlinarith
      have hlt : ‖ρ - (2 + (t k : ℂ) * I)‖ ^ 2 ≤ (22 / 25 * (91 / 50)) ^ 2 := by rw [hsq]; norm_num; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hlt
    exact hmem
  -- the averaged cost
  set g : ℝ → ℝ := fun T => ∑ ρ ∈ W, m ρ * Real.log (1 + δ ^ 2 / (T - ρ.im) ^ 2) with hg
  have hj1 : (j : ℝ) ≤ j + 1 := by linarith
  have hgi : IntervalIntegrable g volume j (j + 1) := by
    simp only [hg]
    have := IntervalIntegrable.sum W fun ρ _ => ((integral_logBump hδ ρ.im hj1).1).const_mul (m ρ)
    rwa [Finset.sum_fn] at this
  have hgint : ∫ T in (j : ℝ)..(j + 1), g T ≤ (∑ ρ ∈ W, m ρ) * (2 * (2 + Real.pi) * δ) := by
    simp only [hg]
    rw [intervalIntegral.integral_finset_sum fun ρ _ => ((integral_logBump hδ ρ.im hj1).1).const_mul (m ρ),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ _ => ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_logBump_le hδ ρ.im hj1) (hm0 ρ)
  -- a height costing no more than the average, off the ordinates
  set μ : Measure ℝ := volume.restrict (Icc (j : ℝ) (j + 1)) with hμ
  have hμuniv : μ univ = 1 := by
    simp only [hμ, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  haveI : IsFiniteMeasure μ := ⟨by rw [hμuniv]; exact ENNReal.one_lt_top⟩
  set N : Set ℝ := (Icc (j : ℝ) (j + 1))ᶜ ∪ ((W.image Complex.im : Finset ℝ) : Set ℝ) with hN
  have hN0 : μ N = 0 := by
    refine measure_union_null ?_ ?_
    · simp only [hμ]
      rw [Measure.restrict_apply' measurableSet_Icc, compl_inter_self, measure_empty]
    · refine le_antisymm ?_ bot_le
      calc μ ((W.image Complex.im : Finset ℝ) : Set ℝ) ≤ volume ((W.image Complex.im : Finset ℝ) : Set ℝ) :=
            Measure.restrict_le_self _
        _ = 0 := (Finset.finite_toSet _).measure_zero volume
  have hgμ : Integrable g μ := by
    simp only [hμ]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hj1).mp hgi
  obtain ⟨T, hTN, hTg⟩ := exists_notMem_null_le_average (μ := μ) (f := g) (by
      intro h0; rw [h0] at hμuniv; simp at hμuniv) hgμ hN0
  have hTIcc : T ∈ Icc (j : ℝ) (j + 1) := by
    by_contra h; exact hTN (Or.inl h)
  have hTW : T ∉ ((W.image Complex.im : Finset ℝ) : Set ℝ) := fun h => hTN (Or.inr h)
  have havg : ⨍ a, g a ∂μ = ∫ T in (j : ℝ)..(j + 1), g T := by
    rw [average_eq]
    simp only [Measure.real]
    rw [hμuniv]
    simp only [ENNReal.toReal_one, inv_one, one_smul, hμ]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hj1]
  have hgT : g T ≤ (∑ ρ ∈ W, m ρ) * (2 * (2 + Real.pi) * δ) := by
    rw [havg] at hTg; exact hTg.trans hgint
  obtain ⟨hT1, hT2⟩ := hTIcc
  have hT8 : 8 ≤ T := by linarith
  have hT6 : 6 ≤ |T| := by rw [abs_of_nonneg (by linarith)]; linarith
  -- `T` is the ordinate of no zero
  have hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T := by
    intro ρ hρ him
    have hre := hRH ρ hρ (by linarith)
    have hmemZ : ρ ∈ Zf T := by
      have : ρ ∈ (↑(Zf T) : Set ℂ) := by
        rw [hZset T hT6]
        refine ⟨?_, hρ⟩
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have e : ρ - (2 + T * I) = ((-3 / 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hre, him] <;> norm_num
        rw [e, Complex.norm_real, Real.norm_eq_abs]; norm_num
      exact this
    exact hTW (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ρ, hcover T hT1 hT2 hmemZ, him⟩))
  refine ⟨T, hT1, hT2, hord, fun σ hσ1 hσ2 => ?_⟩
  have hTne : T ≠ 0 := by linarith
  have hz : ∀ u : ℝ, riemannZeta (u + T * I) ≠ 0 := fun u h => hord _ h (by simp)
  have hbase : ∀ σ' : ℝ, 1 / 2 + δ ≤ σ' → σ' ≤ 2 →
      ‖(riemannZeta (σ' + T * I))⁻¹‖ ≤ C1 * (T + 6) ^ (ε / 2) := by
    intro σ' h1 h2
    have hne : (σ' : ℂ) + T * I ≠ 1 := fun h => hTne (by simpa using congrArg Complex.im h)
    have := hinv (σ' + T * I) (by simpa using h1) (by simpa using h2) hne
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC1.le)
    have him : ((σ' : ℂ) + T * I).im = T := by simp
    rw [him, abs_of_nonneg (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hlog6 : 0 ≤ Real.log (T + 6) := Real.log_nonneg (by linarith)
  rcases le_or_gt (1 / 2 + δ) σ with hσδ | hσδ
  · refine (hbase σ hσδ hσ2).trans (mul_le_mul_of_nonneg_left ?_ hC1.le)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  -- `σ` below `½ + δ`: from `½ + δ` down, along the height `T`
  set σ₁ : ℝ := 1 / 2 + δ with hσ₁
  have hexp := zeta_horizontal_exp hTne hz σ σ₁
  set L : ℝ → ℂ := fun u => logDeriv riemannZeta (u + T * I) with hL
  have hLc : Continuous L := continuous_logDeriv_horizontal hTne hz
  have hre_int : (∫ u in σ₁..σ, L u).re = -∫ u in σ..σ₁, (L u).re := by
    rw [intervalIntegral.integral_symm, neg_re]
    congr 1
    exact (intervalIntegral.intervalIntegral_re (hLc.intervalIntegrable _ _)).symm
  have hZre : ∀ ρ ∈ Zf T, ρ.re = 1 / 2 ∧ ρ.im ≠ T := by
    intro ρ hρ
    have hρs : ρ ∈ (↑(Zf T) : Set ℂ) := hρ
    rw [hZset T hT6] at hρs
    obtain ⟨hball, hzero⟩ := hρs
    refine ⟨hRH ρ hzero ?_, hord ρ hzero⟩
    rw [Metric.mem_closedBall, Complex.dist_eq] at hball
    have h1 := Complex.abs_im_le_norm (ρ - (2 + T * I))
    simp at h1
    have := abs_le.mp (h1.trans hball)
    linarith [this.1]
  have hdpos : ∀ ρ ∈ Zf T, ∀ u : ℝ, 0 < (u - 1 / 2) ^ 2 + (T - ρ.im) ^ 2 := by
    intro ρ hρ u
    have := sub_ne_zero.mpr (hZre ρ hρ).2.symm
    positivity
  set P : ℝ → ℝ := fun u => ∑ ρ ∈ Zf T, m ρ * (Real.log ((u - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) / 2) with hP
  set P' : ℝ → ℝ := fun u => ∑ ρ ∈ Zf T, m ρ * ((u - 1 / 2) / ((u - 1 / 2) ^ 2 + (T - ρ.im) ^ 2)) with hP'
  have hPd : ∀ u, HasDerivAt P (P' u) u := by
    intro u
    simp only [hP, hP']
    refine HasDerivAt.fun_sum fun ρ hρ => ?_
    have h1 : HasDerivAt (fun u : ℝ => (u - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) (2 * (u - 1 / 2)) u := by
      have := (((hasDerivAt_id u).sub_const (1 / 2)).pow 2).add_const ((T - ρ.im) ^ 2)
      simpa using this
    have := ((h1.log (hdpos ρ hρ u).ne').div_const 2).const_mul (m ρ)
    refine this.congr_deriv ?_
    field_simp
  have hP'c : Continuous P' := by
    simp only [hP']
    refine continuous_finset_sum _ fun ρ hρ => continuous_const.mul ?_
    exact (continuous_id.sub continuous_const).div (by fun_prop) (fun u => (hdpos ρ hρ u).ne')
  have hpt : ∀ u ∈ Icc σ σ₁, (L u).re ≤ P' u + C0 * Real.log (|T| + 3) := by
    intro u hu
    have hball : ((u : ℂ) + T * I) ∈ Metric.closedBall (2 + (T : ℂ) * I) (3 / 2) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have e : (u : ℂ) + T * I - (2 + T * I) = ((u - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hu.2, hδ12])]
      linarith [hu.1]
    have hb := hZpf T hT6 _ hball (hz u)
    have hre : (L u).re ≤ (∑ ρ ∈ Zf T, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + T * I - ρ)).re +
        C0 * Real.log (|T| + 3) := by
      have := Complex.re_le_norm
        (L u - ∑ ρ ∈ Zf T, (analyticOrderNatAt riemannZeta ρ : ℂ) / ((u : ℂ) + T * I - ρ))
      rw [sub_re] at this
      simp only [hL] at this ⊢
      linarith
    refine hre.trans (le_of_eq ?_)
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨hre', _⟩ := hZre ρ hρ
    rw [Complex.div_re]
    simp [Complex.normSq_apply, hre', hm]
    ring
  have hσσ₁ : σ ≤ σ₁ := hσδ.le
  have hint_le : ∫ u in σ..σ₁, (L u).re ≤ ∫ u in σ..σ₁, (P' u + C0 * Real.log (|T| + 3)) :=
    intervalIntegral.integral_mono_on hσσ₁ ((Complex.continuous_re.comp hLc).intervalIntegrable _ _)
      ((hP'c.add continuous_const).intervalIntegrable _ _) hpt
  have hftc : ∫ u in σ..σ₁, (P' u + C0 * Real.log (|T| + 3)) =
      (P σ₁ - P σ) + (σ₁ - σ) * (C0 * Real.log (|T| + 3)) := by
    rw [intervalIntegral.integral_add (hP'c.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hPd u) (hP'c.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
  have hPdiff : P σ₁ - P σ ≤ g T / 2 := by
    have hterm : ∀ ρ ∈ Zf T, m ρ * (Real.log ((σ₁ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) / 2) -
        m ρ * (Real.log ((σ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) / 2) ≤
        m ρ * Real.log (1 + δ ^ 2 / (T - ρ.im) ^ 2) / 2 := by
      intro ρ hρ
      have hd := sub_ne_zero.mpr (hZre ρ hρ).2.symm
      have hd2 : 0 < (T - ρ.im) ^ 2 := by positivity
      have e1 : (σ₁ - 1 / 2) ^ 2 = δ ^ 2 := by simp only [hσ₁]; ring
      have h1 : Real.log ((T - ρ.im) ^ 2) ≤ Real.log ((σ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) :=
        Real.log_le_log hd2 (by have := sq_nonneg (σ - 1 / 2); linarith)
      have h2 : Real.log (1 + δ ^ 2 / (T - ρ.im) ^ 2) =
          Real.log (δ ^ 2 + (T - ρ.im) ^ 2) - Real.log ((T - ρ.im) ^ 2) := by
        rw [show 1 + δ ^ 2 / (T - ρ.im) ^ 2 = (δ ^ 2 + (T - ρ.im) ^ 2) / (T - ρ.im) ^ 2 by field_simp; ring,
          Real.log_div (by positivity) hd2.ne']
      rw [e1, h2]
      have h3 := mul_le_mul_of_nonneg_left h1 (hm0 ρ)
      linarith
    calc P σ₁ - P σ = ∑ ρ ∈ Zf T, (m ρ * (Real.log ((σ₁ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) / 2) -
          m ρ * (Real.log ((σ - 1 / 2) ^ 2 + (T - ρ.im) ^ 2) / 2)) := by
          simp only [hP]; rw [Finset.sum_sub_distrib]
      _ ≤ ∑ ρ ∈ Zf T, m ρ * Real.log (1 + δ ^ 2 / (T - ρ.im) ^ 2) / 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ ρ ∈ W, m ρ * Real.log (1 + δ ^ 2 / (T - ρ.im) ^ 2) / 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (hcover T hT1 hT2) (fun ρ _ _ => by
            have : 0 ≤ Real.log (1 + δ ^ 2 / (T - ρ.im) ^ 2) := Real.log_nonneg (by
              have : 0 ≤ δ ^ 2 / (T - ρ.im) ^ 2 := by positivity
              linarith)
            have := hm0 ρ
            positivity)
      _ = g T / 2 := by simp only [hg]; rw [Finset.sum_div]
  have hlogj : Real.log (j + 6) ≤ Real.log (T + 6) := Real.log_le_log (by positivity) (by linarith)
  have hlogT : Real.log (|T| + 3) ≤ Real.log (T + 6) := by
    rw [abs_of_nonneg (by linarith)]; exact Real.log_le_log (by linarith) (by linarith)
  have hReInt : ∫ u in σ..σ₁, (L u).re ≤ ε / 2 * Real.log (T + 6) := by
    have hlogj0 : 0 ≤ Real.log (j + 6) := Real.log_nonneg (by linarith)
    have hWm : 0 ≤ ∑ ρ ∈ W, m ρ := Finset.sum_nonneg fun ρ _ => hm0 ρ
    have h1 : g T / 2 ≤ 11 * (2 + Real.pi) * δ * C0 * Real.log (T + 6) := by
      have := mul_le_mul_of_nonneg_right hWsum (by positivity : (0 : ℝ) ≤ 2 * (2 + Real.pi) * δ)
      have h2 : 11 * (C0 * Real.log (j + 6)) * (2 * (2 + Real.pi) * δ) ≤
          11 * (C0 * Real.log (T + 6)) * (2 * (2 + Real.pi) * δ) := by gcongr
      nlinarith
    have h3 : (σ₁ - σ) * (C0 * Real.log (|T| + 3)) ≤ δ * (C0 * Real.log (T + 6)) := by
      have hl3 : 0 ≤ Real.log (|T| + 3) := Real.log_nonneg (by linarith [abs_nonneg T])
      have : σ₁ - σ ≤ δ := by simp only [hσ₁]; linarith
      calc (σ₁ - σ) * (C0 * Real.log (|T| + 3)) ≤ δ * (C0 * Real.log (|T| + 3)) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ δ * (C0 * Real.log (T + 6)) := by gcongr
    have h4 : δ * K * Real.log (T + 6) ≤ ε / 2 * Real.log (T + 6) := mul_le_mul_of_nonneg_right hδK hlog6
    have hK' : δ * K * Real.log (T + 6) = 11 * (2 + Real.pi) * δ * C0 * Real.log (T + 6) +
        δ * (C0 * Real.log (T + 6)) := by simp only [hK]; ring
    linarith [hint_le, hftc, hPdiff]
  have hnorm : ‖(riemannZeta (σ + T * I))⁻¹‖ =
      ‖(riemannZeta (σ₁ + T * I))⁻¹‖ * Real.exp (∫ u in σ..σ₁, (L u).re) := by
    rw [hexp, mul_inv, norm_mul, ← Complex.exp_neg, Complex.norm_exp, neg_re, hre_int, neg_neg]
  rw [hnorm]
  have hb1 := hbase σ₁ le_rfl (by linarith)
  calc ‖(riemannZeta (σ₁ + T * I))⁻¹‖ * Real.exp (∫ u in σ..σ₁, (L u).re)
      ≤ C1 * (T + 6) ^ (ε / 2) * Real.exp (Real.log (T + 6) * (ε / 2)) := by
        refine mul_le_mul hb1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = C1 * (T + 6) ^ ε := by
        rw [← Real.rpow_def_of_pos (by linarith), mul_assoc, ← Real.rpow_add (by linarith)]
        ring_nf

end

end RH.ZetaDirac
