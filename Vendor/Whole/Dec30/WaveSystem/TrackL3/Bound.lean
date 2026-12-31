import Vendor.Whole.Dec30.WaveSystem.TrackL3.Phase

/-!
# Track L3, module 5: `∫_{−T}^{T} ‖Λ^a E(·, ½ + it)‖² dt ≪ T log T`

Wave plan, section "L6: Selberg's even count", step 3 (L6c). Found-table: `Uniform.lean`.

**Tree hits used by name here.** Module 1: `uniform_lamT` (the bound near `t = 0`, where the formula has `1/(2it)`, comes from the
truncated series itself: `E(·, s) = E*/Λ(2s)` and `1/Λ(2s) → 0` at `s = ½`); module 2: `truncLine`, `truncLine_zero`,
`inner_self_truncLine`, `norm_truncLine_sq_real`, `osc`, `norm_osc_le`, `conj_phi_line`, `densE`; module 4: `phase_integral`,
`phase_re`, `continuousAt_phase`; `RH.EisensteinRung.phi_differentiableAt_line_vendored`;
`RH.TriangleGeometric.Scattering.logDeriv_Lam_conj_vendored` (`Λ′/Λ(s̄) = conj Λ′/Λ(s)`); `TrackC2.integrableOn_inv_sq`.
Mathlib: `ContinuousOn.aestronglyMeasurable`, `Measure.restrict_compl_singleton`, `Measure.integrableOn_of_bounded`,
`intervalIntegral.integral_comp_neg`.

**Here.** Fix `a ≥ 1`.
* `norm_truncLine_sq_le_of_abs_le`: for every `T` one `M` with `‖Λ^a E(·, ½ + it)‖² ≤ M` for `|t| ≤ T` (`t = 0` included).
* `continuousOn_norm_truncLine_sq`: `t ↦ ‖Λ^a E(·, ½ + it)‖²` is continuous off `t = 0`; `intervalIntegrable_norm_truncLine_sq`:
  it is integrable on every bounded interval.
* `norm_truncLine_sq_neg`: it is even in `t`.
* **`integral_norm_truncLine_sq_le`**: there is `C` with, for every `T ≥ 8`,
  `∫_{−T}^{T} ‖Λ^a E(·, ½ + it)‖² dt ≤ C T log T`.

**What it teaches.** The truncated continuous spectrum below energy `¼ + T²` has total weight `≪ T log T`: the box bracketing
puts `≫ T²` orthonormal modes there, so (L6d) almost all of them cannot be carried by the continuous spectrum, and the cusp
forms must take them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL3

open Complex Set Filter MeasureTheory
open scoped Topology Real ComplexConjugate Interval
open RH.BilliardBound (H table measurableSet_table)
open RH.TriangleGeometric.Scattering (Lam phi)
open RH.WaveSystem.TrackC2 (Es ctE lamT dens)

attribute [-instance] LieAlgebra.ofAssociativeAlgebra

/-! ## 1. One bound on a bounded range of `t` -/

theorem norm_truncLine_sq_eq_re {a : ℝ} (ha : 1 ≤ a) {t : ℝ} (ht : t ≠ 0) :
    ‖truncLine a t‖ ^ 2 = (∫ p in table, densE a ((1 / 2 : ℂ) + t * I) p).re := by
  rw [← inner_self_truncLine ha ht, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- **One bound for `‖Λ^a E(·, ½ + it)‖²` over `|t| ≤ T`**, `t = 0` included. -/
theorem norm_truncLine_sq_le_of_abs_le {a : ℝ} (ha : 1 ≤ a) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ T → ‖truncLine a t‖ ^ 2 ≤ M := by
  set S : Set ℂ := (fun t : ℝ => (1 / 2 : ℂ) + t * I) '' Icc (-T) T with hSdef
  have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have hSre : ∀ s ∈ S, 1 / 2 ≤ s.re ∧ s.re ≤ 1 := by
    rintro _ ⟨t, -, rfl⟩
    norm_num
  have hS1 : (1 : ℂ) ∉ S := by
    rintro ⟨t, -, h⟩
    have := congrArg Complex.re h
    norm_num at this
  obtain ⟨B, hB⟩ := uniform_lamT hS hSre hS1 ha
  set K₀ : ℝ := ∫ p in table, ((p.2 ^ 2)⁻¹ : ℝ) with hK₀def
  have hK₀ : 0 ≤ K₀ := setIntegral_nonneg measurableSet_table fun p _ => by positivity
  refine ⟨B * B * K₀, mul_nonneg (mul_self_nonneg B) hK₀, fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    rw [truncLine_zero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (mul_self_nonneg B) hK₀
  · rw [norm_truncLine_sq_eq_re ha ht0]
    have hmem : (1 / 2 : ℂ) + t * I ∈ S := ⟨t, abs_le.mp ht, rfl⟩
    have hne : (1 / 2 : ℂ) + t * I ≠ 1 / 2 := fun h => ht0 (by simpa using congrArg Complex.im h)
    have hbd : ∀ p ∈ table, ‖densE a ((1 / 2 : ℂ) + t * I) p‖ ≤ B * B * (p.2 ^ 2)⁻¹ := by
      intro p hp
      have hl := hB _ hmem hne p hp
      have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hl
      unfold densE dens
      rw [norm_smul, norm_mul, RCLike.norm_conj, Real.norm_of_nonneg (by positivity)]
      calc (p.2 ^ 2)⁻¹ * (‖lamT a (Es ((1 / 2 : ℂ) + t * I)) (ctE ((1 / 2 : ℂ) + t * I)) p‖ *
            ‖lamT a (Es ((1 / 2 : ℂ) + t * I)) (ctE ((1 / 2 : ℂ) + t * I)) p‖) ≤ (p.2 ^ 2)⁻¹ * (B * B) := by
            gcongr
        _ = B * B * (p.2 ^ 2)⁻¹ := by ring
    calc (∫ p in table, densE a ((1 / 2 : ℂ) + t * I) p).re
        ≤ ‖∫ p in table, densE a ((1 / 2 : ℂ) + t * I) p‖ := Complex.re_le_norm _
      _ ≤ ∫ p in table, B * B * ((p.2 ^ 2)⁻¹ : ℝ) :=
          norm_integral_le_of_norm_le (RH.WaveSystem.TrackC2.integrableOn_inv_sq.const_mul (B * B))
            ((ae_restrict_mem measurableSet_table).mono fun p hp => hbd p hp)
      _ = B * B * K₀ := integral_const_mul _ _

/-! ## 2. Continuity off `t = 0`, integrability, evenness -/

theorem continuousAt_osc {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (fun t : ℝ => osc T t) t := by
  have hφ : ContinuousAt (fun t : ℝ => phi ((1 / 2 : ℂ) + t * I)) t :=
    ContinuousAt.comp (f := fun t : ℝ => (1 / 2 : ℂ) + t * I)
      (RH.EisensteinRung.phi_differentiableAt_line_vendored ht).continuousAt (by fun_prop)
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  have hc1 : ContinuousAt (fun t : ℝ => (T : ℂ) ^ (2 * (t : ℂ) * I)) t :=
    ContinuousAt.comp (f := fun t : ℝ => 2 * (t : ℂ) * I) (continuousAt_const_cpow hTc) (by fun_prop)
  have hc2 : ContinuousAt (fun t : ℝ => (T : ℂ) ^ (-(2 * (t : ℂ) * I))) t :=
    ContinuousAt.comp (f := fun t : ℝ => -(2 * (t : ℂ) * I)) (continuousAt_const_cpow hTc) (by fun_prop)
  have hden : (2 * (t : ℂ) * I) ≠ 0 := by simp [ht]
  unfold osc
  exact (((Complex.continuous_conj.continuousAt.comp hφ).mul hc1).sub (hφ.mul hc2)).div (by fun_prop) hden

/-- The right side of `norm_truncLine_sq_real`. -/
def gLine (a t : ℝ) : ℝ := Real.log a + 2 * (logDeriv Lam (1 + 2 * t * I)).re + (1 / 2) * (osc a t).re

theorem continuousOn_norm_truncLine_sq {a : ℝ} (ha : 1 ≤ a) :
    ContinuousOn (fun t : ℝ => ‖truncLine a t‖ ^ 2) {0}ᶜ := by
  intro t ht
  have ht0 : t ≠ 0 := ht
  have hg : ContinuousAt (fun t => gLine a t) t := by
    unfold gLine
    exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_phase ht0))).add
      (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (continuousAt_osc (by linarith) ht0)))
  refine (hg.congr ?_).continuousWithinAt
  filter_upwards [eventually_ne_nhds ht0] with s hs
  exact (norm_truncLine_sq_real ha hs).symm

theorem aestronglyMeasurable_norm_truncLine_sq {a : ℝ} (ha : 1 ≤ a) :
    AEStronglyMeasurable (fun t : ℝ => ‖truncLine a t‖ ^ 2) volume := by
  have h := (continuousOn_norm_truncLine_sq ha).aestronglyMeasurable (μ := volume)
    (measurableSet_singleton (0 : ℝ)).compl
  rwa [MeasureTheory.restrict_compl_singleton] at h

/-- **`t ↦ ‖Λ^a E(·, ½ + it)‖²` is integrable on every bounded interval.** -/
theorem intervalIntegrable_norm_truncLine_sq {a : ℝ} (ha : 1 ≤ a) (b c : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖truncLine a t‖ ^ 2) volume b c := by
  obtain ⟨M, -, hM⟩ := norm_truncLine_sq_le_of_abs_le ha (|b| + |c|)
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne (aestronglyMeasurable_norm_truncLine_sq ha) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  apply hM
  have h1 : -(|b| + |c|) ≤ min b c :=
    le_min (by linarith [neg_abs_le b, abs_nonneg c]) (by linarith [neg_abs_le c, abs_nonneg b])
  have h2 : max b c ≤ |b| + |c| :=
    max_le (by linarith [le_abs_self b, abs_nonneg c]) (by linarith [le_abs_self c, abs_nonneg b])
  exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem re_logDeriv_Lam_neg (t : ℝ) (ht : t ≠ 0) :
    (logDeriv Lam (1 + 2 * ((-t : ℝ) : ℂ) * I)).re = (logDeriv Lam (1 + 2 * t * I)).re := by
  have e : (1 + 2 * ((-t : ℝ) : ℂ) * I) = conj (1 + 2 * (t : ℂ) * I) := by
    apply Complex.ext <;> simp
  have h1 : (1 + 2 * (t : ℂ) * I) ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact ht this
  rw [e, RH.TriangleGeometric.Scattering.logDeriv_Lam_conj_vendored (by simp) h1, Complex.conj_re]

theorem osc_neg (T t : ℝ) : osc T (-t) = osc T t := by
  have e1 : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = (1 / 2 : ℂ) - t * I := by push_cast; ring
  have hc : conj (phi ((1 / 2 : ℂ) - t * I)) = phi ((1 / 2 : ℂ) + t * I) := by
    rw [← conj_phi_line, Complex.conj_conj]
  have e3 : -(2 * ((-t : ℝ) : ℂ) * I) = 2 * t * I := by push_cast; ring
  have e2 : (2 * ((-t : ℝ) : ℂ) * I) = -(2 * t * I) := by push_cast; ring
  rw [osc, osc, e1, hc, ← conj_phi_line t, e3, e2]
  ring

/-- **`‖Λ^a E(·, ½ + it)‖²` is even in `t`.** -/
theorem norm_truncLine_sq_neg {a : ℝ} (ha : 1 ≤ a) (t : ℝ) : ‖truncLine a (-t)‖ ^ 2 = ‖truncLine a t‖ ^ 2 := by
  by_cases ht : t = 0
  · rw [ht, neg_zero]
  · rw [norm_truncLine_sq_real ha (neg_ne_zero.2 ht), norm_truncLine_sq_real ha ht, re_logDeriv_Lam_neg t ht,
      osc_neg]

/-! ## 3. The integrated bound -/

/-- **The integrated Maass–Selberg bound on the critical line**: for a height `a ≥ 1` there is `C` with, for every `T ≥ 8`,
`t ↦ ‖Λ^a E(·, ½ + it)‖²` integrable on `[−T, T]` and `∫_{−T}^{T} ‖Λ^a E(·, ½ + it)‖² dt ≤ C T log T` (norm in `L²(tile)`). -/
theorem integral_norm_truncLine_sq_le {a : ℝ} (ha : 1 ≤ a) : ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T →
    IntervalIntegrable (fun t : ℝ => ‖truncLine a t‖ ^ 2) volume (-T) T ∧
      ∫ t in (-T)..T, ‖truncLine a t‖ ^ 2 ≤ C * T * Real.log T := by
  obtain ⟨Cp, hCp⟩ := phase_integral
  obtain ⟨M₁, hM₁0, hM₁⟩ := norm_truncLine_sq_le_of_abs_le ha 1
  refine ⟨2 * M₁ + 2 * Real.log a + |Cp| + 1, fun T hT => ⟨intervalIntegrable_norm_truncLine_sq ha _ _, ?_⟩⟩
  set f : ℝ → ℝ := fun t => ‖truncLine a t‖ ^ 2 with hfdef
  have hfi : ∀ b c : ℝ, IntervalIntegrable f volume b c := intervalIntegrable_norm_truncLine_sq ha
  have hT1 : (1 : ℝ) ≤ T := by linarith
  -- evenness
  have hsym : ∫ t in (-T)..0, f t = ∫ t in (0 : ℝ)..T, f t := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := T)
    rw [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    exact norm_truncLine_sq_neg ha x
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hfi (-T) 0) (hfi 0 T)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hfi 0 1) (hfi 1 T)
  -- `[0, 1]`
  have h01 : ∫ t in (0 : ℝ)..1, f t ≤ M₁ := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hfi 0 1)
      (intervalIntegrable_const (c := M₁)) fun t ht => hM₁ t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hm
  -- `[1, T]`
  obtain ⟨hψi, hψ⟩ := hCp T hT
  set ψ : ℝ → ℝ := fun t => (-logDeriv phi ((1 / 2 : ℂ) + t * I)).re with hψdef
  have hgi : IntervalIntegrable (fun t => Real.log a + (1 / 2) * ψ t + 1 / 2) volume 1 T :=
    (intervalIntegrable_const.add (hψi.const_mul (1 / 2))).add intervalIntegrable_const
  have h1T : ∫ t in (1 : ℝ)..T, f t ≤ ∫ t in (1 : ℝ)..T, (Real.log a + (1 / 2) * ψ t + 1 / 2) := by
    refine intervalIntegral.integral_mono_on hT1 (hfi 1 T) hgi fun t ht => ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    simp only [hfdef, hψdef]
    rw [norm_truncLine_sq_real ha ht0, phase_re ht0]
    have ho := norm_osc_le (by linarith : (0 : ℝ) < a) ht0
    have hre := (Complex.re_le_norm (osc a t)).trans ho
    have h1t : 1 / |t| ≤ 1 := by
      rw [abs_of_pos (by linarith [ht.1])]
      exact (div_le_one (by linarith [ht.1])).2 ht.1
    linarith
  have hgint : ∫ t in (1 : ℝ)..T, (Real.log a + (1 / 2) * ψ t + 1 / 2) =
      (T - 1) * Real.log a + (1 / 2) * (∫ t in (1 : ℝ)..T, ψ t) + (T - 1) * (1 / 2) := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hψi.const_mul (1 / 2))) intervalIntegrable_const,
      intervalIntegral.integral_add intervalIntegrable_const (hψi.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
  -- assemble
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha
  have hlogT1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hTlog : 1 ≤ T * Real.log T := by nlinarith
  have hTT : T ≤ T * Real.log T := le_mul_of_one_le_right (by linarith) hlogT1
  have hCpb : Cp * T * Real.log T ≤ |Cp| * (T * Real.log T) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  rw [← hsplit, hsym, ← hsplit2]
  have hM : M₁ ≤ M₁ * (T * Real.log T) := le_mul_of_one_le_right hM₁0 hTlog
  have hla : Real.log a * T ≤ Real.log a * (T * Real.log T) := mul_le_mul_of_nonneg_left hTT hloga
  have hψ' : ∫ t in (1 : ℝ)..T, ψ t ≤ Cp * T * Real.log T := hψ
  have hla' : (T - 1) * Real.log a ≤ T * Real.log a := by nlinarith
  linarith [h01, h1T, hgint, hψ']

end RH.WaveSystem.TrackL3
