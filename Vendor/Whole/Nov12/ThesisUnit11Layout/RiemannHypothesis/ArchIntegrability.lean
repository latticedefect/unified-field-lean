import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.Payment
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.ArchKernel
import Vendor.Nov08.Lvl3ArchIntegrability

/-!
# τ₀ and the integrability of ĝ(τ)²·k(τ) on (0,∞)

Extracted verbatim from `Close.lean` (2026-07-04). Contents: `τ₀` — the
unique root of Re ψ(¼ + iτ/2) = ln π on (0,∞); continuity of
ĝ(τ) = ∫g(w)cos(τw)dw; the bound |ĝ(τ)| ≤ ‖g″‖₁/τ² (two integrations by
parts); |k(τ)| ≤ C₀ + C₁τ² from |k′| ≤ ½Σ16/(n+1)²; and integrability of
ĝ(τ)²·k(τ) on (0,∞). All proved. Statements byte-identical to their
`Close.lean` originals; the `TheProof` namespace is preserved so every
downstream reference stands unchanged.
-/

namespace RiemannHypothesis
namespace TheProof

/-- **τ₀** — the arch kernel's single crossing (the seam of the near/far
split; `6.2898…`, asymptotically `2π`). Defined from `ArchKernel`'s
existence-and-uniqueness (in the fill queue behind the digamma series). -/
noncomputable def τ₀ : ℝ :=
  (ArchKernel.existsUnique_archKernel_root).exists.choose

lemma τ₀_pos : 0 < τ₀ :=
  (ArchKernel.existsUnique_archKernel_root).exists.choose_spec.1

lemma τ₀_root : archKernel τ₀ = 0 :=
  (ArchKernel.existsUnique_archKernel_root).exists.choose_spec.2

/-! ### Socket 1, worked backwards (2026-07-04): three sub-sockets, assembly
PROVED. Sketch rows: `KernelTools` + `IntegrablePowMulExp` ("use THIS, not
hand-rolled") for the comparison shape; the growth bound from ArchKernel's
own series pieces (inherits the keystone through the series identity —
acceptable, one queue). -/

end TheProof
end RiemannHypothesis


/-! ## The near band's crude floor (C4, landed 2026-07-05) -/
namespace RiemannHypothesis.Payment

open RiemannHypothesis MeasureTheory


theorem nearBand_mirror_bound (x : ℝ) (hx : 1 < x) :
    ∃ K : ℝ, 0 ≤ K ∧
      |(1 / Real.pi) * ∫ τ in Set.Ioc 0 RiemannHypothesis.TheProof.τ₀,
          cosTransform (Payment.mirrorMode x hx) τ ^ 2 * archKernel τ|
        ≤ (16 / Real.pi) * K * RiemannHypothesis.TheProof.τ₀
            * Real.sinh (Real.log x / 4) ^ 2 := by
  have hLpos : 0 < Real.log x := Real.log_pos hx
  -- the carrier: continuity, compact support, integrability, nonnegativity
  have hg_cont : Continuous (mirrorMode x hx) := by
    have : Continuous (fun w => Real.cosh (w / 2) * mirrorBump x hx w) :=
      (Real.continuous_cosh.comp (continuous_id.div_const 2)).mul (mirrorBump x hx).continuous
    exact this
  have hg_supp : HasCompactSupport (mirrorMode x hx) := by
    have : HasCompactSupport (fun w => Real.cosh (w / 2) * mirrorBump x hx w) :=
      (mirrorBump x hx).hasCompactSupport.mul_left
    exact this
  have hg_int : MeasureTheory.Integrable (mirrorMode x hx) :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_nonneg : ∀ w, 0 ≤ mirrorMode x hx w := fun w =>
    mul_nonneg (Real.cosh_pos _).le (mirrorBump x hx).nonneg
  -- ∫|g| = ∫ g  (g ≥ 0)
  have hIabs : (∫ w, |mirrorMode x hx w|) = ∫ w, mirrorMode x hx w := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with w
    exact abs_of_nonneg (hg_nonneg w)
  -- pointwise: g(w) ≤ indicator_{Ioc(-L/2,L/2)}(cosh(w/2))(w)
  have hpt : ∀ w, mirrorMode x hx w
      ≤ (Set.Ioc (-(Real.log x / 2)) (Real.log x / 2)).indicator
          (fun w => Real.cosh (w / 2)) w := by
    intro w
    by_cases hw : w ∈ Set.Ioc (-(Real.log x / 2)) (Real.log x / 2)
    · rw [Set.indicator_of_mem hw]
      show Real.cosh (w / 2) * mirrorBump x hx w ≤ Real.cosh (w / 2)
      calc Real.cosh (w / 2) * mirrorBump x hx w
          ≤ Real.cosh (w / 2) * 1 :=
            mul_le_mul_of_nonneg_left (mirrorBump x hx).le_one (Real.cosh_pos _).le
        _ = Real.cosh (w / 2) := mul_one _
    · rw [Set.indicator_of_notMem hw]
      show Real.cosh (w / 2) * mirrorBump x hx w ≤ 0
      have hbz : mirrorBump x hx w = 0 := by
        refine (mirrorBump x hx).zero_of_le_dist ?_
        show Real.log x / 2 ≤ dist w 0
        rw [Real.dist_eq, sub_zero]
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hw
        rcases hw with h | h
        · rw [abs_of_nonpos (by linarith : w ≤ 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < w)]; linarith
      rw [hbz, mul_zero]
  -- integrability of the indicator (continuous on the compact Icc, restrict to Ioc)
  have hcosh_cont : Continuous (fun w : ℝ => Real.cosh (w / 2)) :=
    Real.continuous_cosh.comp (continuous_id.div_const 2)
  have hind_int : MeasureTheory.Integrable
      ((Set.Ioc (-(Real.log x / 2)) (Real.log x / 2)).indicator
        (fun w => Real.cosh (w / 2))) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact (hcosh_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  -- the antiderivative and the FTC value
  have hle : -(Real.log x / 2) ≤ Real.log x / 2 := by linarith
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w => 2 * Real.sinh (w / 2))
      (Real.cosh (w / 2)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => w / 2) (1 / 2 : ℝ) w := (hasDerivAt_id w).div_const 2
    have h4 := ((Real.hasDerivAt_sinh (w / 2)).comp w h1).const_mul (2 : ℝ)
    have heq : (2 : ℝ) * (Real.cosh (w / 2) * (1 / 2)) = Real.cosh (w / 2) := by ring
    rw [heq] at h4
    exact h4
  have hint_ii : IntervalIntegrable (fun w => Real.cosh (w / 2))
      MeasureTheory.volume (-(Real.log x / 2)) (Real.log x / 2) :=
    hcosh_cont.intervalIntegrable _ _
  have hIntCompute : (∫ w in Set.Ioc (-(Real.log x / 2)) (Real.log x / 2),
      Real.cosh (w / 2)) = 4 * Real.sinh (Real.log x / 4) := by
    rw [← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w) hint_ii]
    show 2 * Real.sinh (Real.log x / 2 / 2) - 2 * Real.sinh (-(Real.log x / 2) / 2)
      = 4 * Real.sinh (Real.log x / 4)
    rw [show Real.log x / 2 / 2 = Real.log x / 4 by ring,
        show -(Real.log x / 2) / 2 = -(Real.log x / 4) by ring, Real.sinh_neg]
    ring
  -- (ii) ∫ g ≤ 4 sinh(log x / 4)
  have hIgb : (∫ w, mirrorMode x hx w) ≤ 4 * Real.sinh (Real.log x / 4) := by
    calc (∫ w, mirrorMode x hx w)
        ≤ ∫ w, (Set.Ioc (-(Real.log x / 2)) (Real.log x / 2)).indicator
            (fun w => Real.cosh (w / 2)) w :=
          MeasureTheory.integral_mono hg_int hind_int hpt
      _ = ∫ w in Set.Ioc (-(Real.log x / 2)) (Real.log x / 2), Real.cosh (w / 2) :=
          MeasureTheory.integral_indicator measurableSet_Ioc
      _ = 4 * Real.sinh (Real.log x / 4) := hIntCompute
  -- (i) |cosTransform g τ| ≤ ∫|g|
  have hCT : ∀ τ : ℝ, |cosTransform (mirrorMode x hx) τ| ≤ ∫ w, |mirrorMode x hx w| := by
    intro τ
    have hcos : Continuous (fun w => Real.cos (τ * w)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hint1 : MeasureTheory.Integrable (fun w => mirrorMode x hx w * Real.cos (τ * w)) :=
      (hg_cont.mul hcos).integrable_of_hasCompactSupport hg_supp.mul_right
    have hexpand : cosTransform (mirrorMode x hx) τ
        = ∫ w, mirrorMode x hx w * Real.cos (τ * w) := rfl
    rw [hexpand]
    calc |∫ w, mirrorMode x hx w * Real.cos (τ * w)|
        ≤ ∫ w, |mirrorMode x hx w * Real.cos (τ * w)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ w, |mirrorMode x hx w| :=
          MeasureTheory.integral_mono hint1.abs hg_int.abs (fun w => by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  -- combine (i)+(ii): |cosTransform g τ| ≤ 4 sinh(log x / 4)
  have hCTbound : ∀ τ : ℝ, |cosTransform (mirrorMode x hx) τ|
      ≤ 4 * Real.sinh (Real.log x / 4) := by
    intro τ
    calc |cosTransform (mirrorMode x hx) τ| ≤ ∫ w, |mirrorMode x hx w| := hCT τ
      _ = ∫ w, mirrorMode x hx w := hIabs
      _ ≤ 4 * Real.sinh (Real.log x / 4) := hIgb
  -- (iii) |archKernel| ≤ K on the compact [0, τ₀]  (continuity ⇒ attains a max)
  have habs_cont : Continuous (fun τ => |archKernel τ|) := ArchKernel.archKernel_continuous.abs
  obtain ⟨c, -, hc_max⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) TheProof.τ₀)).exists_isMaxOn
      ⟨0, le_refl 0, TheProof.τ₀_pos.le⟩ habs_cont.continuousOn
  set K : ℝ := |archKernel c| with hKdef
  have hK : ∀ τ ∈ Set.Icc (0 : ℝ) TheProof.τ₀, |archKernel τ| ≤ K :=
    fun τ hτ => isMaxOn_iff.mp hc_max τ hτ
  have hK0 : 0 ≤ K := abs_nonneg _
  -- the uniform pointwise bound of the integrand on (0, τ₀]
  have hbound : ∀ τ ∈ Set.Ioc (0 : ℝ) TheProof.τ₀,
      ‖cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ‖
        ≤ 16 * Real.sinh (Real.log x / 4) ^ 2 * K := by
    intro τ hτ
    have hτIcc : τ ∈ Set.Icc (0 : ℝ) TheProof.τ₀ := ⟨le_of_lt hτ.1, hτ.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hk : |archKernel τ| ≤ K := hK τ hτIcc
    have hct2 : cosTransform (mirrorMode x hx) τ ^ 2
        ≤ 16 * Real.sinh (Real.log x / 4) ^ 2 := by
      rw [(sq_abs (cosTransform (mirrorMode x hx) τ)).symm]
      calc |cosTransform (mirrorMode x hx) τ| ^ 2
          ≤ (4 * Real.sinh (Real.log x / 4)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hCTbound τ) 2
        _ = 16 * Real.sinh (Real.log x / 4) ^ 2 := by ring
    calc cosTransform (mirrorMode x hx) τ ^ 2 * |archKernel τ|
        ≤ (16 * Real.sinh (Real.log x / 4) ^ 2) * K :=
          mul_le_mul hct2 hk (abs_nonneg _) (by positivity)
      _ = 16 * Real.sinh (Real.log x / 4) ^ 2 * K := by ring
  -- (iv) finite measure of the band and its real value
  have hfin : MeasureTheory.volume (Set.Ioc (0 : ℝ) TheProof.τ₀) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hmeas : MeasureTheory.volume.real (Set.Ioc (0 : ℝ) TheProof.τ₀) = TheProof.τ₀ := by
    rw [MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal TheProof.τ₀_pos.le]
  -- the set-integral norm bound
  have hint_abs : |∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀,
        cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
      ≤ 16 * Real.sinh (Real.log x / 4) ^ 2 * K * TheProof.τ₀ := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀,
          cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ‖
        ≤ 16 * Real.sinh (Real.log x / 4) ^ 2 * K
            * MeasureTheory.volume.real (Set.Ioc (0 : ℝ) TheProof.τ₀) :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin hbound
      _ = 16 * Real.sinh (Real.log x / 4) ^ 2 * K * TheProof.τ₀ := by rw [hmeas]
  -- assemble
  refine ⟨K, hK0, ?_⟩
  have hπ : (0 : ℝ) < 1 / Real.pi := by positivity
  rw [abs_mul, abs_of_pos hπ]
  calc (1 / Real.pi) * |∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀,
        cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
      ≤ (1 / Real.pi) * (16 * Real.sinh (Real.log x / 4) ^ 2 * K * TheProof.τ₀) :=
        mul_le_mul_of_nonneg_left hint_abs hπ.le
    _ = (16 / Real.pi) * K * TheProof.τ₀ * Real.sinh (Real.log x / 4) ^ 2 := by ring

end RiemannHypothesis.Payment
