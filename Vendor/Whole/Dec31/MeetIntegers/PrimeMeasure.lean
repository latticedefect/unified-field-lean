import Vendor.Nov02.LevyEnergy
import Theorems.Thm_RH_ConnesVSQuad_levyW_hasSum
import Theorems.Thm_RH_P2M_ConnesRZ_explicit_formula
import Theorems.Thm_RH_ArchEnclosure_continuous_archKernel

/-!
# constantterm/gln's prime measure is the tree's Weil distribution away from the diagonal

Tom, 2026-12-31: "Match them".

In constantterm/gln's integers the length of two crossing pieces is an integral against `primeMeasure = (1 − e^{−2ξ})⁻¹ dξ + Σ_n Λ(n) δ_{log n}` on `ξ > 0` (`Zeros/AnalyticHypotheses.lean`, `Zeros/Defs.lean`, commit `9924a353b78b`; copied word for word). The tree's explicit formula (`ConnesRZ.weilDistribution`) has the same primes and,
for the infinite place, `Re ψ(¼ + ir/2) − log π`.

* **`archTerm_eq`**: on a test function supported in `ξ > 0` the infinite place is `−½ ∫ w(u) h(u) du`, `w(u) = 2e^{−u/2}/(1 − e^{−2u})` the tree's Lévy weight (`RH.ConnesVSQuad.levyW`): their density, times `2e^{−u/2}`. In `x = e^ξ` it is Connes's `dx/(x − 1/x)`.
* **`explicit_primeMeasure`**: `Σ_ρ m_ρ ∫ A e^{ρξ} = ∫ A + ∫ e^ξ A − ∫ A d(primeMeasure)` for `A` smooth with compact support in `ξ > 0`. It is the field `explicit` of their class `Zeros.Riemann`, here from the tree's explicit formula, with no hypothesis.

So a prime power `n` weighs `Λ(n)` at distance `log n`, and the infinite place weighs `(1 − e^{−2ξ})⁻¹` at every distance `ξ`: it is a prime too, spread out, and at a large distance it weighs `1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open MeasureTheory Filter Topology Set ArithmeticFunction FourierTransform
open RH.Thesis RH.Thesis.LevyEnergy RH.Thesis.CC RH.ConnesVSQuad ConnesRZ
open scoped ContDiff

theorem exp_lt_one_of_neg {x : ℝ} (h : x < 0) : Real.exp x < 1 := (Real.exp_lt_exp.2 h).trans_eq Real.exp_zero

/-- **Their prime measure**, word for word. -/
def primeMeasure : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun ξ => .ofReal (1 - Real.exp (-2 * ξ))⁻¹) +
  .sum fun n : ℕ => ENNReal.ofReal (vonMangoldt n) • .dirac (Real.log n)

/-- A real test function on `ξ > 0`. -/
structure IsPos (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  compact : HasCompactSupport h
  pos : tsupport h ⊆ Ioi 0

namespace IsPos

variable {h : ℝ → ℝ} (H : IsPos h)
include H

theorem zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : h u = 0 := image_eq_zero_of_notMem_tsupport fun hm => absurd (H.pos hm) (not_lt.2 hu)

theorem exists_gap : ∃ δ > 0, ∀ u < δ, h u = 0 := by
  by_cases hne : (tsupport h).Nonempty
  · obtain ⟨δ, hδ, hle⟩ := H.compact.exists_isMinOn hne continuousOn_id
    exact ⟨δ, H.pos hδ, fun u hu => image_eq_zero_of_notMem_tsupport fun hm => absurd (hle hm) (not_le.2 hu)⟩
  · rw [Set.not_nonempty_iff_eq_empty, tsupport_eq_empty_iff] at hne
    exact ⟨1, one_pos, fun u _ => by rw [hne]; rfl⟩

theorem continuous : Continuous h := H.smooth.continuous

theorem integrable : Integrable h := H.continuous.integrable_of_hasCompactSupport H.compact

/-- As a Schwartz function. -/
def toS : SchwartzMap ℝ ℂ := (H.compact.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp H.smooth)

theorem toS_apply (u : ℝ) : H.toS u = (h u : ℂ) := rfl

/-- Its Fourier transform. -/
def φ : SchwartzMap ℝ ℂ := 𝓕 H.toS

theorem φ_apply (y : ℝ) : H.φ y = 𝓕 (fun u => (h u : ℂ)) y := by
  rw [φ, SchwartzMap.fourier_coe]; rfl

theorem inversion (u : ℝ) : ∫ y, H.φ y * Complex.exp (2 * Real.pi * y * u * Complex.I) = h u := by
  have h1 : 𝓕⁻ (𝓕 (fun u => (h u : ℂ))) u = (h u : ℂ) := by
    refine congrFun (Continuous.fourierInv_fourier_eq (Complex.continuous_ofReal.comp H.continuous) H.integrable.ofReal ?_) u
    have := H.φ.integrable (μ := volume)
    exact this.congr (Eventually.of_forall fun y => H.φ_apply y)
  rw [← h1, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [H.φ_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

theorem integral_φ : ∫ y, H.φ y = 0 := by
  have := H.inversion 0
  rw [H.zero_of_nonpos le_rfl] at this
  simpa using this

theorem integral_cos {u : ℝ} (hu : 0 < u) : ∫ y, H.φ y * (Real.cos (-(2 * Real.pi) * y * u) : ℂ) = h u / 2 := by
  have h1 := H.inversion u
  have h2 := H.inversion (-u)
  rw [H.zero_of_nonpos (by linarith)] at h2
  have hi : ∀ v : ℝ, Integrable fun y => H.φ y * Complex.exp (2 * Real.pi * y * v * Complex.I) := fun v => by
    refine (H.φ.integrable (μ := volume)).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun y => le_of_eq ?_)
    rw [show (2 * Real.pi * y * v * Complex.I : ℂ) = ((2 * Real.pi * y * v : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h3 : (fun y => H.φ y * (Real.cos (-(2 * Real.pi) * y * u) : ℂ)) = fun y => (H.φ y * Complex.exp (2 * Real.pi * y * u * Complex.I) + H.φ y * Complex.exp (2 * Real.pi * y * (-u : ℝ) * Complex.I)) / 2 := by
    funext y
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    rw [show -(2 * Real.pi) * (y : ℂ) * u * Complex.I = 2 * Real.pi * y * -u * Complex.I by ring, show -(-(2 * Real.pi) * (y : ℂ) * u) * Complex.I = 2 * Real.pi * y * u * Complex.I by ring]
    ring
  rw [h3, integral_div, integral_add (hi u) (hi (-u)), h1, h2]
  simp

/-- One term of the kernel's series. -/
theorem integral_term (n : ℕ) : ∫ y, H.φ y * (termK n (-(2 * Real.pi) * y) : ℂ) = ∫ u in Ioi (0 : ℝ), ((2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (-(h u / 2)) : ℝ) : ℂ) := by
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hb
  have hb0 : 0 < b := by positivity
  let F : ℝ → ℝ → ℂ := fun y u => H.φ y * ((2 * Real.exp (-b * u) * (1 - Real.cos (-(2 * Real.pi) * y * u)) : ℝ) : ℂ)
  have hexp : Integrable (fun u : ℝ => (4 * Real.exp (-b * u) : ℝ)) (volume.restrict (Ioi 0)) := (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 4
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    refine ((H.φ.integrable (μ := volume)).norm.mul_prod hexp).mono' ?_ (Eventually.of_forall fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have : Continuous H.φ := H.φ.continuous
      simp only [Function.uncurry_def, F]; fun_prop
    · simp only [Function.uncurry, F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h1 := Real.neg_one_le_cos (-(2 * Real.pi) * z.1 * z.2)
      have h2 := Real.cos_le_one (-(2 * Real.pi) * z.1 * z.2)
      have h3 := Real.exp_pos (-b * z.2)
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      nlinarith
  calc ∫ y, H.φ y * (termK n (-(2 * Real.pi) * y) : ℂ) = ∫ y, ∫ u in Ioi (0 : ℝ), F y u := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [F]
        rw [integral_const_mul, integral_complex_ofReal, termK_eq_integral_vendored]
    _ = ∫ u in Ioi (0 : ℝ), ∫ y, F y u := integral_integral_swap hF
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        simp only [F]
        have h4 : (fun y => H.φ y * ((2 * Real.exp (-b * u) * (1 - Real.cos (-(2 * Real.pi) * y * u)) : ℝ) : ℂ)) = fun y => (2 * Real.exp (-b * u) : ℂ) * (H.φ y - H.φ y * (Real.cos (-(2 * Real.pi) * y * u) : ℂ)) := by
          funext y; push_cast; ring
        have hc : Integrable fun y => H.φ y * (Real.cos (-(2 * Real.pi) * y * u) : ℂ) :=
          (H.φ.integrable (μ := volume)).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun y => by rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
        rw [h4, integral_const_mul, integral_sub (H.φ.integrable (μ := volume)) hc, H.integral_φ, H.integral_cos hu]
        push_cast; ring

theorem termK_le (n : ℕ) (τ : ℝ) : termK n τ ≤ τ ^ 2 * (1 / ((n : ℝ) + 1 / 4) ^ 3) := by
  have ha : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  unfold termK
  rw [div_sub_div _ _ ha.ne' (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg τ) (pow_pos ha 3).le, mul_nonneg (mul_nonneg (sq_nonneg τ) (sq_nonneg τ)) ha.le, pow_pos ha 4]

/-- **The kernel against `φ`, term by term.** -/
theorem hasSum_kernel : HasSum (fun n : ℕ => ∫ y, H.φ y * (termK n (-(2 * Real.pi) * y) : ℂ)) (∫ y, H.φ y * (archKernel (-(2 * Real.pi) * y) : ℂ)) := by
  have hsq : Integrable fun y => ‖H.φ y‖ * (-(2 * Real.pi) * y) ^ 2 := by
    refine ((H.φ.integrable_pow_mul volume 2).const_mul ((2 * Real.pi) ^ 2)).congr (Eventually.of_forall fun y => ?_)
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hle : ∀ n y, ‖H.φ y * (termK n (-(2 * Real.pi) * y) : ℂ)‖ ≤ ‖H.φ y‖ * (-(2 * Real.pi) * y) ^ 2 * (1 / ((n : ℝ) + 1 / 4) ^ 3) := fun n y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (RH.Thesis.CC.termK_nonneg n _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (termK_le H n _) (norm_nonneg _)
  have hint : ∀ n, Integrable fun y => H.φ y * (termK n (-(2 * Real.pi) * y) : ℂ) := fun n => by
    refine (hsq.mul_const (1 / ((n : ℝ) + 1 / 4) ^ 3)).mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall (hle n))
    exact H.φ.continuous.mul (Complex.continuous_ofReal.comp ((termK_continuous n).comp (by fun_prop)))
  have hsum : Summable fun n : ℕ => ∫ y, ‖H.φ y * (termK n (-(2 * Real.pi) * y) : ℂ)‖ := by
    have h3 : Summable fun n : ℕ => (∫ y, ‖H.φ y‖ * (-(2 * Real.pi) * y) ^ 2) * (1 / ((n : ℝ) + 1 / 4) ^ 3) := by
      refine Summable.mul_left _ ?_
      have := (Real.summable_one_div_nat_add_rpow (1 / 4) 3).2 (by norm_num)
      refine this.congr fun n => ?_
      rw [abs_of_pos (by positivity)]
      norm_cast
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_) h3
    rw [← integral_mul_const]
    exact integral_mono (hint n).norm (hsq.mul_const _) (hle n)
  have h4 := hasSum_integral_of_summable_integral_norm hint hsum
  have h5 : ∀ y, ∑' n, H.φ y * (termK n (-(2 * Real.pi) * y) : ℂ) = H.φ y * (archKernel (-(2 * Real.pi) * y) : ℂ) - H.φ y * archKernel 0 := fun y => by
    rw [tsum_mul_left, ← Complex.ofReal_tsum, (hasSum_termK _).tsum_eq]; push_cast; ring
  have h6 : Integrable fun y => H.φ y * (archKernel (-(2 * Real.pi) * y) : ℂ) := by
    have h7 : Integrable fun y => ∑' n, H.φ y * (termK n (-(2 * Real.pi) * y) : ℂ) := by
      refine ((hsq.mul_const (∑' n : ℕ, (1 / ((n : ℝ) + 1 / 4) ^ 3)))).mono' ?_ (Eventually.of_forall fun y => ?_)
      · simp only [h5]
        have hk : Continuous fun y : ℝ => archKernel (-(2 * Real.pi) * y) := RH.ArchEnclosure.continuous_archKernel.comp (by fun_prop)
        exact ((H.φ.continuous.mul (Complex.continuous_ofReal.comp hk)).sub (H.φ.continuous.mul continuous_const)).aestronglyMeasurable
      · have hs3 : Summable fun n : ℕ => (1 / ((n : ℝ) + 1 / 4) ^ 3) := by
          have := (Real.summable_one_div_nat_add_rpow (1 / 4) 3).2 (by norm_num)
          refine this.congr fun n => ?_
          rw [abs_of_pos (by positivity)]; norm_cast
        rw [← tsum_mul_left]
        exact tsum_of_norm_bounded (hs3.mul_left _).hasSum fun n => hle n y
    simp only [h5] at h7
    refine (h7.add ((H.φ.integrable (μ := volume)).mul_const (archKernel 0 : ℂ))).congr (Eventually.of_forall fun y => ?_)
    simp
  simp only [h5] at h4
  rw [integral_sub h6 ((H.φ.integrable (μ := volume)).mul_const _), integral_mul_const, H.integral_φ, zero_mul, sub_zero] at h4
  exact h4

/-- The series summed on the other side: the Lévy weight. -/
theorem hasSum_levy : HasSum (fun n : ℕ => ∫ u in Ioi (0 : ℝ), ((2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (-(h u / 2)) : ℝ) : ℂ)) (∫ u in Ioi (0 : ℝ), ((-(levyW u * h u / 2) : ℝ) : ℂ)) := by
  obtain ⟨δ, hδ, hz⟩ := H.exists_gap
  have hle : ∀ (n : ℕ) (u : ℝ), ‖((2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (-(h u / 2)) : ℝ) : ℂ)‖ ≤ |h u| * Real.exp (-(2 * (n : ℝ) + 1 / 2) * δ) := fun n u => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_two, abs_mul, abs_two, abs_of_pos (Real.exp_pos _)]
    by_cases hu : u < δ
    · rw [hz u hu]; simp
    · have h1 : Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) ≤ Real.exp (-(2 * (n : ℝ) + 1 / 2) * δ) := Real.exp_le_exp.2 (by nlinarith [not_lt.1 hu, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      nlinarith [abs_nonneg (h u), mul_le_mul_of_nonneg_left h1 (abs_nonneg (h u))]
  have hint : ∀ n : ℕ, Integrable (fun u => ((2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (-(h u / 2)) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := fun n => by
    refine ((H.integrable.abs.mul_const (Real.exp (-(2 * (n : ℝ) + 1 / 2) * δ))).mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall (hle n))).restrict
    have := H.continuous; fun_prop
  have hsum : Summable fun n : ℕ => ∫ u in Ioi (0 : ℝ), ‖((2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (-(h u / 2)) : ℝ) : ℂ)‖ := by
    have h3 : Summable fun n : ℕ => (∫ u in Ioi (0 : ℝ), |h u|) * Real.exp (-(2 * (n : ℝ) + 1 / 2) * δ) := by
      refine Summable.mul_left _ ?_
      have h4 := (summable_geometric_of_lt_one (Real.exp_pos (-2 * δ)).le (exp_lt_one_of_neg (by linarith))).mul_left (Real.exp (-δ / 2))
      refine h4.congr fun n => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _) (fun n => ?_) h3
    rw [← integral_mul_const]
    exact integral_mono (hint n).norm (H.integrable.abs.mul_const _).restrict (hle n)
  have h5 := hasSum_integral_of_summable_integral_norm hint hsum
  have h7 : (∫ u in Ioi (0 : ℝ), ((-(levyW u * h u / 2) : ℝ) : ℂ)) = ∫ u in Ioi (0 : ℝ), ∑' n : ℕ, ((2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (-(h u / 2)) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have h6 := ((levyW_hasSum hu).mul_right (-(h u / 2))).tsum_eq
    rw [← Complex.ofReal_tsum, h6]; congr 1; ring
  rw [h7]; exact h5

/-- **The infinite place on a test function supported in `ξ > 0`**: the density `w/2`, with a minus sign. -/
theorem archTerm_eq : archTerm (fun u => (h u : ℂ)) = ((-∫ u in Ioi (0 : ℝ), levyW u * h u / 2 : ℝ) : ℂ) := by
  have h1 : (∫ y, H.φ y * (archKernel (-(2 * Real.pi) * y) : ℂ)) = ∫ u in Ioi (0 : ℝ), ((-(levyW u * h u / 2) : ℝ) : ℂ) := by
    have h2 := H.hasSum_kernel
    simp only [H.integral_term] at h2
    exact h2.unique H.hasSum_levy
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set G : ℝ → ℂ := fun r => mellinHat (fun u => (h u : ℂ)) (1 / 2 + Complex.I * r) * ((((logDeriv Complex.Gamma (1 / 4 + Complex.I * r / 2)).re - Real.log Real.pi : ℝ) : ℂ)) with hG
  have h3 : ∀ y : ℝ, G (-(2 * Real.pi) * y) = H.φ y * (archKernel (-(2 * Real.pi) * y) : ℂ) := fun y => by
    simp only [hG]
    congr 1
    · rw [H.φ_apply, Real.fourier_eq', mellinHat]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [mul_comm]; congr 2; push_cast; ring
    · congr 1
      unfold archKernel Complex.digamma
      congr 4; push_cast; ring
  have h4 := Measure.integral_comp_mul_left G (-(2 * Real.pi))
  simp only [h3] at h4
  rw [h1, abs_inv, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h4
  have h5 : archTerm (fun u => (h u : ℂ)) = ((2 * Real.pi)⁻¹ : ℝ) • ∫ r, G r := by
    rw [archTerm, Complex.real_smul, one_div]
    congr 1; push_cast; rfl
  rw [h5, ← h4, integral_complex_ofReal, integral_neg]

end IsPos

/-! ## 2. Their explicit formula -/

variable {A : ℝ → ℝ}

theorem IsPos.mul_exp (H : IsPos A) (c : ℝ) : IsPos fun ξ => A ξ * Real.exp (c * ξ) where
  smooth := H.smooth.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  compact := H.compact.mul_right
  pos := (closure_mono (Function.support_mul_subset_left _ _)).trans H.pos

theorem mellin_shift (A : ℝ → ℝ) (z : ℂ) : mellinHat (fun ξ => ((A ξ * Real.exp (1 / 2 * ξ) : ℝ) : ℂ)) z = ∫ ξ : ℝ, (A ξ : ℂ) * Complex.exp (z * ξ) := by
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  push_cast
  rw [mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- The primes. -/
theorem prime_part (H : IsPos A) : primeSum (fun ξ => ((A ξ * Real.exp (1 / 2 * ξ) : ℝ) : ℂ)) = ((∑' n : ℕ, vonMangoldt n * A (Real.log n) : ℝ) : ℂ) := by
  rw [primeSum, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : A (-Real.log n) = 0 := H.zero_of_nonpos (neg_nonpos.2 (Real.log_nonneg (by exact_mod_cast hn)))
    have h2 : Real.exp (1 / 2 * Real.log n) = √n := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h0, mul_comm]
    have h3 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    rw [h1, zero_mul, Complex.ofReal_zero, add_zero, h2, ← Complex.ofReal_mul]
    congr 1; field_simp

theorem finite_logs (H : IsPos A) : {n : ℕ | A (Real.log n) ≠ 0}.Finite := by
  obtain ⟨R, hR⟩ := H.compact.isBounded.subset_closedBall 0
  refine (Set.finite_le_nat ⌊Real.exp R⌋₊).subset fun n hn => ?_
  have h1 := hR (subset_tsupport _ hn)
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact Nat.zero_le _
  · exact Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast h0)).1 (le_of_abs_le h1))

/-- **The integral against their prime measure**: the density of the infinite place, and the prime powers. -/
theorem integral_primeMeasure (H : IsPos A) : ∫ ξ, A ξ ∂primeMeasure = (∫ ξ in Ioi (0 : ℝ), (1 - Real.exp (-2 * ξ))⁻¹ * A ξ) + ∑' n : ℕ, vonMangoldt n * A (Real.log n) := by
  have hpos : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-2 * ξ))⁻¹ := fun ξ hξ => inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (by have : 0 < ξ := hξ; linarith)))
  have hm : Measurable fun ξ : ℝ => (1 - Real.exp (-2 * ξ))⁻¹ := by fun_prop
  obtain ⟨δ, hδ, hz⟩ := H.exists_gap
  have hi1 : Integrable (fun ξ => (1 - Real.exp (-2 * ξ))⁻¹ * A ξ) (volume.restrict (Ioi 0)) := by
    refine ((H.integrable.abs.const_mul (1 - Real.exp (-2 * δ))⁻¹).restrict).mono' (hm.aestronglyMeasurable.mul H.continuous.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioi).mono fun ξ hξ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos ξ hξ)]
    by_cases hu : ξ < δ
    · rw [hz ξ hu]; simp
    · refine mul_le_mul_of_nonneg_right (inv_anti₀ (sub_pos.2 (exp_lt_one_of_neg (by linarith))) ?_) (abs_nonneg _)
      linarith [Real.exp_le_exp.2 (show -2 * ξ ≤ -2 * δ by linarith [not_lt.1 hu])]
  have hf : ∀ᵐ ξ ∂volume.restrict (Ioi (0 : ℝ)), ENNReal.ofReal (1 - Real.exp (-2 * ξ))⁻¹ < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e1 : ∀ᵐ ξ ∂volume.restrict (Ioi (0 : ℝ)), (ENNReal.ofReal (1 - Real.exp (-2 * ξ))⁻¹).toReal • A ξ = (1 - Real.exp (-2 * ξ))⁻¹ * A ξ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun ξ hξ => by rw [ENNReal.toReal_ofReal (hpos ξ hξ), smul_eq_mul]
  have hI1 : Integrable A ((volume.restrict (Ioi 0)).withDensity fun ξ => .ofReal (1 - Real.exp (-2 * ξ))⁻¹) :=
    (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal hf).2 (hi1.congr (e1.mono fun _ h => h.symm))
  have hsupp : ∀ n ∉ (finite_logs H).toFinset, A (Real.log n) = 0 := fun n hn => by simpa using hn
  have hI2 : Integrable A (.sum fun n : ℕ => ENNReal.ofReal (vonMangoldt n) • .dirac (Real.log n)) := by
    refine ⟨H.continuous.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    have e2 : ∀ n : ℕ, ∫⁻ ξ, ‖A ξ‖ₑ ∂(ENNReal.ofReal (vonMangoldt n) • Measure.dirac (Real.log n)) = ENNReal.ofReal (vonMangoldt n) * ‖A (Real.log n)‖ₑ := fun n => by
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    simp only [e2]
    rw [tsum_eq_sum (s := (finite_logs H).toFinset) fun n hn => by rw [hsupp n hn]; simp]
    exact ENNReal.sum_lt_top.2 fun n _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
  rw [primeMeasure, integral_add_measure hI1 hI2, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal hf, integral_congr_ae e1, integral_sum_measure hI2]
  congr 1
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal vonMangoldt_nonneg, smul_eq_mul]

/-- **Their explicit formula, from the tree's**: over the zeros of `ζ` in the strip, `Σ m_ρ ∫ A e^{ρξ} = ∫ A + ∫ e^ξ A − ∫ A d(primeMeasure)`. -/
theorem explicit_primeMeasure (H : IsPos A) : HasSum (fun ρ : {s : ℂ // IsCriticalZero s} => (zeroMult ρ.1 : ℂ) * ∫ ξ : ℝ, (A ξ : ℂ) * Complex.exp (ρ.1 * ξ))
    (((∫ ξ, A ξ) + (∫ ξ, Real.exp ξ * A ξ) - ∫ ξ, A ξ ∂primeMeasure : ℝ) : ℂ) := by
  have H' := H.mul_exp (1 / 2)
  have h1 := RH.P2M.ConnesRZ.explicit_formula (fun ξ => ((A ξ * Real.exp (1 / 2 * ξ) : ℝ) : ℂ)) ⟨Complex.ofRealCLM.contDiff.comp H'.smooth, H'.compact.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero⟩
  simp only [mellin_shift] at h1
  convert h1 using 1
  rw [weilDistribution, mellin_shift, mellin_shift, prime_part H, H'.archTerm_eq, integral_primeMeasure H]
  have e0 : (∫ ξ : ℝ, (A ξ : ℂ) * Complex.exp (0 * ξ)) = ((∫ ξ, A ξ : ℝ) : ℂ) := by simp [integral_complex_ofReal]
  have e1 : (∫ ξ : ℝ, (A ξ : ℂ) * Complex.exp (1 * ξ)) = ((∫ ξ, Real.exp ξ * A ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only; push_cast; rw [one_mul, mul_comm]
  have e2 : (∫ u in Ioi (0 : ℝ), levyW u * (A u * Real.exp (1 / 2 * u)) / 2) = ∫ ξ in Ioi (0 : ℝ), (1 - Real.exp (-2 * ξ))⁻¹ * A ξ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have e3 : Real.exp (-u / 2) * Real.exp (1 / 2 * u) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have e4 : levyW u * (A u * Real.exp (1 / 2 * u)) / 2 = (Real.exp (-u / 2) * Real.exp (1 / 2 * u)) * ((1 - Real.exp (-2 * u))⁻¹ * A u) := by unfold levyW; ring
    simp only [e4, e3, one_mul]
  rw [e0, e1, e2]
  push_cast; ring

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.IsPos.archTerm_eq
#print axioms RH.MeetIntegers.explicit_primeMeasure
