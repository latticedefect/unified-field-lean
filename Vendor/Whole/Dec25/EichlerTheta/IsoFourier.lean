import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.HarmFourierN

/-!
# The Fourier transform of a Gaussian times `ℓ_a(v)ⁿ`, `a` isotropic, and the `S`-law of its theta series

Part B1 of Eichler's link at level 2 (the modular side), in every dimension `d`.

**Used by name.** `RH.ThetaEveryRank.Harm.fourier_kernel` (the Fourier transform of the Gaussian kernel at `−1/τ`),
`gauss`, `gauss1`, `hasLineDerivAt_gauss`, `inner_temperate` (`ThetaEveryRank/HarmFourierN.lean`); Mathlib's
`SchwartzMap.lineDerivOp_fourier_eq` (`∂_e 𝓕 g = 𝓕(−2πi ⟨·, e⟩ g)`); the corpus' `thetaKernel`, `thetaKernel_apply`
(`WittSixteen/RankEight/SPn/ThetaTransform.lean`) and Poisson summation over any full lattice,
`SPPort.SchwartzMap.poissonSummation_lattice` (`LeechLattice/SP/CohnElkies/PoissonSummationGeneral.lean`), as
`RH.ThetaEveryRank.harm_transform_S` uses it; `RH.ThetaEveryRank.wSeries`, `wTerm`.

**Here.**
* `isoForm a v = ∑ aᵢ vᵢ` for `a : Fin d → ℂ`; `IsIso a` (`∑ aᵢ² = 0`); **`isoSpan d n`**, the `ℂ`-span of the functions
  `v ↦ isoForm a v ^ n` with `a` isotropic (B1).
* `isoKer a hτ n`, the Schwartz map `v ↦ ℓ_a(v)ⁿ e^{πi(−1/τ)‖v‖²}` (`isoKer_apply`), built by `n` multiplications by
  `⟨·, Re a⟩ + i⟨·, Im a⟩`.
* **`fourier_isoKer`**: for `a` isotropic, `𝓕(ℓ_aⁿ e^{πi(−1/τ)‖·‖²})(ξ) = (τ/i)^{d/2} (−τ)ⁿ ℓ_a(ξ)ⁿ e^{πiτ‖ξ‖²}`. One line
  derivative per power: `ℓ_a(Re a) + i ℓ_a(Im a) = ∑ aᵢ² = 0` kills the derivative of `ℓ_aⁿ` (`isoForm_iso`).
* **`exists_isoSchwartz`**: the same for every `P ∈ isoSpan d n`; **`iso_transform_S`**: for every full lattice `L`,
  `Θ_{L,P}(−1/τ) = covol(L)⁻¹ (τ/i)^{d/2} (−τ)ⁿ Θ_{L*,P}(τ)`.
* On the span: `norm_le_of_mem_isoSpan` (`‖P v‖ ≤ K (1 + ‖v‖²)ⁿ`), `isoSpan_comp_smul` (`P(t·)` is in it),
  `isoSpan_neg` (`P(−v) = (−1)ⁿ P(v)`), `isoSpan_zero` (`P(0) = 0` for `n ≥ 1`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerTheta

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify
open RH.ThetaEveryRank RH.ThetaEveryRank.Harm
open scoped RealInnerProductSpace SchwartzMap FourierTransform
open Complex LineDeriv SchwartzMap

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-! ## 1. Isotropic linear forms -/

/-- `ℓ_a(v) = ∑ aᵢ vᵢ`. -/
def isoForm (a : Fin d → ℂ) (v : ℝᵈ) : ℂ := ∑ i, a i * (v i : ℂ)

/-- `a` is isotropic: `∑ aᵢ² = 0`. -/
def IsIso (a : Fin d → ℂ) : Prop := ∑ i, a i ^ 2 = 0

/-- **The weights of degree `n`**: the `ℂ`-span of `v ↦ ℓ_a(v)ⁿ`, `a` isotropic. -/
def isoSpan (d n : ℕ) : Submodule ℂ (EuclideanSpace ℝ (Fin d) → ℂ) :=
  Submodule.span ℂ {P | ∃ a : Fin d → ℂ, IsIso a ∧ P = fun v => isoForm a v ^ n}

/-- The real part of `a`, a vector of `ℝᵈ`. -/
def rePart (a : Fin d → ℂ) : ℝᵈ := WithLp.toLp 2 fun i => (a i).re

/-- The imaginary part of `a`, a vector of `ℝᵈ`. -/
def imPart (a : Fin d → ℂ) : ℝᵈ := WithLp.toLp 2 fun i => (a i).im

theorem isoForm_add_smul (a : Fin d → ℂ) (ξ e : ℝᵈ) (t : ℝ) :
    isoForm a (ξ + t • e) = isoForm a ξ + (t : ℂ) * isoForm a e := by
  simp only [isoForm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem isoForm_eq_inner (a : Fin d → ℂ) (v : ℝᵈ) :
    isoForm a v = ((⟪v, rePart a⟫ : ℝ) : ℂ) + Complex.I * ((⟪v, imPart a⟫ : ℝ) : ℂ) := by
  simp only [isoForm, rePart, imPart, PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  linear_combination (↑(v i) : ℂ) * (Complex.re_add_im (a i)).symm

/-- **Isotropy kills the derivative of `ℓ_aⁿ`**: `ℓ_a(Re a) + i ℓ_a(Im a) = ∑ aᵢ² = 0`. -/
theorem isoForm_iso {a : Fin d → ℂ} (ha : IsIso a) :
    isoForm a (rePart a) + Complex.I * isoForm a (imPart a) = 0 := by
  rw [← ha]
  simp only [isoForm, rePart, imPart, PiLp.toLp_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (a i) * Complex.re_add_im (a i)

/-! ## 2. The kernel `ℓ_aⁿ e^{πi(−1/τ)‖v‖²}` and its Fourier transform -/

/-- The Schwartz map `v ↦ ℓ_a(v)ⁿ e^{πi(−1/τ)‖v‖²}`. -/
def isoKer (a : Fin d → ℂ) {τ : ℂ} (hτ : 0 < τ.im) : ℕ → 𝓢(ℝᵈ, ℂ)
  | 0 => thetaKernel (-1 / τ) (neg_one_div_im_pos hτ)
  | n + 1 => smulLeftCLM ℂ (inner ℝ · (rePart a)) (isoKer a hτ n) +
      Complex.I • smulLeftCLM ℂ (inner ℝ · (imPart a)) (isoKer a hτ n)

theorem isoKer_apply (a : Fin d → ℂ) {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) (v : ℝᵈ) :
    isoKer a hτ n v =
      isoForm a v ^ n * Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 / τ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) := by
  induction n with
  | zero => simp [isoKer]
  | succ n ih =>
    rw [isoKer, add_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (inner_temperate _),
      SchwartzMap.smulLeftCLM_apply_apply (inner_temperate _), ih, isoForm_eq_inner a v]
    simp only [Complex.real_smul, smul_eq_mul]
    ring

/-- The line derivative of `ℓ_aⁿ · gauss C s`. -/
theorem hasLineDerivAt_pow_gauss (a : Fin d → ℂ) (C s : ℂ) (ξ e : ℝᵈ) (n : ℕ) :
    HasLineDerivAt ℝ (fun η => isoForm a η ^ n * gauss C s η)
      ((n : ℂ) * isoForm a ξ ^ (n - 1) * isoForm a e * gauss C s ξ + isoForm a ξ ^ n * gauss1 C s e ξ) ξ e := by
  unfold HasLineDerivAt
  have hl : HasDerivAt (fun t : ℝ => isoForm a (ξ + t • e)) (isoForm a e) 0 := by
    have hfun : (fun t : ℝ => isoForm a (ξ + t • e)) = fun t : ℝ => isoForm a ξ + (t : ℂ) * isoForm a e :=
      funext fun t => isoForm_add_smul a ξ e t
    rw [hfun]
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (isoForm a e)).const_add (isoForm a ξ)
    simpa using h
  have hg : HasDerivAt (fun t : ℝ => gauss C s (ξ + t • e)) (gauss1 C s e ξ) 0 := hasLineDerivAt_gauss C s ξ e
  refine ((hl.fun_pow n).fun_mul hg).congr_deriv ?_
  simp

/-- `(−2πi) 𝓕(⟨·, e⟩ K)(ξ)` is the line derivative of `𝓕 K` along `e`. -/
theorem fourier_smulLeft_apply (K : 𝓢(ℝᵈ, ℂ)) (e ξ : ℝᵈ) :
    -(2 * (Real.pi : ℂ) * Complex.I) * (𝓕 (smulLeftCLM ℂ (inner ℝ · e) K) : 𝓢(ℝᵈ, ℂ)) ξ =
      lineDeriv ℝ ((𝓕 K : 𝓢(ℝᵈ, ℂ)) : ℝᵈ → ℂ) ξ e := by
  have h := congrArg (fun F : 𝓢(ℝᵈ, ℂ) => F ξ) (lineDerivOp_fourier_eq K e)
  simp only [lineDerivOp_apply] at h
  rw [h, FourierSMul.fourier_smul, smul_apply, smul_eq_mul]

/-- **The Fourier transform of `ℓ_aⁿ e^{πi(−1/τ)‖v‖²}`, `a` isotropic**: `ξ ↦ ℓ_a(ξ)ⁿ (τ/i)^{d/2} (−τ)ⁿ e^{πiτ‖ξ‖²}`. -/
theorem fourier_isoKer {a : Fin d → ℂ} (ha : IsIso a) {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) :
    ((𝓕 (isoKer a hτ n) : 𝓢(ℝᵈ, ℂ)) : ℝᵈ → ℂ) = fun ξ => isoForm a ξ ^ n * gauss ((τ / Complex.I) ^ ((d : ℂ) / 2) * (-τ) ^ n) τ ξ := by
  have hne : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero this) Complex.I_ne_zero)
  induction n with
  | zero =>
    funext ξ
    show 𝓕 (thetaKernel (-1 / τ) (neg_one_div_im_pos hτ)) ξ = _
    rw [fourier_kernel hτ ξ]
    simp [gauss]
  | succ n ih =>
    funext ξ
    apply mul_left_cancel₀ hne
    have hb := fourier_smulLeft_apply (isoKer a hτ n) (rePart a) ξ
    have hc := fourier_smulLeft_apply (isoKer a hτ n) (imPart a) ξ
    rw [ih, (hasLineDerivAt_pow_gauss a _ τ ξ _ n).lineDeriv] at hb hc
    have hiso := isoForm_iso ha
    have heq := isoForm_eq_inner a ξ
    rw [isoKer, FourierAdd.fourier_add, FourierSMul.fourier_smul, add_apply, smul_apply, smul_eq_mul]
    simp only [gauss, gauss1] at hb hc ⊢
    linear_combination hb + Complex.I * hc
      + ((n : ℂ) * isoForm a ξ ^ (n - 1) * ((τ / Complex.I) ^ ((d : ℂ) / 2) * (-τ) ^ n) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) * hiso
      - (isoForm a ξ ^ n * (2 * (Real.pi : ℂ) * Complex.I * τ) * ((τ / Complex.I) ^ ((d : ℂ) / 2) * (-τ) ^ n) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) * heq

theorem fourier_isoKer_apply {a : Fin d → ℂ} (ha : IsIso a) {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) (ξ : ℝᵈ) :
    (𝓕 (isoKer a hτ n) : 𝓢(ℝᵈ, ℂ)) ξ = (τ / Complex.I) ^ ((d : ℂ) / 2) * (-τ) ^ n * isoForm a ξ ^ n *
      Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  rw [fourier_isoKer ha hτ n]
  simp only [gauss]
  ring

/-! ## 3. Every weight of the span -/

theorem fourier_zero_schwartz (ξ : ℝᵈ) : (𝓕 (0 : 𝓢(ℝᵈ, ℂ)) : 𝓢(ℝᵈ, ℂ)) ξ = 0 := by
  have h : (0 : 𝓢(ℝᵈ, ℂ)) = (0 : ℂ) • (0 : 𝓢(ℝᵈ, ℂ)) := (zero_smul ℂ _).symm
  rw [h, FourierSMul.fourier_smul, zero_smul]
  rfl

/-- **Every weight `P ∈ isoSpan d n`** gives a Schwartz function `P(v) e^{πi(−1/τ)‖v‖²}` whose Fourier transform is
`(τ/i)^{d/2} (−τ)ⁿ P(ξ) e^{πiτ‖ξ‖²}`. -/
theorem exists_isoSchwartz {n : ℕ} {P : ℝᵈ → ℂ} (hP : P ∈ isoSpan d n) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ f : 𝓢(ℝᵈ, ℂ),
      (∀ v, f v = P v * Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 / τ) * ((‖v‖ ^ 2 : ℝ) : ℂ))) ∧
      ∀ ξ, (𝓕 f : 𝓢(ℝᵈ, ℂ)) ξ = (τ / Complex.I) ^ ((d : ℂ) / 2) * (-τ) ^ n * P ξ *
        Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a, ha, rfl⟩ := hP
    exact ⟨isoKer a hτ n, isoKer_apply a hτ n, fourier_isoKer_apply ha hτ n⟩
  | zero =>
    refine ⟨0, fun v => ?_, fun ξ => ?_⟩
    · simp
    · rw [fourier_zero_schwartz]
      simp
  | add P Q _ _ hP hQ =>
    obtain ⟨f, hf1, hf2⟩ := hP
    obtain ⟨g, hg1, hg2⟩ := hQ
    refine ⟨f + g, fun v => ?_, fun ξ => ?_⟩
    · rw [add_apply, hf1, hg1, Pi.add_apply]
      ring
    · rw [FourierAdd.fourier_add, add_apply, hf2, hg2, Pi.add_apply]
      ring
  | smul c P _ hP =>
    obtain ⟨f, hf1, hf2⟩ := hP
    refine ⟨c • f, fun v => ?_, fun ξ => ?_⟩
    · rw [smul_apply, hf1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    · rw [FourierSMul.fourier_smul, smul_apply, hf2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring

/-- **The `S`-law of an isotropic weight**, by one Poisson summation: for every full lattice `L ⊂ ℝᵈ` and `P ∈ isoSpan d n`,
`Θ_{L,P}(−1/τ) = covol(L)⁻¹ (τ/i)^{d/2} (−τ)ⁿ Θ_{L*,P}(τ)`. -/
theorem iso_transform_S (L : Submodule ℤ ℝᵈ) [DiscreteTopology L] [IsZLattice ℝ L] {n : ℕ} {P : ℝᵈ → ℂ}
    (hP : P ∈ isoSpan d n) {τ : ℂ} (hτ : 0 < τ.im) :
    wSeries L P (-1 / τ) = (1 / ZLattice.covolume L MeasureTheory.volume) *
      ((τ / Complex.I) ^ ((d : ℂ) / 2) * (-τ) ^ n) * wSeries (DualLattice L) P τ := by
  obtain ⟨f, hf1, hf2⟩ := exists_isoSchwartz hP hτ
  have hps := SPPort.SchwartzMap.poissonSummation_lattice (d := d) (L := L) (f := f) (v := 0)
  have hlhs : (∑' ℓ : L, f (0 + (ℓ : ℝᵈ))) = wSeries L P (-1 / τ) := by
    unfold wSeries
    refine tsum_congr fun ℓ => ?_
    rw [zero_add, hf1, wTerm, thetaTerm]
    ring_nf
  rw [hlhs] at hps
  rw [hps]
  unfold wSeries
  conv_rhs => rw [mul_assoc, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro m
  have hm : 𝓕 (fun x : ℝᵈ => f x) m = (𝓕 f : 𝓢(ℝᵈ, ℂ)) m := rfl
  rw [hm, hf2]
  simp [wTerm, thetaTerm]
  ring_nf

/-! ## 4. The span: growth, scaling, parity, value at `0` -/

theorem norm_isoForm_le (a : Fin d → ℂ) (v : ℝᵈ) : ‖isoForm a v‖ ≤ (∑ i, ‖a i‖) * ‖v‖ := by
  unfold isoForm
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)

/-- **Polynomial growth**: `‖P v‖ ≤ K (1 + ‖v‖²)ⁿ` for `P ∈ isoSpan d n`. -/
theorem norm_le_of_mem_isoSpan {n : ℕ} {P : ℝᵈ → ℂ} (hP : P ∈ isoSpan d n) :
    ∃ K : ℝ, ∀ v, ‖P v‖ ≤ K * (1 + ‖v‖ ^ 2) ^ n := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a, -, rfl⟩ := hP
    refine ⟨(∑ i, ‖a i‖) ^ n, fun v => ?_⟩
    rw [norm_pow, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_isoForm_le a v).trans ?_) n
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  | zero => exact ⟨0, fun v => by simp⟩
  | add P Q _ _ hP hQ =>
    obtain ⟨K₁, h₁⟩ := hP
    obtain ⟨K₂, h₂⟩ := hQ
    exact ⟨K₁ + K₂, fun v => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h₁ v) (h₂ v))⟩
  | smul c P _ hP =>
    obtain ⟨K, h⟩ := hP
    refine ⟨‖c‖ * K, fun v => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)

theorem isoForm_smul_right (a : Fin d → ℂ) (t : ℝ) (v : ℝᵈ) : isoForm a (t • v) = isoForm ((t : ℂ) • a) v := by
  simp only [isoForm, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem isIso_smul {a : Fin d → ℂ} (ha : IsIso a) (c : ℂ) : IsIso (c • a) := by
  unfold IsIso at *
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ha, mul_zero]

/-- `P(t ·)` is again a weight of degree `n`. -/
theorem isoSpan_comp_smul {n : ℕ} {P : ℝᵈ → ℂ} (hP : P ∈ isoSpan d n) (t : ℝ) :
    (fun v => P (t • v)) ∈ isoSpan d n := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a, ha, rfl⟩ := hP
    refine Submodule.subset_span ⟨(t : ℂ) • a, isIso_smul ha _, ?_⟩
    funext v
    simp only [isoForm_smul_right]
  | zero => exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => exact Submodule.add_mem _ hP hQ
  | smul c P _ hP => exact Submodule.smul_mem _ c hP

/-- **Parity**: `P(−v) = (−1)ⁿ P(v)`. -/
theorem isoSpan_neg {n : ℕ} {P : ℝᵈ → ℂ} (hP : P ∈ isoSpan d n) (v : ℝᵈ) : P (-v) = (-1) ^ n * P v := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a, -, rfl⟩ := hP
    have h : isoForm a (-v) = -isoForm a v := by
      simp [isoForm, Finset.sum_neg_distrib]
    show isoForm a (-v) ^ n = (-1) ^ n * isoForm a v ^ n
    rw [h, neg_pow]
  | zero => exact (mul_zero _).symm
  | add P Q _ _ hP hQ =>
    simp only [Pi.add_apply, hP, hQ]
    ring
  | smul c P _ hP =>
    simp only [Pi.smul_apply, smul_eq_mul, hP]
    ring

/-- `P(0) = 0` for a weight of degree `n ≥ 1`. -/
theorem isoSpan_apply_zero {n : ℕ} (hn : n ≠ 0) {P : ℝᵈ → ℂ} (hP : P ∈ isoSpan d n) : P 0 = 0 := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a, -, rfl⟩ := hP
    simp [isoForm, zero_pow hn]
  | zero => rfl
  | add P Q _ _ hP hQ => simp [hP, hQ]
  | smul c P _ hP => simp [hP]

/-- The constant `1` is the weight of degree `0`. -/
theorem one_mem_isoSpan_zero : (fun _ : ℝᵈ => (1 : ℂ)) ∈ isoSpan d 0 :=
  Submodule.subset_span ⟨0, by simp [IsIso], by funext v; simp⟩

end RH.EichlerTheta

#print axioms RH.EichlerTheta.fourier_isoKer
#print axioms RH.EichlerTheta.exists_isoSchwartz
#print axioms RH.EichlerTheta.iso_transform_S
#print axioms RH.EichlerTheta.norm_le_of_mem_isoSpan
#print axioms RH.EichlerTheta.isoSpan_comp_smul
#print axioms RH.EichlerTheta.isoSpan_neg
#print axioms RH.EichlerTheta.isoSpan_apply_zero
#print axioms RH.EichlerTheta.one_mem_isoSpan_zero
