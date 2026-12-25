import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.HarmFourier24

/-!
# The theta series with a harmonic quadratic coefficient is a cusp form of weight 14, hence zero

Tom, 2026-12-24 (the Niemeier job; the rank-24 copy of `RH.WittSixteen.Harm`). For a lattice `L ⊂ ℝ²⁴` and `a, b ∈ ℝ²⁴` with `‖a‖ = ‖b‖`, the
polynomial `P(v) = ⟨v, a⟩² − ⟨v, b⟩²` is harmonic of degree 2 and

`Θ_P(τ) = Σ_{v ∈ L} P(v) exp(π i τ ‖v‖²)` (`harmSeries`).

* **`S`** (`harmSeries_transform_S`): Poisson summation (the corpus' `poissonSummation_lattice`) with the Schwartz map
  `hK a − hK b` of `HarmFourier.lean`; the terms `i τ ‖e‖²/(2π)` of `fourier_hK` cancel because `‖a‖ = ‖b‖`, so
  `Θ_P(−1/τ) = covol(L)⁻¹ (τ/i)^12 τ² Θ_{P, L*}(τ)`, and for `L` even unimodular `Θ_P(−1/τ) = τ^14 Θ_P(τ)`.
* **`T`**, holomorphy, boundedness (`harmSeries_add_one`, `harm_MDifferentiable`, `harm_isBoundedAtImInfty`): from the
  bound `‖P(v) e^{πiτ‖v‖²}‖ ≤ (‖a‖² + ‖b‖²) (2/(π y)) e^{−π (y/2) ‖v‖²}` on `Im τ ≥ y` (`norm_harmTerm_le`).
* **Weight 14** (`harm_isModularForm`): a modular form of weight 14 for `SL₂(ℤ)`. Its `q^N` coefficient is
  `Σ_{‖v‖² = 2N} P(v)` (`harm_coeff`), so the constant term is `P(0) = 0`, it is a cusp form of weight 14; dividing by `Δ` gives a
  modular form of weight 2 (`SPPort.CuspForms_iso_Modforms`), which is `0` (`SPPort.weight_two_zero`; `cusp14_eq_zero`), and every shell sum vanishes (`shell_sum_harm_eq_zero`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NiemeierClasses.Harm

open SPPort.SpherePacking.Dim24 SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.NiemeierHarm24
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.NiemeierRootless
open scoped RealInnerProductSpace SchwartzMap FourierTransform CongruenceSubgroup MatrixGroups Manifold ModularForm
open Complex SchwartzMap UpperHalfPlane

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

variable (L : Submodule ℤ ℝ²⁴) (a b : ℝ²⁴)

/-- `P(v) = ⟨v, a⟩² − ⟨v, b⟩²`. -/
def Pw (v : ℝ²⁴) : ℝ := ⟪v, a⟫ ^ 2 - ⟪v, b⟫ ^ 2

/-- The weighted theta term. -/
def harmTerm (τ : ℂ) (z : L) : ℂ := ((Pw a b (z : ℝ²⁴) : ℝ) : ℂ) * thetaTerm L τ z

/-- `Θ_P(τ) = Σ_{v ∈ L} P(v) exp(π i τ ‖v‖²)`. -/
def harmSeries (τ : ℂ) : ℂ := ∑' z : L, harmTerm L a b τ z

/-! ## 1. Bounds and summability -/

theorem abs_Pw_le (v : ℝ²⁴) : |Pw a b v| ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖v‖ ^ 2 := by
  have ha : ⟪v, a⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖a‖ ^ 2 := by
    have := abs_real_inner_le_norm v a
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hb : ⟪v, b⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖b‖ ^ 2 := by
    have := abs_real_inner_le_norm v b
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [Pw, abs_le]
  constructor <;> nlinarith [sq_nonneg ⟪v, a⟫, sq_nonneg ⟪v, b⟫]

theorem mul_exp_le {y : ℝ} (hy : 0 < y) {s : ℝ} (hs : 0 ≤ s) :
    s * Real.exp (-Real.pi * s * y) ≤ (2 / (Real.pi * y)) * Real.exp (-Real.pi * s * (y / 2)) := by
  have hpy : 0 < Real.pi * y := mul_pos Real.pi_pos hy
  have h1 : Real.pi * y / 2 * s ≤ Real.exp (Real.pi * y / 2 * s) := by
    have := Real.add_one_le_exp (Real.pi * y / 2 * s)
    linarith
  have hsplit : Real.exp (-Real.pi * s * y) =
      Real.exp (-Real.pi * s * (y / 2)) * Real.exp (-(Real.pi * y / 2 * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  have hE : 0 < Real.exp (-Real.pi * s * (y / 2)) := Real.exp_pos _
  have h2 : s * Real.exp (-(Real.pi * y / 2 * s)) ≤ 2 / (Real.pi * y) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hpy]
    nlinarith
  calc s * (Real.exp (-Real.pi * s * (y / 2)) * Real.exp (-(Real.pi * y / 2 * s)))
      = (s * Real.exp (-(Real.pi * y / 2 * s))) * Real.exp (-Real.pi * s * (y / 2)) := by ring
    _ ≤ (2 / (Real.pi * y)) * Real.exp (-Real.pi * s * (y / 2)) :=
        mul_le_mul_of_nonneg_right h2 hE.le

/-- **The weighted terms are dominated by a Gaussian**, uniformly on `Im τ ≥ y`. -/
theorem norm_harmTerm_le {y : ℝ} (hy : 0 < y) {τ : ℂ} (hτ : y ≤ τ.im) (z : L) :
    ‖harmTerm L a b τ z‖ ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (2 / (Real.pi * y)) * Real.exp (-Real.pi * (‖(z : ℝ²⁴)‖ ^ 2) * (y / 2)) := by
  have hs : 0 ≤ ‖(z : ℝ²⁴)‖ ^ 2 := by positivity
  have hθ : ‖thetaTerm L τ z‖ ≤ Real.exp (-Real.pi * (‖(z : ℝ²⁴)‖ ^ 2) * y) := by
    rw [norm_thetaTerm]
    apply Real.exp_le_exp.2
    have : 0 ≤ Real.pi * ‖(z : ℝ²⁴)‖ ^ 2 := by positivity
    nlinarith
  rw [harmTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hK : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by positivity
  calc |Pw a b (z : ℝ²⁴)| * ‖thetaTerm L τ z‖
      ≤ ((‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖(z : ℝ²⁴)‖ ^ 2) * Real.exp (-Real.pi * (‖(z : ℝ²⁴)‖ ^ 2) * y) :=
        mul_le_mul (abs_Pw_le a b _) hθ (norm_nonneg _) (by positivity)
    _ = (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖(z : ℝ²⁴)‖ ^ 2 * Real.exp (-Real.pi * (‖(z : ℝ²⁴)‖ ^ 2) * y)) := by ring
    _ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * ((2 / (Real.pi * y)) * Real.exp (-Real.pi * (‖(z : ℝ²⁴)‖ ^ 2) * (y / 2))) :=
        mul_le_mul_of_nonneg_left (mul_exp_le hy hs) hK
    _ = _ := by ring

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem summable_majorant {y : ℝ} (hy : 0 < y) :
    Summable fun z : L =>
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (2 / (Real.pi * y)) * Real.exp (-Real.pi * (‖(z : ℝ²⁴)‖ ^ 2) * (y / 2)) :=
  (summable_gaussian (L := L) (a := y / 2) (by linarith)).mul_left _

theorem summable_harmTerm {τ : ℂ} (hτ : 0 < τ.im) : Summable (harmTerm L a b τ) :=
  Summable.of_norm_bounded (summable_majorant L a b hτ) (norm_harmTerm_le L a b hτ le_rfl)

/-! ## 2. `T` and `S` -/

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem thetaTerm_add_one (hEven : EvenNormSq L) (τ : ℂ) (z : L) : thetaTerm L (τ + 1) z = thetaTerm L τ z := by
  rcases hEven (z : ℝ²⁴) z.property with ⟨n, hn⟩
  let A : ℂ := (Real.pi : ℂ) * Complex.I * ((‖(z : ℝ²⁴)‖ ^ 2 : ℝ) : ℂ)
  have hτ1 : thetaTerm L (τ + 1) z = Complex.exp (A * (τ + 1)) := by
    simp [thetaTerm, A, mul_assoc, mul_left_comm, mul_comm]
  have hτ0 : thetaTerm L τ z = Complex.exp (A * τ) := by
    simp [thetaTerm, A, mul_assoc, mul_left_comm, mul_comm]
  have hextra : Complex.exp A = 1 := by
    have hnC : ((‖(z : ℝ²⁴)‖ ^ 2 : ℝ) : ℂ) = (2 : ℂ) * n := by exact_mod_cast hn
    have hA : A = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      simp [A, hnC, mul_assoc, mul_left_comm, mul_comm]
    simpa [hA, mul_assoc] using (Complex.exp_nat_mul_two_pi_mul_I n)
  rw [hτ1, hτ0, mul_add, Complex.exp_add]
  simp [hextra]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem harmSeries_add_one (hEven : EvenNormSq L) (τ : ℂ) : harmSeries L a b (τ + 1) = harmSeries L a b τ := by
  unfold harmSeries harmTerm
  exact tsum_congr fun z => by rw [thetaTerm_add_one L hEven]

/-- **Poisson summation for `Θ_P`**: `Θ_P(−1/τ) = covol(L)⁻¹ (τ/i)^12 τ² Θ_{P, L*}(τ)` when `‖a‖ = ‖b‖`. -/
theorem harmSeries_transform_S (hab : ‖a‖ = ‖b‖) {τ : ℂ} (hτ : 0 < τ.im) :
    harmSeries L a b (-1 / τ) =
      (1 / ZLattice.covolume L MeasureTheory.volume) * ((τ / Complex.I) ^ (12 : ℂ) * τ ^ 2) *
        harmSeries (DualLattice L) a b τ := by
  let f : 𝓢(ℝ²⁴, ℂ) := hK hτ a - hK hτ b
  have hps := SPPort.SchwartzMap.poissonSummation_lattice (d := 24) (L := L) (f := f) (v := 0)
  have hlhs : (∑' ℓ : L, f (0 + (ℓ : ℝ²⁴))) = harmSeries L a b (-1 / τ) := by
    unfold harmSeries
    refine tsum_congr fun ℓ => ?_
    simp only [f, zero_add, SchwartzMap.sub_apply, hK_apply, harmTerm, Pw, thetaTerm]
    push_cast
    ring_nf
  have hF : ∀ m : ℝ²⁴, 𝓕 (fun x : ℝ²⁴ => f x) m =
      (τ / Complex.I) ^ (12 : ℂ) * τ ^ 2 * (((Pw a b m : ℝ)) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖m‖ ^ 2 : ℝ) : ℂ)) := by
    intro m
    have h1 : 𝓕 (fun x : ℝ²⁴ => f x) m = 𝓕 (hK hτ a) m - 𝓕 (hK hτ b) m := by
      change 𝓕 f m = _
      have h := map_sub (SchwartzMap.fourierTransformCLM ℂ (V := ℝ²⁴) (E := ℂ)) (hK hτ a) (hK hτ b)
      simp only [SchwartzMap.fourierTransformCLM_apply] at h
      simp only [f, h]
      rfl
    rw [h1, fourier_hK, fourier_hK, hab, Pw]
    push_cast
    ring
  rw [hlhs] at hps
  rw [hps]
  unfold harmSeries
  conv_rhs => rw [mul_assoc, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro m
  rw [hF]
  simp [harmTerm, thetaTerm]
  ring_nf

theorem cpow_twelve_div_I (τ : ℂ) : (τ / Complex.I) ^ (12 : ℂ) = τ ^ 12 := by
  rw [show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, div_pow]
  have : Complex.I ^ 12 = 1 := by
    rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, Complex.I_pow_four, one_pow]
  rw [this, div_one]

/-- **For an even unimodular lattice, `Θ_P(−1/τ) = τ^14 Θ_P(τ)`.** -/
theorem harmSeries_S (hEven : EvenNormSq L) (hUnimod : Unimodular L) (hab : ‖a‖ = ‖b‖) {τ : ℂ}
    (hτ : 0 < τ.im) : harmSeries L a b (-1 / τ) = τ ^ 14 * harmSeries L a b τ := by
  have hS := harmSeries_transform_S L a b hab hτ
  have hcov : ZLattice.covolume L MeasureTheory.volume = 1 := by simpa [Unimodular] using hUnimod
  have hdual : DualLattice L = L :=
    dualLattice_eq_of_integral_unimodular (L := L) (integral_of_evenNormSq (L := L) hEven) hUnimod
  rw [hS, hcov, cpow_twelve_div_I, hdual]
  push_cast
  ring

/-- **A cusp form of weight 14 for `SL₂(ℤ)` is zero**: divided by `Δ` it is a modular form of weight 2, and those are 0. -/
theorem cusp14_eq_zero (f : ModularForm Γ(1) (14 : ℤ)) (hf : SPPort.IsCuspForm Γ(1) 14 f) : f = 0 := by
  have h2 : SPPort.CuspForms_iso_Modforms 14 (SPPort.IsCuspForm_to_CuspForm Γ(1) 14 f hf) = 0 :=
    SPPort.weight_two_zero _
  have hF : SPPort.IsCuspForm_to_CuspForm Γ(1) 14 f hf = 0 := (SPPort.CuspForms_iso_Modforms 14).map_eq_zero_iff.1 h2
  ext z
  simpa [hF] using (congr_fun (SPPort.CuspForm_to_ModularForm_Fun_coe (Γ := Γ(1)) (k := 14) f hf) z).symm

/-! ## 3. A modular form of weight 14 -/

/-- `Θ_P` on `ℍ`. -/
def harmUHP (z : ℍ) : ℂ := harmSeries L a b (z : ℂ)

theorem harm_isBoundedAtImInfty : IsBoundedAtImInfty (harmUHP L a b) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨∑' z : L, (‖a‖ ^ 2 + ‖b‖ ^ 2) * (2 / (Real.pi * 1)) *
      Real.exp (-Real.pi * (‖(z : ℝ²⁴)‖ ^ 2) * (1 / 2)), 1, fun z hz => ?_⟩
  exact tsum_of_norm_bounded (summable_majorant L a b one_pos).hasSum
    (fun x => norm_harmTerm_le L a b one_pos (by simpa using hz) x)

theorem harm_MDifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (harmUHP L a b) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hzIm : 0 < z.im := by simpa using hz
  let y : ℝ := z.im / 2
  have hy : 0 < y := by dsimp [y]; linarith
  let U : Set ℂ := {w : ℂ | y < w.im}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := by dsimp [U, y]; linarith
  have hterm : ∀ x : L, DifferentiableOn ℂ (fun w : ℂ => harmTerm L a b w x) U := by
    intro x
    let c : ℂ := (Real.pi : ℂ) * Complex.I * ((‖(x : ℝ²⁴)‖ ^ 2 : ℝ) : ℂ)
    have hdiff : Differentiable ℂ (fun w : ℂ => ((Pw a b (x : ℝ²⁴) : ℝ) : ℂ) * Complex.exp (c * w)) :=
      (differentiable_const _).mul ((differentiable_const c).mul differentiable_id).cexp
    simpa [harmTerm, thetaTerm, c, mul_assoc, mul_left_comm, mul_comm] using hdiff.differentiableOn
  have hle : ∀ (x : L) (w : ℂ), w ∈ U → ‖harmTerm L a b w x‖ ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (2 / (Real.pi * y)) * Real.exp (-Real.pi * (‖(x : ℝ²⁴)‖ ^ 2) * (y / 2)) :=
    fun x w hw => norm_harmTerm_le L a b hy (le_of_lt hw) x
  have hUdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' x : L, harmTerm L a b w x) U :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_majorant L a b hy) hterm hUopen hle
  have hAt : DifferentiableAt ℂ (fun w : ℂ => ∑' x : L, harmTerm L a b w x) z :=
    (hUdiff z hzU).differentiableAt (hUopen.mem_nhds hzU)
  have hWithin : DifferentiableWithinAt ℂ (harmSeries L a b) {w : ℂ | 0 < w.im} z := by
    unfold harmSeries
    exact hAt.differentiableWithinAt
  have hEq : ∀ w ∈ {w : ℂ | 0 < w.im}, (harmUHP L a b ∘ UpperHalfPlane.ofComplex) w = harmSeries L a b w := by
    intro w hw
    have hw' : 0 < w.im := by simpa using hw
    simp [Function.comp, harmUHP, UpperHalfPlane.ofComplex_apply_of_im_pos hw']
  exact hWithin.congr hEq (hEq z hz)

/-- **`Θ_P` is a modular form of weight 14 for `SL₂(ℤ)`.** -/
theorem harm_isModularForm (hEven : EvenNormSq L) (hUnimod : Unimodular L) (hab : ‖a‖ = ‖b‖) :
    ∃ f : ModularForm Γ(1) (14 : ℤ), ∀ z : ℍ, f z = harmUHP L a b z := by
  let θ : ℍ → ℂ := harmUHP L a b
  have hT : θ ∣[(14 : ℤ)] ModularGroup.T = θ := by
    ext z
    have h := harmSeries_add_one L a b hEven (z : ℂ)
    simp only [modular_slash_T_apply, θ, harmUHP, UpperHalfPlane.coe_vadd]
    simpa [add_comm] using h
  have hS : θ ∣[(14 : ℤ)] ModularGroup.S = θ := by
    ext z
    have hz0 : (z : ℂ) ≠ 0 := ne_zero z
    rw [modular_slash_S_apply (f := θ) (k := (14 : ℤ)) (z := z)]
    have hθS : θ (UpperHalfPlane.mk (-z : ℂ)⁻¹ z.im_inv_neg_coe_pos) = (z : ℂ) ^ 14 * θ z := by
      have h := harmSeries_S L a b hEven hUnimod hab z.2
      simpa [θ, harmUHP, div_eq_mul_inv, UpperHalfPlane.coe_mk, inv_neg] using h
    rw [hθS]
    have hzpow : z ^ (-(14 : ℤ)) = ((z : ℂ) ^ (14 : ℕ))⁻¹ := rfl
    rw [hzpow]
    have hz10 : ((z : ℂ) ^ (14 : ℕ)) ≠ 0 := pow_ne_zero _ hz0
    field_simp
  let θSIF : SlashInvariantForm (CongruenceSubgroup.Gamma 1) (14 : ℤ) :=
    { toFun := θ
      slash_action_eq' := slashaction_generators_GL2R θ 14 hS hT }
  have hθbdd : UpperHalfPlane.IsBoundedAtImInfty θ := harm_isBoundedAtImInfty L a b
  have hθbdd_slash :
      ∀ A ∈ 𝒮ℒ, UpperHalfPlane.IsBoundedAtImInfty (θ ∣[(14 : ℤ)] (A : GL (Fin 2) ℝ)) := by
    intro A hA
    rcases hA with ⟨A', rfl⟩
    have θ_SL2Z_invariant : ∀ γ : SL(2, ℤ), θ ∣[(14 : ℤ)] γ = θ :=
      slashaction_generators_SL2Z θ 14 hS hT
    have θ_slash_eq (A' : SL(2, ℤ)) :
        θ ∣[(14 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ A') = θ := by
      simpa [ModularForm.SL_slash] using! θ_SL2Z_invariant A'
    rw [θ_slash_eq A']
    exact hθbdd
  let θMF : ModularForm (CongruenceSubgroup.Gamma 1) (14 : ℤ) :=
    { θSIF with
      holo' := harm_MDifferentiable L a b
      bdd_at_cusps' := fun hc =>
        SPPort.bounded_at_cusps_of_bounded_at_infty (k := (14 : ℤ)) (f := θ) hc hθbdd_slash }
  exact ⟨θMF, fun z => rfl⟩

/-! ## 4. The `q`-coefficients, and the vanishing -/

/-- The weighted integrand on the line `u + i`. -/
def wIntegrand (n : ℕ) (z : L) : C(ℝ, ℂ) :=
  ((Pw a b (z : ℝ²⁴) : ℝ) : ℂ) • qParamPowInvMulThetaTerm (L := L) n z

theorem summable_norm_restrict_wIntegrand (n : ℕ) :
    Summable fun z : L =>
      ‖(wIntegrand L a b n z).restrict (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩
  have hS := summable_norm_restrict_qParamPowInvMulThetaTerm (L := L) n
  have hmaj : Summable fun z : L => (‖a‖ ^ 2 + ‖b‖ ^ 2) * (2 / (Real.pi * 1)) *
      Real.exp (-Real.pi * (‖(z : ℝ²⁴)‖ ^ 2) * (1 / 2)) := summable_majorant L a b one_pos
  have hSn : Summable fun z : L =>
      Real.exp (2 * (n : ℝ) * Real.pi) * ‖harmTerm L a b (Complex.I : ℂ) z‖ :=
    ((summable_harmTerm L a b (τ := Complex.I) (by simp)).norm).mul_left _
  refine hSn.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro u
  have hq : ‖(Function.Periodic.qParam (1 : ℝ) (((u : ℝ) : ℂ) + Complex.I) ^ n)⁻¹‖ =
      Real.exp (2 * (n : ℝ) * Real.pi) := by
    have hq0 : ‖Function.Periodic.qParam (1 : ℝ) (((u : ℝ) : ℂ) + Complex.I)‖ = Real.exp (-2 * Real.pi) := by
      simpa using (norm_qParam_add_I (u := (u : ℝ)))
    rw [norm_inv, norm_pow, hq0, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  have hθ : ‖thetaTerm L (((u : ℝ) : ℂ) + Complex.I) z‖ = ‖thetaTerm L (Complex.I : ℂ) z‖ :=
    norm_thetaTerm_add_I (L := L) (u := (u : ℝ)) z
  simp only [ContinuousMap.restrict_apply, wIntegrand, ContinuousMap.smul_apply, qParamPowInvMulThetaTerm_apply,
    smul_eq_mul, norm_mul, harmTerm, hq, hθ]
  apply le_of_eq
  ring

theorem harm_integral_swap (n : ℕ) :
    (∫ u : ℝ in (0 : ℝ)..1, ∑' z : L, wIntegrand L a b n z u) =
      ∑' z : L, ∫ u : ℝ in (0 : ℝ)..1, wIntegrand L a b n z u :=
  Eq.symm (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (summable_norm_restrict_wIntegrand L a b n))

/-- **The `q^N` coefficient of `Θ_P` is `Σ_{‖v‖² = 2N} P(v)`.** -/
theorem harm_coeff (hEven : EvenNormSq L) (N : ℕ) (f : ModularForm Γ(1) (14 : ℤ))
    (hf : ∀ z : ℍ, f z = harmUHP L a b z) :
    (qExpansion (1 : ℝ) f).coeff N =
      ∑' z : L, if ‖(z : ℝ²⁴)‖ ^ 2 = (2 : ℝ) * N then ((Pw a b (z : ℝ²⁴) : ℝ) : ℂ) else 0 := by
  have hcoeff :=
    ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := f) (h := (1 : ℝ)) zero_lt_one_real
      one_mem_strictPeriods_Gamma1 N zero_lt_one_real
  simp only [ofReal_one, one_mul, one_div] at hcoeff
  have hτpos : ∀ u : ℝ, 0 < (u + (Complex.I : ℂ)).im := im_add_I_pos
  have hrewrite :
      (fun u : ℝ =>
          (Function.Periodic.qParam (1 : ℝ) ((u : ℂ) + Complex.I) ^ (N : ℕ))⁻¹ *
            f ⟨(u : ℂ) + Complex.I, hτpos u⟩) =
        fun u : ℝ => ∑' z : L, wIntegrand L a b N z u := by
    funext u
    simp only [hf, harmUHP, harmSeries, wIntegrand, ContinuousMap.smul_apply, qParamPowInvMulThetaTerm_apply,
      smul_eq_mul, harmTerm]
    rw [← tsum_mul_left]
    exact tsum_congr fun z => by ring
  rw [hrewrite, harm_integral_swap] at hcoeff
  rw [hcoeff, inv_one, one_mul]
  apply tsum_congr
  intro z
  rcases hEven (z : ℝ²⁴) z.property with ⟨m, hm⟩
  let k : ℤ := (m : ℤ) - N
  let A : ℂ := (k : ℂ) * ((2 * (Real.pi : ℝ)) * Complex.I)
  have hk_cast : (k : ℂ) = (m : ℂ) - N := by simp [k]
  have hrewrite_z :
      (fun u : ℝ => wIntegrand L a b N z u) =
        fun u : ℝ => ((Pw a b (z : ℝ²⁴) : ℝ) : ℂ) * Complex.exp (A * ((u : ℂ) + Complex.I)) := by
    have h := qParamPowInvMulThetaTerm_fun_eq_exp (L := L) (n := N) (z := z) (m := m) hm
    funext u
    have hu := congrFun h u
    simp only [wIntegrand, ContinuousMap.smul_apply, qParamPowInvMulThetaTerm_apply, smul_eq_mul]
    rw [hu]
    simp [A, hk_cast, mul_assoc]
  rw [show (∫ u : ℝ in (0 : ℝ)..1, wIntegrand L a b N z u) =
      ∫ u : ℝ in (0 : ℝ)..1, ((Pw a b (z : ℝ²⁴) : ℝ) : ℂ) * Complex.exp (A * ((u : ℂ) + Complex.I)) from by
    rw [hrewrite_z], intervalIntegral.integral_const_mul]
  by_cases hzS : ‖(z : ℝ²⁴)‖ ^ 2 = (2 : ℝ) * N
  · have hk0 : k = 0 := by
      have hmN : (m : ℝ) = N := by nlinarith
      have : m = N := by exact_mod_cast hmN
      simp [k, this]
    rw [if_pos hzS, exp_mul_add_I_split (A := A)]
    simp [A, hk0]
  · have hk : k ≠ 0 := by
      intro hk0
      have hmN : (m : ℤ) = N := by have : (m : ℤ) - N = 0 := by simpa [k] using hk0
                                   linarith
      have : m = N := by exact_mod_cast hmN
      apply hzS
      rw [hm, this]
    rw [if_neg hzS]
    have := intervalIntegral_cexp_two_pi_mul_I_int_mul_add_I_eq_zero_of_ne_zero (k := k) hk
    simp only [A] at this ⊢
    rw [this, mul_zero]

/-- **Every shell sum of a harmonic quadratic vanishes**: for `L` even unimodular in `ℝ²⁴`, `‖a‖ = ‖b‖` and every `N`,
`Σ_{v ∈ L, ‖v‖² = 2N} (⟨v, a⟩² − ⟨v, b⟩²) = 0`. -/
theorem shell_sum_harm_eq_zero (hEven : EvenNormSq L) (hUnimod : Unimodular L) (hab : ‖a‖ = ‖b‖) (N : ℕ) :
    (∑' z : L, if ‖(z : ℝ²⁴)‖ ^ 2 = (2 : ℝ) * N then ((Pw a b (z : ℝ²⁴) : ℝ) : ℂ) else 0) = 0 := by
  obtain ⟨f, hf⟩ := harm_isModularForm L a b hEven hUnimod hab
  have h0 := harm_coeff L a b hEven 0 f hf
  have hzero : (∑' z : L, if ‖(z : ℝ²⁴)‖ ^ 2 = (2 : ℝ) * (0 : ℕ) then ((Pw a b (z : ℝ²⁴) : ℝ) : ℂ) else 0) = 0 := by
    refine (tsum_congr fun z => ?_).trans tsum_zero
    split_ifs with h
    · have hz : (z : ℝ²⁴) = 0 := by
        have : ‖(z : ℝ²⁴)‖ ^ 2 = 0 := by simpa using h
        exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
      simp [hz, Pw]
    · rfl
  have hcusp : SPPort.IsCuspForm Γ(1) 14 f := by
    rw [SPPort.IsCuspForm_iff_coeffZero_eq_zero, h0, hzero]
  have hf0 : f = 0 := cusp14_eq_zero f hcusp
  rw [← harm_coeff L a b hEven N f hf, hf0]
  simp [qExpansion_zero]

end RH.NiemeierClasses.Harm

#print axioms RH.NiemeierClasses.Harm.abs_Pw_le
#print axioms RH.NiemeierClasses.Harm.norm_harmTerm_le
#print axioms RH.NiemeierClasses.Harm.summable_harmTerm
#print axioms RH.NiemeierClasses.Harm.harmSeries_add_one
#print axioms RH.NiemeierClasses.Harm.harmSeries_transform_S
#print axioms RH.NiemeierClasses.Harm.harmSeries_S
#print axioms RH.NiemeierClasses.Harm.harm_MDifferentiable
#print axioms RH.NiemeierClasses.Harm.cusp14_eq_zero
#print axioms RH.NiemeierClasses.Harm.harm_isModularForm
#print axioms RH.NiemeierClasses.Harm.harm_coeff
#print axioms RH.NiemeierClasses.Harm.shell_sum_harm_eq_zero
