import Vendor.Whole.Dec30.EinsteinLimit.OnlyDefs

/-!
# The operator of a field in one point, and in one point of `N`

`X` is a smooth field of the half plane that vanishes off a compact set inside the open table (`Fld`; `fld_vf`: the field `χ (α + β z)`), `q = divX X` its divergence for the area `dx dy/y²`.

* `DD`: the derivative of a function along a vector, with the rules for sums, products and conjugates.
* `integral_div_eq_zero`: the integral of a divergence over the table is `0`, for a field of class `C¹` that vanishes off a compact set inside it. No wall enters.
* `x1 X f = X·∇f + ½ q f`. **`integral_x1_anti`**: `∫ (ḡ x1 f + conj (x1 g) f) dμ = 0`.
* `xj X j F`: the same at the point `j` of `N`; `xF_eq`: the operator `xF` of all points is the sum with the weights. **`integral_xj_anti`**: it is antisymmetric. `memLp_xj`: it takes the core to square-integrable functions.

Used by name: `integral_slice_eq'` (`ManyPoints/GreenTwo.lean`), `sl_update`, `sl_contDiffOn`, `fderiv_sl`, `Dx_eq`, `Dy_eq` (`ManyPoints/Geometry.lean`), `WaveBasis.integral_tile` (`WaveBasis/Laplacian.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate

namespace Current

/-! ## 1. Derivatives along a vector -/

/-- `F` has the derivative `d` along `v` at `z`. -/
def DD (F : ℂ → ℂ) (z v d : ℂ) : Prop := ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt F A z ∧ A v = d

namespace DD

variable {F G : ℂ → ℂ} {z v d e : ℂ}

theorem of (h : DifferentiableAt ℝ F z) (v : ℂ) : DD F z v (fderiv ℝ F z v) := ⟨_, h.hasFDerivAt, rfl⟩

theorem ofReal {u : ℂ → ℝ} (h : DifferentiableAt ℝ u z) (v : ℂ) : DD (fun w => (u w : ℂ)) z v ((fderiv ℝ u z v : ℝ) : ℂ) :=
  ⟨Complex.ofRealCLM ∘L fderiv ℝ u z, Complex.ofRealCLM.hasFDerivAt.comp z h.hasFDerivAt, rfl⟩

theorem eq (h : DD F z v d) : fderiv ℝ F z v = d := by obtain ⟨A, hA, e⟩ := h; rw [hA.fderiv, e]

theorem add (h : DD F z v d) (k : DD G z v e) : DD (fun w => F w + G w) z v (d + e) := by
  obtain ⟨A, hA, rfl⟩ := h; obtain ⟨B, hB, rfl⟩ := k
  exact ⟨A + B, hA.add hB, rfl⟩

theorem sub (h : DD F z v d) (k : DD G z v e) : DD (fun w => F w - G w) z v (d - e) := by
  obtain ⟨A, hA, rfl⟩ := h; obtain ⟨B, hB, rfl⟩ := k
  exact ⟨A - B, hA.sub hB, rfl⟩

theorem mul (h : DD F z v d) (k : DD G z v e) : DD (fun w => F w * G w) z v (F z * e + G z * d) := by
  obtain ⟨A, hA, rfl⟩ := h; obtain ⟨B, hB, rfl⟩ := k
  exact ⟨F z • B + G z • A, hA.mul hB, rfl⟩

theorem conj' (h : DD F z v d) : DD (fun w => conj (F w)) z v (conj d) := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L A, (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hA, rfl⟩

end DD

theorem split_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : ℂ →L[ℝ] E) (v : ℂ) : A v = v.re • A 1 + v.im • A Complex.I := by
  conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp [Complex.re_add_im]]
  rw [map_add, map_smul, map_smul]

/-! ## 2. A field with compact support inside the table -/

/-- A smooth field that vanishes off a compact set inside the open table. -/
structure Fld (X : ℂ → ℂ) (K : Set ℂ) : Prop where
  smooth : ContDiff ℝ ∞ X
  compact : IsCompact K
  inside : K ⊆ tileC
  off : ∀ w, w ∉ K → X w = 0

theorem tileC_upper : tileC ⊆ upper := fun _ h => h.2.2.2

theorem fld_vf {χ : ℂ → ℝ} {U : Set ℂ} (h : CutF χ U) (α β : ℝ) : Fld (vf χ α β) (tsupport χ) where
  smooth := h.smooth.smul (contDiff_const.add (contDiff_const.mul contDiff_id))
  compact := h.compact
  inside := h.inside
  off w hw := by rw [vf, image_eq_zero_of_notMem_tsupport hw, zero_smul]

section cont

variable {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ tileC)
include hK hKt

theorem contDiff_of_off {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {u : ℂ → E} (h : ContDiffOn ℝ n u upper) (h0 : ∀ w, w ∉ K → u w = 0) : ContDiff ℝ n u :=
  contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ K
    · exact h.contDiffAt (isOpen_upper.mem_nhds (tileC_upper (hKt hw)))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with x hx using h0 x hx

/-- **The integral of a divergence is `0`**, for a field of class `C¹` that vanishes off a compact set inside the table. -/
theorem integral_div_eq_zero {V₁ V₂ : ℂ → ℂ} (h1 : ContDiffOn ℝ 1 V₁ upper) (h2 : ContDiffOn ℝ 1 V₂ upper) (z1 : ∀ w, w ∉ K → V₁ w = 0) (z2 : ∀ w, w ∉ K → V₂ w = 0) :
    ∫ z : ℍ, (z.im : ℂ) ^ 2 * (fderiv ℝ V₁ z 1 + fderiv ℝ V₂ z Complex.I) ∂muT = 0 := by
  have key : ∀ {V : ℂ → ℂ}, ContDiffOn ℝ 1 V upper → (∀ w, w ∉ K → V w = 0) → ∀ v, (∀ w, w ∉ K → fderiv ℝ V w v = 0) ∧ Integrable (fun w => fderiv ℝ V w v) ∧ ∫ w, fderiv ℝ V w v = 0 := by
    intro V hV h0 v
    have hc : ContDiff ℝ 1 V := contDiff_of_off hK hKt hV h0
    have hs : HasCompactSupport V := HasCompactSupport.intro hK h0
    have hs' : HasCompactSupport fun w => fderiv ℝ V w v := (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun A : ℂ →L[ℝ] ℂ => A v) rfl
    have hi : Integrable (fun w => fderiv ℝ V w v) := ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport hs'
    have hi' : Integrable V := hc.continuous.integrable_of_hasCompactSupport hs
    refine ⟨fun w hw => ?_, hi, ?_⟩
    · have : V =ᶠ[𝓝 w] fun _ => 0 := by filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with x hx using h0 x hx
      rw [this.fderiv_eq]; simp
    · have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ)) (𝕜 := ℂ) (f := fun _ => 1) (g := V) (v := v) (by simp) (by simpa using hi) (by simpa using hi')
        (fun _ _ => differentiableAt_const _) (fun x _ => (hc.differentiable one_ne_zero) x)
      simpa using this
  obtain ⟨a1, b1, c1⟩ := key h1 z1 1
  obtain ⟨a2, b2, c2⟩ := key h2 z2 Complex.I
  have e1 := RH.GravityLaw.WaveBasis.integral_tile (fun w => (w.im : ℂ) ^ 2 * (fderiv ℝ V₁ w 1 + fderiv ℝ V₂ w Complex.I))
  refine e1.trans ?_
  have e2 : ∀ p ∈ table, ((p.2 ^ 2)⁻¹ : ℝ) • ((((p.1 : ℂ) + p.2 * Complex.I).im : ℂ) ^ 2 * (fderiv ℝ V₁ (p.1 + p.2 * Complex.I) 1 + fderiv ℝ V₂ (p.1 + p.2 * Complex.I) Complex.I)) =
      fderiv ℝ V₁ (p.1 + p.2 * Complex.I) 1 + fderiv ℝ V₂ (p.1 + p.2 * Complex.I) Complex.I := fun p hp => by
    have hy : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (table_subset_upper hp).ne'
    have e : ((p.1 : ℂ) + p.2 * Complex.I).im = p.2 := by simp
    rw [e, Complex.real_smul]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_table e2, setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_]
  · have e3 := Complex.volume_preserving_equiv_real_prod.symm.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding (fun w => fderiv ℝ V₁ w 1 + fderiv ℝ V₂ w Complex.I)
    rw [integral_add b1 b2, c1, c2, add_zero] at e3
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) e3
    simp [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
  · have hn : ((p.1 : ℂ) + p.2 * Complex.I) ∉ K := fun hin => hp (by
      obtain ⟨x1, x2, x3, x4⟩ := hKt hin
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add] at x1 x2 x4
      rw [Complex.normSq_add_mul_I] at x3
      exact ⟨x1, x2, x4, x3⟩)
    rw [a1 _ hn, a2 _ hn, add_zero]

theorem bdd_of_off {u : ℂ → ℝ} (h : ContinuousOn u upper) (h0 : ∀ w, w ∉ K → u w = 0) : ∃ C, 0 ≤ C ∧ ∀ w, |u w| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.mono (hKt.trans tileC_upper))
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : w ∈ K
  · exact (hC w hw).trans (le_max_left _ _)
  · rw [h0 w hw, abs_zero]; exact le_max_right _ _

end cont

section one

variable {X : ℂ → ℂ} {K : Set ℂ}

theorem Fld.fderiv_off (hX : Fld X K) {w : ℂ} (hw : w ∉ K) : fderiv ℝ X w = 0 := by
  have : X =ᶠ[𝓝 w] fun _ => 0 := by filter_upwards [hX.compact.isClosed.isOpen_compl.mem_nhds hw] with x hx using hX.off x hx
  rw [this.fderiv_eq]; simp

theorem Fld.divX_off (hX : Fld X K) {w : ℂ} (hw : w ∉ K) : divX X w = 0 := by simp [divX, hX.fderiv_off hw, hX.off w hw]

/-- The two components of the derivative of a field along `v`, as functions of class `C^∞`. -/
theorem Fld.contDiff_fderiv (hX : Fld X K) (v : ℂ) : ContDiff ℝ ∞ fun w => fderiv ℝ X w v :=
  (hX.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem Fld.contDiffOn_divX (hX : Fld X K) : ContDiffOn ℝ ∞ (divX X) upper := by
  have a := Complex.reCLM.contDiff.comp (hX.contDiff_fderiv 1)
  have b := Complex.imCLM.contDiff.comp (hX.contDiff_fderiv Complex.I)
  have c := Complex.imCLM.contDiff.comp hX.smooth
  exact (a.add b).contDiffOn.sub ((contDiff_const.mul c).contDiffOn.div Complex.imCLM.contDiff.contDiffOn fun w hw => (show 0 < w.im from hw).ne')

/-- The first-order operator of the field in one point: the derivative along the field, and half the divergence. -/
def x1 (X : ℂ → ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ := fderiv ℝ f w (X w) + ((1 / 2 * divX X w : ℝ) : ℂ) * f w

/-- `1/y²`. -/
def wt (w : ℂ) : ℂ := (((w.im ^ 2)⁻¹ : ℝ) : ℂ)

theorem contDiffOn_wt {n : WithTop ℕ∞} : ContDiffOn ℝ n wt upper :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn ((Complex.imCLM.contDiff.contDiffOn.pow 2).inv fun w hw => pow_ne_zero 2 (show 0 < w.im from hw).ne')

theorem DD_wt (z : ℍ) (v : ℂ) : DD wt z v (((-2 * v.im / z.im ^ 3 : ℝ)) : ℂ) := by
  have hy : (z : ℂ).im ≠ 0 := z.im_pos.ne'
  have h1 : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM (z : ℂ) := Complex.imCLM.hasFDerivAt
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * (z : ℂ).im) / ((z : ℂ).im ^ 2) ^ 2) (z : ℂ).im := ((hasDerivAt_pow 2 (z : ℂ).im).inv (pow_ne_zero 2 hy)).congr_deriv (by simp)
  refine ⟨_, Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) (h2.comp_hasFDerivAt (z : ℂ) h1), ?_⟩
  show (((-(2 * (z : ℂ).im) / ((z : ℂ).im ^ 2) ^ 2) • v.im : ℝ) : ℂ) = _
  congr 1
  rw [smul_eq_mul, coe_im] at *
  field_simp

/-- **The operator of a field is antisymmetric in one point.** -/
theorem integral_x1_anti (hX : Fld X K) {f g : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f upper) (hg : ContDiffOn ℝ 1 g upper) :
    ∫ z : ℍ, (conj (g z) * x1 X f z + conj (x1 X g z) * f z) ∂muT = 0 := by
  have cX : ContDiff ℝ 1 X := hX.smooth.of_le (by exact_mod_cast le_top)
  have cr : ContDiff ℝ 1 fun w => (X w).re := Complex.reCLM.contDiff.comp cX
  have ci : ContDiff ℝ 1 fun w => (X w).im := Complex.imCLM.contDiff.comp cX
  have cP : ContDiffOn ℝ 1 (fun w => wt w * (conj (g w) * f w)) upper := contDiffOn_wt.mul (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hg).mul hf)
  rw [← integral_div_eq_zero hX.compact hX.inside (V₁ := fun w => ((X w).re : ℂ) * (wt w * (conj (g w) * f w))) (V₂ := fun w => ((X w).im : ℂ) * (wt w * (conj (g w) * f w)))
    ((Complex.ofRealCLM.contDiff.comp cr).contDiffOn.mul cP) ((Complex.ofRealCLM.contDiff.comp ci).contDiffOn.mul cP) (fun w hw => by simp [hX.off w hw]) (fun w hw => by simp [hX.off w hw])]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hz : (z : ℂ) ∈ upper := z.im_pos
  have df := (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hz)
  have dg := (hg.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds hz)
  have dX : HasFDerivAt X (fderiv ℝ X z) z := (cX.differentiable one_ne_zero z).hasFDerivAt
  have d1 : DD (fun w => ((X w).re : ℂ)) z 1 (((fderiv ℝ X z 1).re : ℝ) : ℂ) := ⟨_, Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) (Complex.reCLM.hasFDerivAt.comp (z : ℂ) dX), rfl⟩
  have d2 : DD (fun w => ((X w).im : ℂ)) z Complex.I (((fderiv ℝ X z Complex.I).im : ℝ) : ℂ) := ⟨_, Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) (Complex.imCLM.hasFDerivAt.comp (z : ℂ) dX), rfl⟩
  have e1 := (d1.mul ((DD_wt z 1).mul ((DD.of dg 1).conj'.mul (DD.of df 1)))).eq
  have e2 := (d2.mul ((DD_wt z Complex.I).mul ((DD.of dg Complex.I).conj'.mul (DD.of df Complex.I)))).eq
  simp only
  rw [e1, e2, x1, x1, split_one (fderiv ℝ f z) (X z), split_one (fderiv ℝ g z) (X z)]
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  simp only [divX, wt, coe_im, map_add, map_mul, Complex.conj_ofReal, Complex.real_smul, Complex.one_im, Complex.I_im]
  push_cast
  field_simp
  ring

end one

/-! ## 3. `N` points -/

variable {N : ℕ}

/-- An integral over `N` points is `0` if the integral over one of them is. -/
theorem integral_eq_zero_slice {H : (Fin N → ℍ) → ℂ} (hH : Integrable H (muN N)) (i : Fin N) (h : ∀ z : Fin N → ℍ, ∫ w, H (Function.update z i w) ∂muT = 0) : ∫ z, H z ∂muN N = 0 := by
  have h0 : Integrable (fun _ : Fin N → ℍ => (0 : ℂ)) (muN N) := integrable_zero _ _ _
  rw [integral_slice_eq' hH h0 h0 h0 i fun z _ _ _ _ _ => by rw [h z, integral_zero], integral_zero]

/-- The operator of the field at the point `j`. -/
def xj (X : ℂ → ℂ) (j : Fin N) (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) : ℂ := x1 X (sl F (cz z) j) (z j)

theorem xj_update (X : ℂ → ℂ) (j : Fin N) (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) (w : ℍ) : xj X j F (Function.update z j w) = x1 X (sl F (cz z) j) w := by
  rw [xj, sl_update, Function.update_self]

theorem xj_eq' (X : ℂ → ℂ) {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (j : Fin N) (z : Fin N → ℍ) :
    xj X j F z = fderiv ℝ F (cz z) (Pi.single j (X (z j))) + ((1 / 2 * divX X (z j) : ℝ) : ℂ) * F (cz z) := by
  rw [xj, x1, fderiv_sl hF, sl_self]

/-- The operator in terms of the components of the gradient. -/
theorem xj_eq (X : ℂ → ℂ) {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (j : Fin N) (z : Fin N → ℍ) :
    xj X j F z = (((X (z j)).re / (z j).im : ℝ) : ℂ) * Dx j F z + (((X (z j)).im / (z j).im : ℝ) : ℂ) * Dy j F z + ((1 / 2 * divX X (z j) : ℝ) : ℂ) * F (cz z) := by
  have hy : ((z j).im : ℂ) ≠ 0 := by exact_mod_cast (z j).im_pos.ne'
  rw [xj, x1, split_one (fderiv ℝ (sl F (cz z) j) (z j)) (X (z j)), fderiv_sl hF, fderiv_sl hF, sl_self, Dx_eq hF, Dy_eq hF, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp

/-- **The operator of all points is the sum over the points.** -/
theorem xF_eq (X : ℂ → ℂ) (h : Fin N → ℝ) {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (z : Fin N → ℍ) : xF X h F (cz z) = ∑ j, (h j : ℂ) * xj X j F z := by
  have e : (fun j => h j • X (cz z j)) = ∑ j, h j • (Pi.single j (X (z j)) : Fin N → ℂ) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj.symm]) (by simp)]
    simp [cz]
  rw [xF, e, map_sum]
  simp only [xj_eq' X hF, map_smul, mul_add, Finset.sum_add_distrib, Complex.real_smul]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by simp only [cz]; ring

section field

variable {X : ℂ → ℂ} {K : Set ℂ} (hX : Fld X K)
include hX

theorem Fld.bounds : ∃ C, 0 ≤ C ∧ (∀ w, |(X w).re / w.im| ≤ C) ∧ (∀ w, |(X w).im / w.im| ≤ C) ∧ ∀ w, |1 / 2 * divX X w| ≤ C := by
  have ci : ContinuousOn (fun w : ℂ => w.im) upper := Complex.continuous_im.continuousOn
  have hn : ∀ w ∈ upper, w.im ≠ 0 := fun w hw => (show 0 < w.im from hw).ne'
  obtain ⟨A, a0, a1⟩ := bdd_of_off hX.compact hX.inside (u := fun w => (X w).re / w.im) ((Complex.continuous_re.comp hX.smooth.continuous).continuousOn.div ci hn) fun w hw => by simp [hX.off w hw]
  obtain ⟨B, b0, b1⟩ := bdd_of_off hX.compact hX.inside (u := fun w => (X w).im / w.im) ((Complex.continuous_im.comp hX.smooth.continuous).continuousOn.div ci hn) fun w hw => by simp [hX.off w hw]
  obtain ⟨D, d0, d1⟩ := bdd_of_off hX.compact hX.inside (u := fun w => 1 / 2 * divX X w) (continuousOn_const.mul hX.contDiffOn_divX.continuousOn) fun w hw => by simp [hX.divX_off hw]
  exact ⟨A + B + D, by positivity, fun w => (a1 w).trans (by linarith), fun w => (b1 w).trans (by linarith), fun w => (d1 w).trans (by linarith)⟩

theorem continuous_xj {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (j : Fin N) : Continuous (xj X j F) := by
  rw [funext (xj_eq X hF j)]
  have c1 : Continuous fun z : Fin N → ℍ => X (z j) := hX.smooth.continuous.comp (continuous_coe.comp (continuous_apply j))
  have c2 : Continuous fun z : Fin N → ℍ => (z j).im := continuous_im.comp (continuous_apply j)
  have c3 : Continuous fun z : Fin N → ℍ => divX X (z j) := hX.contDiffOn_divX.continuousOn.comp_continuous (continuous_coe.comp (continuous_apply j)) fun z => (z j).im_pos
  have hn : ∀ z : Fin N → ℍ, (z j).im ≠ 0 := fun z => (z j).im_pos.ne'
  exact (((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp c1).div c2 hn)).mul (continuous_Dx hF j)).add
    ((Complex.continuous_ofReal.comp ((Complex.continuous_im.comp c1).div c2 hn)).mul (continuous_Dy hF j))).add ((Complex.continuous_ofReal.comp (continuous_const.mul c3)).mul (continuous_F hF))

theorem memLp_xj {F : (Fin N → ℂ) → ℂ} (hF : IsCore F) (j : Fin N) : MemLp (xj X j F) 2 (muN N) := by
  obtain ⟨C, h0, h1, h2, h3⟩ := hX.bounds
  refine MemLp.of_le_mul (c := C) (((hF.memx j).norm.add (hF.memy j).norm).add hF.mem.norm) (continuous_xj hX hF.c1 j).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [xj_eq X hF.c1, Pi.add_apply, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_add, mul_add]
  gcongr
  · exact h1 _
  · exact h2 _
  · exact h3 _

/-- **The operator of the field at one point is antisymmetric.** -/
theorem integral_xj_anti {F G : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (hG : ContDiffOn ℝ 1 G (upN N)) (j : Fin N)
    (hi : Integrable (fun z => conj (G (cz z)) * xj X j F z + conj (xj X j G z) * F (cz z)) (muN N)) : ∫ z, (conj (G (cz z)) * xj X j F z + conj (xj X j G z) * F (cz z)) ∂muN N = 0 := by
  refine integral_eq_zero_slice hi j fun z => ?_
  simp only [xj_update, F_update]
  exact integral_x1_anti hX (sl_contDiffOn hF (cz_mem z) j) (sl_contDiffOn hG (cz_mem z) j)

end field

end Current

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Current.integral_div_eq_zero
#print axioms RH.GravityLaw.EinsteinLimit.Current.integral_xj_anti
