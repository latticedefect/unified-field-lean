import Vendor.Whole.Dec30.EinsteinLimit.OnlyDefs

/-!
# The Hamiltonian against a real factor times a function of the core

For section 4 of `ONLY.md`. `F` is a function of the core of `N` points, `hamF ε F` the Hamiltonian `∑_i (−y_i²Δ_i) + ε ∑_j d_j²` on it.

* `Fac G K`: a real factor `G` of the positions, of class `C¹`, at most `K` with its gradient in the metric of the half plane. `Fac.isForm`: `G F` vanishes on the walls because `F` does, so it is in the form
  domain, and Green's identity holds for it.
* **`Fac.ham`**: `⟪G F, H F⟫ = ∑_i ∫ G |∇_i F|² + ε ∫ G V |F|² + ∑_i ∫ F̄ ∇_i G · ∇_i F`, `V` the sum of the squared distances of neighbours.
* `Fac.fderiv_split`, `Fac.point_le`: the derivative of `F` along a field, point by point, and its bound by the length of the field and `|∇_j F|`.

Used by name: `IsForm`, `green_two_core` (`ManyPoints/GreenTwo.lean`), `Dx_eq`, `Dy_eq`, `continuous_Dx`, `cv`, `lv`, `cv_ae` (`ManyPoints/Geometry.lean`), `bv_ae`, `gv_ae`, `norm_sq_int`, `differentiableAt_up`
(`RootIILimit/ConeBond.lean`). The gradient of the product goes as in `RootIILimit.comp_expF` (`TimesPhase.lean`) and `fderiv_regF` (`ConeBond.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate

variable {N : ℕ}

/-! ## 1. A real factor times a function of the core -/

/-- **A real factor of the positions**: of class `C¹`, at most `K`, with the components of the gradient in the metric of the half plane at most `K`. -/
structure Fac (G : (Fin N → ℂ) → ℝ) (K : ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 G (upN N)
  bd : ∀ z : Fin N → ℍ, |G (cz z)| ≤ K
  gradx : ∀ (i : Fin N) (z : Fin N → ℍ), |(z i).im * fderiv ℝ G (cz z) (Pi.single i 1)| ≤ K
  grady : ∀ (i : Fin N) (z : Fin N → ℍ), |(z i).im * fderiv ℝ G (cz z) (Pi.single i Complex.I)| ≤ K

namespace Fac

/-- The product. -/
def mulF (G : (Fin N → ℂ) → ℝ) (F : (Fin N → ℂ) → ℂ) (ζ : Fin N → ℂ) : ℂ := (G ζ : ℂ) * F ζ

/-- The components of the gradient of the factor. -/
def gc (G : (Fin N → ℂ) → ℝ) : Comp N → (Fin N → ℍ) → ℝ
  | none => fun _ => 0
  | some (i, true) => fun z => (z i).im * fderiv ℝ G (cz z) (Pi.single i 1)
  | some (i, false) => fun z => (z i).im * fderiv ℝ G (cz z) (Pi.single i Complex.I)

variable {G : (Fin N → ℂ) → ℝ} {K : ℝ}

theorem contDiffOn_mulF (hG : Fac G K) {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) : ContDiffOn ℝ 1 (mulF G F) (upN N) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn hG.smooth).mul hF

theorem K_nonneg (hG : Fac G K) : 0 ≤ K := (abs_nonneg _).trans (hG.bd fun _ => UpperHalfPlane.I)

theorem abs_gc_le (hG : Fac G K) (k : Comp N) (z : Fin N → ℍ) : |gc G k z| ≤ K := by
  rcases k with _ | ⟨i, _ | _⟩
  · simpa [gc] using hG.K_nonneg
  · exact hG.grady i z
  · exact hG.gradx i z

/-- The gradient of the product. -/
theorem comp_mulF (hG : Fac G K) {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (k : Comp N) (z : Fin N → ℍ) :
    comp (mulF G F) k z = (G (cz z) : ℂ) * comp F k z + (gc G k z : ℂ) * F (cz z) := by
  have key : ∀ (i : Fin N) (v : ℂ), fderiv ℝ (mulF G F) (cz z) (Pi.single i v) =
      (G (cz z) : ℂ) * fderiv ℝ F (cz z) (Pi.single i v) + ((fderiv ℝ G (cz z) (Pi.single i v) : ℝ) : ℂ) * F (cz z) := fun i v => by
    have h3 := (Complex.ofRealCLM.hasFDerivAt.comp (cz z) (differentiableAt_up hG.smooth z)).mul (differentiableAt_up hF z)
    have h4 : fderiv ℝ (mulF G F) (cz z) = _ := h3.fderiv
    rw [h4]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, Function.comp_apply, Complex.ofRealCLM_apply]
    ring
  rcases k with _ | ⟨i, _ | _⟩
  · simp [comp, gc, mulF]
  · show Dy i (mulF G F) z = _ * Dy i F z + _
    rw [Dy_eq (hG.contDiffOn_mulF hF), Dy_eq hF, key, gc]
    push_cast; ring
  · show Dx i (mulF G F) z = _ * Dx i F z + _
    rw [Dx_eq (hG.contDiffOn_mulF hF), Dx_eq hF, key, gc]
    push_cast; ring

theorem continuous_comp {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (k : Comp N) : Continuous (comp F k) := by
  rcases k with _ | ⟨i, _ | _⟩
  · exact continuous_F hF
  · exact continuous_Dy hF i
  · exact continuous_Dx hF i

/-- **The product is in the form domain.** -/
theorem isForm (hG : Fac G K) (F : Core N) : IsForm (mulF G F.1) where
  smooth := hG.contDiffOn_mulF (IsCore.c1 F.2)
  walls i z hz x y h1 h2 h3 h4 h5 := by
    show _ * sl F.1 (cz z) i _ = 0
    rw [IsCore.walls F.2 i z hz x y h1 h2 h3 h4 h5, mul_zero]
  memc k := by
    refine MemLp.of_le (((IsCore.memc F.2 k).norm.const_mul K).add ((IsCore.mem F.2).norm.const_mul K)) (continuous_comp (hG.contDiffOn_mulF (IsCore.c1 F.2)) k).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [hG.comp_mulF (IsCore.c1 F.2)]
    refine (norm_add_le _ _).trans (le_trans ?_ (le_abs_self _))
    simp only [Pi.add_apply]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    exact add_le_add (mul_le_mul_of_nonneg_right (hG.bd z) (norm_nonneg _)) (mul_le_mul_of_nonneg_right (hG.abs_gc_le k z) (norm_nonneg _))

/-! ### Integrals -/

theorem inner_int {A B : HN N} {f g : (Fin N → ℍ) → ℂ} (hA : (A : (Fin N → ℍ) → ℂ) =ᵐ[muN N] f) (hB : (B : (Fin N → ℍ) → ℂ) =ᵐ[muN N] g) :
    ⟪A, B⟫_ℂ = ∫ z, conj (f z) * g z ∂muN N ∧ Integrable (fun z => conj (f z) * g z) (muN N) := by
  refine ⟨?_, ((Lp.memLp A).ae_eq hA).star.integrable_mul ((Lp.memLp B).ae_eq hB)⟩
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA, hB] with z a b
  rw [a, b, RCLike.inner_apply, mul_comm]

theorem integrable_grad2 (F : Core N) (i : Fin N) : Integrable (grad2 F i) (muN N) :=
  (norm_sq_int (cv_ae (some (i, true)) F)).2.add (norm_sq_int (cv_ae (some (i, false)) F)).2

theorem grad2_nonneg (F : Core N) (i : Fin N) (z : Fin N → ℍ) : 0 ≤ grad2 F i z := by unfold grad2; positivity

theorem integrable_gap (F : Core N) (j : Fin N) : Integrable (fun z => ManyPoints.gap j z ^ 2 * ‖F.1 (cz z)‖ ^ 2) (muN N) := by
  refine (norm_sq_int (gv_ae F j)).2.congr (ae_of_all _ fun z => ?_)
  simp only
  rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

theorem integrable_coupling (F : Core N) : Integrable (fun z => coupling z * ‖F.1 (cz z)‖ ^ 2) (muN N) := by
  simp only [coupling, Finset.sum_mul]
  exact integrable_finsetSum _ fun j _ => integrable_gap F j

theorem integrable_mul (hG : Fac G K) {f : (Fin N → ℍ) → ℝ} (hf : Integrable f (muN N)) : Integrable (fun z => G (cz z) * f z) (muN N) := by
  refine hf.bdd_mul (c := K) ?_ (ae_of_all _ fun z => hG.bd z)
  exact (hG.smooth.continuousOn.comp_continuous continuous_cz cz_mem).aestronglyMeasurable

/-- The product of the gradients of the factor and of the function, at the point `i`. -/
def cross (G : (Fin N → ℂ) → ℝ) (F : Core N) (i : Fin N) (z : Fin N → ℍ) : ℂ :=
  (gc G (some (i, true)) z : ℂ) * comp F.1 (some (i, true)) z + (gc G (some (i, false)) z : ℂ) * comp F.1 (some (i, false)) z

theorem continuous_gc (hG : Fac G K) (k : Comp N) : Continuous (gc G k) := by
  have h : ∀ (i : Fin N) (v : ℂ), Continuous fun z : Fin N → ℍ => (z i).im * fderiv ℝ G (cz z) (Pi.single i v) := fun i v => by
    have h1 : Continuous fun z : Fin N → ℍ => fderiv ℝ G (cz z) := (hG.smooth.continuousOn_fderiv_of_isOpen isOpen_upN le_rfl).comp_continuous continuous_cz cz_mem
    exact (continuous_im.comp (continuous_apply i)).mul (h1.clm_apply continuous_const)
  rcases k with _ | ⟨i, _ | _⟩
  · exact continuous_const
  · exact h i _
  · exact h i _

theorem integrable_cross (hG : Fac G K) (F : Core N) (i : Fin N) : Integrable (fun z => conj (F.1 (cz z)) * cross G F i z) (muN N) := by
  have h : ∀ k : Comp N, Integrable (fun z => conj (F.1 (cz z)) * ((gc G k z : ℂ) * comp F.1 k z)) (muN N) := fun k => by
    refine (((IsCore.mem F.2).star.integrable_mul (IsCore.memc F.2 k)).bdd_mul (c := K) (f := fun z => ((gc G k z : ℝ) : ℂ)) ?_ (ae_of_all _ fun z => ?_)).congr (ae_of_all _ fun z => ?_)
    · exact (Complex.continuous_ofReal.comp (hG.continuous_gc k)).aestronglyMeasurable
    · rw [Complex.norm_real]; exact hG.abs_gc_le k z
    · show (gc G k z : ℂ) * (conj (F.1 (cz z)) * comp F.1 k z) = _
      ring
  refine ((h (some (i, true))).add (h (some (i, false)))).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, cross]; ring

/-- The Laplacian of the point `i`. -/
theorem lap (hG : Fac G K) (F : Core N) (i : Fin N) {M : HN N} (hM : (M : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (G (cz z) : ℂ) * F.1 (cz z)) :
    ⟪M, lv i F⟫_ℂ = ((∫ z, G (cz z) * grad2 F i z ∂muN N : ℝ) : ℂ) + ∫ z, conj (F.1 (cz z)) * cross G F i z ∂muN N := by
  have hf := hG.isForm F
  have e0 : M = (hf.memc none).toLp _ := Lp.ext (hM.trans (hf.memc none).coeFn_toLp.symm)
  obtain ⟨a1, b1⟩ := inner_int (hf.memc (some (i, true))).coeFn_toLp (cv_ae (some (i, true)) F)
  obtain ⟨a2, b2⟩ := inner_int (hf.memc (some (i, false))).coeFn_toLp (cv_ae (some (i, false)) F)
  have b3 : Integrable (fun z => ((G (cz z) * grad2 F i z : ℝ) : ℂ)) (muN N) := (hG.integrable_mul (integrable_grad2 F i)).ofReal
  rw [e0, green_two_core i hf F, a1, a2, ← integral_add b1 b2, ← integral_complex_ofReal, ← integral_add b3 (hG.integrable_cross F i)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [hG.comp_mulF (IsCore.c1 F.2), cross, grad2, map_add, map_mul, Complex.conj_ofReal]
  push_cast
  rw [← Complex.conj_mul', ← Complex.conj_mul']
  ring

/-- The bonds. -/
theorem bonds (hG : Fac G K) (F : Core N) {M : HN N} (hM : (M : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (G (cz z) : ℂ) * F.1 (cz z)) :
    ⟪M, ∑ j, RootIILimit.bv F j⟫_ℂ = ((∫ z, G (cz z) * (coupling z * ‖F.1 (cz z)‖ ^ 2) ∂muN N : ℝ) : ℂ) := by
  have h1 : ∀ j, ⟪M, RootIILimit.bv F j⟫_ℂ = ((∫ z, G (cz z) * (ManyPoints.gap j z ^ 2 * ‖F.1 (cz z)‖ ^ 2) ∂muN N : ℝ) : ℂ) := fun j => by
    rw [(inner_int hM (bv_ae F j)).1, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [inner_sum, Finset.sum_congr rfl fun j _ => h1 j, ← Complex.ofReal_sum, ← integral_finsetSum _ fun j _ => hG.integrable_mul (integrable_gap F j)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [coupling, Finset.sum_mul, Finset.mul_sum]

/-- **The Hamiltonian against a real factor times the function.** -/
theorem ham (hG : Fac G K) (ε : ℝ) (F : Core N) {M : HN N} (hM : (M : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (G (cz z) : ℂ) * F.1 (cz z)) :
    ⟪M, hamF ε F⟫_ℂ = ((∑ i, ∫ z, G (cz z) * grad2 F i z ∂muN N + ε * ∫ z, G (cz z) * (coupling z * ‖F.1 (cz z)‖ ^ 2) ∂muN N : ℝ) : ℂ) +
      ∑ i, ∫ z, conj (F.1 (cz z)) * cross G F i z ∂muN N := by
  rw [hamF, inner_add_right, inner_smul_right, hG.bonds F hM, inner_sum, Finset.sum_congr rfl fun i _ => hG.lap F i hM, Finset.sum_add_distrib]
  push_cast
  ring

/-! ### Along a field -/

/-- The derivative along a field, point by point. -/
theorem fderiv_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : (Fin N → ℂ) →L[ℝ] E) (v : Fin N → ℂ) : A v = ∑ j, ((v j).re • A (Pi.single j 1) + (v j).im • A (Pi.single j Complex.I)) := by
  have h : v = ∑ j, ((v j).re • (Pi.single j 1 : Fin N → ℂ) + (v j).im • (Pi.single j Complex.I : Fin N → ℂ)) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · exact fun hk => absurd (Finset.mem_univ k) hk
  conv_lhs => rw [h]
  simp only [map_sum, map_add, map_smul]

theorem grad2_eq (F : Core N) (j : Fin N) (z : Fin N → ℍ) :
    grad2 F j z = (z j).im ^ 2 * (‖fderiv ℝ F.1 (cz z) (Pi.single j 1)‖ ^ 2 + ‖fderiv ℝ F.1 (cz z) (Pi.single j Complex.I)‖ ^ 2) := by
  show ‖Dx j F.1 z‖ ^ 2 + ‖Dy j F.1 z‖ ^ 2 = _
  rw [Dx_eq (IsCore.c1 F.2), Dy_eq (IsCore.c1 F.2), norm_mul, norm_mul, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- One point of the field. -/
theorem point_le (F : Core N) (j : Fin N) (z : Fin N → ℍ) (v : ℂ) {δ : ℝ} (hv : ‖v‖ ≤ (z j).im * δ) :
    ‖v.re • fderiv ℝ F.1 (cz z) (Pi.single j 1) + v.im • fderiv ℝ F.1 (cz z) (Pi.single j Complex.I)‖ ≤ |δ| * √(grad2 F j z) := by
  rw [grad2_eq]
  set a := ‖fderiv ℝ F.1 (cz z) (Pi.single j 1)‖
  set b := ‖fderiv ℝ F.1 (cz z) (Pi.single j Complex.I)‖
  have hy := (z j).im_pos
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have h1 : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h2 : ‖v‖ ^ 2 ≤ ((z j).im * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have h3 : (|v.re| * a + |v.im| * b) ^ 2 ≤ (v.re ^ 2 + v.im ^ 2) * (a ^ 2 + b ^ 2) := by
    have := sq_nonneg (|v.re| * b - |v.im| * a)
    rw [← sq_abs v.re, ← sq_abs v.im]
    nlinarith
  calc _ ≤ _ := h3
    _ ≤ ((z j).im * δ) ^ 2 * (a ^ 2 + b ^ 2) := by rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

end Fac

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Fac.ham
#print axioms RH.GravityLaw.EinsteinLimit.Fac.isForm
#print axioms RH.GravityLaw.EinsteinLimit.Fac.point_le
