import Vendor.Whole.Dec30.EinsteinLimit.OnlyVelBound
import Vendor.Whole.Dec30.EinsteinLimit.OnlyCurrentKin

/-!
# The velocity of the function whose velocity is the current

* **`Slow.vel_deriv`**: the derivative in the time of `∑_j c_j ∫ u(w(t, θ_j), z_j) |F_t|²` along a slow curve: the part from the motion of the path, and twice the real part of `⟨F', G F⟩`.
* `vel_algebra`: the Schrödinger equation turns the second part into the Hamiltonian; **`im_ham_Gv`** (from `hamF_fun`) and `im_XF` write it and the current as integrals of `F̄ ∇F` along fields.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {N : ℕ}

/-! ## 1. The Schrödinger equation against a real function -/

theorem vel_algebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a e X u v : H} {r l : ℝ} (he : e = a + (Complex.I * (r : ℂ)) • (X - (l : ℂ) • u)) (h0 : (⟪u, v⟫_ℂ).im = 0) :
    2 * (⟪a, v⟫_ℂ).re = -(2 * r * (⟪X, v⟫_ℂ).im) + 2 * (⟪e, v⟫_ℂ).re := by
  have ha : a = e - (Complex.I * (r : ℂ)) • (X - (l : ℂ) • u) := by rw [he]; abel
  have h1 : ⟪a, v⟫_ℂ = ⟪e, v⟫_ℂ + Complex.I * (r : ℂ) * (⟪X, v⟫_ℂ - (l : ℂ) * ⟪u, v⟫_ℂ) := by
    rw [ha, inner_sub_left, inner_smul_left, inner_sub_left, inner_smul_left]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h1]
  simp only [Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, h0]
  ring

/-- The state multiplied with `∑_j c_j u(w_j, z_j)`. -/
def Gv {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (c : Fin N → ℝ) (W : Fin N → ℂ) (F : Core N) : HN N :=
  ∑ j, ∑ i, ((c j * c3 α β (W j) i : ℝ) : ℂ) • mulOp (bcj (g3 χ i) (continuous_g3 hχ i) (compact_g3 hχ i) j) (cv none F)

theorem sum_ae {ι : Type*} (s : Finset ι) {G : ι → HN N} {g : ι → (Fin N → ℍ) → ℂ} (h : ∀ i ∈ s, (G i : (Fin N → ℍ) → ℂ) =ᵐ[muN N] g i) : ((∑ i ∈ s, G i : HN N) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 (muN N)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (G a) (∑ i ∈ s, G i), h a (Finset.mem_insert_self a s), ih fun i hi => h i (Finset.mem_insert_of_mem hi)] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]

theorem Gv_ae {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (c : Fin N → ℝ) (W : Fin N → ℂ) (F : Core N) :
    (Gv hχ α β c W F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((∑ j, c j * uF χ α β (W j) (z j) : ℝ) : ℂ) * F.1 (cz z) := by
  have h : ∀ j i, (((c j * c3 α β (W j) i : ℝ) : ℂ) • mulOp (bcj (g3 χ i) (continuous_g3 hχ i) (compact_g3 hχ i) j) (cv none F) : HN N) =ᵐ[muN N] fun z => ((c j * c3 α β (W j) i * g3 χ i (z j) : ℝ) : ℂ) * F.1 (cz z) := fun j i => by
    filter_upwards [Lp.coeFn_smul ((c j * c3 α β (W j) i : ℝ) : ℂ) (mulOp (bcj (g3 χ i) (continuous_g3 hχ i) (compact_g3 hχ i) j) (cv none F)), bcj_ae (g3 χ i) (continuous_g3 hχ i) (compact_g3 hχ i) j F] with z a b
    rw [a, Pi.smul_apply, b, smul_eq_mul]; push_cast; ring
  refine (sum_ae Finset.univ fun j _ => sum_ae Finset.univ fun i _ => h j i).trans (ae_of_all _ fun z => ?_)
  simp only
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [uF_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- The derivative of the function whose velocity is the current. -/
theorem Slow.vel_deriv {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {k μ s η E : ℝ} {F F' : ℝ → Core (n + 1)} (hS : Slow T L ħ n σ τ V y k μ s η E F F')
    {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (c θ : Fin (n + 1) → ℝ) {t : ℝ} (ht : t ∈ Icc σ τ) :
    HasDerivWithinAt (fun s => ∑ j, c j * ∫ z, uF χ α β (w (s, θ j)) (z j) * ‖(F s).1 (cz z)‖ ^ 2 ∂muN (n + 1))
      (∑ j, c j * ∫ z, uF' χ α β (w (t, θ j)) (dt w (t, θ j)) (z j) * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) + 2 * (⟪cv none (F' t), Gv hχ α β c (fun j => w (t, θ j)) (F t)⟫_ℂ).re) (Icc σ τ) t := by
  have e0 : ∀ (a : Fin 3 → ℝ) (j : Fin (n + 1)) (G : Core (n + 1)), ∫ z, (∑ i, a i * g3 χ i (z j)) * ‖G.1 (cz z)‖ ^ 2 ∂muN (n + 1) = ∑ i, a i * ∫ z, g3 χ i (z j) * ‖G.1 (cz z)‖ ^ 2 ∂muN (n + 1) := fun a j G => by
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => ?_]
    · exact Finset.sum_congr rfl fun i _ => by rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
    · refine ((int_fF (continuous_g3 hχ i) (compact_g3 hχ i) j G).const_mul (a i)).congr (ae_of_all _ fun z => by simp only; ring)
  have e1 : ∀ s j, ∫ z, uF χ α β (w (s, θ j)) (z j) * ‖(F s).1 (cz z)‖ ^ 2 ∂muN (n + 1) = ∑ i, c3 α β (w (s, θ j)) i * ∫ z, g3 χ i (z j) * ‖(F s).1 (cz z)‖ ^ 2 ∂muN (n + 1) := fun s j => by
    rw [← e0]; simp only [uF_sum]
  have e2 : ∀ j, ∫ z, uF' χ α β (w (t, θ j)) (dt w (t, θ j)) (z j) * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) = ∑ i, c3' α β (w (t, θ j)) (dt w (t, θ j)) i * ∫ z, g3 χ i (z j) * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) := fun j => by
    rw [← e0]; simp only [uF'_sum]
  simp only [e1, e2]
  have h1 : ∀ j, HasDerivWithinAt (fun s => c j * ∑ i, c3 α β (w (s, θ j)) i * ∫ z, g3 χ i (z j) * ‖(F s).1 (cz z)‖ ^ 2 ∂muN (n + 1))
      (c j * ∑ i, (c3' α β (w (t, θ j)) (dt w (t, θ j)) i * ∫ z, g3 χ i (z j) * ‖(F t).1 (cz z)‖ ^ 2 ∂muN (n + 1) +
        c3 α β (w (t, θ j)) i * (2 * (⟪cv none (F' t), mulOp (bcj (g3 χ i) (continuous_g3 hχ i) (compact_g3 hχ i) j) (cv none (F t))⟫_ℂ).re))) (Icc σ τ) t := fun j =>
    (HasDerivWithinAt.fun_sum fun i _ => ((c3_deriv α β (hasDerivAt_dt ((hw.smooth (t, θ j) ht).of_le (by norm_num))) (hw.im_pos ht (θ j)).ne' i).hasDerivWithinAt).mul
      (hS.mean_deriv (g3 χ i) (continuous_g3 hχ i) (compact_g3 hχ i) j ht)).const_mul (c j)
  refine (HasDerivWithinAt.fun_sum fun j _ => h1 j).congr_deriv ?_
  have e3 : 2 * (⟪cv none (F' t), Gv hχ α β c (fun j => w (t, θ j)) (F t)⟫_ℂ).re = ∑ j, c j * ∑ i, c3 α β (w (t, θ j)) i * (2 * (⟪cv none (F' t), mulOp (bcj (g3 χ i) (continuous_g3 hχ i) (compact_g3 hχ i) j) (cv none (F t))⟫_ℂ).re) := by
    rw [Gv, inner_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, Complex.re_ofReal_mul]; ring
  rw [e3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]

/-! ## 2. The fields as integrals -/

theorem int_field (F : Core N) {D : Fin N → ℂ → ℂ} (hD : ∀ j, Continuous (D j)) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ j (z : ℍ), ‖D j z‖ ≤ z.im * K) :
    Integrable (fun z => conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => D j (z j))) (muN N) := by
  have h2 : Continuous fun z : Fin N → ℍ => cz z := continuous_pi fun i => UpperHalfPlane.continuous_coe.comp (continuous_apply i)
  have h1 : ContinuousOn (fderiv ℝ F.1) (upN N) := (IsCore.c1 F.2).continuousOn_fderiv_of_isOpen isOpen_upN le_rfl
  have cF : Continuous fun z : Fin N → ℍ => F.1 (cz z) := (IsCore.c1 F.2).continuousOn.comp_continuous h2 fun z => cz_mem z
  have cD : Continuous fun z : Fin N → ℍ => fderiv ℝ F.1 (cz z) (fun j => D j (z j)) :=
    (h1.comp_continuous h2 fun z => cz_mem z).clm_apply (continuous_pi fun j => (hD j).comp (UpperHalfPlane.continuous_coe.comp (continuous_apply j)))
  have hg : Integrable (fun z => ∑ j, K * (‖F.1 (cz z)‖ ^ 2 + grad2 F j z)) (muN N) := integrable_finsetSum _ fun j _ => ((int_F F).add (int_grad2 F j)).const_mul K
  refine hg.mono' ((Complex.continuous_conj.comp cF).mul cD).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_mul, RCLike.norm_conj, Fac.fderiv_split, ← Finset.mul_sum]
  have a1 : ‖∑ j, ((D j (z j)).re • fderiv ℝ F.1 (cz z) (Pi.single j 1) + (D j (z j)).im • fderiv ℝ F.1 (cz z) (Pi.single j Complex.I))‖ ≤ ∑ j, K * √(grad2 F j z) :=
    norm_sum_le_of_le _ fun j _ => (Fac.point_le F j z _ (hb j (z j))).trans (by rw [abs_of_nonneg hK])
  refine (mul_le_mul_of_nonneg_left a1 (norm_nonneg _)).trans ?_
  rw [← Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have a2 := Real.sq_sqrt (g2_nonneg F j z)
  have a3 : ‖F.1 (cz z)‖ * √(grad2 F j z) ≤ ‖F.1 (cz z)‖ ^ 2 + grad2 F j z := by nlinarith [sq_nonneg (‖F.1 (cz z)‖ - √(grad2 F j z)), sq_nonneg (‖F.1 (cz z)‖), Real.sqrt_nonneg (grad2 F j z)]
  calc _ = K * (‖F.1 (cz z)‖ * √(grad2 F j z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left a3 hK

theorem im_integral {f : (Fin N → ℍ) → ℂ} (hf : Integrable f (muN N)) : (∫ z, f z ∂muN N).im = ∫ z, (f z).im ∂muN N := (integral_im hf).symm

/-- The current of a function of the core: the half of the divergence is real and drops out. -/
theorem im_XF {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) (F : Core N) (hi : Integrable (fun z => conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => h j • vf χ α β (z j))) (muN N)) :
    (⟪cv none F, XF hχ α β h F⟫_ℂ).im = (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => h j • vf χ α β (z j)) ∂muN N).im := by
  have e1 : ⟪cv none F, XF hχ α β h F⟫_ℂ = ∫ z, conj (F.1 (cz z)) * xF (vf χ α β) h F.1 (cz z) ∂muN N := Current.inner_ae (cv_ae none F) (memLp_xF hχ α β h F).coeFn_toLp
  have i1 : Integrable (fun z => conj (F.1 (cz z)) * xF (vf χ α β) h F.1 (cz z)) (muN N) := (IsCore.memc F.2 none).star.integrable_mul (memLp_xF hχ α β h F)
  rw [e1, im_integral i1, im_integral hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [xF, mul_add, Complex.add_im, show conj (F.1 (cz z)) * (((1 / 2 * ∑ j, h j * divX (vf χ α β) (cz z j) : ℝ) : ℂ) * F.1 (cz z)) = (((1 / 2 * ∑ j, h j * divX (vf χ α β) (cz z j)) * ‖F.1 (cz z)‖ ^ 2 : ℝ) : ℂ) by
    rw [mul_left_comm, Complex.conj_mul']; push_cast; ring, Complex.ofReal_im, add_zero]
  rfl

theorem gradC₁_mul (c : ℝ) {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (z : ℂ) : gradC₁ (fun z => c * g z) z = (c : ℂ) * gradC₁ g z := by
  have h : fderiv ℝ (fun z => c * g z) z = c • fderiv ℝ g z := fderiv_const_mul (hg.differentiable one_ne_zero z) c
  rw [gradC₁, h, gradC₁]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  push_cast; ring

/-- The Hamiltonian against the function whose velocity is the current. -/
theorem im_ham_Gv {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β a ε : ℝ) (h : Fin N → ℝ) (W : Fin N → ℂ) (F : Core N) : (⟪hamF ε F, Gv hχ α β (fun j => a * h j) W F⟫_ℂ).im =
    -(a * (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (fun j => h j • ((((z j).im ^ 2 : ℝ) : ℂ) * gradC₁ (uF χ α β (W j)) (z j))) ∂muN N).im) := by
  have e1 : ⟪hamF ε F, Gv hχ α β (fun j => a * h j) W F⟫_ℂ = ∫ z, conj ((hamF ε F : HN N) z) * (((∑ j, a * h j * uF χ α β (W j) (z j) : ℝ) : ℂ) * F.1 (cz z)) ∂muN N :=
    Current.inner_ae (ae_of_all _ fun _ => rfl) (Gv_ae hχ α β _ W F)
  have hd : ∀ j, ContDiff ℝ 1 fun z => a * h j * uF χ α β (W j) z := fun j => contDiff_const.mul (contDiff_uF hχ α β (W j))
  rw [e1, hamF_fun ε (fun j z => a * h j * uF χ α β (W j) z) hd (fun j => (compact_uF hχ α β (W j)).mul_left) (fun j => ?_) F]
  · congr 1
    rw [← Complex.im_ofReal_mul, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [show (fun j => (((z j).im ^ 2 : ℝ) : ℂ) * gradC₁ (fun z => a * h j * uF χ α β (W j) z) (z j)) = a • fun j => h j • ((((z j).im ^ 2 : ℝ) : ℂ) * gradC₁ (uF χ α β (W j)) (z j)) from funext fun j => by
      rw [gradC₁_mul _ (contDiff_uF hχ α β (W j)), Pi.smul_apply, Complex.real_smul, Complex.real_smul]; push_cast; ring, map_smul, Complex.real_smul]
    ring
  · refine (closure_mono fun z hz => ?_).trans hχ.inside
    rw [Function.mem_support] at hz ⊢
    exact fun h0 => hz (by rw [uF, h0]; ring)

theorem im_F_Gv {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (c : Fin N → ℝ) (W : Fin N → ℂ) (F : Core N) : (⟪cv none F, Gv hχ α β c W F⟫_ℂ).im = 0 := by
  rw [Gv, inner_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_smul_right, Complex.im_ofReal_mul, inner_bcj, Complex.ofReal_im, mul_zero]

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Slow.vel_deriv
#print axioms RH.GravityLaw.EinsteinLimit.im_ham_Gv
#print axioms RH.GravityLaw.EinsteinLimit.im_XF
