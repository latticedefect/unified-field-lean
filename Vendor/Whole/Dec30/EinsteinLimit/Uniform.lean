import Vendor.Whole.Dec30.EinsteinLimit.Residual

/-!
# The cut-off and the remainder of the coupling, with powers of the number of points

* **`exists_cutoff_poly`**: on `ℂ^N` there are cut-offs at every radius `r ≤ 1` whose constant is at most `b N/r⁵`, `b` one number for all `N` and `r`: a product of one fixed cut-off in each point.
* **`rem3_le`**: near configurations whose points lie in a compact set `K₁` of the half plane the remainder of third order of the coupling is at most `C N ‖ξ‖³`, `C` one number for all `N`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.Root

open scoped Topology ContDiff

variable {N : ℕ}

/-! ## 1. The cut-off -/

/-- The product of one cut-off in each point, at the radius `r`. -/
def prodCut (φ : ℂ → ℝ) (r : ℝ) (ξ : Fin N → ℂ) : ℝ := ∏ i, φ (r⁻¹ • ξ i)

/-- `t³ ≥ 1` for `t = 2‖ξ‖/r ≥ 1`. -/
theorem cube_ge {r u : ℝ} (hr : 0 < r) (hu : r / 2 ≤ u) : 1 ≤ 8 / r ^ 3 * u ^ 3 := by
  have h1 : 1 ≤ 2 / r * u := by rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
  calc (1 : ℝ) ≤ (2 / r * u) ^ 3 := one_le_pow₀ h1
    _ = _ := by ring

theorem exists_cutoff_poly : ∃ b : ℝ, 0 ≤ b ∧ ∀ (N : ℕ) (r : ℝ), 1 ≤ N → 0 < r → r ≤ 1 → ∃ χ : (Fin N → ℂ) → ℝ, Cut r (b * N / r ^ 5) χ := by
  let f : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ 2 f := f.contDiff
  have f0 : ∀ w, 0 ≤ f w := fun w => f.nonneg
  have f1 : ∀ w, f w ≤ 1 := fun w => f.le_one
  have fone : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → f w = 1 := fun w hw => f.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hw)
  have fzero : ∀ w : ℂ, 1 ≤ ‖w‖ → f w = 0 := fun w hw => f.zero_of_le_dist (by rw [dist_zero_right]; exact hw)
  have hc : HasCompactSupport f := f.hasCompactSupport
  have s1 : ContDiff ℝ 1 (fderiv ℝ f) := hs.fderiv_right (by norm_num)
  obtain ⟨b1, hb1⟩ := s1.continuous.bounded_above_of_compact_support (HasCompactSupport.fderiv ℝ hc)
  have c2 : ∀ v : ℂ, Continuous fun w => fderiv ℝ (fun w => fderiv ℝ f w v) w v := fun v =>
    ((s1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have k2 : ∀ v : ℂ, HasCompactSupport fun w => fderiv ℝ (fun w => fderiv ℝ f w v) w v := fun v => by
    have a : HasCompactSupport fun w => fderiv ℝ f w v := HasCompactSupport.fderiv_apply ℝ hc v
    exact HasCompactSupport.fderiv_apply ℝ a v
  obtain ⟨b2, hb2⟩ := (c2 1).bounded_above_of_compact_support (k2 1)
  obtain ⟨b3, hb3⟩ := (c2 Complex.I).bounded_above_of_compact_support (k2 Complex.I)
  have hb10 : 0 ≤ b1 := (norm_nonneg _).trans (hb1 0)
  have hb20 : 0 ≤ b2 := (norm_nonneg _).trans (hb2 0)
  have hb30 : 0 ≤ b3 := (norm_nonneg _).trans (hb3 0)
  refine ⟨8 * (b1 + b2 + b3), by positivity, fun N r hN hr hr1 => ⟨prodCut f r, ?_⟩⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsm : ContDiff ℝ 2 (prodCut f r : (Fin N → ℂ) → ℝ) := by
    unfold prodCut
    exact contDiff_prod fun i _ => hs.comp ((contDiff_const (c := r⁻¹)).smul (contDiff_apply ℝ ℂ i))
  have hP0 : ∀ ξ : Fin N → ℂ, 0 ≤ prodCut f r ξ := fun ξ => Finset.prod_nonneg fun i _ => f0 _
  have hnorm : ∀ (w : ℂ), ‖r⁻¹ • w‖ = ‖w‖ / r := fun w => by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hone : ∀ ξ : Fin N → ℂ, ‖ξ‖ ≤ r / 2 → prodCut f r ξ = 1 := fun ξ hξ => Finset.prod_eq_one fun i _ => fone _ (by
    rw [hnorm, div_le_iff₀ hr]; linarith [(norm_le_pi_norm ξ i).trans hξ])
  have hzero : ∀ ξ : Fin N → ℂ, r ≤ ‖ξ‖ → prodCut f r ξ = 0 := fun ξ hξ => by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖ξ i‖
    have h1 : ‖ξ‖ ≤ ‖ξ i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (fzero _ (by rw [hnorm, le_div_iff₀ hr, one_mul]; exact hξ.trans h1))
  -- the product with one factor changed is at most one factor
  have hrest : ∀ (i : Fin N) (ξ : Fin N → ℂ), |∏ k ∈ Finset.univ.erase i, f (r⁻¹ • ξ k)| ≤ 1 := fun i ξ => by
    rw [abs_of_nonneg (Finset.prod_nonneg fun k _ => f0 _)]
    exact Finset.prod_le_one (fun k _ => f0 _) fun k _ => f1 _
  -- the first derivative
  have hd1 : ∀ ξ : Fin N → ℂ, HasFDerivAt (prodCut f r) (∑ i, (∏ k ∈ Finset.univ.erase i, f (r⁻¹ • ξ k)) •
      ((fderiv ℝ f (r⁻¹ • ξ i)).comp (r⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i))) ξ := fun ξ => by
    refine HasFDerivAt.finsetProd fun i _ => ?_
    exact ((hs.differentiable two_ne_zero) _).hasFDerivAt.comp ξ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).hasFDerivAt.const_smul r⁻¹)
  have hb1' : ∀ ξ : Fin N → ℂ, ‖fderiv ℝ (prodCut f r) ξ‖ ≤ N * (b1 / r) := fun ξ => by
    rw [(hd1 ξ).fderiv]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => b1 / r) fun i _ => ?_).trans (le_of_eq ?_))
    · rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ 1 * (‖fderiv ℝ f (r⁻¹ • ξ i)‖ * ‖r⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i‖) :=
            mul_le_mul (hrest i ξ) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (b1 * r⁻¹) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hb1 _) ?_ (norm_nonneg _) hb10) zero_le_one
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            refine mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_)
            rw [one_mul]; exact norm_le_pi_norm v i
        _ = _ := by rw [one_mul, div_eq_mul_inv]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- along a basis vector only one factor moves
  have hline : ∀ (j : Fin N × Bool) (ξ : Fin N → ℂ), fderiv ℝ (prodCut f r) ξ (bv j) =
      (∏ k ∈ Finset.univ.erase j.1, f (r⁻¹ • ξ k)) * (r⁻¹ * fderiv ℝ f (r⁻¹ • ξ j.1) (if j.2 then 1 else Complex.I)) := fun j ξ => by
    rw [(hd1 ξ).fderiv, _root_.sum_apply, Finset.sum_eq_single j.1]
    · simp [bv]
    · intro i _ hi
      simp [bv, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsecond : ∀ (j : Fin N × Bool) (ξ : Fin N → ℂ), fderiv ℝ (fun ζ => fderiv ℝ (prodCut f r) ζ (bv j)) ξ (bv j) =
      (∏ k ∈ Finset.univ.erase j.1, f (r⁻¹ • ξ k)) * (r⁻¹ * (r⁻¹ * fderiv ℝ (fun w => fderiv ℝ f w (if j.2 then 1 else Complex.I)) (r⁻¹ • ξ j.1) (if j.2 then 1 else Complex.I))) := fun j ξ => by
    set v : ℂ := if j.2 then 1 else Complex.I with hv
    have hdiff : DifferentiableAt ℝ (fun ζ => fderiv ℝ (prodCut f r) ζ (bv j)) ξ := ((hsm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero ξ
    have a1 : HasDerivAt (fun s : ℝ => ξ + s • bv j) (bv j) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (bv j)).const_add ξ
    have a2 : HasFDerivAt (fun ζ => fderiv ℝ (prodCut f r) ζ (bv j)) (fderiv ℝ (fun ζ => fderiv ℝ (prodCut f r) ζ (bv j)) ξ) (ξ + (0 : ℝ) • bv j) := by simpa using hdiff.hasFDerivAt
    have a3 := a2.comp_hasDerivAt (0 : ℝ) a1
    have hbj : ∀ k, k ≠ j.1 → (bv j : Fin N → ℂ) k = 0 := fun k hk => by rw [bv, Pi.single_eq_of_ne hk]
    have hbj' : (bv j : Fin N → ℂ) j.1 = v := by rw [bv, Pi.single_eq_same]
    have e : (fun s : ℝ => fderiv ℝ (prodCut f r) (ξ + s • bv j) (bv j)) =
        fun s => (∏ k ∈ Finset.univ.erase j.1, f (r⁻¹ • ξ k)) * (r⁻¹ * fderiv ℝ f (r⁻¹ • ξ j.1 + s • (r⁻¹ • v)) v) := funext fun s => by
      rw [hline]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        rw [Pi.add_apply, Pi.smul_apply, hbj k (Finset.ne_of_mem_erase hk), smul_zero, add_zero]
      · rw [Pi.add_apply, Pi.smul_apply, hbj', smul_add, smul_comm s]
    have b1' : HasDerivAt (fun s : ℝ => r⁻¹ • ξ j.1 + s • (r⁻¹ • v)) (r⁻¹ • v) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r⁻¹ • v)).const_add (r⁻¹ • ξ j.1)
    have hd2 : DifferentiableAt ℝ (fun w => fderiv ℝ f w v) (r⁻¹ • ξ j.1) := (s1.clm_apply contDiff_const).differentiable one_ne_zero _
    have b2' : HasFDerivAt (fun w => fderiv ℝ f w v) (fderiv ℝ (fun w => fderiv ℝ f w v) (r⁻¹ • ξ j.1)) (r⁻¹ • ξ j.1 + (0 : ℝ) • (r⁻¹ • v)) := by simpa using hd2.hasFDerivAt
    have a4 := ((b2'.comp_hasDerivAt (0 : ℝ) b1').const_mul r⁻¹).const_mul (∏ k ∈ Finset.univ.erase j.1, f (r⁻¹ • ξ k))
    have a5 : HasDerivAt (fun s : ℝ => fderiv ℝ (prodCut f r) (ξ + s • bv j) (bv j)) (fderiv ℝ (fun ζ => fderiv ℝ (prodCut f r) ζ (bv j)) ξ (bv j)) 0 := a3
    rw [e] at a5
    refine a5.unique (a4.congr_deriv ?_)
    rw [map_smul, smul_eq_mul]
  have hb2' : ∀ (j : Fin N × Bool) (ξ : Fin N → ℂ), |fderiv ℝ (fun ζ => fderiv ℝ (prodCut f r) ζ (bv j)) ξ (bv j)| ≤ (b2 + b3) / r ^ 2 := fun j ξ => by
    have h2 : |fderiv ℝ (fun w => fderiv ℝ f w (if j.2 then 1 else Complex.I)) (r⁻¹ • ξ j.1) (if j.2 then 1 else Complex.I)| ≤ b2 + b3 := by
      rcases j.2 with _ | _
      · exact (hb3 _).trans (by linarith)
      · exact (hb2 _).trans (by linarith)
    rw [hsecond, abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < r⁻¹ by positivity)]
    calc _ ≤ 1 * (r⁻¹ * (r⁻¹ * (b2 + b3))) := mul_le_mul (hrest _ ξ) (by gcongr) (by positivity) zero_le_one
      _ = _ := by field_simp
  -- where the derivatives vanish
  have hnear : ∀ ξ : Fin N → ℂ, ‖ξ‖ < r / 2 → ∀ᶠ ζ in 𝓝 ξ, prodCut f r ζ = 1 := fun ξ hξ => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with ζ hζ using hone ζ (le_of_lt hζ)
  have hfar : ∀ ξ : Fin N → ℂ, r < ‖ξ‖ → ∀ᶠ ζ in 𝓝 ξ, prodCut f r ζ = 0 := fun ξ hξ => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with ζ hζ using hzero ζ (le_of_lt hζ)
  have zero1 : ∀ ξ : Fin N → ℂ, (‖ξ‖ < r / 2 ∨ r < ‖ξ‖) → fderiv ℝ (prodCut f r) ξ = 0 := fun ξ hξ => by
    rcases hξ with h | h
    · rw [Filter.EventuallyEq.fderiv_eq (f₁ := prodCut f r) (f := fun _ => 1) (hnear ξ h)]; simp
    · rw [Filter.EventuallyEq.fderiv_eq (f₁ := prodCut f r) (f := fun _ => 0) (hfar ξ h)]; simp
  have zero2 : ∀ (j : Fin N × Bool) (ξ : Fin N → ℂ), (‖ξ‖ < r / 2 ∨ r < ‖ξ‖) → fderiv ℝ (fun ζ => fderiv ℝ (prodCut f r) ζ (bv j)) ξ (bv j) = 0 := fun j ξ hξ => by
    have : ∀ᶠ ζ in 𝓝 ξ, fderiv ℝ (prodCut f r) ζ (bv j) = 0 := by
      rcases hξ with h | h
      · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with ζ hζ
        rw [zero1 ζ (Or.inl hζ)]; rfl
      · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with ζ hζ
        rw [zero1 ζ (Or.inr hζ)]; rfl
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) this]; simp
  have hK : ∀ {x u : ℝ}, 0 ≤ u → (u < r / 2 → x = 0) → |x| ≤ N * (b1 + b2 + b3) / r ^ 2 → |x| ≤ 8 * (b1 + b2 + b3) * N / r ^ 5 * u ^ 3 := fun {x u} hu h0 h1 => by
    by_cases h : u < r / 2
    · rw [h0 h, abs_zero]; positivity
    · refine h1.trans ?_
      have h2 := cube_ge hr (not_lt.1 h)
      calc _ ≤ N * (b1 + b2 + b3) / r ^ 2 * (8 / r ^ 3 * u ^ 3) := le_mul_of_one_le_right (by positivity) h2
        _ = _ := by field_simp
  have hr2 : r ^ 2 ≤ r := by nlinarith
  refine ⟨hsm, hP0, fun ξ => Finset.prod_le_one (fun i _ => f0 _) fun i _ => f1 _, hone, hzero, by positivity, fun ξ => ?_, fun ξ j => ?_, fun ξ h => zero1 ξ (Or.inr h), fun ξ j h => zero2 j ξ (Or.inr h)⟩
  · have h1 := hK (x := ‖fderiv ℝ (prodCut f r) ξ‖) (norm_nonneg ξ) (fun h => by rw [zero1 ξ (Or.inl h), norm_zero]) (by
      rw [abs_of_nonneg (norm_nonneg _)]
      refine (hb1' ξ).trans ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ hr (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hr2 hb10, mul_nonneg (add_nonneg hb20 hb30) hr.le])
    rwa [abs_of_nonneg (norm_nonneg _)] at h1
  · refine hK (norm_nonneg ξ) (fun h => zero2 j ξ (Or.inl h)) ((hb2' j ξ).trans ?_)
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith

/-! ## 2. The remainder of the coupling -/

/-- The values at the point `i` and at the next one. -/
def pairL (i : Fin N) : (Fin N → ℂ) →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) (finRotate N i))

theorem pairL_apply (i : Fin N) (ζ : Fin N → ℂ) : pairL i ζ = (ζ i, ζ (finRotate N i)) := rfl

theorem norm_pairL_le (i : Fin N) (ζ : Fin N → ℂ) : ‖pairL i ζ‖ ≤ ‖ζ‖ := by
  rw [pairL_apply, Prod.norm_def]; exact max_le (norm_le_pi_norm ζ i) (norm_le_pi_norm ζ _)

theorem pairL_mem {ζ : Fin N → ℂ} (h : ζ ∈ upN N) (i : Fin N) : pairL i ζ ∈ upp := ⟨h i, h _⟩

theorem fderiv_cpl_sum {q : Fin N → ℂ} (hq : q ∈ upN N) (ξ : Fin N → ℂ) : fderiv ℝ cpl q ξ = ∑ i, fderiv ℝ sqd (pairL i q) (pairL i ξ) := by
  have h : HasFDerivAt (cpl (N := N)) (∑ i, (fderiv ℝ sqd (pairL i q)).comp (pairL i)) q := by
    refine HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
    exact HasFDerivAt.comp (g := sqd) q (hasFDerivAt_sqd (pairL_mem hq i)).differentiableAt.hasFDerivAt (pairL i).hasFDerivAt
  rw [h.fderiv]
  simp

/-- The derivative of a linear form along a line. -/
theorem hasDerivAt_form {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F →L[ℝ] ℝ} {x : E} (hG : DifferentiableAt ℝ G x) (v : E) (w : F) :
    HasDerivAt (fun s : ℝ => G (x + s • v) w) (fderiv ℝ G x v w) 0 := by
  have a : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have e : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have b : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v) := by rw [e]; exact hG.hasFDerivAt
  have c : HasDerivAt (fun s : ℝ => G (x + s • v)) (fderiv ℝ G x v) 0 := b.comp_hasDerivAt (0 : ℝ) a
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) c

theorem second_cpl_sum {q : Fin N → ℂ} (hq : q ∈ upN N) (ξ : Fin N → ℂ) :
    fderiv ℝ (fderiv ℝ cpl) q ξ ξ = ∑ i, fderiv ℝ (fderiv ℝ sqd) (pairL i q) (pairL i ξ) (pairL i ξ) := by
  have d1 : DifferentiableAt ℝ (fderiv ℝ (cpl (N := N))) q :=
    (((contDiffOn_cpl (n := 2) (by norm_num)).fderiv_of_isOpen isOpen_upN (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt (isOpen_upN.mem_nhds hq)
  have d2 : ∀ i, DifferentiableAt ℝ (fderiv ℝ sqd) (pairL i q) := fun i =>
    (((contDiffOn_sqd_all (n := 2) (by norm_num)).fderiv_of_isOpen isOpen_upp (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt (isOpen_upp.mem_nhds (pairL_mem hq i))
  have h1 := hasDerivAt_form d1 ξ ξ
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDerivAt_form (d2 i) (pairL i ξ) (pairL i ξ)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  have hc : ContinuousAt (fun s : ℝ => q + s • ξ) 0 := by fun_prop
  have hn : ∀ᶠ s : ℝ in 𝓝 0, q + s • ξ ∈ upN N := hc.eventually (by simpa using isOpen_upN.mem_nhds hq)
  filter_upwards [hn] with s hs
  rw [fderiv_cpl_sum hs]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_smul]

/-- **The remainder of the coupling is at most `C N ‖ξ‖³`**, for configurations with points in a compact set, `C` and the radius the same for every number of points. -/
theorem rem3_le {K₁ : Set ℂ} (hK : IsCompact K₁) (hup : ∀ w ∈ K₁, 0 < w.im) : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (q : Fin N → ℂ), (∀ i, q i ∈ K₁) → ∀ ξ : Fin N → ℂ, ‖ξ‖ ≤ r →
    |rem3 q ξ| ≤ C * N * ‖ξ‖ ^ 3 := by
  obtain ⟨r, hr, C, hC, h⟩ := taylor_three isOpen_upp (contDiffOn_sqd_all (by norm_num)) (hK.prod hK) fun p hp => ⟨hup _ hp.1, hup _ hp.2⟩
  refine ⟨r, hr, C, hC, fun N q hq ξ hξ => ?_⟩
  have hqu : q ∈ upN N := fun i => hup _ (hq i)
  have e : rem3 q ξ = ∑ i, (sqd (pairL i q + pairL i ξ) - sqd (pairL i q) - fderiv ℝ sqd (pairL i q) (pairL i ξ) -
      1 / 2 * fderiv ℝ (fderiv ℝ sqd) (pairL i q) (pairL i ξ) (pairL i ξ)) := by
    rw [rem3, fderiv_cpl_sum hqu, second_cpl_sum hqu, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 3
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => C * ‖ξ‖ ^ 3) fun i _ => ?_).trans (le_of_eq ?_))
  · refine ((h (pairL i q) ⟨hq i, hq _⟩ (pairL i ξ) ((norm_pairL_le i ξ).trans hξ)).2).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_pairL_le i ξ) 3) hC
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_cutoff_poly
#print axioms RH.GravityLaw.EinsteinLimit.rem3_le
