import Vendor.Whole.Dec31.UnfoldedOnly.Along

/-!
# Site functions: bounds that do not depend on the number of points, and integrals in the gauge of one point

Eleventh file of the second half of Root II on the unfolded lattice.

* `DD_site`, `lapH_site`: the derivatives of a function of one point. **`exists_site`**: for a smooth function with compact support in the table, carried to all the copies, one bound serves every point and every number of points.
* `pol i G H = ∑ (∇_i G)‾ · ∇_i H`; `pol_smul`: a common relabelling carries it along.
* **`int_gauge`**: the integral of a density that a common relabelling does not change is the same over the gauge of every point.
* `off_mul`: a multiplication that vanishes where `ϑ ≠ 1` sees only `ϑx`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ}

/-! ## 1. Functions of one point -/

/-- `y ∂_v f` at a point. -/
def dS (f : ℂ → ℝ) (v w : ℂ) : ℝ := w.im * fderiv ℝ f w v

theorem DD_site {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (j i : Fin (N + 1)) (v : ℂ) (z : Cf N) :
    DD v i (fun z => (siteU f j z : ℂ)) z = if i = j then (dS f v (z j) : ℂ) else 0 := by
  have h1 : HasFDerivAt (fun ζ : Fin (N + 1) → ℂ => ζ j) (ContinuousLinearMap.proj j : (Fin (N + 1) → ℂ) →L[ℝ] ℂ) (cz z) := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.proj j : (Fin (N + 1) → ℂ) →L[ℝ] ℂ)
  have h2 : HasFDerivAt f (fderiv ℝ f (z j)) (cz z j) := (hf.differentiable (by simp) _).hasFDerivAt
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp (cz z) (h2.comp (cz z) h1)
  have e : exN (fun z : Cf N => (siteU f j z : ℂ)) =ᶠ[𝓝 (cz z)] Complex.ofRealCLM ∘ f ∘ fun ζ : Fin (N + 1) → ℂ => ζ j := by
    filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ using exN_site f j hζ
  rw [DD, e.fderiv_eq, h3.fderiv]
  by_cases hi : i = j
  · subst hi; simp [dS]
  · simp [hi, Pi.single_apply, Ne.symm hi]

theorem dS_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℂ) : ContDiff ℝ ∞ (dS f v) :=
  Complex.imCLM.contDiff.mul ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

theorem dS_off {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) {z : ℍ} (hz : z ∉ K) (v : ℂ) : dS f v z = 0 := by
  have h : f =ᶠ[𝓝 (z : ℂ)] fun _ => 0 := by
    have h1 : (UpperHalfPlane.coe '' Kᶜ) ∈ 𝓝 (z : ℂ) := (isOpenEmbedding_coe.isOpenMap _ hf.cpt.isClosed.isOpen_compl).mem_nhds ⟨z, hz, rfl⟩
    filter_upwards [h1] with _ ⟨w, hw, e⟩
    rw [← e]; exact hf.off w hw
  rw [dS, h.fderiv_eq]; simp

/-- The derivative of a site function is a site function. -/
theorem SiteF.deriv {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) (v : ℂ) : SiteF (dS f v) K := ⟨dS_smooth hf.smooth v, hf.cpt, hf.sub, fun _ hz => dS_off hf hz v⟩

theorem SiteF.exists_bound {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℍ, |f z| ≤ B := by
  obtain ⟨B, hB⟩ := hf.cpt.exists_bound_of_continuousOn (f := fun z : ℍ => f z) (hf.smooth.continuous.comp UpperHalfPlane.continuous_coe).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact (hB z hz).trans (le_max_left _ _)
  · rw [hf.off z hz, abs_zero]; exact le_max_right _ _

theorem lapH_site {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (j i : Fin (N + 1)) (z : Cf N) :
    lapH i (fun z => (siteU f j z : ℂ)) z = if i = j then ((-(dS (dS f 1) 1 (z j) + dS (dS f Complex.I) Complex.I (z j) - dS f Complex.I (z j)) : ℝ) : ℂ) else 0 := by
  rw [lapH_eq (c2_site hf j)]
  by_cases hi : i = j
  · subst hi
    have e : ∀ v, DD v i (fun z : Cf N => (siteU f i z : ℂ)) = fun z => (siteU (dS f v) i z : ℂ) := fun v => funext fun z => by rw [DD_site hf, if_pos rfl]; rfl
    rw [e, e, DD_site (dS_smooth hf _), DD_site (dS_smooth hf _), if_pos rfl, if_pos rfl, if_pos rfl]
    push_cast; rfl
  · have e : ∀ v, DD v i (fun z : Cf N => (siteU f j z : ℂ)) = fun _ => 0 := fun v => funext fun z => by rw [DD_site hf, if_neg hi]
    rw [e, e, DD_const, DD_const, if_neg hi]; simp

/-- **One bound for every point and every number of points.** -/
theorem exists_site {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) : ∃ B B' : ℝ, 0 ≤ B ∧ 0 ≤ B' ∧ ∀ (N : ℕ) (j : Fin (N + 1)), ∃ h : Inv (tg j (siteU (N := N) f j)) B, ∀ i z, ‖h.lp i z‖ ≤ B' := by
  obtain ⟨b0, p0, h0⟩ := hf.exists_bound
  obtain ⟨b1, p1, h1⟩ := (hf.deriv 1).exists_bound
  obtain ⟨b2, p2, h2⟩ := (hf.deriv Complex.I).exists_bound
  obtain ⟨b3, p3, h3⟩ := ((hf.deriv 1).deriv 1).exists_bound
  obtain ⟨b4, p4, h4⟩ := ((hf.deriv Complex.I).deriv Complex.I).exists_bound
  refine ⟨b0 + b1 + b2, b3 + b4 + b2, by positivity, by positivity, fun N j => ?_⟩
  have hoff : ∀ z : Cf N, z j ∉ K → siteU f j z = 0 := fun z hz => hf.off _ hz
  refine ⟨inv_tg hf.cpt hf.sub hoff (c2_site hf.smooth j) (by positivity) (fun z => (h0 _).trans (by linarith)) fun i z => ?_, fun i z => ?_⟩
  · rw [gden, DD_site hf.smooth, DD_site hf.smooth]
    by_cases hi : i = j
    · rw [if_pos hi, if_pos hi, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have a := pow_le_pow_left₀ (abs_nonneg _) (h1 (z j)) 2
      have b := pow_le_pow_left₀ (abs_nonneg _) (h2 (z j)) 2
      nlinarith [mul_nonneg p0 p1, mul_nonneg p0 p2, mul_nonneg p1 p2, sq_nonneg b0]
    · rw [if_neg hi, if_neg hi, norm_zero, zero_pow two_ne_zero, add_zero]; positivity
  · show ‖lapH i (fun z => (tg j (siteU f j) z : ℂ)) z‖ ≤ _
    have key : ∀ w : Cf N, ‖lapH i (fun z => (siteU f j z : ℂ)) w‖ ≤ b3 + b4 + b2 := fun w => by
      rw [lapH_site hf.smooth]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h3 _) (h4 _))) (h2 _))
      · rw [norm_zero]; positivity
    rcases tg_cases (j := j) hf.sub z with ⟨g, hg⟩ | h
    · rw [lapH_tg hf.cpt hf.sub hoff (c2_site hf.smooth j) hg]; exact key _
    · rw [lapH_congr (c2_tg hf.cpt hf.sub hoff (c2_site hf.smooth j)) UnfoldedLimit.c2_zero (tg_near_zeroC hf.cpt hoff h), lapH_const0, norm_zero]; positivity

/-! ## 2. The product of two gradients -/

/-- The product of the gradients of two functions at the point `i`. -/
def pol (i : Fin (N + 1)) (G H : Cf N → ℂ) (z : Cf N) : ℂ := ∑ b, conj (DD (dir b) i G z) * DD (dir b) i H z

theorem pol_eq (i : Fin (N + 1)) {G H : Cf N → ℂ} (hG : C2N G) (hH : C2N H) (z : Cf N) :
    pol i G H z = (((gden i (fun z => G z + 1 * H z) z : ℝ) : ℂ) - ((gden i (fun z => G z + (-1) * H z) z : ℝ) : ℂ) - Complex.I * (((gden i (fun z => G z + Complex.I * H z) z : ℝ) : ℂ) - ((gden i (fun z => G z + (-Complex.I) * H z) z : ℝ) : ℂ))) / 4 := by
  have k : ∀ (c : ℂ) (v : ℂ), DD v i (fun z => G z + c * H z) z = DD v i G z + c * DD v i H z := fun c v => by
    rw [DD_add hG.c1 (hH.const_mul c).c1, DD_smul c hH.c1]
  simp only [pol, gden, k, Fintype.sum_bool]
  show conj (DD 1 i G z) * DD 1 i H z + conj (DD Complex.I i G z) * DD Complex.I i H z = _
  push_cast
  simp only [← Complex.conj_mul', map_add, map_mul, map_one, map_neg, Complex.conj_I]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI]
  ring

/-- **A common relabelling carries it along.** -/
theorem pol_smul (i : Fin (N + 1)) {G H : Cf N → ℂ} (hG : C2N G) (hH : C2N H) (g : W) (z : Cf N) : pol i (fun z => G (g • z)) (fun z => H (g • z)) z = pol i G H (g • z) := by
  rw [pol_eq i (hG.smul g) (hH.smul g), pol_eq i hG hH]
  have k : ∀ c : ℂ, gden i (fun z => G (g • z) + c * H (g • z)) z = gden i (fun z => G z + c * H z) (g • z) := fun c => gden_smul (hG.add' (hH.const_mul c)) g i z
  rw [k, k, k, k]

/-- **The integral of an invariant density is the same over the gauge of every point.** -/
theorem int_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : Fin (N + 1)) {f : Cf N → E} (hf : ∀ (g : W) z, f (g • z) = f z) : ∫ z, f z ∂muU N = ∫ z, f z ∂muG j :=
  (isFundamentalDomain_gset 0).setIntegral_eq (isFundamentalDomain_gset j) hf

/-! ## 3. Multiplications that see only a part -/

/-- **A multiplication that vanishes where `ϑ ≠ 1` sees only `ϑx`.** -/
theorem off_mul {w w' : C(Cf N, ℂ)} {B B' : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (hw' : ∀ z, ‖w' z‖ ≤ B') (h : ∀ z, w z ≠ 0 → w' z = 1) (x : HU N) : bmul w B hw x = bmul w B hw (bmul w' B' hw' x) := by
  refine Lp.ext ?_
  filter_upwards [bmul_ae w hw x, bmul_ae w hw (bmul w' B' hw' x), bmul_ae w' hw' x] with z a b c
  rw [a, b, c]
  by_cases h0 : w z = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [h z h0, one_mul]

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.exists_site
#print axioms RH.GravityLaw.UnfoldedOnly.pol_smul
#print axioms RH.GravityLaw.UnfoldedOnly.off_mul
