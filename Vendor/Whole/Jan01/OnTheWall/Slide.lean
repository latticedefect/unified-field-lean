import Vendor.Whole.Jan01.OnTheWall.Fold

/-!
# The motion along a wall, of one point

Second file on universes that lie on a wall. `sl c s z = e^s (z − c) + c` moves the half plane along the line `Re = c`. It is an isometry, `sl s ∘ sl t = sl (s + t)`, and it commutes with the reflection in the line. `slj` moves the point `j` only.

* `slj_comm`: it commutes with `σ` on configurations. `integral_slj`, `c2_slj`, `gden_slj`: area and gradients do not change.
* `exists_keep`: for a short time a compact part of `D` stays in a compact part of `D`, and moves by at most `C |s|`.
* `kf`: the derivative along the motion; `hasDerivAt_kf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ} {c : ℝ} {σ : W} {D : Set ℍ}

/-- **The motion along the line `Re = c`.** -/
def sl (c s : ℝ) : ℍ → ℍ := mv (c * (1 - Real.exp s)) s 1

theorem sl_coe (s : ℝ) (z : ℍ) : (sl c s z : ℂ) = (Real.exp s : ℂ) * ((z : ℂ) - c) + c := by
  rw [sl, mv_coe, mvC, mul_one, mul_one]; push_cast; ring

theorem sl_zero (z : ℍ) : sl c 0 z = z := UpperHalfPlane.ext (by rw [sl_coe]; simp)

theorem sl_add (s t : ℝ) (z : ℍ) : sl c s (sl c t z) = sl c (s + t) z := UpperHalfPlane.ext (by
  rw [sl_coe, sl_coe, sl_coe, Real.exp_add]; push_cast; ring)

theorem sl_im (s : ℝ) (z : ℍ) : (sl c s z).im = Real.exp s * z.im := by
  show (mvC (c * (1 - Real.exp s)) s 1 z).im = _
  rw [mvC_im, mul_one]; rfl

theorem dist_sl (s : ℝ) (z v : ℍ) : dist (sl c s z) (sl c s v) = dist z v := dist_mv _ _ _

theorem sl_comm (w : Wl c σ D) (s : ℝ) (z : ℍ) : sl c s (σ • z) = σ • sl c s z := UpperHalfPlane.ext (by
  rw [sl_coe, w.refl, w.refl, sl_coe]
  simp only [map_add, map_mul, map_sub, Complex.conj_ofReal]; ring)

theorem continuous_sl : Continuous fun p : ℝ × ℍ => sl c p.1 p.2 := by
  refine UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
  have h : (UpperHalfPlane.coe ∘ fun p : ℝ × ℍ => sl c p.1 p.2) = fun p : ℝ × ℍ => (Real.exp p.1 : ℂ) * ((p.2 : ℂ) - c) + c := funext fun p => sl_coe _ _
  rw [h]
  have := UpperHalfPlane.continuous_coe
  fun_prop

/-- **The point `j` moved along the wall.** -/
def slj (c : ℝ) (j : Fin (N + 1)) (s : ℝ) : Cf N → Cf N := mvj (c * (1 - Real.exp s)) s j 1

variable {j : Fin (N + 1)}

theorem slj_self (s : ℝ) (z : Cf N) : slj c j s z j = sl c s (z j) := mvj_self _ _

theorem slj_ne {i : Fin (N + 1)} (h : i ≠ j) (s : ℝ) (z : Cf N) : slj c j s z i = z i := Function.update_of_ne h _ _

theorem slj_ext {z v : Cf N} (h1 : z j = v j) (h2 : ∀ i, i ≠ j → z i = v i) : z = v := funext fun i => by
  by_cases h : i = j
  · rw [h, h1]
  · exact h2 i h

theorem slj_zero (z : Cf N) : slj c j 0 z = z := slj_ext (j := j) (by rw [slj_self, sl_zero]) fun i h => slj_ne h _ _

theorem slj_add (s t : ℝ) (z : Cf N) : slj c j s (slj c j t z) = slj c j (s + t) z :=
  slj_ext (j := j) (by rw [slj_self, slj_self, slj_self, sl_add]) fun i h => by rw [slj_ne h, slj_ne h, slj_ne h]

theorem slj_neg (s : ℝ) (z : Cf N) : slj c j s (slj c j (-s) z) = z := by rw [slj_add, add_neg_cancel, slj_zero]

theorem slj_neg' (s : ℝ) (z : Cf N) : slj c j (-s) (slj c j s z) = z := by rw [slj_add, neg_add_cancel, slj_zero]

theorem slj_comm (w : Wl c σ D) (s : ℝ) (z : Cf N) : slj c j s (σ • z) = σ • slj c j s z :=
  slj_ext (j := j) (by rw [slj_self]; show sl c s (σ • z j) = σ • slj c j s z j; rw [slj_self, sl_comm w]) fun i h => by rw [slj_ne h]; show σ • z i = σ • slj c j s z i; rw [slj_ne h]

theorem continuous_slj : Continuous fun p : ℝ × Cf N => slj c j p.1 p.2 :=
  continuous_snd.update j (continuous_sl.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)))

theorem continuous_slj' (s : ℝ) : Continuous (slj (N := N) c j s) := continuous_slj.comp (by fun_prop : Continuous fun z : Cf N => (s, z))

theorem integral_slj (s : ℝ) (f : Cf N → ℝ) : ∫ z, f (slj c j s z) ∂volN (N + 1) = ∫ z, f z ∂volN (N + 1) := integral_mvj 1 f

theorem c2_slj {V : Cf N → ℂ} (hV : C2N V) (s : ℝ) : C2N fun z => V (slj c j s z) := c2_mvj hV 1

theorem gden_slj {V : Cf N → ℂ} (hV : C1N V) (s : ℝ) (i : Fin (N + 1)) (z : Cf N) : gden i (fun z => V (slj c j s z)) z = gden i V (slj c j s z) := gden_mvj hV 1 i z

/-! ## The derivative along the motion -/

theorem cz_slj (s : ℝ) (z : Cf N) : cz (slj c j s z) = cz z + ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j (((Real.exp s : ℝ) : ℂ) * ((z j : ℂ) - c) + c - z j) := by
  funext i
  by_cases h : i = j
  · subst h
    show (slj c i s z i : ℂ) = _
    rw [slj_self, sl_coe]; simp [cz]
  · show (slj c j s z i : ℂ) = _
    rw [slj_ne h]; simp [cz, h]

theorem hasDerivAt_cz (s : ℝ) (z : Cf N) : HasDerivAt (fun s => cz (slj c j s z)) (Pi.single j ((slj c j s z j : ℂ) - c)) s := by
  simp only [cz_slj]
  have h1 : HasDerivAt (fun s : ℝ => ((Real.exp s : ℝ) : ℂ) * ((z j : ℂ) - c) + c - z j) (((Real.exp s : ℝ) : ℂ) * ((z j : ℂ) - c)) s :=
    (((Real.hasDerivAt_exp s).ofReal_comp.mul_const ((z j : ℂ) - c)).add_const (c : ℂ)).sub_const (z j : ℂ)
  have e : (slj c j s z j : ℂ) - c = ((Real.exp s : ℝ) : ℂ) * ((z j : ℂ) - c) := by rw [slj_self, sl_coe]; ring
  rw [e]
  exact ((ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j).hasFDerivAt.comp_hasDerivAt s h1).const_add _

/-- **The derivative along the motion** of a function of the coordinates. -/
def kf (c : ℝ) (j : Fin (N + 1)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : (Fin (N + 1) → ℂ) → E) (z : Cf N) : E := fderiv ℝ G (cz z) (Pi.single j ((z j : ℂ) - c))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : (Fin (N + 1) → ℂ) → E}

theorem hasDerivAt_kf (hG : ContDiffOn ℝ 1 G (upN (N + 1))) (s : ℝ) (z : Cf N) : HasDerivAt (fun s => G (cz (slj c j s z))) (kf c j G (slj c j s z)) s :=
  ((hG.contDiffAt (isOpen_upN.mem_nhds (cz_mem _))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_cz s z)

theorem continuous_kf (hG : ContDiffOn ℝ 1 G (upN (N + 1))) : Continuous (kf c j G) := by
  have h1 : ContinuousOn (fderiv ℝ G) (upN (N + 1)) := hG.continuousOn_fderiv_of_isOpen isOpen_upN le_rfl
  have hj : Continuous fun z : Cf N => ((z j : ℍ) : ℂ) := UpperHalfPlane.continuous_coe.comp (continuous_apply j)
  refine (h1.comp_continuous (continuous_pi fun i => UpperHalfPlane.continuous_coe.comp (continuous_apply i)) fun z => cz_mem z).clm_apply ?_
  exact (ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j).continuous.comp (hj.sub continuous_const)

/-- It follows `σ` as the function does. -/
theorem kf_ev (w : Wl c σ D) (hG : ContDiffOn ℝ 1 G (upN (N + 1))) {a : ℝ} (h : ∀ z : Cf N, G (cz (σ • z)) = a • G (cz z)) (z : Cf N) : kf c j G (σ • z) = a • kf c j G z := by
  have h1 := hasDerivAt_kf (c := c) (j := j) hG 0 (σ • z)
  have h2 := (hasDerivAt_kf (c := c) (j := j) hG 0 z).const_smul a
  rw [slj_zero] at h1 h2
  refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))
  show G (cz (slj c j s (σ • z))) = a • G (cz (slj c j s z))
  rw [slj_comm w, h]

/-! ## Room -/

/-- For a short time a compact part of the region stays in a compact part of it. -/
theorem exists_keep (w : Wl c σ D) {K : Set ℍ} (hK : IsCompact K) (hKD : K ⊆ D) : ∃ (s₀ C : ℝ) (K' : Set ℍ), 0 < s₀ ∧ s₀ ≤ 1 ∧ 0 ≤ C ∧ IsCompact K' ∧ K' ⊆ D ∧ ∀ s, |s| ≤ s₀ → ∀ z ∈ K, sl c s z ∈ K' ∧ dist (sl c s z) z ≤ C * |s| := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ‖(z : ℂ) - c‖ / z.im ≤ R := by
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℍ => ‖(z : ℂ) - c‖ / z.im) (Continuous.continuousOn (((UpperHalfPlane.continuous_coe.sub continuous_const).norm).div UpperHalfPlane.continuous_im fun z => z.im_pos.ne'))
    exact ⟨max R 0, le_max_right _ _, fun z hz => ((le_abs_self _).trans (hR z hz)).trans (le_max_left _ _)⟩
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ K, sl c s z ∈ D := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    refine (continuous_sl (c := c)).continuousAt.eventually_mem ?_
    show D ∈ 𝓝 (sl c 0 z)
    rw [sl_zero]; exact w.op.mem_nhds (hKD hz)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (δ / 2) 1, 4 * R, (fun p : ℝ × ℍ => sl c p.1 p.2) '' (Icc (-min (δ / 2) 1) (min (δ / 2) 1) ×ˢ K), by positivity, min_le_right _ _, by positivity, (isCompact_Icc.prod hK).image continuous_sl, ?_, fun s hs z hz => ⟨⟨(s, z), ⟨abs_le.1 hs, hz⟩, rfl⟩, ?_⟩⟩
  · rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    refine h2 ?_ z hz
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 hs).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  · have s1 : |s| ≤ 1 := hs.trans (min_le_right _ _)
    have hy := z.im_pos
    have e1 := Real.abs_exp_sub_one_le s1
    have e2 : 1 / 4 ≤ Real.exp s := by
      have h3 : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.2 (by linarith [(abs_le.1 s1).1])
      have h4 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]; linarith [Real.exp_one_lt_d9]
      exact h4.trans h3
    have e3 : dist (sl c s z : ℂ) z ≤ 2 * |s| * ‖(z : ℂ) - c‖ := by
      have : (sl c s z : ℂ) - z = ((Real.exp s - 1 : ℝ) : ℂ) * ((z : ℂ) - c) := by rw [sl_coe]; push_cast; ring
      rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
    have q : z.im / 2 ≤ √((sl c s z).im * z.im) := Real.le_sqrt_of_sq_le (by rw [sl_im]; nlinarith [mul_pos hy hy])
    have q0 : 0 < √((sl c s z).im * z.im) := by linarith
    refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ?_
    rw [div_le_iff₀ q0]
    have h5 := (div_le_iff₀ hy).1 (hR z hz)
    calc _ ≤ 2 * |s| * (R * z.im) := e3.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
      _ = 4 * R * |s| * (z.im / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left q (by positivity)

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.exists_keep
#print axioms RH.GravityLaw.OnTheWall.kf_ev
