import Vendor.Whole.Dec31.UnfoldedOnly.Site

/-!
# Moving one point of the lattice by a motion of the half plane

Fifth file of the second half of Root II on the unfolded lattice. `mv α β s` is the motion `z ↦ e^{βs} z + αs`; its velocity at `s = 0` is the field `α + βz`. `mvj j s` moves the point `j` by it and leaves the others.

* `mp_mvj`: it preserves the area. `c2_mvj`, **`DD_mvj`**: the derivatives in hyperbolic length are those at the moved configuration, so the kinetic energy of a function does not change.
* `dist_mv_le`: near a compact part of the half plane a small motion moves little. `exists_room`: a compact part of the table stays in a compact part of the table.
* `deriv_mvj`: the derivative in `s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

variable {N : ℕ} {α β : ℝ}

/-- The motion in the complex coordinate. -/
def mvC (α β s : ℝ) (w : ℂ) : ℂ := ((Real.exp (β * s) : ℝ) : ℂ) * w + ((α * s : ℝ) : ℂ)

theorem mvC_im (s : ℝ) (w : ℂ) : (mvC α β s w).im = Real.exp (β * s) * w.im := by
  rw [mvC, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]

/-- **The motion** `z ↦ e^{βs} z + αs`. -/
def mv (α β s : ℝ) (z : ℍ) : ℍ := ⟨mvC α β s z, by rw [mvC_im]; exact mul_pos (Real.exp_pos _) z.im_pos⟩

theorem mv_coe (s : ℝ) (z : ℍ) : (mv α β s z : ℂ) = mvC α β s z := rfl

theorem mv_zero (z : ℍ) : mv α β 0 z = z := UpperHalfPlane.ext (by rw [mv_coe, mvC]; simp)

theorem mv_eq (s : ℝ) (z : ℍ) : mv α β s z = (α * s) +ᵥ ((⟨Real.exp (β * s), Real.exp_pos _⟩ : {x : ℝ // 0 < x}) • z) := UpperHalfPlane.ext (by
  rw [mv_coe, mvC, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_pos_real_smul, add_comm]
  simp)

theorem dist_mv (s : ℝ) (z w : ℍ) : dist (mv α β s z) (mv α β s w) = dist z w := by
  rw [mv_eq, mv_eq]
  exact ((UpperHalfPlane.isometry_real_vadd (α * s)).dist_eq _ _).trans ((UpperHalfPlane.isometry_pos_mul ⟨Real.exp (β * s), Real.exp_pos _⟩).dist_eq _ _)

/-- The motion back. -/
def mi (α β s : ℝ) (z : ℍ) : ℍ := (⟨Real.exp (-(β * s)), Real.exp_pos _⟩ : {x : ℝ // 0 < x}) • ((-(α * s)) +ᵥ z)

theorem mi_coe (s : ℝ) (z : ℍ) : (mi α β s z : ℂ) = (Real.exp (-(β * s)) : ℝ) * ((z : ℂ) - ((α * s : ℝ) : ℂ)) := by
  rw [mi, UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd, Complex.real_smul]
  push_cast; ring

theorem mv_mi (s : ℝ) (z : ℍ) : mv α β s (mi α β s z) = z := UpperHalfPlane.ext (by
  rw [mv_coe, mvC, mi_coe, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; simp)

theorem mi_mv (s : ℝ) (z : ℍ) : mi α β s (mv α β s z) = z := UpperHalfPlane.ext (by
  rw [mi_coe, mv_coe, mvC, add_sub_cancel_right, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; simp)

theorem continuous_mv : Continuous fun p : ℝ × ℍ => mv α β p.1 p.2 := by
  refine UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
  show Continuous fun p : ℝ × ℍ => mvC α β p.1 p.2
  unfold mvC
  have := UpperHalfPlane.continuous_coe
  fun_prop

theorem continuous_mi : Continuous fun p : ℝ × ℍ => mi α β p.1 p.2 := by
  refine UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
  have h : (UpperHalfPlane.coe ∘ fun p : ℝ × ℍ => mi α β p.1 p.2) = fun p : ℝ × ℍ => (Real.exp (-(β * p.1)) : ℝ) * ((p.2 : ℂ) - ((α * p.1 : ℝ) : ℂ)) := funext fun p => mi_coe _ _
  rw [h]
  have := UpperHalfPlane.continuous_coe
  fun_prop

/-- **The motion preserves the area.** -/
theorem mp_mv (s : ℝ) : MeasurePreserving (mv α β s) (volume : Measure ℍ) volume := by
  have hd : (!![Real.exp (β * s), α * s; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = Real.exp (β * s) := by rw [Matrix.det_fin_two_of]; ring
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin 2) ℝ, g = Matrix.GeneralLinearGroup.mkOfDetNeZero !![Real.exp (β * s), α * s; 0, 1] (by rw [hd]; exact (Real.exp_pos _).ne') := ⟨_, rfl⟩
  have hv : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.exp (β * s), α * s; 0, 1] := by rw [hg]; rfl
  have e : mv α β s = fun z => g • z := by
    funext z
    refine UpperHalfPlane.ext ?_
    rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [show g.det.val = (g : Matrix (Fin 2) (Fin 2) ℝ).det from rfl, hv, hd]; exact Real.exp_pos _), mv_coe, mvC]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, hv]
  rw [e]
  exact measurePreserving_smul g volume

/-! ## One point -/

/-- **The configuration with the point `j` moved.** -/
def mvj (α β : ℝ) (j : Fin (N + 1)) (s : ℝ) (z : Cf N) : Cf N := Function.update z j (mv α β s (z j))

/-- The configuration with the point `j` moved back. -/
def mij (α β : ℝ) (j : Fin (N + 1)) (s : ℝ) (z : Cf N) : Cf N := Function.update z j (mi α β s (z j))

variable {j : Fin (N + 1)}

theorem mvj_zero (z : Cf N) : mvj α β j 0 z = z := by rw [mvj, mv_zero, Function.update_eq_self]

theorem mvj_self (s : ℝ) (z : Cf N) : mvj α β j s z j = mv α β s (z j) := Function.update_self _ _ _

theorem mij_self (s : ℝ) (z : Cf N) : mij α β j s z j = mi α β s (z j) := Function.update_self _ _ _

theorem mvj_mij (s : ℝ) (z : Cf N) : mvj α β j s (mij α β j s z) = z := by
  rw [mvj, mij_self, mv_mi, mij, Function.update_idem, Function.update_eq_self]

theorem mij_mvj (s : ℝ) (z : Cf N) : mij α β j s (mvj α β j s z) = z := by
  rw [mij, mvj_self, mi_mv, mvj, Function.update_idem, Function.update_eq_self]

theorem continuous_mvj : Continuous fun p : ℝ × Cf N => mvj α β j p.1 p.2 :=
  continuous_snd.update j (continuous_mv.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)))

theorem continuous_mij : Continuous fun p : ℝ × Cf N => mij α β j p.1 p.2 :=
  continuous_snd.update j (continuous_mi.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)))

theorem mp_mvj (s : ℝ) : MeasurePreserving (mvj α β j s) (volN (N + 1)) (volN (N + 1)) := by
  have h : mvj α β j s = fun z i => (if i = j then mv α β s else id) (z i) := by
    funext z i
    by_cases hi : i = j
    · subst hi; simp [mvj_self]
    · simp [mvj, hi]
  rw [h]
  refine measurePreserving_pi _ _ fun i => ?_
  split_ifs
  exacts [mp_mv s, MeasurePreserving.id _]

theorem integral_mvj (s : ℝ) (f : Cf N → ℝ) : ∫ z, f (mvj α β j s z) ∂volN (N + 1) = ∫ z, f z ∂volN (N + 1) :=
  (mp_mvj s).integral_comp (by
    have hc : Continuous (mvj α β j s) := continuous_mvj.comp (by fun_prop : Continuous fun z : Cf N => (s, z))
    have hc' : Continuous (mij α β j s) := continuous_mij.comp (by fun_prop : Continuous fun z : Cf N => (s, z))
    exact (Homeomorph.mk ⟨mvj α β j s, mij α β j s, mij_mvj s, mvj_mij s⟩ hc hc').measurableEmbedding) f

/-! ## Derivatives -/

/-- The motion of the point `j` in the complex coordinates. -/
def mvjC (α β : ℝ) (j : Fin (N + 1)) (s : ℝ) (ζ : Fin (N + 1) → ℂ) : Fin (N + 1) → ℂ := Function.update ζ j (mvC α β s (ζ j))

theorem mvjC_cz (s : ℝ) (z : Cf N) : mvjC α β j s (cz z) = cz (mvj α β j s z) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [mvjC, cz, mvj_self, mv_coe]
  · simp [mvjC, cz, mvj, hi]

theorem exN_mvj (V : Cf N → ℂ) (s : ℝ) {ζ : Fin (N + 1) → ℂ} (hζ : ζ ∈ upN (N + 1)) : exN (fun z => V (mvj α β j s z)) ζ = exN V (mvjC α β j s ζ) := by
  obtain ⟨z, rfl⟩ := upN_cases hζ
  rw [mvjC_cz, exN_cz, exN_cz]

theorem mvjC_eq (s : ℝ) (ζ : Fin (N + 1) → ℂ) : mvjC α β j s ζ = ζ + Pi.single j (mvC α β s (ζ j) - ζ j) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [mvjC]
  · simp [mvjC, hi]

theorem contDiff_mvjC {n : WithTop ℕ∞} (s : ℝ) : ContDiff ℝ n (mvjC (N := N) α β j s) := by
  rw [show mvjC (N := N) α β j s = fun ζ => ζ + ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j (mvC α β s (ζ j) - ζ j) from funext fun ζ => mvjC_eq s ζ]
  have h : ContDiff ℝ n fun ζ : Fin (N + 1) → ℂ => mvC α β s (ζ j) - ζ j := by unfold mvC; fun_prop
  exact contDiff_id.add ((ContinuousLinearMap.contDiff _).comp h)

theorem c2_mvj {V : Cf N → ℂ} (hV : C2N V) (s : ℝ) : C2N fun z => V (mvj α β j s z) := by
  refine ((ContDiffOn.comp hV (contDiff_mvjC (α := α) (β := β) (j := j) s).contDiffOn fun ζ hζ => ?_).congr fun ζ hζ => exN_mvj V s hζ)
  obtain ⟨z, rfl⟩ := upN_cases hζ
  rw [mvjC_cz]; exact cz_mem _

theorem fderiv_mvjC (s : ℝ) (ζ : Fin (N + 1) → ℂ) (i : Fin (N + 1)) (v : ℂ) :
    fderiv ℝ (mvjC α β j s) ζ (Pi.single i v) = Pi.single i (if i = j then ((Real.exp (β * s) : ℝ) : ℂ) * v else v) := by
  have h2 : HasFDerivAt (fun ζ : Fin (N + 1) → ℂ => ζ j) (ContinuousLinearMap.proj j : (Fin (N + 1) → ℂ) →L[ℝ] ℂ) ζ := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.proj j : (Fin (N + 1) → ℂ) →L[ℝ] ℂ)
  have h1 := ((h2.const_mul ((Real.exp (β * s) : ℝ) : ℂ)).add_const ((α * s : ℝ) : ℂ)).sub h2
  have h3 : HasFDerivAt (mvjC (N := N) α β j s) (ContinuousLinearMap.id ℝ (Fin (N + 1) → ℂ) + (ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j) ∘L (((Real.exp (β * s) : ℝ) : ℂ) • (ContinuousLinearMap.proj j : (Fin (N + 1) → ℂ) →L[ℝ] ℂ) - (ContinuousLinearMap.proj j : (Fin (N + 1) → ℂ) →L[ℝ] ℂ))) ζ := by
    rw [show mvjC (N := N) α β j s = fun ζ => ζ + ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j (mvC α β s (ζ j) - ζ j) from funext fun ζ => mvjC_eq s ζ]
    exact (hasFDerivAt_id (𝕜 := ℝ) ζ).add ((ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j).hasFDerivAt.comp ζ h1)
  rw [h3.fderiv]
  funext k
  by_cases hi : i = j
  · subst hi
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · by_cases hk : k = j
    · subst hk; simp [hi, Ne.symm hi, Pi.single_apply]
    · simp [hi, hk, Ne.symm hi, Pi.single_apply]

/-- **The derivatives in hyperbolic length are those at the moved configuration.** -/
theorem DD_mvj {V : Cf N → ℂ} (hV : C1N V) (s : ℝ) (v : ℂ) (i : Fin (N + 1)) (z : Cf N) : DD v i (fun z => V (mvj α β j s z)) z = DD v i V (mvj α β j s z) := by
  have e : exN (fun z => V (mvj α β j s z)) =ᶠ[𝓝 (cz z)] exN V ∘ mvjC α β j s := by
    filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ using exN_mvj V s hζ
  have h1 := hV.diffAt (mvj α β j s z)
  rw [← mvjC_cz] at h1
  have h2 := h1.comp (cz z) ((contDiff_mvjC (n := 1) (α := α) (β := β) (j := j) s).differentiable one_ne_zero (cz z)).hasFDerivAt
  rw [DD, e.fderiv_eq, h2.fderiv, ContinuousLinearMap.comp_apply, fderiv_mvjC, mvjC_cz, DD]
  by_cases hi : i = j
  · subst hi
    rw [if_pos rfl, mvj_self, show (mv α β s (z i)).im = Real.exp (β * s) * (z i).im from mvC_im s _]
    have : (Pi.single i (((Real.exp (β * s) : ℝ) : ℂ) * v) : Fin (N + 1) → ℂ) = Real.exp (β * s) • (Pi.single i v : Fin (N + 1) → ℂ) := by
      rw [← Pi.single_smul, Complex.real_smul]
    rw [this, map_smul, Complex.real_smul]
    push_cast; ring
  · rw [if_neg hi, show mvj α β j s z i = z i by simp [mvj, hi]]

theorem gden_mvj {V : Cf N → ℂ} (hV : C1N V) (s : ℝ) (i : Fin (N + 1)) (z : Cf N) : gden i (fun z => V (mvj α β j s z)) z = gden i V (mvj α β j s z) := by
  rw [gden, gden, DD_mvj hV, DD_mvj hV]

/-- The velocity of the motion. -/
def vel (α β s : ℝ) (w : ℂ) : ℂ := (β * Real.exp (β * s) : ℝ) * w + (α : ℂ)

theorem hasDerivAt_mvC (s : ℝ) (w : ℂ) : HasDerivAt (fun s => mvC α β s w) (vel α β s w) s := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (β * s)) (β * Real.exp (β * s)) s := (((hasDerivAt_id s).const_mul β).exp).congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun s : ℝ => α * s) α s := by simpa using (hasDerivAt_id s).const_mul α
  exact ((h1.ofReal_comp).mul_const w).add h2.ofReal_comp

/-- The derivative of a function along the motion of the point `j`. -/
def dmv (α β : ℝ) (j : Fin (N + 1)) (V : Cf N → ℂ) (s : ℝ) (z : Cf N) : ℂ := fderiv ℝ (exN V) (cz (mvj α β j s z)) (Pi.single j (vel α β s (z j)))

theorem hasDerivAt_mvj {V : Cf N → ℂ} (hV : C1N V) (s : ℝ) (z : Cf N) : HasDerivAt (fun s => V (mvj α β j s z)) (dmv α β j V s z) s := by
  have h1 : HasDerivAt (fun s => cz (mvj α β j s z)) (Pi.single j (vel α β s (z j))) s := by
    have e : (fun s => cz (mvj α β j s z)) = fun s => cz z + ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j (mvC α β s (z j) - z j) := funext fun s => by
      rw [← mvjC_cz, mvjC_eq]; rfl
    rw [e]
    exact (((ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_mvC s (z j : ℂ)).sub_const _)).const_add _)
  have h2 := (hV.diffAt (mvj α β j s z)).comp_hasDerivAt s h1
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun s => (exN_cz V _).symm)

theorem continuous_dmv {V : Cf N → ℂ} (hV : C1N V) : Continuous fun p : ℝ × Cf N => dmv α β j V p.1 p.2 := by
  have h1 : ContinuousOn (fderiv ℝ (exN V)) (upN (N + 1)) := hV.continuousOn_fderiv_of_isOpen isOpen_upN le_rfl
  have hcz : Continuous fun z : Cf N => cz z := continuous_pi fun i => UpperHalfPlane.continuous_coe.comp (continuous_apply i)
  refine (h1.comp_continuous (hcz.comp continuous_mvj) fun p => cz_mem _).clm_apply ?_
  refine (ContinuousLinearMap.single ℝ (fun _ : Fin (N + 1) => ℂ) j).continuous.comp ?_
  have h2 : Continuous fun p : ℝ × Cf N => ((p.2 j : ℍ) : ℂ) := UpperHalfPlane.continuous_coe.comp ((continuous_apply j).comp continuous_snd)
  unfold vel
  fun_prop

/-- The derivative along the motion is bounded by the gradient. -/
theorem norm_dmv_le {V : Cf N → ℂ} {C : ℝ} (s : ℝ) (z : Cf N) (hC : ‖vel α β s (z j)‖ ≤ C * (mvj α β j s z j).im) : ‖dmv α β j V s z‖ ^ 2 ≤ 2 * C ^ 2 * gden j V (mvj α β j s z) := by
  obtain ⟨v, hv⟩ : ∃ v, v = vel α β s (z j) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (mvj α β j s z j).im := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ UpperHalfPlane.im_pos _
  rw [← hv, ← hy] at hC
  have e : dmv α β j V s z = ((v.re / y : ℝ) : ℂ) * DD 1 j V (mvj α β j s z) + ((v.im / y : ℝ) : ℂ) * DD Complex.I j V (mvj α β j s z) := by
    have e1 : (Pi.single j v : Fin (N + 1) → ℂ) = v.re • (Pi.single j (1 : ℂ) : Fin (N + 1) → ℂ) + v.im • (Pi.single j Complex.I : Fin (N + 1) → ℂ) := by
      rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
      congr 1
      simp
    rw [dmv, ← hv, e1, map_add, map_smul, map_smul, DD, DD, ← hy, Complex.real_smul, Complex.real_smul]
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    push_cast
    field_simp
  have b1 : |v.re / y| ≤ C := by rw [abs_div, abs_of_pos hy0, div_le_iff₀ hy0]; exact (Complex.abs_re_le_norm _).trans hC
  have b2 : |v.im / y| ≤ C := by rw [abs_div, abs_of_pos hy0, div_le_iff₀ hy0]; exact (Complex.abs_im_le_norm _).trans hC
  have h1 : ‖dmv α β j V s z‖ ≤ C * ‖DD 1 j V (mvj α β j s z)‖ + C * ‖DD Complex.I j V (mvj α β j s z)‖ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h2.trans ?_
  rw [gden]
  nlinarith [sq_nonneg (C * ‖DD 1 j V (mvj α β j s z)‖ - C * ‖DD Complex.I j V (mvj α β j s z)‖)]

/-- **Room for the motion**: for a compact part `K` of the open table there is a time `s₀` up to which the motion back keeps `K` in the table, moves each of its points by at most `C |s|`, and has velocity at most `C` in hyperbolic length. -/
theorem exists_room {K : Set ℍ} (hK : IsCompact K) (hKt : K ⊆ tile) (α β : ℝ) : ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 ≤ C ∧ ∀ s, |s| ≤ s₀ → ∀ z ∈ K, mi α β s z ∈ tile ∧ dist (mi α β s z) z ≤ C * |s| ∧ ‖vel α β s (mi α β s z)‖ ≤ C * z.im := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K, ‖(z : ℂ)‖ ≤ R := by
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn UpperHalfPlane.continuous_coe.continuousOn
    exact ⟨max R 0, le_max_right _ _, fun z hz => (hR z hz).trans (le_max_left _ _)⟩
  have hi : ∀ z ∈ tile, 1 / 2 ≤ z.im := fun z hz => by
    obtain ⟨a, b, c⟩ := hz
    rw [Complex.normSq_apply] at c
    have c : 1 < z.re * z.re + z.im * z.im := c
    have := z.im_pos
    nlinarith
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ K, mi α β s z ∈ tile := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have h2 : (fun p : ℝ × ℍ => mi α β p.1 p.2) (0, z) = z := by
      have := mi_mv (α := α) (β := β) 0 z
      rwa [mv_zero] at this
    have h3 := (continuous_mi (α := α) (β := β)).continuousAt (x := (0, z))
    refine h3.eventually_mem ?_
    show tile ∈ 𝓝 (mi α β 0 z)
    rw [show mi α β 0 z = z from h2]; exact isOpen_tile.mem_nhds (hKt hz)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨b, hb⟩ : ∃ b, b = |β| := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = |α| := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ abs_nonneg _
  have ha0 : 0 ≤ a := ha ▸ abs_nonneg _
  refine ⟨min (δ / 2) (1 / (b + 1)), 2 * (2 * b * R + 3 * a) + 2 * (b * R + b * a + a), by positivity, by positivity, fun s hs z hz => ?_⟩
  have s1 : |s| < δ := (hs.trans (min_le_left _ _)).trans_lt (by linarith)
  have s2 : |s| * (b + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hs.trans (min_le_right _ _))
  have hs0 := abs_nonneg s
  have s3 : |s| ≤ 1 := by nlinarith
  have hm : mi α β s z ∈ tile := h2 (by rw [Real.dist_eq, sub_zero]; exact s1) z hz
  have x1 : |-(β * s)| ≤ 1 := by rw [abs_neg, abs_mul, ← hb]; nlinarith
  have e1 : |Real.exp (-(β * s)) - 1| ≤ 2 * (b * |s|) := by
    have := Real.abs_exp_sub_one_le x1
    rwa [abs_neg, abs_mul, ← hb] at this
  have e2 : Real.exp (-(β * s)) ≤ 3 := by
    have := abs_le.1 e1
    nlinarith
  have hz1 := hi z (hKt hz)
  have hz2 := hi _ hm
  refine ⟨hm, ?_, ?_⟩
  · have d1 : dist (mi α β s z : ℂ) z ≤ (2 * b * R + 3 * a) * |s| := by
      have e : (mi α β s z : ℂ) - z = ((Real.exp (-(β * s)) - 1 : ℝ) : ℂ) * z - ((Real.exp (-(β * s)) * (α * s) : ℝ) : ℂ) := by rw [mi_coe]; push_cast; ring
      rw [dist_eq_norm, e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, ← ha, abs_of_pos (Real.exp_pos _)]
      have k1 := mul_le_mul e1 (hR z hz) (norm_nonneg _) (by positivity)
      have k2 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ a * |s| by positivity)
      calc _ ≤ 2 * (b * |s|) * R + 3 * (a * |s|) := add_le_add k1 k2
        _ = _ := by ring
    refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ?_
    have q : 1 / 2 ≤ √((mi α β s z).im * z.im) := Real.le_sqrt_of_sq_le (by nlinarith)
    have q0 : 0 < √((mi α β s z).im * z.im) := by linarith
    rw [div_le_iff₀ q0]
    have k3 : 0 ≤ (2 * b * R + 3 * a) * |s| := by positivity
    have k4 : 0 ≤ 2 * (b * R + b * a + a) * |s| := by positivity
    have k5 : (2 * (2 * b * R + 3 * a) + 2 * (b * R + b * a + a)) * |s| * (1 / 2) ≤ (2 * (2 * b * R + 3 * a) + 2 * (b * R + b * a + a)) * |s| * √((mi α β s z).im * z.im) := mul_le_mul_of_nonneg_left q (by positivity)
    nlinarith
  · have e : vel α β s (mi α β s z) = (β : ℂ) * z - ((β * α * s : ℝ) : ℂ) + (α : ℂ) := by
      have : ((Real.exp (β * s) : ℝ) : ℂ) * ((Real.exp (-(β * s)) : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      rw [vel, mi_coe, Complex.ofReal_mul]
      push_cast at this ⊢
      linear_combination (β * ((z : ℂ) - α * s)) * this
    have k : ‖vel α β s (mi α β s z)‖ ≤ b * R + b * a + a := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (by rw [Complex.norm_real, Real.norm_eq_abs, ha]))
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hb]; exact mul_le_mul_of_nonneg_left (hR z hz) hb0
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, ← hb, ← ha]
        exact mul_le_of_le_one_right (by positivity) s3
    have k0 : 0 ≤ b * R + b * a + a := by positivity
    have k1 : 0 ≤ 2 * (2 * b * R + 3 * a) := by positivity
    nlinarith

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.DD_mvj
#print axioms RH.GravityLaw.UnfoldedOnly.mp_mvj
#print axioms RH.GravityLaw.UnfoldedOnly.norm_dmv_le
#print axioms RH.GravityLaw.UnfoldedOnly.exists_room
