import Vendor.Whole.Dec31.UnfoldedOnly.Motion

/-!
# Moving one point of a function of the core

Sixth file of the second half of Root II on the unfolded lattice. `SiteF χ K`: a cut-off in a compact part `K` of the open table. `VF χ j F = χ(z_j) F`, read with the point `j` in the table; it is moved by `mvj`, and then carried to all the copies with the sign (`glue`).

* `loc_norm`, `loc_grad`, `loc_gap`: the norm, the gradients and the bonds of a function that is glued are the integrals over all configurations.
* `shC s F`: the function of the core `χF` with the point `j` moved by `mv s`. **`shC_norm`**, **`shC_grad`**: the norm and the kinetic energy do not change. **`shC_pot`**: the bonds are those of the configuration moved back.
* **`shC_deriv`**: it is differentiable in `s`; `dvC`: the derivative at `s = 0`, the derivative of `χF` along the motion. **`shC_sub_le`**: it moves by at most `C |s|` times the square root of the kinetic energy.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.UnfoldedLimit (gS gS_ae gS_size gS_mono gS_add_smul gS_deriv size gC stU_gC NoReturn)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ}

/-- A cut-off in a compact part of the open table. -/
structure SiteF (χ : ℂ → ℝ) (K : Set ℍ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  cpt : IsCompact K
  sub : K ⊆ tile
  off : ∀ z : ℍ, z ∉ K → χ z = 0

/-- The cut-off at the point `j`. -/
def siteU (χ : ℂ → ℝ) (j : Fin (N + 1)) (z : Cf N) : ℝ := χ (z j)

theorem exN_site (f : ℂ → ℝ) (j : Fin (N + 1)) {ζ : Fin (N + 1) → ℂ} (hζ : ζ ∈ upN (N + 1)) : exN (fun z : Cf N => (f (z j) : ℂ)) ζ = (f (ζ j) : ℂ) := by
  obtain ⟨z, rfl⟩ := upN_cases hζ
  rw [exN_cz]; rfl

theorem c2_site {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin (N + 1)) : C2N fun z : Cf N => (siteU f j z : ℂ) := by
  have h : ContDiff ℝ 2 fun ζ : Fin (N + 1) → ℂ => (f (ζ j) : ℂ) := Complex.ofRealCLM.contDiff.comp ((hf.of_le (by norm_cast)).comp (contDiff_apply ℝ ℂ j))
  exact h.contDiffOn.congr fun ζ hζ => exN_site f j hζ

/-! ## 1. Functions that are glued -/

section loc

variable {j : Fin (N + 1)} {Kf : Set (Cf N)} {V : Cf N → ℂ} (hK : IsCompact Kf) (hKj : Kf ⊆ gset j) (hV : C2N V) (h0 : ∀ z, z ∉ Kf → V z = 0)

theorem nr_sub {j : Fin (N + 1)} {Kf : Set (Cf N)} (hKj : Kf ⊆ gset j) : NoReturn Kf := fun _ _ hz hg => smul_mem_gset (hKj hz) (hKj hg)

theorem glue_gset {j : Fin (N + 1)} {Kf : Set (Cf N)} {V : Cf N → ℂ} (hKj : Kf ⊆ gset j) (h0 : ∀ z, z ∉ Kf → V z = 0) : glue Kf V = glue (gset j) V := UnfoldedLimit.glue_mono (gset_nr j) hKj h0

/-- The glued function in the core. -/
def lC : CoreU (N + 1) := gC (nr_sub hKj) hK hV h0

theorem lC_val (z : Cf N) : (lC hK hKj hV h0).1 z = glue Kf V z := rfl

/-- The integral of an invariant density over one copy. -/
theorem loc_int {j : Fin (N + 1)} {Kf : Set (Cf N)} (hKj : Kf ⊆ gset j) {f h : Cf N → ℝ} (hf : Continuous f) (hh : Continuous h) (f0 : ∀ z, 0 ≤ f z) (h0' : ∀ z, 0 ≤ h z) (hK0 : ∀ z, z ∉ Kf → f z = 0) (h1 : ∀ z (g : W), g • z ∈ Kf → h z = f (g • z)) (h2 : ∀ z, (¬∃ g : W, g • z ∈ Kf) → h z = 0) :
    ∫ z, h z ∂muU N = ∫ z, f z ∂volN (N + 1) := unfold_integral (nr_sub hKj) 0 hf hh f0 h0' hK0 h1 h2

theorem loc_norm : ‖stU (lC hK hKj hV h0)‖ ^ 2 = ∫ z, ‖V z‖ ^ 2 ∂volN (N + 1) := by
  rw [norm_sq_ae (stU_ae _)]
  have hc : Continuous (lC hK hKj hV h0).1 := (IsCoreU.smooth (lC hK hKj hV h0).2).c1.continuous
  refine loc_int hKj (f := fun z => ‖V z‖ ^ 2) (h := fun z => ‖(lC hK hKj hV h0).1 z‖ ^ 2) (hV.c1.continuous.norm.pow 2) (hc.norm.pow 2) (fun z => by positivity) (fun z => by positivity) (fun z hz => by rw [h0 z hz]; simp) (fun z g hg => ?_) fun z hz => ?_
  · rw [lC_val, glue_of_mem (nr_sub hKj) hg, norm_mul, norm_chi, one_mul]
  · rw [lC_val, glue_of_not hz]; simp

theorem loc_grad (i : Fin (N + 1)) : ∑ b, ‖gradU i b (toQU 1 (lC hK hKj hV h0))‖ ^ 2 = ∫ z, gden i V z ∂volN (N + 1) := by
  have hC : IsCoreU (lC hK hKj hV h0).1 := (lC hK hKj hV h0).2
  have e : ∀ b, ‖gradU i b (toQU 1 (lC hK hKj hV h0))‖ ^ 2 = ∫ z, ‖DD (dir b) i (lC hK hKj hV h0).1 z‖ ^ 2 ∂muU N := fun b => norm_sq_ae (cvU_ae 1 (Sum.inl (some (i, b))) _)
  have hi : ∀ b, Integrable (fun z => ‖DD (dir b) i (lC hK hKj hV h0).1 z‖ ^ 2) (muU N) := fun b => (hC.memc 1 0 (Sum.inl (some (i, b)))).integrable_norm_pow two_ne_zero
  rw [Fintype.sum_bool, e, e, ← integral_add (hi _) (hi _)]
  have hg := gden_glue (nr_sub hKj) hK h0 j hV i
  refine loc_int hKj (f := gden i V) (h := gden i (lC hK hKj hV h0).1) (continuous_gden hV.c1 i) (continuous_gden hC.smooth.c1 i) (fun z => by rw [gden]; positivity) (fun z => by rw [gden]; positivity) (fun z hz => ?_) (fun z g h => (hg z).1 g h) fun z h => (hg z).2 h
  rw [gden, DD_zero_off isOpen_univ hK (fun z _ => h0 z) _ _ z trivial hz, DD_zero_off isOpen_univ hK (fun z _ => h0 z) _ _ z trivial hz]; simp

theorem loc_gap (i : Fin (N + 1)) : ‖gapC N i (toQU 1 (lC hK hKj hV h0))‖ ^ 2 = ∫ z, gap i z ^ 2 * ‖V z‖ ^ 2 ∂volN (N + 1) := by
  have hC : IsCoreU (lC hK hKj hV h0).1 := (lC hK hKj hV h0).2
  have e : ‖gapC N i (toQU 1 (lC hK hKj hV h0))‖ ^ 2 = ∫ z, gap i z ^ 2 * ‖(lC hK hKj hV h0).1 z‖ ^ 2 ∂muU N := by
    refine (norm_sq_ae (cvU_ae 1 (Sum.inr i) _)).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [compU, norm_mul, Complex.norm_real, Real.sqrt_one, one_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e]
  refine loc_int hKj (f := fun z => gap i z ^ 2 * ‖V z‖ ^ 2) (h := fun z => gap i z ^ 2 * ‖(lC hK hKj hV h0).1 z‖ ^ 2) (((continuous_gap i).pow 2).mul (hV.c1.continuous.norm.pow 2)) (((continuous_gap i).pow 2).mul (hC.smooth.c1.continuous.norm.pow 2)) (fun z => by positivity) (fun z => by positivity) (fun z hz => by rw [h0 z hz]; simp) (fun z g hg => ?_) fun z hz => ?_
  · rw [lC_val, glue_of_mem (nr_sub hKj) hg, norm_mul, norm_chi, one_mul, show gap i (g • z) = gap i z from gap_smul g i z]
  · rw [lC_val, glue_of_not hz]; simp

end loc

/-! ## 2. The point moved -/

section move

variable {χ : ℂ → ℝ} {K : Set ℍ} (hχ : SiteF χ K) (j : Fin (N + 1)) (α β : ℝ)

/-- The function cut off at the point `j`. -/
def VF (χ : ℂ → ℝ) (j : Fin (N + 1)) (F : Cf N → ℂ) (z : Cf N) : ℂ := (siteU χ j z : ℂ) * F z

include hχ in
theorem c2_VF (F : CoreU (N + 1)) : C2N (VF χ j F.1) := ContDiffOn.mul (c2_site hχ.smooth j) (IsCoreU.smooth F.2)

/-- Room for the motion up to the time `s₀`. -/
def Room (K : Set ℍ) (α β s₀ C : ℝ) : Prop := ∀ s, |s| ≤ s₀ → ∀ z ∈ K, mi α β s z ∈ tile ∧ dist (mi α β s z) z ≤ C * |s| ∧ ‖vel α β s (mi α β s z)‖ ≤ C * z.im

variable {α β} {s₀ C : ℝ} (hr : Room K α β s₀ C)
include hχ hr

/-- **One compact set that holds the function at all the times of the motion.** -/
theorem exists_cpt (F : CoreU (N + 1)) : ∃ Kf : Set (Cf N), IsCompact Kf ∧ Kf ⊆ gset j ∧ ∀ s, |s| ≤ s₀ → ∀ z, z ∉ Kf → VF χ j F.1 (mvj α β j s z) = 0 ∧ dmv α β j (VF χ j F.1) s z = 0 := by
  obtain ⟨K₀, hK₀, h0⟩ := (IsCoreU.cpt_over F.2 j reach_tile)
  have hK₁ : IsCompact (K₀ ∩ {z | z j ∈ K}) := hK₀.inter_right (hχ.cpt.isClosed.preimage (continuous_apply j))
  have h1 : ∀ z, z ∉ K₀ ∩ {z | z j ∈ K} → VF χ j F.1 z = 0 := fun z hz => by
    by_cases hj : z j ∈ K
    · rw [VF, h0 z (hχ.sub hj) fun h => hz ⟨h, hj⟩, mul_zero]
    · rw [VF, siteU, hχ.off _ hj, Complex.ofReal_zero, zero_mul]
  refine ⟨(fun p : ℝ × Cf N => mij α β j p.1 p.2) '' (Icc (-s₀) s₀ ×ˢ (K₀ ∩ {z | z j ∈ K})), (isCompact_Icc.prod hK₁).image continuous_mij, ?_, fun s hs z hz => ?_⟩
  · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    show mij α β j s w j ∈ tile
    rw [mij_self]
    exact (hr s (abs_le.2 hs) _ hw.2).1
  · have h2 : mvj α β j s z ∉ K₀ ∩ {z | z j ∈ K} := fun h => hz ⟨(s, mvj α β j s z), ⟨abs_le.1 hs, h⟩, mij_mvj s z⟩
    refine ⟨h1 _ h2, ?_⟩
    have h3 : exN (VF χ j F.1) =ᶠ[𝓝 (cz (mvj α β j s z))] fun _ => 0 := exN_eventually (H := fun _ => 0) (by
      filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds h2] with w hw using h1 w hw)
    rw [dmv, h3.fderiv_eq]; simp

/-- The moved function is in the core. -/
theorem shC_core (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : IsCoreU (glue (gset j) fun z => VF χ j F.1 (mvj α β j s z)) := by
  obtain ⟨Kf, hK, hKj, h0⟩ := exists_cpt hχ j hr F
  rw [← glue_gset hKj fun z hz => (h0 s hs z hz).1]
  exact isCoreU_glue (nr_sub hKj) hK (fun z hz => (h0 s hs z hz).1) j (c2_mvj (c2_VF hχ j F) s)

/-- **The function of the core `χF` with the point `j` moved.** -/
def shC {s : ℝ} (hs : |s| ≤ s₀) : CoreU (N + 1) →ₗ[ℂ] CoreU (N + 1) where
  toFun F := ⟨_, shC_core hχ j hr F hs⟩
  map_add' F G := Subtype.ext (funext fun z => by
    change glue (gset j) (fun z => VF χ j (F.1 + G.1) (mvj α β j s z)) z = glue (gset j) (fun z => VF χ j F.1 (mvj α β j s z)) z + glue (gset j) (fun z => VF χ j G.1 (mvj α β j s z)) z
    have h := UnfoldedLimit.glue_add_smul (gset_nr j) (fun z => VF χ j F.1 (mvj α β j s z)) (fun z => VF χ j G.1 (mvj α β j s z)) 1 z
    rw [one_mul] at h
    rw [← h]; congr 1; funext z
    show _ * (F.1 _ + G.1 _) = _
    rw [VF, VF]; ring)
  map_smul' c F := Subtype.ext (funext fun z => by
    change glue (gset j) (fun z => VF χ j (c • F.1) (mvj α β j s z)) z = c * glue (gset j) (fun z => VF χ j F.1 (mvj α β j s z)) z
    have h := UnfoldedLimit.glue_add_smul (gset_nr j) (fun _ => 0) (fun z => VF χ j F.1 (mvj α β j s z)) c z
    have h0 : glue (gset j) (fun _ : Cf N => (0 : ℂ)) z = 0 := by rw [glue]; split_ifs <;> simp
    rw [h0, zero_add] at h
    rw [← h]; congr 1; funext z
    show _ * (c * F.1 _) = _
    rw [VF]; ring)

/-- It is a glued function. -/
theorem shC_eq (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) {Kf : Set (Cf N)} (hK : IsCompact Kf) (hKj : Kf ⊆ gset j) (h0 : ∀ z, z ∉ Kf → VF χ j F.1 (mvj α β j s z) = 0) :
    shC hχ j hr hs F = lC hK hKj (c2_mvj (c2_VF hχ j F) s) h0 := Subtype.ext (glue_gset hKj h0).symm

theorem stU_shC (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) {Kf : Set (Cf N)} (hK : IsCompact Kf) (hKj : Kf ⊆ gset j) (h0 : ∀ z, z ∉ Kf → VF χ j F.1 (mvj α β j s z) = 0) :
    stU (shC hχ j hr hs F) = gS Kf fun z => VF χ j F.1 (mvj α β j s z) := by
  rw [shC_eq hχ j hr F hs hK hKj h0]; exact stU_gC _ _ _ _

/-- **The norm does not change.** -/
theorem shC_norm (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : ‖stU (shC hχ j hr hs F)‖ ^ 2 = ∫ z, ‖VF χ j F.1 z‖ ^ 2 ∂volN (N + 1) := by
  obtain ⟨Kf, hK, hKj, h0⟩ := exists_cpt hχ j hr F
  rw [shC_eq hχ j hr F hs hK hKj fun z hz => (h0 s hs z hz).1, loc_norm]
  exact integral_mvj s fun z => ‖VF χ j F.1 z‖ ^ 2

/-- **The kinetic energy does not change.** -/
theorem shC_grad (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) (i : Fin (N + 1)) : ∑ b, ‖gradU i b (toQU 1 (shC hχ j hr hs F))‖ ^ 2 = ∫ z, gden i (VF χ j F.1) z ∂volN (N + 1) := by
  obtain ⟨Kf, hK, hKj, h0⟩ := exists_cpt hχ j hr F
  rw [shC_eq hχ j hr F hs hK hKj fun z hz => (h0 s hs z hz).1, loc_grad]
  simp only [gden_mvj (c2_VF hχ j F).c1]
  exact integral_mvj s fun z => gden i (VF χ j F.1) z

/-- **The bonds are those of the configuration moved back.** -/
theorem shC_pot (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) (i : Fin (N + 1)) : ‖gapC N i (toQU 1 (shC hχ j hr hs F))‖ ^ 2 = ∫ z, gap i (mij α β j s z) ^ 2 * ‖VF χ j F.1 z‖ ^ 2 ∂volN (N + 1) := by
  obtain ⟨Kf, hK, hKj, h0⟩ := exists_cpt hχ j hr F
  rw [shC_eq hχ j hr F hs hK hKj fun z hz => (h0 s hs z hz).1, loc_gap]
  rw [← integral_mvj (α := α) (β := β) (j := j) s fun z => gap i (mij α β j s z) ^ 2 * ‖VF χ j F.1 z‖ ^ 2]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [mij_mvj])

/-! ## 3. The derivative -/

/-- **The moved function is differentiable in `s`.** -/
theorem shC_deriv (F : CoreU (N + 1)) {Kf : Set (Cf N)} (hK : IsCompact Kf) (hKj : Kf ⊆ gset j) (h0 : ∀ s, |s| ≤ s₀ → ∀ z, z ∉ Kf → VF χ j F.1 (mvj α β j s z) = 0 ∧ dmv α β j (VF χ j F.1) s z = 0) {s : ℝ} (hs : |s| < s₀) :
    HasDerivAt (fun s => gS Kf fun z => VF χ j F.1 (mvj α β j s z)) (gS Kf (dmv α β j (VF χ j F.1) s)) s := by
  have hV := c2_VF hχ j F
  have hc : ∀ s : ℝ, Continuous fun z : Cf N => mvj α β j s z := fun s => continuous_mvj.comp (by fun_prop : Continuous fun z : Cf N => (s, z))
  have hd : ∀ s : ℝ, Continuous (dmv α β j (VF χ j F.1) s) := fun s => (continuous_dmv hV.c1).comp (by fun_prop : Continuous fun z : Cf N => (s, z))
  have hnear : ∀ᶠ t in 𝓝 s, |t| ≤ s₀ := (continuous_abs.continuousAt.eventually_lt continuousAt_const hs).mono fun t ht => ht.le
  refine gS_deriv (nr_sub hKj) hK (fun t => hV.c1.continuous.comp (hc t)) (hnear.mono fun t ht z hz => (h0 t ht z hz).1) (hd s) (fun z hz => (h0 s hs.le z hz).2) fun ε hε => ?_
  have h1 : ∀ᶠ t in 𝓝 s, ∀ z ∈ Kf, ‖dmv α β j (VF χ j F.1) t z - dmv α β j (VF χ j F.1) s z‖ < ε := by
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have h2 : Continuous fun p : ℝ × Cf N => ‖dmv α β j (VF χ j F.1) p.1 p.2 - dmv α β j (VF χ j F.1) s p.2‖ := ((continuous_dmv hV.c1).sub ((hd s).comp continuous_snd)).norm
    exact h2.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hnear)
  filter_upwards [Metric.ball_mem_nhds s hδ] with t ht z
  by_cases hz : z ∈ Kf
  · have h3 := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r : ℝ => VF χ j F.1 (mvj α β j r z) - (r : ℂ) * dmv α β j (VF χ j F.1) s z) (f' := fun r => dmv α β j (VF χ j F.1) r z - dmv α β j (VF χ j F.1) s z) (C := ε)
      (fun r _ => ((hasDerivAt_mvj hV.c1 r z).sub ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const _ |>.congr_deriv (by simp))).hasDerivWithinAt) (fun r hr => ((h2 r hr).1 z hz).le) (Metric.mem_ball_self hδ) ht
    refine le_trans (le_of_eq ?_) h3
    congr 1; push_cast; ring
  · rw [(h0 t (h2 t ht).2 z hz).1, (h0 s hs.le z hz).1, (h0 s hs.le z hz).2]
    simp; positivity

/-- **The size of the derivative.** -/
theorem dmv_size (hC : 0 ≤ C) (F : CoreU (N + 1)) {Kf : Set (Cf N)} (hK : IsCompact Kf) (hKj : Kf ⊆ gset j) (h0 : ∀ s, |s| ≤ s₀ → ∀ z, z ∉ Kf → VF χ j F.1 (mvj α β j s z) = 0 ∧ dmv α β j (VF χ j F.1) s z = 0) {s : ℝ} (hs : |s| ≤ s₀) :
    ‖gS Kf (dmv α β j (VF χ j F.1) s)‖ ^ 2 ≤ 2 * C ^ 2 * ∫ z, gden j (VF χ j F.1) z ∂volN (N + 1) := by
  have hV := c2_VF hχ j F
  have hd : Continuous (dmv α β j (VF χ j F.1) s) := (continuous_dmv hV.c1).comp (by fun_prop : Continuous fun z : Cf N => (s, z))
  have hc : Continuous fun z : Cf N => mvj α β j s z := continuous_mvj.comp (by fun_prop : Continuous fun z : Cf N => (s, z))
  have e1 : ‖gS Kf (dmv α β j (VF χ j F.1) s)‖ ^ 2 = ∫ z, ‖dmv α β j (VF χ j F.1) s z‖ ^ 2 ∂volN (N + 1) := by
    have h1 := gS_size (nr_sub hKj) hK hd fun z hz => (h0 s hs z hz).2
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun z => ‖dmv α β j (VF χ j F.1) s z‖ ^ 2) (ae_of_all _ fun z => by positivity) (hd.norm.pow 2).aestronglyMeasurable, ← ENNReal.toReal_ofReal (sq_nonneg ‖gS Kf (dmv α β j (VF χ j F.1) s)‖), h1]
    rfl
  have iv : ∀ {f : Cf N → ℝ}, Continuous f → (∀ z, z ∉ Kf → f z = 0) → Integrable f (volN (N + 1)) := fun hf hz => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)
  have g0 : ∀ z, z ∉ Kf → gden j (VF χ j F.1) (mvj α β j s z) = 0 := fun z hz => by
    rw [← gden_mvj hV.c1, gden, DD_zero_off isOpen_univ hK (fun w _ hw => (h0 s hs w hw).1) _ _ z trivial hz, DD_zero_off isOpen_univ hK (fun w _ hw => (h0 s hs w hw).1) _ _ z trivial hz]; simp
  rw [e1, ← integral_mvj (α := α) (β := β) (j := j) s fun z => gden j (VF χ j F.1) z, ← integral_const_mul]
  refine integral_mono (iv (hd.norm.pow 2) fun z hz => by rw [(h0 s hs z hz).2]; simp) ((iv ((continuous_gden hV.c1 j).comp hc) g0).const_mul _) fun z => ?_
  by_cases hz : mvj α β j s z j ∈ K
  · refine norm_dmv_le s z ?_
    have h1 := (hr s hs _ hz).2.2
    rwa [mvj_self, mi_mv, ← mvj_self] at h1
  · have h2 : VF χ j F.1 =ᶠ[𝓝 (mvj α β j s z)] fun _ => 0 := by
      filter_upwards [(hχ.cpt.isClosed.isOpen_compl.preimage (continuous_apply j)).mem_nhds (show mvj α β j s z ∈ (fun p : Cf N => p j) ⁻¹' Kᶜ from hz)] with w hw
      rw [VF, siteU, hχ.off _ hw, Complex.ofReal_zero, zero_mul]
    have h3 : dmv α β j (VF χ j F.1) s z = 0 := by
      rw [dmv, (exN_eventually (H := fun _ => 0) h2).fderiv_eq]
      have : exN (fun _ : Cf N => (0 : ℂ)) = fun _ => 0 := rfl
      rw [this]; simp
    show ‖dmv α β j (VF χ j F.1) s z‖ ^ 2 ≤ _
    rw [h3, norm_zero, zero_pow two_ne_zero, gden]; positivity

/-- **It moves by at most `C |s|` times the square root of the kinetic energy.** -/
theorem shC_sub_le (hC : 0 ≤ C) (F : CoreU (N + 1)) {s : ℝ} (hs : |s| < s₀) {h00 : |(0 : ℝ)| ≤ s₀} :
    ‖stU (shC hχ j hr hs.le F) - stU (shC hχ j hr h00 F)‖ ≤ 2 * C * √(∫ z, gden j (VF χ j F.1) z ∂volN (N + 1)) * |s| := by
  obtain ⟨Kf, hK, hKj, h0⟩ := exists_cpt hχ j hr F
  rw [stU_shC hχ j hr F hs.le hK hKj fun z hz => (h0 s hs.le z hz).1, stU_shC hχ j hr F h00 hK hKj fun z hz => (h0 0 h00 z hz).1]
  have hs0 : 0 < s₀ := (abs_nonneg s).trans_lt hs
  have h1 := (convex_ball (0 : ℝ) s₀).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => gS Kf fun z => VF χ j F.1 (mvj α β j s z)) (C := 2 * C * √(∫ z, gden j (VF χ j F.1) z ∂volN (N + 1)))
    (fun r hr' => (shC_deriv hχ j hr F hK hKj h0 (by simpa using hr')).hasDerivWithinAt) (fun r hr' => ?_) (Metric.mem_ball_self hs0) (by simpa using hs : s ∈ Metric.ball 0 s₀)
  · simpa using h1
  · have h2 := dmv_size hχ j hr hC F hK hKj h0 (s := r) (by have : |r| < s₀ := by simpa using hr'
                                                            exact this.le)
    have hi : 0 ≤ ∫ z, gden j (VF χ j F.1) z ∂volN (N + 1) := integral_nonneg fun z => by rw [gden]; positivity
    refine le_of_sq_le_sq (h2.trans ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt hi]
    nlinarith [mul_nonneg (sq_nonneg C) hi]

end move

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.shC_grad
#print axioms RH.GravityLaw.UnfoldedOnly.shC_pot
#print axioms RH.GravityLaw.UnfoldedOnly.shC_deriv
#print axioms RH.GravityLaw.UnfoldedOnly.shC_sub_le
