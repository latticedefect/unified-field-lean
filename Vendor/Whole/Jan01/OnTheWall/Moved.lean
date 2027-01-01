import Vendor.Whole.Jan01.OnTheWall.Slide

/-!
# A function of the core cut off near a wall, and moved along it

Third file on universes that lie on a wall. `χ` is a cut-off near the wall, even under the reflection. `tS s F` is `χ(z_j) F` with the point `j` moved along the wall, carried to all the copies with the sign. Because the motion commutes with the reflection it is again a function of the core.

* `xc_norm`, `xc_grad`, `xc_gap`: norm, gradients and bonds are half the integrals over all configurations.
* `tS_norm`, `tS_grad`: the motion changes neither the norm nor the kinetic energy. `tS_pot`: the bonds are those of the configuration moved back.
* **`tS_deriv`**, `tS_step`: it is differentiable in `s`, and moves at most `|s|` times the norm of the derivative.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.EinsteinLimit (cpl cpl_cz contDiffOn_cpl)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ} {c : ℝ} {σ : W} {D : Set ℍ}

/-- A cut-off near the wall, even under the reflection. -/
structure SiteW (σ : W) (D : Set ℍ) (χ : ℂ → ℝ) (K : Set ℍ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  cpt : IsCompact K
  sub : K ⊆ D
  off : ∀ z : ℍ, z ∉ K → χ z = 0
  even : ∀ z : ℍ, χ ((σ • z : ℍ) : ℂ) = χ z

/-- Room for the motion. -/
structure Rm (c : ℝ) (D K : Set ℍ) (s₀ C : ℝ) (K' : Set ℍ) : Prop where
  pos : 0 < s₀
  le_one : s₀ ≤ 1
  nonneg : 0 ≤ C
  cpt : IsCompact K'
  sub : K' ⊆ D
  keep : ∀ s, |s| ≤ s₀ → ∀ z ∈ K, sl c s z ∈ K' ∧ dist (sl c s z) z ≤ C * |s|

theorem exists_rm (w : Wl c σ D) {K : Set ℍ} (hK : IsCompact K) (hKD : K ⊆ D) : ∃ s₀ C K', Rm c D K s₀ C K' := by
  obtain ⟨s₀, C, K', a, b, d, e, f, g⟩ := exists_keep w hK hKD
  exact ⟨s₀, C, K', a, b, d, e, f, g⟩

theorem xt_lin (ε : W → ℝ) (j : Fin (N + 1)) (U V : Cf N → ℂ) (a : ℂ) (z : Cf N) : xt D ε j (fun z => U z + a * V z) z = xt D ε j U z + a * xt D ε j V z := by
  unfold xt; split_ifs <;> ring

theorem VF_add (χ : ℂ → ℝ) (j : Fin (N + 1)) (F G : Cf N → ℂ) (v : Cf N) : VF χ j (F + G) v = VF χ j F v + 1 * VF χ j G v := by
  show _ * (F v + G v) = _ * F v + 1 * (_ * G v); ring

theorem VF_smul (χ : ℂ → ℝ) (j : Fin (N + 1)) (a : ℂ) (F : Cf N → ℂ) (v : Cf N) : VF χ j (a • F) v = 0 + a * VF χ j F v := by
  show _ * (a * F v) = 0 + a * (_ * F v); ring

/-! ## 1. Square integrable functions -/

/-- A continuous function whose support is compact up to relabelling is square integrable on one copy. -/
theorem memLp_sat {G : Cf N → ℂ} (cG : Continuous G) {K : Set (Cf N)} (hK : IsCompact K) (h : ∀ z, G z ≠ 0 → ∃ g : W, g • z ∈ K) : MemLp G 2 (muU N) := by
  have hf := reach_tile _ (hK.image (continuous_apply (0 : Fin (N + 1))))
  refine (memLp_cpt (isOpen_gset (0 : Fin (N + 1))).measurableSet cG (K := ⋃ g ∈ {g : W | ∃ z ∈ (fun z : Cf N => z 0) '' K, g • z ∈ tile}, (fun z => g • z) '' K) (hf.isCompact_biUnion fun g _ => hK.image (continuous_const_smul g)) fun z hz hn => ?_).1
  by_contra h0
  obtain ⟨g, hg⟩ := h z h0
  refine hn (mem_iUnion₂.2 ⟨g⁻¹, ⟨_, ⟨_, hg, rfl⟩, ?_⟩, _, hg, inv_smul_smul g z⟩)
  show g⁻¹ • g • z 0 ∈ tile
  rw [inv_smul_smul]; exact hz

open Classical in
/-- A function as a state (`0` if it is not square integrable). -/
def toH (G : Cf N → ℂ) : HU N := if h : MemLp G 2 (muU N) then h.toLp _ else 0

theorem toH_ae {G : Cf N → ℂ} (h : MemLp G 2 (muU N)) : (toH G : Cf N → ℂ) =ᵐ[muU N] G := by rw [toH, dif_pos h]; exact MemLp.coeFn_toLp _

/-! ## 2. Functions read near the wall -/

section read

variable {j : Fin (N + 1)} (w : Wl c σ D) {V : Cf N → ℂ} (hE : ∀ z, V (σ • z) = (chi σ : ℂ) * V z) {K' : Set ℍ} (hK' : IsCompact K') (hKD : K' ⊆ D) (h0 : ∀ z, z j ∉ K' → V z = 0) {Kf : Set (Cf N)} (hKf : IsCompact Kf) (h1 : ∀ z, z ∉ Kf → V z = 0)
include w hE hK' hKD h0

theorem xt_sq (cV : Continuous V) : ∫ z, ‖xt D chi j V z‖ ^ 2 ∂muU N = 1 / 2 * ∫ z, ‖V z‖ ^ 2 ∂volN (N + 1) := by
  have cX := continuous_xt (N := N) w sg_chi (fun z _ => hE z) hK' hKD h0 cV
  rw [xt_int w (j := j) (f := fun z => ‖V z‖ ^ 2) (h := fun z => ‖xt D chi j V z‖ ^ 2) (cV.norm.pow 2) (cX.norm.pow 2) (fun z => by positivity) (fun z => by positivity) (fun z hz => by rw [h0 z fun h => hz (hKD h)]; simp)
    (fun z g hg => by rw [xt_of w sg_chi (fun z _ => hE z) hg, norm_mul, norm_chi, one_mul]) fun z hz => by rw [xt_not hz]; simp]
  ring

include hKf h1

theorem xt_sat (z : Cf N) (hz : xt D chi j V z ≠ 0) : ∃ g : W, g • z ∈ Kf := by
  by_contra h
  push Not at h
  refine hz ?_
  by_cases h2 : ∃ g : W, g • z ∈ dset D j
  · obtain ⟨g, hg⟩ := h2; rw [xt_of w sg_chi (fun z _ => hE z) hg, h1 _ (h g), mul_zero]
  · exact xt_not h2

theorem xt_memLp (cV : Continuous V) : MemLp (xt D chi j V) 2 (muU N) :=
  memLp_sat (continuous_xt w sg_chi (fun z _ => hE z) hK' hKD h0 cV) hKf (xt_sat w hE hK' hKD h0 hKf h1)

/-- The norm of a function read near the wall. -/
theorem toH_norm (cV : Continuous V) : ‖toH (xt D chi j V)‖ ^ 2 = 1 / 2 * ∫ z, ‖V z‖ ^ 2 ∂volN (N + 1) := by
  rw [norm_sq_ae (toH_ae (xt_memLp w hE hK' hKD h0 hKf h1 cV)), xt_sq w hE hK' hKD h0 cV]

/-- It is at most its largest value times the root of a volume. -/
theorem toH_le (cV : Continuous V) {b : ℝ} (hb : ∀ z, ‖V z‖ ≤ b) : ‖toH (xt D chi j V)‖ ^ 2 ≤ b ^ 2 * (volN (N + 1) Kf).toReal := by
  rw [toH_norm w hE hK' hKD h0 hKf h1 cV]
  have h2 : ∫ z, ‖V z‖ ^ 2 ∂volN (N + 1) ≤ ∫ z, Kf.indicator (fun _ => b ^ 2) z ∂volN (N + 1) := by
    refine integral_mono ((cV.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro hKf fun z hz => by show ‖V z‖ ^ 2 = 0; rw [h1 z hz]; simp)) ((continuousOn_const.integrableOn_compact hKf : IntegrableOn (fun _ => b ^ 2) Kf (volN (N + 1))).integrable_indicator hKf.measurableSet) fun z => ?_
    by_cases hz : z ∈ Kf
    · rw [indicator_of_mem hz]; exact pow_le_pow_left₀ (norm_nonneg _) (hb z) 2
    · rw [indicator_of_notMem hz, h1 z hz]; simp
  rw [integral_indicator hKf.measurableSet, setIntegral_const, smul_eq_mul] at h2
  have h3 : 0 ≤ b ^ 2 * (volN (N + 1) Kf).toReal := by positivity
  have h4 : (volN (N + 1)).real Kf = (volN (N + 1) Kf).toReal := rfl
  rw [h4] at h2; linarith

theorem core_xt (hV : C2N V) : IsCoreU (xt D chi j V) :=
  ⟨c2_xt w sg_chi (fun z _ => hE z) hK' hKD h0 hV, fun g z => xt_odd w sg_chi (fun z _ => hE z) g z, Kf, hKf, xt_sat w hE hK' hKD h0 hKf h1⟩

variable (hV : C2N V) (F : CoreU (N + 1)) (hF : F.1 = xt D chi j V)
include hV hF

theorem xc_norm : ‖stU F‖ ^ 2 = 1 / 2 * ∫ z, ‖V z‖ ^ 2 ∂volN (N + 1) := by
  rw [norm_sq_ae (stU_ae _), hF, xt_sq w hE hK' hKD h0 hV.c1.continuous]

theorem xc_grad (i : Fin (N + 1)) : ∑ b, ‖gradU i b (toQU 1 F)‖ ^ 2 = 1 / 2 * ∫ z, gden i V z ∂volN (N + 1) := by
  have hC : IsCoreU F.1 := F.2
  have e : ∀ b, ‖gradU i b (toQU 1 F)‖ ^ 2 = ∫ z, ‖DD (dir b) i F.1 z‖ ^ 2 ∂muU N := fun b => norm_sq_ae (cvU_ae 1 (Sum.inl (some (i, b))) _)
  have hi : ∀ b, Integrable (fun z => ‖DD (dir b) i F.1 z‖ ^ 2) (muU N) := fun b => (hC.memc 1 0 (Sum.inl (some (i, b)))).integrable_norm_pow two_ne_zero
  rw [Fintype.sum_bool, e, e, ← integral_add (hi _) (hi _)]
  have hg := gden_xt w sg_chi (fun z _ => hE z) hK' hKD h0 hV i
  have off : ∀ z, z j ∉ K' → gden i V z = 0 := fun z hz => by
    have h : V =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(hK'.isClosed.isOpen_compl.preimage (continuous_apply j)).mem_nhds (show z ∈ (fun p : Cf N => p j) ⁻¹' K'ᶜ from hz)] with v hv using h0 v hv
    rw [gden, DD_congr h, DD_congr h, DD_const, DD_const]; simp
  have k := xt_int w (j := j) (f := gden i V) (h := gden i F.1) (continuous_gden hV.c1 i) (continuous_gden hC.smooth.c1 i) (fun z => by rw [gden]; positivity) (fun z => by rw [gden]; positivity) (fun z hz => off z fun h => hz (hKD h))
    (fun z g h => by rw [hF]; exact (hg z).1 g h) fun z h => by rw [hF]; exact (hg z).2 fun g hg => h ⟨g, hKD hg⟩
  rw [k]
  have : ∫ z, ‖DD (dir true) i F.1 z‖ ^ 2 + ‖DD (dir false) i F.1 z‖ ^ 2 ∂muU N = ∫ z, gden i F.1 z ∂muU N := rfl
  rw [this]; ring

theorem xc_gap (i : Fin (N + 1)) : ‖gapC N i (toQU 1 F)‖ ^ 2 = 1 / 2 * ∫ z, gap i z ^ 2 * ‖V z‖ ^ 2 ∂volN (N + 1) := by
  have hC : IsCoreU F.1 := F.2
  have e : ‖gapC N i (toQU 1 F)‖ ^ 2 = ∫ z, gap i z ^ 2 * ‖F.1 z‖ ^ 2 ∂muU N := by
    refine (norm_sq_ae (cvU_ae 1 (Sum.inr i) _)).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    simp only [compU, norm_mul, Complex.norm_real, Real.sqrt_one, one_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  have k := xt_int w (j := j) (f := fun z => gap i z ^ 2 * ‖V z‖ ^ 2) (h := fun z => gap i z ^ 2 * ‖F.1 z‖ ^ 2) (((continuous_gap i).pow 2).mul (hV.c1.continuous.norm.pow 2)) (((continuous_gap i).pow 2).mul (hC.smooth.c1.continuous.norm.pow 2)) (fun z => by positivity) (fun z => by positivity)
    (fun z hz => by rw [h0 z fun h => hz (hKD h)]; simp) (fun z g hg => by rw [hF, xt_of w sg_chi (fun z _ => hE z) hg, norm_mul, norm_chi, one_mul, show gap i (g • z) = gap i z from gap_smul g i z]) fun z hz => by rw [hF, xt_not hz]; simp
  rw [e, k]; ring

end read

/-! ## 3. The moved function -/

section move

variable (w : Wl c σ D) {χ : ℂ → ℝ} {K : Set ℍ} (hχ : SiteW σ D χ K) {s₀ C : ℝ} {K' : Set ℍ} (hr : Rm c D K s₀ C K') (j : Fin (N + 1))
include w hχ

theorem c2_VW (F : CoreU (N + 1)) : C2N (VF χ j F.1) := ContDiffOn.mul (c2_site hχ.smooth j) (IsCoreU.smooth F.2)

theorem VW_ev (F : CoreU (N + 1)) (z : Cf N) : VF χ j F.1 (σ • z) = (chi σ : ℂ) * VF χ j F.1 z := by
  have h1 : siteU χ j (σ • z) = siteU χ j z := hχ.even (z j)
  rw [VF, VF, h1, show F.1 (σ • z) = (chi σ : ℂ) * F.1 z from IsCoreU.odd F.2 σ z]; ring

theorem VW_off (F : CoreU (N + 1)) (z : Cf N) (hz : z j ∉ K) : VF χ j F.1 z = 0 := by rw [VF, siteU, hχ.off _ hz]; simp

/-- The derivative of the cut-off function along the motion. -/
def kV (c : ℝ) (χ : ℂ → ℝ) (j : Fin (N + 1)) (F : Cf N → ℂ) : Cf N → ℂ := kf c j (exN (VF χ j F))

theorem hasDerivAt_kV (F : CoreU (N + 1)) (s : ℝ) (z : Cf N) : HasDerivAt (fun s => VF χ j F.1 (slj c j s z)) (kV c χ j F.1 (slj c j s z)) s := by
  have h := hasDerivAt_kf (c := c) (j := j) (c2_VW w hχ j F).c1 s z
  exact h.congr_of_eventuallyEq (.of_forall fun s => (exN_cz _ _).symm)

theorem continuous_kV (F : CoreU (N + 1)) : Continuous (kV c χ j F.1) := continuous_kf (c2_VW w hχ j F).c1

theorem kV_ev (F : CoreU (N + 1)) (z : Cf N) : kV c χ j F.1 (σ • z) = (chi σ : ℂ) * kV c χ j F.1 z := by
  have h := kf_ev (c := c) (j := j) w (c2_VW w hχ j F).c1 (a := chi σ) (fun z => by rw [exN_cz, exN_cz, VW_ev w hχ, Complex.real_smul]) z
  rw [Complex.real_smul] at h; exact h

include hr

theorem back {s : ℝ} (hs : |s| ≤ s₀) {z : Cf N} (hz : slj c j s z j ∈ K) : z j ∈ K' := by
  have h := (hr.keep (-s) (by rwa [abs_neg]) _ hz).1
  rwa [slj_self, sl_add, neg_add_cancel, sl_zero] at h

theorem VW_mv_off (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) (z : Cf N) (hz : z j ∉ K') : VF χ j F.1 (slj c j s z) = 0 := VW_off w hχ j F _ fun h => hz (back w hχ hr j hs h)

/-- One compact set for all the times of the motion. -/
theorem exists_kf (F : CoreU (N + 1)) : ∃ Kf : Set (Cf N), IsCompact Kf ∧ ∀ s, |s| ≤ s₀ → ∀ z, z ∉ Kf → VF χ j F.1 (slj c j s z) = 0 := by
  obtain ⟨Kd, hKd, hDK⟩ := w.cpt
  obtain ⟨K₀, hK₀, h0⟩ := IsCoreU.cpt_over F.2 j (reach_compact hKd)
  refine ⟨(fun p : ℝ × Cf N => slj c j p.1 p.2) '' (Icc (-s₀) s₀ ×ˢ K₀), (isCompact_Icc.prod hK₀).image continuous_slj, fun s hs z hz => ?_⟩
  by_cases hj : slj c j s z j ∈ K
  · rw [VF, h0 _ (hDK (hχ.sub hj)) fun h => hz ⟨(-s, slj c j s z), ⟨⟨by linarith [(abs_le.1 hs).2], by linarith [(abs_le.1 hs).1]⟩, h⟩, slj_neg' s z⟩, mul_zero]
  · exact VW_off w hχ j F _ hj

theorem tS_core (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : IsCoreU (xt D chi j fun z => VF χ j F.1 (slj c j s z)) := by
  obtain ⟨Kf, hKf, h1⟩ := exists_kf w hχ hr j F
  exact core_xt w (fun z => by rw [slj_comm w, VW_ev w hχ]) hr.cpt hr.sub (VW_mv_off w hχ hr j F hs) hKf (h1 s hs) (c2_slj (c2_VW w hχ j F) s)

open Classical in
/-- **The cut-off function with the point `j` moved along the wall** (`0` where there is no room). -/
def tS (s : ℝ) : CoreU (N + 1) →ₗ[ℂ] CoreU (N + 1) := if hs : |s| ≤ s₀ then
  { toFun := fun F => ⟨_, tS_core w hχ hr j F hs⟩
    map_add' := fun F G => Subtype.ext (funext fun z => by
      have h := xt_lin (D := D) chi j (fun z => VF χ j F.1 (slj c j s z)) (fun z => VF χ j G.1 (slj c j s z)) 1 z
      rw [one_mul] at h
      refine Eq.trans ?_ h
      exact congrFun (congrArg (xt D chi j) (funext fun z => VF_add χ j F.1 G.1 (slj c j s z))) z)
    map_smul' := fun a F => Subtype.ext (funext fun z => by
      have h := xt_lin (D := D) chi j (fun _ => 0) (fun z => VF χ j F.1 (slj c j s z)) a z
      have h0 : xt D chi j (fun _ : Cf N => (0 : ℂ)) z = 0 := by unfold xt; split_ifs <;> simp
      rw [h0, zero_add] at h
      refine Eq.trans ?_ h
      exact congrFun (congrArg (xt D chi j) (funext fun z => VF_smul χ j a F.1 (slj c j s z))) z) }
  else 0

theorem tS_val (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : (tS w hχ hr j s F).1 = xt D chi j fun z => VF χ j F.1 (slj c j s z) := by rw [tS, dif_pos hs]; rfl

theorem tS_norm (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : ‖stU (tS w hχ hr j s F)‖ ^ 2 = 1 / 2 * ∫ z, ‖VF χ j F.1 z‖ ^ 2 ∂volN (N + 1) := by
  obtain ⟨Kf, hKf, h1⟩ := exists_kf w hχ hr j F
  rw [xc_norm w (fun z => by rw [slj_comm w, VW_ev w hχ]) hr.cpt hr.sub (VW_mv_off w hχ hr j F hs) hKf (h1 s hs) (c2_slj (c2_VW w hχ j F) s) _ (tS_val w hχ hr j F hs)]
  congr 1
  exact integral_slj s fun z => ‖VF χ j F.1 z‖ ^ 2

theorem tS_grad (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) (i : Fin (N + 1)) : ∑ b, ‖gradU i b (toQU 1 (tS w hχ hr j s F))‖ ^ 2 = 1 / 2 * ∫ z, gden i (VF χ j F.1) z ∂volN (N + 1) := by
  obtain ⟨Kf, hKf, h1⟩ := exists_kf w hχ hr j F
  rw [xc_grad w (fun z => by rw [slj_comm w, VW_ev w hχ]) hr.cpt hr.sub (VW_mv_off w hχ hr j F hs) hKf (h1 s hs) (c2_slj (c2_VW w hχ j F) s) _ (tS_val w hχ hr j F hs)]
  congr 1
  simp only [gden_slj (c2_VW w hχ j F).c1]
  exact integral_slj s fun z => gden i (VF χ j F.1) z

/-- **The bonds are those of the configuration moved back.** -/
theorem tS_pot (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : ∑ i, ‖gapC N i (toQU 1 (tS w hχ hr j s F))‖ ^ 2 = 1 / 2 * ∫ z, coupling (slj c j (-s) z) * ‖VF χ j F.1 z‖ ^ 2 ∂volN (N + 1) := by
  obtain ⟨Kf, hKf, h1⟩ := exists_kf w hχ hr j F
  have hV := c2_slj (c := c) (j := j) (c2_VW w hχ j F) s
  simp only [xc_gap w (fun z => by rw [slj_comm w, VW_ev w hχ]) hr.cpt hr.sub (VW_mv_off w hχ hr j F hs) hKf (h1 s hs) hV _ (tS_val w hχ hr j F hs)]
  rw [← Finset.mul_sum, ← integral_finsetSum (f := fun i z => gap i z ^ 2 * ‖VF χ j F.1 (slj c j s z)‖ ^ 2) _ fun i _ => (((continuous_gap i).pow 2).mul (hV.c1.continuous.norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.intro hKf fun z hz => by show gap i z ^ 2 * ‖_‖ ^ 2 = 0; rw [h1 s hs z hz]; simp),
    ← integral_slj (c := c) (j := j) s fun z => coupling (slj c j (-s) z) * ‖VF χ j F.1 z‖ ^ 2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show ∑ i, gap i z ^ 2 * _ = coupling (slj c j (-s) (slj c j s z)) * _
  rw [slj_neg', ← Finset.sum_mul]; rfl

/-! ## 4. The derivative -/

theorem kV_off (F : CoreU (N + 1)) {P : Cf N → Prop} (hP : ∀ s, |s| ≤ s₀ → ∀ z, P z → VF χ j F.1 (slj c j s z) = 0) {s : ℝ} (hs : |s| < s₀) (z : Cf N) (hz : P z) : kV c χ j F.1 (slj c j s z) = 0 := by
  refine (hasDerivAt_kV w hχ j F s z).unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [(continuous_abs.continuousAt.eventually_lt continuousAt_const hs : ∀ᶠ t in 𝓝 s, |t| < s₀)] with t ht using hP t ht.le z hz

/-- The derivative of the moved function, as a state. -/
def dS' (c : ℝ) (D : Set ℍ) (χ : ℂ → ℝ) (j : Fin (N + 1)) (F : CoreU (N + 1)) (s : ℝ) : HU N := toH (xt D chi j fun z => kV c χ j F.1 (slj c j s z))

theorem dS'_norm (F : CoreU (N + 1)) {s : ℝ} (hs : |s| < s₀) : ‖dS' c D χ j F s‖ ^ 2 = 1 / 2 * ∫ z, ‖kV c χ j F.1 z‖ ^ 2 ∂volN (N + 1) := by
  obtain ⟨Kf, hKf, h1⟩ := exists_kf w hχ hr j F
  rw [dS', toH_norm w (fun z => by rw [slj_comm w, kV_ev w hχ]) hr.cpt hr.sub (kV_off w hχ hr j F (fun s hs z => VW_mv_off w hχ hr j F hs z) hs) hKf (kV_off w hχ hr j F (fun s hs z => h1 s hs z) hs) ((continuous_kV w hχ j F).comp (continuous_slj' s))]
  congr 1
  exact integral_slj s fun z => ‖kV c χ j F.1 z‖ ^ 2

/-- **The moved function is differentiable in `s`.** -/
theorem tS_deriv (F : CoreU (N + 1)) {s : ℝ} (hs : |s| < s₀) : HasDerivAt (fun s => stU (tS w hχ hr j s F)) (dS' c D χ j F s) s := by
  obtain ⟨Kf, hKf, h1⟩ := exists_kf w hχ hr j F
  have hV := c2_VW w hχ j F
  have cK := continuous_kV w hχ j F
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m, m = (volN (N + 1) Kf).toReal := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ ENNReal.toReal_nonneg
  obtain ⟨e, he⟩ : ∃ e, e = ε / (√m + 1) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have n1 : ∀ᶠ t in 𝓝 s, ∀ z ∈ Kf, ‖kV c χ j F.1 (slj c j t z) - kV c χ j F.1 (slj c j s z)‖ < e := by
    refine hKf.eventually_forall_of_forall_eventually fun z _ => ?_
    have h2 : Continuous fun p : ℝ × Cf N => ‖kV c χ j F.1 (slj c j p.1 p.2) - kV c χ j F.1 (slj c j s p.2)‖ := ((cK.comp continuous_slj).sub ((cK.comp (continuous_slj' s)).comp continuous_snd)).norm
    exact h2.continuousAt.eventually_lt continuousAt_const (by simpa using he0)
  have n2 : ∀ᶠ t in 𝓝 s, |t| < s₀ := continuous_abs.continuousAt.eventually_lt continuousAt_const hs
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (n1.and n2)
  filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
  have ht' := (h2 t ht).2
  -- the difference as a function read near the wall
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Cf N → ℂ, ψ = fun z => VF χ j F.1 (slj c j t z) + (-1) * (VF χ j F.1 (slj c j s z) + ((t - s : ℝ) : ℂ) * kV c χ j F.1 (slj c j s z)) := ⟨_, rfl⟩
  have cψ : Continuous ψ := by
    rw [hψ]
    exact (hV.c1.continuous.comp (continuous_slj' t)).add (continuous_const.mul ((hV.c1.continuous.comp (continuous_slj' s)).add (continuous_const.mul (cK.comp (continuous_slj' s)))))
  have eψ : ∀ z, ψ (σ • z) = (chi σ : ℂ) * ψ z := fun z => by rw [hψ]; simp only [slj_comm w, VW_ev w hχ, kV_ev w hχ]; ring
  have oψ : ∀ z, z j ∉ K' → ψ z = 0 := fun z hz => by
    rw [hψ]; simp only [VW_mv_off w hχ hr j F ht'.le z hz, VW_mv_off w hχ hr j F hs.le z hz, kV_off w hχ hr j F (fun s hs z => VW_mv_off w hχ hr j F hs z) hs z hz]; simp
  have kψ : ∀ z, z ∉ Kf → ψ z = 0 := fun z hz => by
    rw [hψ]; simp only [h1 t ht'.le z hz, h1 s hs.le z hz, kV_off w hχ hr j F (fun s hs z => h1 s hs z) hs z hz]; simp
  have bψ : ∀ z, ‖ψ z‖ ≤ e * |t - s| := fun z => by
    by_cases hz : z ∈ Kf
    · have h3 := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r : ℝ => VF χ j F.1 (slj c j r z) - (r : ℂ) * kV c χ j F.1 (slj c j s z)) (f' := fun r => kV c χ j F.1 (slj c j r z) - kV c χ j F.1 (slj c j s z)) (C := e)
        (fun r _ => ((hasDerivAt_kV w hχ j F r z).sub ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const _ |>.congr_deriv (by simp))).hasDerivWithinAt) (fun r hr => ((h2 r hr).1 z hz).le) (Metric.mem_ball_self hδ) ht
      refine le_trans (le_of_eq ?_) h3
      rw [hψ]; congr 1; push_cast; ring
    · rw [kψ z hz, norm_zero]; positivity
  have e1 : stU (tS w hχ hr j t F) - stU (tS w hχ hr j s F) - (t - s) • dS' c D χ j F s = toH (xt D chi j ψ) := by
    have mK := xt_memLp (V := fun z => kV c χ j F.1 (slj c j s z)) w (fun z => by rw [slj_comm w, kV_ev w hχ]) hr.cpt hr.sub (kV_off w hχ hr j F (fun s hs z => VW_mv_off w hχ hr j F hs z) hs) hKf (kV_off w hχ hr j F (fun s hs z => h1 s hs z) hs) (cK.comp (continuous_slj' s))
    refine Lp.ext ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    filter_upwards [toH_ae (xt_memLp w eψ hr.cpt hr.sub oψ hKf kψ cψ), stU_ae (tS w hχ hr j t F), stU_ae (tS w hχ hr j s F), toH_ae mK, Lp.coeFn_sub (stU (tS w hχ hr j t F) - stU (tS w hχ hr j s F)) (((t - s : ℝ) : ℂ) • dS' c D χ j F s),
      Lp.coeFn_sub (stU (tS w hχ hr j t F)) (stU (tS w hχ hr j s F)), Lp.coeFn_smul ((t - s : ℝ) : ℂ) (dS' c D χ j F s)] with z a1 a2 a3 a4 a5 a6 a7
    have a4' : dS' c D χ j F s z = xt D chi j (fun z => kV c χ j F.1 (slj c j s z)) z := a4
    have a7' : (((t - s : ℝ) : ℂ) • dS' c D χ j F s : HU N) z = ((t - s : ℝ) : ℂ) * dS' c D χ j F s z := a7
    refine Eq.trans ?_ a1.symm
    refine Eq.trans a5 ?_
    rw [Pi.sub_apply, a6, Pi.sub_apply, a2, a3, tS_val w hχ hr j F ht'.le, tS_val w hχ hr j F hs.le, hψ, xt_lin, xt_lin]
    refine Eq.trans (congrArg _ a7') ?_
    rw [a4']; ring
  rw [e1]
  have s1 := toH_le w eψ hr.cpt hr.sub oψ hKf kψ cψ bψ
  rw [← hm] at s1
  refine le_of_sq_le_sq (s1.trans ?_) (by positivity)
  have h5 : √m / (√m + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h6 : (e * |t - s|) ^ 2 * m = (√m / (√m + 1)) ^ 2 * (ε * |t - s|) ^ 2 := by
    nth_rw 1 [← Real.sq_sqrt hm0]; rw [he]; field_simp
  rw [h6, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) h5)

/-- **It moves at most `|s|` times the norm of its derivative.** -/
theorem tS_step (F : CoreU (N + 1)) {s : ℝ} (hs : |s| < s₀) : ‖stU (tS w hχ hr j s F) - stU (tS w hχ hr j 0 F)‖ ≤ ‖dS' c D χ j F 0‖ * |s| := by
  have hz : |(0 : ℝ)| < s₀ := by rw [abs_zero]; exact hr.pos
  have h1 := (convex_ball (0 : ℝ) s₀).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => stU (tS w hχ hr j s F)) (C := ‖dS' c D χ j F 0‖)
    (fun r hr' => (tS_deriv w hχ hr j F (by simpa using hr')).hasDerivWithinAt) (fun r hr' => le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [dS'_norm w hχ hr j F (s := r) (by simpa using hr'), dS'_norm w hχ hr j F hz])))
    (Metric.mem_ball_self hr.pos) (by simpa using hs : s ∈ Metric.ball 0 s₀)
  simpa using h1

end move

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.tS_pot
#print axioms RH.GravityLaw.OnTheWall.tS_step
