import Vendor.Whole.Dec31.UnfoldedLimit.Vol

/-!
# A packet repeated over all relabellings is a state of the lattice relabelled together

Second file of Root II on the unfolded lattice. `K` is a compact set of configurations that no relabelling but `1` carries to meet itself (`NoReturn K`), `U` a function that vanishes off `K`. `glue K U` of `UnfoldedLattice.lean` is `U` on `K`, carried to all the copies `g K` with the sign.

* `glue_sub_smul`: it is linear in `U`. `glue_mono`: it does not depend on `K`, as long as `U` vanishes off the smaller set.
* `gS K U`: the state. **`gS_size`**: the square of its norm is `size U`: nothing is counted twice and nothing is lost.
* **`gS_deriv`**: it moves with the derivative of `U`.
* **`hamH_glue`**, **`gS_ham`**: the Hamiltonian of the lattice on it is the differential expression on `U`, glued.

Used by name: `glue`, `glue_of_mem`, `glue_of_not`, `glue_near`, `glue_near_zero`, `isCoreU_glue`, `isFundamentalDomain_gset`, `hamU_core`, `hvU_ae`, `stU_ae`, `hamH_congr`, `lapH_smul`, `coupling_smul` (`UnfoldedLattice.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.UnfoldedLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice

open scoped Topology InnerProductSpace ENNReal

variable {M N : ℕ} {K K' : Set (Fin M → ℍ)} {U U' : (Fin M → ℍ) → ℂ}

/-- No relabelling but `1` carries the set to meet itself. -/
def NoReturn (K : Set (Fin M → ℍ)) : Prop := ∀ (g : W) (z : Fin M → ℍ), z ∈ K → g • z ∈ K → g = 1

theorem NoReturn.mono (h : NoReturn K') (hK : K ⊆ K') : NoReturn K := fun g z hz hg => h g z (hK hz) (hK hg)

theorem c2_zero : C2N fun _ : Fin M → ℍ => (0 : ℂ) := by
  show ContDiffOn ℝ 2 (exN fun _ : Fin M → ℍ => (0 : ℂ)) (upN M)
  exact contDiffOn_const

theorem cont_comb {U D : (Fin M → ℍ) → ℂ} (hU : Continuous U) (hD : Continuous D) (a : ℂ) : Continuous fun z => U z + a * D z := hU.add (continuous_const.mul hD)

/-! ## 1. Linear -/

theorem glue_sub_smul (hd : NoReturn K) (U V D : (Fin M → ℍ) → ℂ) (a : ℂ) (z : Fin M → ℍ) :
    glue K (fun z => U z - V z - a * D z) z = glue K U z - glue K V z - a * glue K D z := by
  by_cases h : ∃ g : W, g • z ∈ K
  · obtain ⟨g, hg⟩ := h
    simp only [glue_of_mem hd hg]; ring
  · simp only [glue_of_not h]; ring

theorem glue_add_smul (hd : NoReturn K) (U V : (Fin M → ℍ) → ℂ) (a : ℂ) (z : Fin M → ℍ) :
    glue K (fun z => U z + a * V z) z = glue K U z + a * glue K V z := by
  by_cases h : ∃ g : W, g • z ∈ K
  · obtain ⟨g, hg⟩ := h
    simp only [glue_of_mem hd hg]; ring
  · simp only [glue_of_not h]; ring

/-- The set may be taken larger. -/
theorem glue_mono (hd : NoReturn K') (hK : K ⊆ K') (h0 : ∀ z, z ∉ K → U z = 0) : glue K U = glue K' U := by
  funext z
  by_cases h : ∃ g : W, g • z ∈ K'
  · obtain ⟨g, hg⟩ := h
    rw [glue_of_mem hd hg]
    by_cases h' : g • z ∈ K
    · rw [glue_of_mem (hd.mono hK) h']
    · rw [h0 _ h', mul_zero, glue_of_not]
      rintro ⟨g', hg'⟩
      have : g' = g := glue_uniq hd hg (hK hg')
      exact h' (this ▸ hg')
  · rw [glue_of_not h, glue_of_not]
    rintro ⟨g, hg⟩
    exact h ⟨g, hK hg⟩

theorem continuous_glue (hd : NoReturn K) (hK : IsCompact K) (j : Fin M) (hU : Continuous U) (h0 : ∀ z, z ∉ K → U z = 0) : Continuous (glue K U) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases h : ∃ g : W, g • z ∈ K
  · obtain ⟨g, hg⟩ := h
    exact ((continuous_const.mul (hU.comp (continuous_const_smul g))).continuousAt).congr (glue_near hd hK h0 j hg).symm
  · exact continuousAt_const.congr (glue_near_zero (U := U) hK j h).symm

/-! ## 2. The size -/

/-- **Unfolding**: the square of the glued function over one copy is the square of `U` over all configurations. -/
theorem size_glue (hd : NoReturn K) (j : Fin M) (hU : Continuous U) (h0 : ∀ z, z ∉ K → U z = 0) :
    ∫⁻ z, ENNReal.ofReal (‖glue K U z‖ ^ 2) ∂muG j = size U := by
  rw [size, (isFundamentalDomain_gset j).lintegral_eq_tsum'' fun z => ENNReal.ofReal (‖U z‖ ^ 2),
    ← lintegral_tsum (f := fun (g : W) z => ENNReal.ofReal (‖U (g • z)‖ ^ 2))
      fun g => by
        have h1 : Continuous fun z : Fin M → ℍ => U (g • z) := hU.comp (continuous_const_smul g)
        have h2 : Measurable fun z : Fin M → ℍ => ENNReal.ofReal (‖U (g • z)‖ ^ 2) := (h1.norm.pow 2).measurable.ennreal_ofReal
        exact h2.aemeasurable]
  refine lintegral_congr fun z => ?_
  by_cases hz : ∃ g : W, g • z ∈ K
  · obtain ⟨g, hg⟩ := hz
    rw [glue_of_mem hd hg, norm_mul, norm_chi, one_mul, tsum_eq_single g fun g' hg' => ?_]
    rw [h0 _ fun h => hg' (glue_uniq hd hg h)]; simp
  · rw [glue_of_not hz]
    refine (by simp : ENNReal.ofReal (‖(0 : ℂ)‖ ^ 2) = 0).trans (ENNReal.tsum_eq_zero.2 fun g => ?_).symm
    rw [h0 _ fun h => hz ⟨g, h⟩]; simp

theorem size_le (hK : IsCompact K) {C : ℝ} (hb : ∀ z, ‖U z‖ ≤ C) (h0 : ∀ z, z ∉ K → U z = 0) : size U ≤ ENNReal.ofReal (C ^ 2) * volN M K := by
  rw [size]
  calc _ ≤ ∫⁻ z, K.indicator (fun _ => ENNReal.ofReal (C ^ 2)) z ∂volN M := by
        refine lintegral_mono fun z => ?_
        by_cases h : z ∈ K
        · rw [indicator_of_mem h]; exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)
        · rw [h0 z h]; simp
    _ = _ := by rw [lintegral_indicator hK.measurableSet, setLIntegral_const]

theorem exists_bound (hK : IsCompact K) (hU : Continuous U) (h0 : ∀ z, z ∉ K → U z = 0) : ∃ C, ∀ z, ‖U z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hU.continuousOn
  refine ⟨max C 0, fun z => ?_⟩
  by_cases h : z ∈ K
  · exact (hC z h).trans (le_max_left _ _)
  · rw [h0 z h, norm_zero]; exact le_max_right _ _

theorem size_lt_top (hK : IsCompact K) (hU : Continuous U) (h0 : ∀ z, z ∉ K → U z = 0) : size U < ⊤ := by
  obtain ⟨C, hC⟩ := exists_bound hK hU h0
  exact (size_le hK hC h0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

/-! ## 3. The state -/

section state

variable {K K' : Set (Fin (N + 1) → ℍ)} {U D : (Fin (N + 1) → ℍ) → ℂ}

theorem memLp_glue (hd : NoReturn K) (hK : IsCompact K) (hU : Continuous U) (h0 : ∀ z, z ∉ K → U z = 0) : MemLp (glue K U) 2 (muU N) := by
  refine ⟨(continuous_glue hd hK 0 hU h0).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  refine lt_of_le_of_lt (le_of_eq ?_) (size_lt_top hK hU h0)
  rw [← size_glue hd 0 hU h0]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; norm_num

open Classical in
/-- **The glued function as a state** (`0` if it is not square-integrable). -/
def gS (K : Set (Fin (N + 1) → ℍ)) (U : (Fin (N + 1) → ℍ) → ℂ) : HU N := if h : MemLp (glue K U) 2 (muU N) then h.toLp _ else 0

theorem gS_ae (hd : NoReturn K) (hK : IsCompact K) (hU : Continuous U) (h0 : ∀ z, z ∉ K → U z = 0) : (gS K U : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] glue K U := by
  rw [gS, dif_pos (memLp_glue hd hK hU h0)]; exact MemLp.coeFn_toLp _

theorem enorm_sq_HU (f : HU N) : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂muU N := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Nothing is counted twice and nothing is lost.** -/
theorem gS_size (hd : NoReturn K) (hK : IsCompact K) (hU : Continuous U) (h0 : ∀ z, z ∉ K → U z = 0) : ENNReal.ofReal (‖gS K U‖ ^ 2) = size U := by
  rw [enorm_sq_HU, ← size_glue hd 0 hU h0]
  exact lintegral_congr_ae ((gS_ae hd hK hU h0).mono fun z hz => by beta_reduce; rw [hz])

theorem gS_mono (hd : NoReturn K') (hK : K ⊆ K') (h0 : ∀ z, z ∉ K → U z = 0) : gS K U = gS K' U := by
  rw [gS, gS]; simp only [glue_mono hd hK h0]

theorem gS_add_smul (hd : NoReturn K) (hK : IsCompact K) (hU : Continuous U) (h0 : ∀ z, z ∉ K → U z = 0) (hD : Continuous D) (d0 : ∀ z, z ∉ K → D z = 0) (a : ℂ) :
    gS K (fun z => U z + a * D z) = gS K U + a • gS K D := by
  refine Lp.ext ?_
  filter_upwards [gS_ae hd hK hU h0, gS_ae hd hK hD d0, gS_ae hd hK (cont_comb hU hD a) (fun z hz => by rw [h0 z hz, d0 z hz]; simp : ∀ z, z ∉ K → U z + a * D z = 0),
    Lp.coeFn_add (gS K U) (a • gS K D), Lp.coeFn_smul a (gS K D)] with z a1 a2 a3 a4 a5
  rw [a3, a4, Pi.add_apply, a5, Pi.smul_apply, a1, a2, smul_eq_mul]
  exact glue_add_smul hd U D a z

/-- **The state moves with the derivative.** -/
theorem gS_deriv (hd : NoReturn K) (hK : IsCompact K) {F : ℝ → (Fin (N + 1) → ℍ) → ℂ} {t₀ : ℝ} (hF : ∀ t, Continuous (F t)) (h0 : ∀ᶠ t in 𝓝 t₀, ∀ z, z ∉ K → F t z = 0)
    (hD : Continuous D) (d0 : ∀ z, z ∉ K → D z = 0) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 t₀, ∀ z, ‖F t z - F t₀ z - ((t - t₀ : ℝ) : ℂ) * D z‖ ≤ ε * |t - t₀|) :
    HasDerivAt (fun t => gS K (F t)) (gS K D) t₀ := by
  have h00 : ∀ z, z ∉ K → F t₀ z = 0 := h0.self_of_nhds
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set m : ℝ := (volN (N + 1) K).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmt : volN (N + 1) K = ENNReal.ofReal m := (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
  filter_upwards [h (ε / (√m + 1)) (by positivity), h0] with t ht h1
  have e : gS K (F t) - gS K (F t₀) - (t - t₀) • gS K D = gS K (fun z => F t z + (-1) * (F t₀ z + ((t - t₀ : ℝ) : ℂ) * D z)) := by
    rw [gS_add_smul hd hK (hF t) h1 (cont_comb (hF t₀) hD _) (fun z hz => by rw [h00 z hz, d0 z hz]; simp) (-1), gS_add_smul hd hK (hF t₀) h00 hD d0]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_add, neg_one_smul, neg_one_smul]
    abel
  rw [e]
  have hb : ∀ z, ‖F t z + (-1) * (F t₀ z + ((t - t₀ : ℝ) : ℂ) * D z)‖ ≤ ε / (√m + 1) * |t - t₀| := fun z => by
    refine le_trans (le_of_eq ?_) (ht z); congr 1; ring
  have z0 : ∀ z, z ∉ K → F t z + (-1) * (F t₀ z + ((t - t₀ : ℝ) : ℂ) * D z) = 0 := fun z hz => by rw [h1 z hz, h00 z hz, d0 z hz]; simp
  have s1 := gS_size hd hK (cont_comb (hF t) (cont_comb (hF t₀) hD _) (-1)) z0
  have s2 := size_le hK hb z0
  rw [← s1, hmt, ← ENNReal.ofReal_mul (sq_nonneg _)] at s2
  have s3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 s2
  have s4 : (ε / (√m + 1) * |t - t₀|) ^ 2 * m ≤ (ε * ‖t - t₀‖) ^ 2 := by
    have h5 : √m / (√m + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h6 : (ε / (√m + 1) * |t - t₀|) ^ 2 * m = (√m / (√m + 1)) ^ 2 * (ε * |t - t₀|) ^ 2 := by
      nth_rw 2 [← Real.sq_sqrt hm0]; field_simp
    rw [h6, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) h5)
  exact le_of_sq_le_sq (s3.trans s4) (by positivity)

/-! ## 4. The Hamiltonian -/

theorem hamH_off (hK : IsCompact K) (hU : C2N U) (h0 : ∀ z, z ∉ K → U z = 0) (ε : ℝ) {z : Fin (N + 1) → ℍ} (hz : z ∉ K) : hamH ε U z = 0 := by
  have h1 := hamH_congr hU (c2_zero (M := N + 1)) hK.isClosed.isOpen_compl (fun w hw => h0 w hw) ε hz
  rw [h1]
  have h2 := lapH_const_mul (c2_zero (M := N + 1)) 0
  have h3 : ∀ i, lapH i (fun _ : Fin (N + 1) → ℍ => (0 : ℂ)) z = 0 := fun i => by simpa using h2 i z
  simp [hamH, h3]

/-- **The differential expression passes through the gluing.** -/
theorem hamH_glue (hd : NoReturn K) (hK : IsCompact K) (hU : C2N U) (h0 : ∀ z, z ∉ K → U z = 0) (ε : ℝ) (z : Fin (N + 1) → ℍ) :
    hamH ε (glue K U) z = glue K (hamH ε U) z := by
  have hG : C2N (glue K U) := (isCoreU_glue hd hK h0 0 hU).smooth
  by_cases h : ∃ g : W, g • z ∈ K
  · obtain ⟨g, hg⟩ := h
    obtain ⟨S, hS, hSo, hzS⟩ := eventually_nhds_iff.1 (glue_near hd hK h0 0 hg)
    rw [glue_of_mem hd hg, hamH_congr hG ((hU.smul g).const_mul (chi g : ℂ)) hSo hS ε hzS]
    simp only [hamH, lapH_const_mul (hU.smul g), lapH_smul hU g]
    rw [← Finset.mul_sum, show coupling (g • z) = coupling z from coupling_smul g z]
    ring
  · obtain ⟨S, hS, hSo, hzS⟩ := eventually_nhds_iff.1 (glue_near_zero (U := U) hK 0 h)
    rw [glue_of_not h, hamH_congr hG (c2_zero (M := N + 1)) hSo hS ε hzS]
    have h2 := lapH_const_mul (c2_zero (M := N + 1)) 0
    have h3 : ∀ i, lapH i (fun _ : Fin (N + 1) → ℍ => (0 : ℂ)) z = 0 := fun i => by simpa using h2 i z
    simp [hamH, h3]

/-- The glued function in the core. -/
def gC (hd : NoReturn K) (hK : IsCompact K) (hU : C2N U) (h0 : ∀ z, z ∉ K → U z = 0) : CoreU (N + 1) := ⟨glue K U, isCoreU_glue hd hK h0 0 hU⟩

theorem stU_gC (hd : NoReturn K) (hK : IsCompact K) (hU : C2N U) (h0 : ∀ z, z ∉ K → U z = 0) : stU (gC hd hK hU h0) = gS K U :=
  Lp.ext ((stU_ae _).trans (gS_ae hd hK hU.c1.continuous h0).symm)

/-- **The Hamiltonian on the state.** -/
theorem gS_ham (hd : NoReturn K) (hK : IsCompact K) (hU : C2N U) (h0 : ∀ z, z ∉ K → U z = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ h : stU (gC hd hK hU h0) ∈ (hamU N ε).domain, hamU N ε ⟨stU (gC hd hK hU h0), h⟩ = gS K (hamH ε U) := by
  obtain ⟨h, e⟩ := hamU_core hε (gC hd hK hU h0)
  refine ⟨h, e.trans (Lp.ext ?_)⟩
  refine (hvU_ae ε _).trans (EventuallyEq.trans (Eventually.of_forall fun z => hamH_glue hd hK hU h0 ε z) ?_)
  exact (gS_ae hd hK (continuous_hamH hU ε) fun z hz => hamH_off hK hU h0 ε hz).symm

/-- The Hamiltonian is real on its domain. -/
theorem hamU_real {ε : ℝ} (x : (hamU N ε).domain) : (⟪(x : HU N), hamU N ε x⟫_ℂ).im = 0 := by
  have h := op_formalAdjoint (formU N ε) (le_refl (1 : QU N ε →L[ℂ] QU N ε)) x x
  have h' : ⟪hamU N ε x, (x : HU N)⟫_ℂ = ⟪(x : HU N), hamU N ε x⟫_ℂ := h
  rw [← inner_conj_symm] at h'
  exact Complex.conj_eq_iff_im.1 h'

end state

end RH.GravityLaw.UnfoldedLimit

#print axioms RH.GravityLaw.UnfoldedLimit.gS_size
#print axioms RH.GravityLaw.UnfoldedLimit.gS_deriv
#print axioms RH.GravityLaw.UnfoldedLimit.hamH_glue
#print axioms RH.GravityLaw.UnfoldedLimit.gS_ham
#print axioms RH.GravityLaw.UnfoldedLimit.hamU_real
