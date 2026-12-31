import Vendor.Whole.Dec30.EinsteinLimit.Residual
import Vendor.Whole.Dec30.EinsteinLimit.Track
import Vendor.Whole.Dec30.EinsteinLimit.Measure

/-!
# A packet as a state, and its derivative in the time

* `Data N`: the action, the amplitude, the momentum, the width and the centre of a packet; `pkF ħ χ u`: the packet as a function of the configuration, `pkS`: as a state.
* `uniform_deriv`: a `C¹` function of a parameter and of a point of a compact set is differentiable along a path of the parameter, uniformly in the point.
* **`hasDerivAt_pkS`**: the state moves with the derivative of `pk_time`.
* `core_pkF`, `ham_pkS`: inside the table the packet is in the core, and the Hamiltonian acts on it as a differential operator.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology ContDiff InnerProductSpace

variable {N : ℕ}

/-! ## 1. Differentiability along a path, uniformly on a compact set -/

theorem uniform_deriv {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : P × E → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
    {u : ℝ → P} {u' : P} {t₀ : ℝ} (hu : HasDerivAt u u' t₀) {K : Set E} (hK : IsCompact K) (h0 : ∀ᶠ t in 𝓝 t₀, ∀ ζ, ζ ∉ K → Ψ (u t, ζ) = 0) {D : E → ℂ}
    (hD : ∀ ζ, HasDerivAt (fun t => Ψ (u t, ζ)) (D ζ) t₀) : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 t₀, ∀ ζ, ‖Ψ (u t, ζ) - Ψ (u t₀, ζ) - ((t - t₀ : ℝ) : ℂ) * D ζ‖ ≤ ε * |t - t₀| := by
  intro ε hε
  have := FiniteDimensional.proper_real P
  set G : P × E → P →L[ℝ] ℂ := fun x => (fderiv ℝ Ψ x).comp (ContinuousLinearMap.inl ℝ P E) with hG
  have cG : Continuous G := (hΨ.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have dG : ∀ (v : P) (ζ : E), HasFDerivAt (fun v => Ψ (v, ζ)) (G (v, ζ)) v := fun v ζ =>
    ((hΨ.differentiable one_ne_zero) (v, ζ)).hasFDerivAt.comp v (hasFDerivAt_prodMk_left v ζ)
  have eD : ∀ ζ, D ζ = G (u t₀, ζ) u' := fun ζ => (hD ζ).unique ((dG (u t₀) ζ).comp_hasDerivAt t₀ hu)
  have hc : IsCompact (Metric.closedBall (u t₀) 1 ×ˢ K) := (isCompact_closedBall _ _).prod hK
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn cG.continuousOn
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  set ε' := ε / (2 * (‖u'‖ + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 (hc.uniformContinuousOn_of_continuous cG.continuousOn) ε' hε'0
  have h1 := (hasDerivAt_iff_isLittleO.1 hu).def (c := min 1 (ε / (2 * (max C 0 + 1)))) (by positivity)
  have h2 : ∀ᶠ t in 𝓝 t₀, u t ∈ Metric.ball (u t₀) (min δ 1) := hu.continuousAt.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [h0, h1, h2] with t a1 a2 a3 ζ
  by_cases hζ : ζ ∈ K
  swap
  · have : D ζ = 0 := by
      refine (hD ζ).unique ((hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq ?_)
      filter_upwards [h0] with s hs using hs ζ hζ
    rw [a1 ζ hζ, h0.self_of_nhds ζ hζ, this]; simp; positivity
  have a4 : ‖u t - u t₀‖ < min δ 1 := by rw [← dist_eq_norm]; exact a3
  have b1 : ‖u t - u t₀‖ ≤ (‖u'‖ + 1) * |t - t₀| := by
    have e : u t - u t₀ = (u t - u t₀ - (t - t₀) • u') + (t - t₀) • u' := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := a2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    rw [Real.norm_eq_abs] at this
    linarith
  have b2 : ‖Ψ (u t, ζ) - Ψ (u t₀, ζ) - G (u t₀, ζ) (u t - u t₀)‖ ≤ ε' * ‖u t - u t₀‖ := by
    have hs : Convex ℝ (Metric.ball (u t₀) (min δ 1)) := convex_ball _ _
    refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun v => Ψ (v, ζ)) (fun v _ => (dG v ζ).hasFDerivWithinAt) (fun v hv => ?_)
      (Metric.mem_ball_self (by positivity)) a3
    have hv' : dist v (u t₀) < min δ 1 := hv
    have := hδ' (v, ζ) ⟨Metric.mem_closedBall.2 (hv'.le.trans (min_le_right _ _)), hζ⟩ (u t₀, ζ) ⟨Metric.mem_closedBall_self zero_le_one, hζ⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hv'.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  have b3 : ‖G (u t₀, ζ) (u t - u t₀ - (t - t₀) • u')‖ ≤ max C 0 * (ε / (2 * (max C 0 + 1)) * |t - t₀|) := by
    refine ((G (u t₀, ζ)).le_opNorm _).trans (mul_le_mul ((hC _ ⟨Metric.mem_closedBall_self zero_le_one, hζ⟩).trans (le_max_left _ _)) ?_ (norm_nonneg _) hC0)
    exact a2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have e1 : Ψ (u t, ζ) - Ψ (u t₀, ζ) - ((t - t₀ : ℝ) : ℂ) * D ζ = (Ψ (u t, ζ) - Ψ (u t₀, ζ) - G (u t₀, ζ) (u t - u t₀)) + G (u t₀, ζ) (u t - u t₀ - (t - t₀) • u') := by
    rw [eD, map_sub (G (u t₀, ζ)) (u t - u t₀), map_smul, Complex.real_smul]; ring
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add (b2.trans (mul_le_mul_of_nonneg_left b1 hε'0.le)) b3).trans ?_)
  have c1 : ε' * ((‖u'‖ + 1) * |t - t₀|) = ε / 2 * |t - t₀| := by rw [hε']; field_simp
  have c2 : max C 0 * (ε / (2 * (max C 0 + 1)) * |t - t₀|) ≤ ε / 2 * |t - t₀| := by
    have : max C 0 / (max C 0 + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc _ = max C 0 / (max C 0 + 1) * (ε / 2 * |t - t₀|) := by field_simp
      _ ≤ 1 * (ε / 2 * |t - t₀|) := by gcongr
      _ = _ := one_mul _
  rw [c1]; linarith

/-! ## 2. The packet -/

/-- The data of a packet: action, amplitude, momentum, width, centre. -/
abbrev Data (N : ℕ) : Type := ℂ × ℂ × (Fin N × Bool → ℝ) × (Fin N × Bool → Fin N × Bool → ℂ) × (Fin N → ℂ)

variable (ħ : ℝ) {χ : (Fin N → ℂ) → ℝ} {r B : ℝ}

/-- The packet as a function of the configuration. -/
def pkF (χ : (Fin N → ℂ) → ℝ) (u : Data N) (ζ : Fin N → ℂ) : ℂ := pk ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 χ (ζ - u.2.2.2.2)

theorem contDiff_pkF_joint (hχ : ContDiff ℝ 2 χ) : ContDiff ℝ 1 fun x : Data N × (Fin N → ℂ) => pkF ħ χ x.1 x.2 := by
  have hξ : ContDiff ℝ 1 fun x : Data N × (Fin N → ℂ) => x.2 - x.1.2.2.2.2 := contDiff_snd.sub contDiff_fst.snd.snd.snd.snd
  have hX : ∀ j : Fin N × Bool, ContDiff ℝ 1 fun x : Data N × (Fin N → ℂ) => ((crd j (x.2 - x.1.2.2.2.2) : ℝ) : ℂ) := fun j => (contDiff_crd j).comp hξ
  have hp : ∀ j : Fin N × Bool, ContDiff ℝ 1 fun x : Data N × (Fin N → ℂ) => ((x.1.2.2.1 j : ℝ) : ℂ) := fun j =>
    Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ j).comp contDiff_fst.snd.snd.fst)
  have hM : ∀ j k : Fin N × Bool, ContDiff ℝ 1 fun x : Data N × (Fin N → ℂ) => x.1.2.2.2.1 j k := fun j k =>
    (contDiff_apply_apply ℝ ℂ j k).comp contDiff_fst.snd.snd.snd.fst
  unfold pkF pk phs
  refine (Complex.ofRealCLM.contDiff.comp ((hχ.of_le (by norm_num)).comp hξ)).mul (Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.add (ContDiff.div_const (ContDiff.add
    (contDiff_fst.fst.add ?_) (contDiff_const.mul ?_)) _) contDiff_fst.snd.fst)))
  · exact ContDiff.sum fun j _ => (hp j).mul (hX j)
  · exact ContDiff.sum fun j _ => ContDiff.sum fun k _ => ((hX j).mul (hM j k)).mul (hX k)

theorem contDiff_pkF (hχ : ContDiff ℝ 2 χ) (u : Data N) : ContDiff ℝ 2 (pkF ħ χ u) := (contDiff_pk ħ _ _ _ _ hχ).comp (contDiff_id.sub contDiff_const)

theorem pkF_zero (hχ : Cut r B χ) (u : Data N) {ζ : Fin N → ℂ} (h : ζ ∉ Metric.closedBall u.2.2.2.2 r) : pkF ħ χ u ζ = 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
  rw [pkF, pk, hχ.zero _ h.le]; simp

theorem tsupport_pkF (hχ : Cut r B χ) (u : Data N) : tsupport (pkF ħ χ u) ⊆ Metric.closedBall u.2.2.2.2 r :=
  closure_minimal (fun ζ hζ => by by_contra h; exact hζ (pkF_zero ħ hχ u h)) Metric.isClosed_closedBall

theorem compact_pkF (hχ : Cut r B χ) (u : Data N) : HasCompactSupport (pkF ħ χ u) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_pkF ħ hχ u)

/-- A continuous function with compact support is square-integrable on the tables. -/
theorem memLp_cz {F : (Fin N → ℂ) → ℂ} (hF : Continuous F) (hc : HasCompactSupport F) : MemLp (fun z => F (cz z)) 2 (muN N) := by
  obtain ⟨C, hC⟩ := hF.bounded_above_of_compact_support hc
  exact MemLp.of_bound (hF.comp continuous_cz).aestronglyMeasurable C (ae_of_all _ fun z => hC _)

theorem memLp_pkF (hχ : Cut r B χ) (u : Data N) : MemLp (fun z => pkF ħ χ u (cz z)) 2 (muN N) := memLp_cz (contDiff_pkF ħ hχ.smooth u).continuous (compact_pkF ħ hχ u)

/-- **The packet as a state.** -/
def pkS (hχ : Cut r B χ) (u : Data N) : HN N := (memLp_pkF ħ hχ u).toLp _

theorem core_pkF (hχ : Cut r B χ) (u : Data N) (hu : Metric.closedBall u.2.2.2.2 r ⊆ tc N) : IsCore (pkF ħ χ u) :=
  isCore_of_compact (contDiff_pkF ħ hχ.smooth u) (compact_pkF ħ hχ u) ((tsupport_pkF ħ hχ u).trans hu)

theorem pkS_eq (hχ : Cut r B χ) (u : Data N) (hu : Metric.closedBall u.2.2.2.2 r ⊆ tc N) : pkS ħ hχ u = cv none (⟨pkF ħ χ u, core_pkF ħ hχ u hu⟩ : Core N) := rfl

/-- **The state moves with the derivative of the packet.** -/
theorem hasDerivAt_pkS (hχ : Cut r B χ) {u : ℝ → Data N} {u' : Data N} {t₀ : ℝ} (hu : HasDerivAt u u' t₀) {D : (Fin N → ℂ) → ℂ}
    (hD : ∀ ζ, HasDerivAt (fun t => pkF ħ χ (u t) ζ) (D ζ) t₀) (hm : MemLp (fun z => D (cz z)) 2 (muN N)) :
    HasDerivAt (fun t => pkS ħ hχ (u t)) (hm.toLp _) t₀ := by
  refine hasDerivAt_toLp (fun t => memLp_pkF ħ hχ (u t)) hm ?_
  have h0 : ∀ᶠ t in 𝓝 t₀, ∀ ζ, ζ ∉ Metric.closedBall (u t₀).2.2.2.2 (r + 1) → pkF ħ χ (u t) ζ = 0 := by
    have hc : ContinuousAt (fun t => (u t).2.2.2.2) t₀ := (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt.comp hu.continuousAt
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ one_pos)] with t ht ζ hζ
    refine pkF_zero ħ hχ (u t) fun h => hζ ?_
    rw [Metric.mem_closedBall] at h ⊢
    have ht : dist (u t).2.2.2.2 (u t₀).2.2.2.2 < 1 := ht
    linarith [dist_triangle ζ (u t).2.2.2.2 (u t₀).2.2.2.2]
  intro ε hε
  filter_upwards [uniform_deriv (contDiff_pkF_joint ħ hχ.smooth) hu (isCompact_closedBall _ _) h0 hD ε hε] with t ht z using ht (cz z)

/-- The Hamiltonian on a packet inside the table. -/
theorem ham_pkS {κ : Type*} (T : WaveSystem κ) (hχ : Cut r B χ) (u : Data N) (hu : Metric.closedBall u.2.2.2.2 r ⊆ tc N) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ hd : cv none (⟨pkF ħ χ u, core_pkF ħ hχ u hu⟩ : Core N) ∈ (ham T N hε).domain,
      (ham T N hε ⟨_, hd⟩ : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ i, lapAt i (pkF ħ χ u) z + ε * (coupling z * pkF ħ χ u (cz z)) :=
  ham_core T N hε ⟨pkF ħ χ u, core_pkF ħ hχ u hu⟩

/-- The Hamiltonian is real on its domain. -/
theorem ham_real {κ : Type*} (T : WaveSystem κ) {ε : ℝ} (hε : 0 ≤ ε) (x : (ham T N hε).domain) : (⟪(x : HN N), ham T N hε x⟫_ℂ).im = 0 := by
  have h := op_formalAdjoint (formE T N) (one_le_formM N hε) x x
  have h' : ⟪ham T N hε x, (x : HN N)⟫_ℂ = ⟪(x : HN N), ham T N hε x⟫_ℂ := h
  rw [← inner_conj_symm] at h'
  exact Complex.conj_eq_iff_im.1 h'

/-- **The derivative of the packet in the time exists and is a state.** -/
theorem exists_deriv_pkF (hχ : Cut r B χ) {u : ℝ → Data N} {u' : Data N} {t₀ : ℝ} (hu : HasDerivAt u u' t₀) :
    ∃ D : (Fin N → ℂ) → ℂ, (∀ ζ, HasDerivAt (fun t => pkF ħ χ (u t) ζ) (D ζ) t₀) ∧ MemLp (fun z => D (cz z)) 2 (muN N) := by
  have hΨ := contDiff_pkF_joint (N := N) ħ hχ.smooth
  set D : (Fin N → ℂ) → ℂ := fun ζ => fderiv ℝ (fun x : Data N × (Fin N → ℂ) => pkF ħ χ x.1 x.2) (u t₀, ζ) (u', 0) with hD
  refine ⟨D, fun ζ => ?_, memLp_cz (F := D) ?_ ?_⟩
  · exact ((hΨ.differentiable one_ne_zero) (u t₀, ζ)).hasFDerivAt.comp_hasDerivAt t₀ (hu.prodMk (hasDerivAt_const t₀ ζ))
  · exact ((hΨ.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  · refine HasCompactSupport.intro (isCompact_closedBall (u t₀).2.2.2.2 r) fun ζ hζ => ?_
    have h1 : (fun x : Data N × (Fin N → ℂ) => pkF ħ χ x.1 x.2) =ᶠ[𝓝 (u t₀, ζ)] fun _ => 0 := by
      have hc : Continuous fun x : Data N × (Fin N → ℂ) => dist x.2 x.1.2.2.2.2 := by fun_prop
      have hm : r < dist ζ (u t₀).2.2.2.2 := by rw [Metric.mem_closedBall, not_le] at hζ; exact hζ
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (show r < dist (u t₀, ζ).2 (u t₀, ζ).1.2.2.2.2 from hm)] with x hx
      refine pkF_zero ħ hχ x.1 ?_
      rw [Metric.mem_closedBall, not_le]; exact hx
    rw [hD]; simp only; rw [h1.fderiv_eq]; simp

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.hasDerivAt_pkS
#print axioms RH.GravityLaw.EinsteinLimit.exists_deriv_pkF
