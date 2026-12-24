import Vendor.Whole.Dec24.GravityLaw.ManyPoints.HeckeState

/-!
# Which operators on the state space commute with the coupled Hamiltonian

`Commutes T N hε S`: the bounded operator `S` maps the domain of the Hamiltonian of `N` points at coupling `ε` to itself
and commutes with it there.

* `commutes_iff_res`: this is commutation with the resolvent.
* `diagW_commutes`: the diagonal action of the reflection group `W` commutes with the Hamiltonian at every coupling.
* `heckeOne_commutes_zero`: at zero coupling every Hecke operator at every point commutes with the Hamiltonian;
  `heckeOne_commutes_one`: with one point of space it does so at every coupling.
* `not_commutes_of_local`: an operator that near some configuration is a composition with hyperbolic isometries which
  change the coupling does not commute with the Hamiltonian at any positive coupling.
* `heckeOne_not_commutes`, `heckeAll_not_commutes`: for two or more points, every prime `p` and every positive coupling,
  neither `T_p` at one point nor the diagonal `T_p` commutes with the coupled Hamiltonian on the state space.

On the proof path: the Hecke symmetry of the billiard is a symmetry of each point of space at the singularity, where the
coupling vanishes, and is broken by the coupling of neighbouring points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.HeckeTau

open scoped Topology ENNReal NNReal ComplexConjugate InnerProductSpace

variable {N : ℕ}

/-! ## 1. Commutation with the Hamiltonian -/

section comm

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)

/-- `S` maps the domain of the Hamiltonian to itself and commutes with the Hamiltonian there. -/
def Commutes (S : HN N →L[ℂ] HN N) : Prop :=
  ∀ x : (ham T N hε).domain, ∃ h : S x ∈ (ham T N hε).domain, ham T N hε ⟨S x, h⟩ = S (ham T N hε x)

/-- **Commuting with the Hamiltonian is commuting with its resolvent.** -/
theorem commutes_iff_res (S : HN N →L[ℂ] HN N) :
    Commutes T N hε S ↔ ∀ f, S (res (formE T N) (formM N ε) f) = res (formE T N) (formM N ε) (S f) := by
  have hr : ∀ f (h : res (formE T N) (formM N ε) f ∈ (ham T N hε).domain),
      ham T N hε ⟨_, h⟩ = f - res (formE T N) (formM N ε) f := fun f h => op_res _ (one_le_formM N hε) f h
  constructor
  · intro h f
    obtain ⟨⟨g, hg⟩, h2⟩ := h ⟨res (formE T N) (formM N ε) f, ⟨f, rfl⟩⟩
    have hg' : res (formE T N) (formM N ε) g = S (res (formE T N) (formM N ε) f) := hg
    have h3 := hr g ⟨g, rfl⟩
    simp only [hg'] at h3
    have h4 : g - S (res (formE T N) (formM N ε) f) = S (f - res (formE T N) (formM N ε) f) :=
      h3.symm.trans (h2.trans (congrArg S (hr f ⟨f, rfl⟩)))
    rw [map_sub, sub_left_inj] at h4
    rw [← hg', h4]
  · rintro h ⟨_, f, rfl⟩
    have e : S (res (formE T N) (formM N ε) f) = res (formE T N) (formM N ε) (S f) := h f
    have h3 := hr (S f) ⟨S f, rfl⟩
    simp only [← e] at h3
    refine ⟨⟨S f, e.symm⟩, h3.trans ?_⟩
    refine Eq.trans ?_ (congrArg S (hr f ⟨f, rfl⟩)).symm
    rw [map_sub]

/-- An operator with the products of waves as eigenvectors commutes with the uncoupled Hamiltonian. -/
theorem commutes_zero_of_eigen (S : HN N →L[ℂ] HN N) (t : (Fin N → κ) → ℂ)
    (h : ∀ J, S (T.waveBasis N J) = t J • T.waveBasis N J) : Commutes T N le_rfl S := by
  rw [commutes_iff_res]
  have hR : ∀ J, res (formE T N) (formM N 0) (T.waveBasis N J) = (1 + (T.evN J : ℝ) : ℂ)⁻¹ • T.waveBasis N J := by
    intro J
    have hne : (1 + (T.evN J : ℝ) : ℂ) ≠ 0 := by
      have : 0 ≤ T.evN J := Finset.sum_nonneg fun i _ => (T.ev_pos _).le
      have h1 : (1 + T.evN J : ℝ) ≠ 0 := by positivity
      exact_mod_cast h1
    have h1 : res (formE T N) (formM N 0) (T.waveBasis N J) =
        (formE T N).emb ((1 + (T.evN J : ℝ) : ℂ)⁻¹ • toQ (T.waveC J)) := by
      rw [res_eq_iff _ (one_le_formM N le_rfl)]
      intro v
      have h2 : ⟪v, (1 + (T.evN J : ℝ) : ℂ)⁻¹ • toQ (T.waveC J)⟫_ℂ = ⟪embN N v, T.waveBasis N J⟫_ℂ :=
        (inner_smul_right v (toQ (T.waveC J)) _).trans (by rw [T.weak_eigen, inv_mul_cancel_left₀ hne])
      rw [inner_pert, h2, Complex.ofReal_zero, zero_mul, add_zero]
      rfl
    rw [h1, map_smul]
    congr 1
    exact T.embN_waveC J
  intro f
  have hd : Dense (Submodule.span ℂ (range (T.waveBasis N)) : Set (HN N)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact (T.waveBasis N).dense_span
  have := ContinuousLinearMap.ext_on (f := S ∘L res (formE T N) (formM N 0))
    (g := res (formE T N) (formM N 0) ∘L S) hd (by
    rintro _ ⟨J, rfl⟩
    show S (res (formE T N) (formM N 0) (T.waveBasis N J)) = res (formE T N) (formM N 0) (S (T.waveBasis N J))
    rw [hR, h, map_smul, map_smul, h, hR, smul_comm])
  exact congrArg (fun A : HN N →L[ℂ] HN N => A f) this

/-- **The diagonal action of `W` commutes with the coupled Hamiltonian on the state space**, at every coupling: an element
`g` acting on all the points of the extension of a state gives an operator on states, which commutes with the Hamiltonian.
By `extN_diag` it is multiplication by `χ(g)^N`. -/
theorem diagW_commutes (g : W) : ∃ S : HN N →L[ℂ] HN N,
    (∀ F : HN N, (S F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => extN F fun k => g • z k) ∧ Commutes T N hε S := by
  refine ⟨((chi g : ℂ) ^ N) • ContinuousLinearMap.id ℂ (HN N), fun F => ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul ((chi g : ℂ) ^ N) F, ae_mem_tile N] with z h1 h2
    rw [extN_diag, extN_tile _ h2]
    exact h1
  · rw [commutes_iff_res]
    exact fun f => (map_smul (res (formE T N) (formM N ε)) ((chi g : ℂ) ^ N) f).symm

variable (p : ℕ) [hp : Fact p.Prime]

/-- **At zero coupling every Hecke operator at every point is a symmetry.** -/
theorem heckeOne_commutes_zero (i : Fin N) : Commutes T N le_rfl (heckeOne p i) :=
  commutes_zero_of_eigen T N _ (fun J => T.lam (J i) p) (heckeOne_waveBasis p T i)

/-- With one point the coupling vanishes. -/
theorem coupOp_one : coupOp 1 = 0 := by
  have h0 : ∀ z : Fin 1 → ℍ, coupling z = 0 := fun z => by
    rw [coupling]
    exact Finset.sum_eq_zero fun i _ => by rw [gap, Subsingleton.elim (finRotate 1 i) i, dist_self]; norm_num
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => ?_
  rw [inner_coupOp]
  simp [h0]

/-- **With one point of space every Hecke operator is a symmetry at every coupling.** -/
theorem heckeOne_commutes_one (i : Fin 1) : Commutes T 1 hε (heckeOne p i) := by
  have e : formM 1 ε = formM 1 0 := by simp only [formM, pert, coupOp_one, smul_zero]
  have h := (commutes_iff_res T 1 le_rfl _).1 (heckeOne_commutes_zero T 1 p i)
  rw [commutes_iff_res, e]
  exact h

end comm

/-! ## 2. The test -/

/-- The Laplacian at each point is symmetric on the core. -/
theorem lv_symm (i : Fin N) (F K : Core N) : ⟪lv i F, cv none K⟫_ℂ = ⟪cv none F, lv i K⟫_ℂ := by
  rw [← inner_conj_symm, green_core, green_core, map_add, inner_conj_symm, inner_conj_symm]

theorem isInducing_cz : Topology.IsInducing (cz : (Fin N → ℍ) → Fin N → ℂ) :=
  Topology.IsInducing.piMap fun _ : Fin N => isOpenEmbedding_coe.isInducing

/-- An open set of configurations that contains one in the open table has positive measure. -/
theorem muN_pos {A : Set (Fin N → ℍ)} (hA : IsOpen A) {z : Fin N → ℍ} (hz : z ∈ A) (ht : ∀ k, z k ∈ tile) :
    0 < muN N A := by
  obtain ⟨u, hu, hs⟩ := isOpen_pi_iff'.1 hA z hz
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Measure.pi_pi]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ => ?_)
  rw [Measure.restrict_apply (hu k).1.measurableSet]
  exact (((hu k).1.inter isOpen_tile).measure_pos volume ⟨z k, (hu k).2, ht k⟩).ne'

theorem IsSym.comp {α β : ℍ → ℍ} (hα : IsSym α) (hβ : IsSym β) : IsSym fun z => α (β z) where
  dist_eq z w := by rw [hα.dist_eq, hβ.dist_eq]
  lap_eq φ h z := (hβ.lap_eq (fun w => φ (α w)) (hα.c2 φ h) z).trans (hα.lap_eq φ h _)
  c2 φ h := hβ.c2 _ (hα.c2 φ h)

theorem isSym_id : IsSym fun z => z := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => h⟩

/-- The Laplacian at one point commutes with maps acting at each point. -/
theorem lapH_comp {β : Fin N → ℍ → ℍ} (hβ : ∀ k, IsSym (β k)) {G : (Fin N → ℍ) → ℂ} (hG : C2N G) (i : Fin N)
    (z : Fin N → ℍ) : lapH i (fun z => G fun k => β k (z k)) z = lapH i G fun k => β k (z k) := by
  have e : (fun w => G fun k => β k (Function.update z i w k)) =
      fun w => (fun u => G (Function.update (fun k => β k (z k)) i u)) (β i w) := by
    funext w
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [lapH, e]
  exact (hβ i).lap_eq _ (hG.slice _ i) (z i)

theorem C2N_cz {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 2 F (upN N)) : C2N fun z => F (cz z) := by
  refine hF.congr fun ζ hζ => ?_
  show F _ = F ζ
  congr 1
  funext k
  exact congrArg _ (ofComplex_apply_of_im_pos (hζ k)) |>.trans rfl

/-- **An operator that is locally a composition with isometries that change the coupling is not a symmetry.** `β_k` are
isometries of the half plane that commute with the Laplacian, `h_k` the same maps in the complex coordinate; near the
configuration `z₀` of the open table the operator `S` acts on states supported near `β z₀` as `c · (f ∘ β)`. If the
coupling at `β z₀` differs from the one at `z₀`, then `S` does not commute with the Hamiltonian at positive coupling. -/
theorem not_commutes_of_local {κ : Type*} (T : WaveSystem κ) {ε : ℝ} (hε : 0 < ε) {S : HN N →L[ℂ] HN N}
    {β : Fin N → ℍ → ℍ} (hβ : ∀ k, IsSym (β k)) (h : Fin N → ℂ ≃ₜ ℂ) (hh : ∀ k, ContDiff ℝ 2 (h k))
    (hβh : ∀ k (w : ℍ), h k w = β k w) {z₀ : Fin N → ℍ} (hz : ∀ k, z₀ k ∈ tile) (hz' : ∀ k, β k (z₀ k) ∈ tile)
    {c : ℂ} (hc : c ≠ 0) {U : Set (Fin N → ℍ)} (hU : U ∈ 𝓝 z₀) {O : Set (Fin N → ℂ)}
    (hO : O ∈ 𝓝 (cz fun k => β k (z₀ k)))
    (hS : ∀ (F : HN N) (f : (Fin N → ℍ) → ℂ), (F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] f → (∀ z, cz z ∉ O → f z = 0) →
      ∀ᵐ z ∂muN N, z ∈ U → S F z = c * f fun k => β k (z k))
    (hV : coupling (fun k => β k (z₀ k)) ≠ coupling z₀) : ¬ Commutes T N hε.le S := by
  intro hcomm
  let b : (Fin N → ℂ) ≃ₜ (Fin N → ℂ) := Homeomorph.piCongrRight h
  have hb : ∀ z : Fin N → ℍ, b (cz z) = cz fun k => β k (z k) := fun z => funext fun k => hβh k (z k)
  have hbs : ContDiff ℝ 2 b := contDiff_pi.2 fun k => (hh k).comp (contDiff_apply ℝ ℂ k)
  have hcV : Continuous (coupling : (Fin N → ℍ) → ℝ) :=
    continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2
  have hcβ : Continuous fun z : Fin N → ℍ => fun k => β k (z k) := by
    refine isInducing_cz.continuous_iff.2 ?_
    show Continuous fun z : Fin N → ℍ => cz fun k => β k (z k)
    simp only [← hb]
    exact b.continuous.comp continuous_cz
  let D : (Fin N → ℍ) → ℝ := fun z => coupling (fun k => β k (z k)) - coupling z
  have hD : Continuous D := (hcV.comp hcβ).sub hcV
  have hD0 : D z₀ ≠ 0 := sub_ne_zero.2 hV
  -- the neighbourhoods in complex coordinates
  have hN0 : U ∩ {z | 0 < D z₀ * D z} ∈ 𝓝 z₀ :=
    inter_mem hU ((isOpen_lt continuous_const (continuous_const.mul hD)).mem_nhds (by
      exact mul_self_pos.2 hD0))
  rw [isInducing_cz.nhds_eq_comap, mem_comap] at hN0
  obtain ⟨O1, hO1, hO1s⟩ := hN0
  have hO' : O ∩ b.symm ⁻¹' (O1 ∩ tc N) ∈ 𝓝 (cz fun k => β k (z₀ k)) := by
    refine inter_mem hO (b.symm.continuous.continuousAt.preimage_mem_nhds ?_)
    rw [← hb, b.symm_apply_apply]
    exact inter_mem hO1 (isOpen_tc.mem_nhds (cz_mem_tc.2 hz))
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := exists_bump hz' hO'
  let F : (Fin N → ℂ) → ℂ := fun ζ => (f ζ : ℂ)
  have hFs : tsupport F ⊆ tsupport f := by
    refine closure_mono fun ζ hζ => ?_
    intro h0
    exact hζ (by show ((f ζ : ℝ) : ℂ) = 0; rw [show f ζ = 0 from h0, Complex.ofReal_zero])
  have hF : ContDiff ℝ 2 F := Complex.ofRealCLM.contDiff.comp f3
  have hFc : HasCompactSupport F := IsCompact.of_isClosed_subset f2 (isClosed_tsupport _) hFs
  have hFt : tsupport F ⊆ tc N := fun ζ hζ => (f1 (hFs hζ)).2
  have hFO : ∀ z : Fin N → ℍ, cz z ∉ O → cz z ∉ tsupport F := fun z hz hc => hz (f1 (hFs hc)).1.1
  let G : (Fin N → ℂ) → ℂ := fun ζ => F (b ζ)
  have hG : ContDiff ℝ 2 G := hF.comp hbs
  have hGs : tsupport G = b ⁻¹' tsupport F := (b.preimage_closure (Function.support F)).symm
  have hGc : HasCompactSupport G := by
    show IsCompact (tsupport G)
    rw [hGs]
    exact b.isCompact_preimage.2 hFc
  have hGO : tsupport G ⊆ O1 ∩ tc N := fun ζ hζ => by
    rw [hGs] at hζ
    have := (f1 (hFs hζ)).1.2
    rwa [mem_preimage, b.symm_apply_apply] at this
  have hGt : tsupport G ⊆ tc N := fun ζ hζ => (hGO hζ).2
  have hGz : ∀ z : Fin N → ℍ, G (cz z) = F (cz fun k => β k (z k)) := fun z => by rw [← hb]
  have hlap : ∀ i (z : Fin N → ℍ), lapAt i G z = lapAt i F fun k => β k (z k) := fun i z => by
    rw [lapAt_eq_lapH, lapAt_eq_lapH, ← lapH_comp hβ (C2N_cz hF.contDiffOn)]
    simp only [hGz]
  let FC : Core N := ⟨F, isCore_of_compact hF hFc hFt⟩
  let GC : Core N := ⟨G, isCore_of_compact hG hGc hGt⟩
  obtain ⟨hx, hx1⟩ := ham_bump hF hFc hFt T hε.le
  obtain ⟨hy, hy1⟩ := ham_bump hG hGc hGt T hε.le
  obtain ⟨hSx, hSx1⟩ := hcomm ⟨cv none FC, hx⟩
  -- the vectors of the test
  let y : HN N := cv none GC
  have hyae : (y : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => G (cz z) := cv_ae none GC
  have mV : MemLp (fun z => ((coupling z : ℝ) : ℂ) * G (cz z)) 2 (muN N) := memLp_coupling_mul hG hGc hGt
  have mD : MemLp (fun z => ((D z : ℝ) : ℂ) * G (cz z)) 2 (muN N) :=
    memLp_of_compact ((Complex.continuous_ofReal.comp hD).mul (continuous_F (hG.of_le (by norm_num)).contDiffOn)) hGc
      (hGt.trans tc_subset) fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  let L : HN N := ∑ i, lv i GC
  have hLae : (L : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ i, lapAt i G z := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ z ∂muN N, ∀ i, (lv i GC : (Fin N → ℍ) → ℂ) z = lapAt i G z := ae_all_iff.2 fun i => lv_ae i GC
    filter_upwards [h1] with z hz
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hz i
  have hhy : ham T N hε.le ⟨y, hy⟩ = L + (ε : ℂ) • mV.toLp _ := by
    refine Lp.ext (hy1.trans ?_)
    filter_upwards [Lp.coeFn_add L ((ε : ℂ) • mV.toLp _), Lp.coeFn_smul (ε : ℂ) (mV.toLp _), mV.coeFn_toLp, hLae]
      with z a b c d
    rw [a, Pi.add_apply, b, Pi.smul_apply, c, d, smul_eq_mul]
  -- on the support of `G` the operator `S` is the composition
  have hU1 : ∀ z : Fin N → ℍ, z ∉ U → cz z ∉ tsupport G := fun z hz hc => hz (hO1s (hGO hc).1).1
  have hinner : ∀ (u v w : HN N), (∀ᵐ z ∂muN N, z ∉ U → u z = 0) → (∀ᵐ z ∂muN N, z ∈ U → v z = w z) →
      ⟪u, v⟫_ℂ = ⟪u, w⟫_ℂ := fun u v w h1 h2 => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with z a b
    by_cases hz : z ∈ U
    · rw [b hz]
    · rw [a hz, inner_zero_left, inner_zero_left]
  have hSx2 : ⟪ham T N hε.le ⟨y, hy⟩, S (cv none FC)⟫_ℂ = c * ⟪ham T N hε.le ⟨y, hy⟩, y⟫_ℂ := by
    rw [← inner_smul_right]
    refine hinner _ _ _ ?_ ?_
    · filter_upwards [hy1] with z a hz
      rw [a, image_eq_zero_of_notMem_tsupport (hU1 z hz)]
      simp [lapAt_zero_of_notMem hG.contDiffOn _ (hU1 z hz)]
    · filter_upwards [hS (cv none FC) (fun z => F (cz z)) (cv_ae none FC) (fun z hz =>
        image_eq_zero_of_notMem_tsupport (hFO z hz)), hyae, Lp.coeFn_smul c y] with z a b d hz
      rw [a hz, d, Pi.smul_apply, b, hGz, smul_eq_mul]
  have hSh : ⟪y, S (ham T N hε.le ⟨cv none FC, hx⟩)⟫_ℂ = c * ⟪y, L + (ε : ℂ) • (mV.toLp _ + mD.toLp _)⟫_ℂ := by
    rw [← inner_smul_right]
    refine hinner _ _ _ ?_ ?_
    · filter_upwards [hyae] with z a hz
      rw [a, image_eq_zero_of_notMem_tsupport (hU1 z hz)]
    · filter_upwards [hS _ _ hx1 (fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport (hFO z hz)]
          simp [lapAt_zero_of_notMem hF.contDiffOn _ (hFO z hz)]),
        Lp.coeFn_smul c (L + (ε : ℂ) • (mV.toLp _ + mD.toLp _)), Lp.coeFn_add L ((ε : ℂ) • (mV.toLp _ + mD.toLp _)),
        Lp.coeFn_smul (ε : ℂ) (mV.toLp _ + mD.toLp _), Lp.coeFn_add (mV.toLp _) (mD.toLp _), mV.coeFn_toLp,
        mD.coeFn_toLp, hLae] with z a b d e g h1 h2 h3 hz
      rw [a hz, b, Pi.smul_apply, d, Pi.add_apply, e, Pi.smul_apply, g, Pi.add_apply, h1, h2, h3]
      simp only [← hlap, ← hGz, smul_eq_mul, D]
      push_cast
      ring
  have hsym : ⟪ham T N hε.le ⟨y, hy⟩, S (cv none FC)⟫_ℂ = ⟪y, S (ham T N hε.le ⟨cv none FC, hx⟩)⟫_ℂ := by
    rw [← hSx1]
    exact op_formalAdjoint (formE T N) (one_le_formM N hε.le) ⟨y, hy⟩ ⟨S (cv none FC), hSx⟩
  have hLs : ⟪L, y⟫_ℂ = ⟪y, L⟫_ℂ := by
    rw [sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => lv_symm i GC GC
  have hVs : ⟪mV.toLp _, y⟫_ℂ = ⟪y, mV.toLp _⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mV.coeFn_toLp, hyae] with z a b
    rw [a, b, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hzero : ⟪y, mD.toLp _⟫_ℂ = 0 := by
    rw [hSx2, hSh] at hsym
    have h1 := mul_left_cancel₀ hc hsym
    rw [hhy, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_add_right, hLs, hVs,
      Complex.conj_ofReal] at h1
    have h2 : (ε : ℂ) * ⟪y, mD.toLp _⟫_ℂ = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hε.ne')
  -- the integrand has a sign
  let g : (Fin N → ℍ) → ℝ := fun z => D z₀ * D z * f (b (cz z)) ^ 2
  have hgc : Continuous g := ((continuous_const.mul hD).mul
    ((f3.continuous.comp (b.continuous.comp continuous_cz)).pow 2))
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    by_cases hz : cz z ∈ tsupport G
    · exact mul_nonneg (hO1s (hGO hz).1).2.le (sq_nonneg _)
    · have : f (b (cz z)) = 0 := by
        have h1 : G (cz z) = 0 := image_eq_zero_of_notMem_tsupport hz
        exact_mod_cast (show ((f (b (cz z)) : ℝ) : ℂ) = 0 from h1)
      simp only [g, this]
      norm_num
  have hgint : Integrable (fun z => ((g z : ℝ) : ℂ)) (muN N) ∧ ∫ z, ((g z : ℝ) : ℂ) ∂muN N = 0 := by
    have hGr : ∀ z : Fin N → ℍ, conj (G (cz z)) = G (cz z) := fun z => Complex.conj_ofReal _
    have e : ∀ z, ((g z : ℝ) : ℂ) = (D z₀ : ℂ) * (conj (G (cz z)) * (((D z : ℝ) : ℂ) * G (cz z))) := fun z => by
      rw [hGr]
      simp only [g, G, F]
      push_cast
      ring
    have i1 := (memLp_of_compact (continuous_F (hG.of_le (by norm_num)).contDiffOn) hGc (hGt.trans tc_subset)
      fun z hz => image_eq_zero_of_notMem_tsupport hz).star.integrable_mul mD
    simp only [e]
    refine ⟨i1.const_mul _, ?_⟩
    rw [integral_const_mul]
    have h1 : ∫ z, conj (G (cz z)) * (((D z : ℝ) : ℂ) * G (cz z)) ∂muN N = ⟪y, mD.toLp _⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [mD.coeFn_toLp, hyae] with z a b
      rw [a, b, RCLike.inner_apply]
      ring
    rw [h1, hzero, mul_zero]
  have hg1 : Integrable g (muN N) := by simpa using hgint.1.re
  have hg2 : ∫ z, g z ∂muN N = 0 := by
    have := hgint.2
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  have hg3 := (integral_eq_zero_iff_of_nonneg hg0 hg1).1 hg2
  have hpos : 0 < muN N {z | 0 < g z} := by
    refine muN_pos (isOpen_lt continuous_const hgc) (z := z₀) ?_ hz
    show 0 < D z₀ * D z₀ * f (b (cz z₀)) ^ 2
    rw [hb, f5]
    have := mul_self_pos.2 hD0
    positivity
  have h0 : muN N {z | 0 < g z} = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hg3)
    exact fun h => (ne_of_gt hz) h
  exact hpos.ne' h0

/-! ## 3. High points of the half plane -/

/-- The representative in the strip of a point above height `1`: a translate by an integer, or a translate of its mirror
image. -/
theorem exists_strip (w : ℍ) : ∃ (g : W) (n : ℤ), (g • w).im = w.im ∧ 0 ≤ (g • w).re ∧ (g • w).re ≤ 1 / 2 ∧
    ((g • w).re = w.re - n ∨ (g • w).re = n - w.re) := by
  obtain ⟨gn, -, hn⟩ := exists_W_SL (ModularGroup.T ^ (-⌊w.re⌋))
  have h1 : (gn • w).re = w.re - ⌊w.re⌋ ∧ (gn • w).im = w.im := by
    rw [hn, modular_T_zpow_smul, vadd_re, vadd_im]
    push_cast
    exact ⟨by ring, rfl⟩
  have h2 := Int.floor_le w.re
  have h3 := Int.lt_floor_add_one w.re
  by_cases h : w.re - ⌊w.re⌋ ≤ 1 / 2
  · exact ⟨gn, ⌊w.re⌋, h1.2, by rw [h1.1]; linarith, by rw [h1.1]; exact h, Or.inl h1.1⟩
  · obtain ⟨gJ, -, hJ⟩ := exists_W_J
    obtain ⟨gT, -, hT⟩ := exists_W_SL ModularGroup.T
    have e : ((gT * gJ * gn) • w).re = 1 - (w.re - ⌊w.re⌋) ∧ ((gT * gJ * gn) • w).im = w.im := by
      rw [mul_smul, mul_smul, hT, hJ, ← vadd_one_eq, vadd_re, vadd_im, J_re, J_im, h1.1, h1.2]
      exact ⟨by ring, rfl⟩
    push Not at h
    exact ⟨gT * gJ * gn, ⌊w.re⌋ + 1, e.2, by rw [e.1]; linarith, by rw [e.1]; linarith,
      Or.inr (by rw [e.1]; push_cast; ring)⟩

/-- The odd extension at a point above height `1` is `0` when the function vanishes at the points of the table at that
height whose abscissa is that of the point, up to sign and integers. -/
theorem ext_high' {f : ℍ → ℂ} {w : ℍ} (h1 : 1 < w.im)
    (hf : ∀ t ∈ tile, ∀ n : ℤ, t.im = w.im → (t.re = w.re - n ∨ t.re = n - w.re) → f t = 0) : ext f w = 0 := by
  obtain ⟨g, n, h2, h3, h4, hre⟩ := exists_strip w
  have h5 : ext f (g • w) = 0 := by
    have hn : 1 < (g • w).re ^ 2 + (g • w).im ^ 2 := by rw [h2]; nlinarith [sq_nonneg (g • w).re]
    by_cases hw : 0 < (g • w).re ∧ (g • w).re < 1 / 2
    · have hm : g • w ∈ tile := mem_tile_of hw.1 hw.2 (by rw [h2]; exact h1)
      rw [ext_of_mem_tile hm]
      exact hf _ hm n h2 hre
    · have hodd : RH.BilliardBound.Odd fun z : ℍ => (fun ζ : ℂ => ext f (ofComplex ζ)) z := fun a z => by
        simp only [ofComplex_apply]
        exact ext_odd f a z
      have h6 := odd_walls (ψ := fun ζ : ℂ => ext f (ofComplex ζ)) hodd (g • w).re (g • w).im h3 h4 (g • w).im_pos hn.le (by
        rcases h3.lt_or_eq with a | a
        · rcases h4.lt_or_eq with b | b
          · exact absurd ⟨a, b⟩ hw
          · exact Or.inr (Or.inl b)
        · exact Or.inl a.symm)
      rw [coe_xy] at h6
      simpa only [ofComplex_apply] using h6
  have h6 := ext_odd f g w
  rw [h5] at h6
  exact (mul_eq_zero.1 h6.symm).resolve_left fun h0 => by
    have := norm_chi g
    rw [h0, norm_zero] at this
    exact zero_ne_one this

/-- The odd extension at a point above height `1` is `0` when the function vanishes at that height. -/
theorem ext_high {f : ℍ → ℂ} {w : ℍ} (h1 : 1 < w.im) (hf : ∀ t ∈ tile, t.im = w.im → f t = 0) : ext f w = 0 :=
  ext_high' h1 fun t ht _ hi _ => hf t ht hi

/-- The extension in all the points is `0` when one point is above height `1` and the function vanishes whenever that
point has that height. -/
theorem extN_high {f : (Fin N → ℍ) → ℂ} {z : Fin N → ℍ} (i : Fin N) (h1 : 1 < (z i).im)
    (hf : ∀ v : Fin N → ℍ, (v i).im = (z i).im → f v = 0) : extN f z = 0 := by
  have e := extN_update f z i (z i)
  rw [Function.update_eq_self] at e
  rw [e]
  refine ext_high h1 fun t _ ht => ?_
  rw [hf _ (by rw [Function.update_self]; exact ht), mul_zero]

/-! ## 4. The two Hecke operators -/

section hecke

variable (p : ℕ) [hp : Fact p.Prime]

theorem rgen_im_up (w : ℍ) : (rgen p p w).im = p * w.im := by
  rw [rgen, if_pos rfl]
  have h := congrArg Complex.im (coe_up p w)
  simpa using h

theorem rgen_re_up (w : ℍ) : (rgen p p w).re = p * w.re := by
  rw [rgen, if_pos rfl]
  have h := congrArg Complex.re (coe_up p w)
  simpa using h

theorem rgen_im_down {k : ℕ} (hk : k < p) (w : ℍ) : (rgen p k w).im = w.im / p := by
  rw [rgen, if_neg hk.ne]
  have h := congrArg Complex.im (coe_down p k w)
  have e : ((w : ℂ) + (k : ℤ)) / (p : ℂ) = (((w.re + k) / p : ℝ) : ℂ) + ((w.im / p : ℝ) : ℂ) * Complex.I := by
    rw [← coe_xy w]; push_cast; ring
  rw [e] at h
  simpa using h

theorem isSym_rgen (k : ℕ) : IsSym (rgen p k) := by
  by_cases h : k = p
  · rw [show rgen p k = up p from funext fun z => by rw [rgen, if_pos h]]; exact isSym_up p
  · rw [show rgen p k = down p k from funext fun z => by rw [rgen, if_neg h]]; exact isSym_down p k

/-- The point `x + iy`. -/
def ptH (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, mem_upper hy⟩

theorem ptH_re (x : ℝ) {y : ℝ} (hy : 0 < y) : (ptH x hy).re = x := by simp [ptH, UpperHalfPlane.re]

theorem ptH_im (x : ℝ) {y : ℝ} (hy : 0 < y) : (ptH x hy).im = y := by simp [ptH, UpperHalfPlane.im]

theorem rot_ne (hN : 2 ≤ N) (i : Fin N) : finRotate N i ≠ i := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [finRotate_apply]
  intro h
  simp at h

/-- Multiplication by `p` as a homeomorphism of `ℂ`. -/
def mulP : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (p : ℂ) (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem mulP_apply (w : ℂ) : mulP p w = p * w := rfl

theorem two_le_p : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le

/-- **The Hecke operator at one point does not commute with the coupled Hamiltonian**, for two or more points of space,
every prime and every positive coupling. -/
theorem heckeOne_not_commutes {κ : Type*} (T : WaveSystem κ) (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    ¬ Commutes T N hε.le (heckeOne p i) := by
  classical
  have hp2 := two_le_p p
  have hp0 : (0 : ℝ) < p := by linarith
  let zP : ℍ := ptH (1 / (4 * p)) (show (0 : ℝ) < 2 * p by positivity)
  have hre : zP.re = 1 / (4 * p) := ptH_re _ _
  have him : zP.im = 2 * p := ptH_im _ _
  have hx1 : 1 / (4 * (p : ℝ)) < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hzP : zP ∈ tile := mem_tile_of (by rw [hre]; positivity) (by rw [hre]; exact hx1) (by rw [him]; linarith)
  have hure : (rgen p p zP).re = 1 / 4 := by rw [rgen_re_up, hre]; field_simp
  have huim : (rgen p p zP).im = 2 * p ^ 2 := by rw [rgen_im_up, him]; ring
  have huP : rgen p p zP ∈ tile := mem_tile_of (by rw [hure]; norm_num) (by rw [hure]; norm_num) (by rw [huim]; nlinarith)
  let β : Fin N → ℍ → ℍ := Function.update (fun _ => fun z => z) i (rgen p p)
  have hβi : β i = rgen p p := Function.update_self _ _ _
  have hβk : ∀ {k}, k ≠ i → β k = fun z => z := fun {k} hk => Function.update_of_ne hk _ _
  have hβz : ∀ z : Fin N → ℍ, (fun k => β k (z k)) = Function.update z i (rgen p p (z i)) := fun z => by
    funext k
    by_cases hk : k = i
    · subst hk; rw [hβi, Function.update_self]
    · rw [hβk hk, Function.update_of_ne hk]
  let h : Fin N → ℂ ≃ₜ ℂ := Function.update (fun _ => Homeomorph.refl ℂ) i (mulP p)
  have hc1 : Continuous fun z : Fin N → ℍ => (z i).im := continuous_im.comp (continuous_apply i)
  refine not_commutes_of_local T hε (β := β) (h := h) (z₀ := fun _ => zP) (c := 1)
    (U := {z | (∀ k, z k ∈ tile) ∧ rgen p p (z i) ∈ tile ∧ (p : ℝ) < (z i).im ∧ (z i).im < 4 * p})
    (O := {ζ | 4 < (ζ i).im}) ?_ ?_ ?_ (fun _ => hzP) ?_ one_ne_zero ?_ ?_ ?_ ?_
  · intro k
    by_cases hk : k = i
    · subst hk; rw [hβi]; exact isSym_rgen p p
    · rw [hβk hk]; exact isSym_id
  · intro k
    by_cases hk : k = i
    · subst hk
      simp only [h, Function.update_self]
      exact contDiff_const.mul contDiff_id
    · simp only [h, Function.update_of_ne hk]; exact contDiff_id
  · intro k w
    by_cases hk : k = i
    · subst hk
      simp only [h, Function.update_self, hβi, mulP_apply]
      rw [rgen, if_pos rfl]; exact (coe_up p w).symm
    · simp only [h, Function.update_of_ne hk, hβk hk]; rfl
  · intro k
    by_cases hk : k = i
    · subst hk; rw [hβi]; exact huP
    · rw [hβk hk]; exact hzP
  · have o1 : IsOpen {z : Fin N → ℍ | ∀ k, z k ∈ tile} := by
      have : {z : Fin N → ℍ | ∀ k, z k ∈ tile} = ⋂ k, (fun z => z k) ⁻¹' tile := by ext z; simp
      rw [this]; exact isOpen_iInter_of_finite fun k => isOpen_tile.preimage (continuous_apply k)
    have o2 : IsOpen {z : Fin N → ℍ | rgen p p (z i) ∈ tile} :=
      isOpen_tile.preimage ((continuous_rgen p (Finset.self_mem_range_succ p)).comp (continuous_apply i))
    refine (o1.inter (o2.inter ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)))).mem_nhds
      ⟨fun _ => hzP, huP, ?_, ?_⟩
    · show (p : ℝ) < zP.im
      rw [him]; linarith
    · show zP.im < 4 * p
      rw [him]; linarith
  · refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
    show 4 < (cz (fun k => β k zP) i).im
    show 4 < (β i zP : ℂ).im
    rw [hβi]
    show 4 < (rgen p p zP).im
    rw [huim]; nlinarith
  · intro F f hF hf
    filter_upwards [heckeOne_ae p i F hF] with z hz hzU
    obtain ⟨h1, h2, h3, h4⟩ := hzU
    rw [hz, hβz, heckeH, heckeOp_eq_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, one_mul]
    · refine extN_tile f fun k => ?_
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne hk]; exact h1 k
    · intro k hk
      have hk' := rgen_im_down p (Finset.mem_range.1 hk) (z i)
      refine extN_high i ?_ fun v hv => hf v ?_
      · rw [Function.update_self, hk', lt_div_iff₀ hp0]; linarith
      · rw [Function.update_self, hk'] at hv
        show ¬ 4 < (v i).im
        rw [hv, not_lt, div_le_iff₀ hp0]
        exact h4.le
  · have h0 : coupling (fun _ : Fin N => zP) = 0 := by simp [coupling, gap]
    rw [h0]
    refine ne_of_gt (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩)
    have h5 : β i zP ≠ β (finRotate N i) zP := by
      rw [hβi, hβk (rot_ne hN i)]
      intro e
      have := congrArg UpperHalfPlane.im e
      rw [huim, him] at this
      nlinarith
    have : 0 < dist (β i zP) (β (finRotate N i) zP) := dist_pos.2 h5
    simp only [gap]
    positivity

/-- The reflection `z ↦ 1 − z̄` as a homeomorphism of `ℂ`. -/
def reflC : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans (Homeomorph.subLeft (1 : ℂ))

theorem reflC_apply (w : ℂ) : reflC w = 1 - conj w := rfl

/-- `z ↦ 1 − z̄` as an element of `W` of sign `−1`. -/
theorem exists_W_refl : ∃ g : W, chi g = -1 ∧ ∀ z : ℍ, ((g • z : ℍ) : ℂ) = 1 - conj (z : ℂ) := by
  obtain ⟨gJ, hJ1, hJ2⟩ := exists_W_J
  obtain ⟨gT, hT1, hT2⟩ := exists_W_SL ModularGroup.T
  refine ⟨gT * gJ, by rw [chi_mul, hT1, hJ1]; norm_num, fun z => ?_⟩
  rw [mul_smul, hT2, hJ2, ← vadd_one_eq, coe_vadd, coe_J_smul]
  push_cast
  ring

/-- Two pairs of points at equal heights: the distance is governed by the difference of the abscissas over the height. -/
theorem dist_lt_of_height {a b a' b' : ℍ} (h1 : a.im = b.im) (h2 : a'.im = b'.im)
    (h : (a'.re - b'.re) ^ 2 * a.im ^ 2 < (a.re - b.re) ^ 2 * a'.im ^ 2) : dist a' b' < dist a b := by
  have k : ∀ u v : ℍ, u.im = v.im → Real.cosh (dist u v) = 1 + (u.re - v.re) ^ 2 / (2 * u.im ^ 2) := fun u v huv => by
    have hv := v.im_pos
    rw [cosh_dist', huv]
    field_simp
    ring
  have h3 : Real.cosh (dist a' b') < Real.cosh (dist a b) := by
    rw [k a' b' h2, k a b h1]
    have ha := a.im_pos
    have ha' := a'.im_pos
    have : (a'.re - b'.re) ^ 2 / (2 * a'.im ^ 2) < (a.re - b.re) ^ 2 / (2 * a.im ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  exact lt_of_pow_lt_pow_left₀ 1 dist_nonneg (by
    simpa using (Real.cosh_strictMonoOn.lt_iff_lt (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg)).1 h3)

/-- **The diagonal Hecke operator does not commute with the coupled Hamiltonian on the state space**, for two or more
points of space, every prime and every positive coupling. -/
theorem heckeAll_not_commutes {κ : Type*} (T : WaveSystem κ) (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ¬ Commutes T N hε.le (heckeAll (N := N) p) := by
  classical
  have hp2 := two_le_p p
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨g, hg1, hg2⟩ := exists_W_refl
  have gre : ∀ w : ℍ, (g • w).re = 1 - w.re := fun w => by
    have := congrArg Complex.re (hg2 w); simpa using this
  have gim : ∀ w : ℍ, (g • w).im = w.im := fun w => by
    have := congrArg Complex.im (hg2 w); simpa using this
  let i : Fin N := ⟨0, by omega⟩
  have hy : (0 : ℝ) < 2 * p := by positivity
  let zP : ℍ := ptH (3 / (4 * p)) hy
  let zQ : ℍ := ptH (1 / (8 * p)) hy
  have Pre : zP.re = 3 / (4 * p) := ptH_re _ _
  have Pim : zP.im = 2 * p := ptH_im _ _
  have Qre : zQ.re = 1 / (8 * p) := ptH_re _ _
  have Qim : zQ.im = 2 * p := ptH_im _ _
  have hzP : zP ∈ tile := mem_tile_of (by rw [Pre]; positivity)
    (by rw [Pre, div_lt_div_iff₀ (by positivity) two_pos]; linarith) (by rw [Pim]; linarith)
  have hzQ : zQ ∈ tile := mem_tile_of (by rw [Qre]; positivity)
    (by rw [Qre, div_lt_div_iff₀ (by positivity) two_pos]; linarith) (by rw [Qim]; linarith)
  let P' : ℍ := g • rgen p p zP
  let Q' : ℍ := rgen p p zQ
  have P're : P'.re = 1 / 4 := by rw [gre, rgen_re_up, Pre]; field_simp; norm_num
  have P'im : P'.im = 2 * p ^ 2 := by rw [gim, rgen_im_up, Pim]; ring
  have Q're : Q'.re = 1 / 8 := by rw [rgen_re_up, Qre]; field_simp
  have Q'im : Q'.im = 2 * p ^ 2 := by rw [rgen_im_up, Qim]; ring
  have hP' : P' ∈ tile := mem_tile_of (by rw [P're]; norm_num) (by rw [P're]; norm_num) (by rw [P'im]; nlinarith)
  have hQ' : Q' ∈ tile := mem_tile_of (by rw [Q're]; norm_num) (by rw [Q're]; norm_num) (by rw [Q'im]; nlinarith)
  let β : Fin N → ℍ → ℍ := Function.update (fun _ => rgen p p) i fun z => g • rgen p p z
  have hβi : β i = fun z => g • rgen p p z := Function.update_self _ _ _
  have hβk : ∀ {k}, k ≠ i → β k = rgen p p := fun {k} hk => Function.update_of_ne hk _ _
  let h : Fin N → ℂ ≃ₜ ℂ := Function.update (fun _ => mulP p) i ((mulP p).trans reflC)
  let z₀ : Fin N → ℍ := Function.update (fun _ => zQ) i zP
  have z0i : z₀ i = zP := Function.update_self _ _ _
  have z0k : ∀ {k}, k ≠ i → z₀ k = zQ := fun {k} hk => Function.update_of_ne hk _ _
  have hc1 : Continuous fun z : Fin N → ℍ => (z i).im := continuous_im.comp (continuous_apply i)
  have hcr := continuous_rgen p (Finset.self_mem_range_succ p)
  have hcβ : ∀ k, Continuous (β k) := fun k => by
    by_cases hk : k = i
    · subst hk; rw [hβi]; exact (continuous_const_smul g).comp hcr
    · rw [hβk hk]; exact hcr
  have ht0 : ∀ k, z₀ k ∈ tile := fun k => by
    by_cases hk : k = i
    · subst hk; rw [z0i]; exact hzP
    · rw [z0k hk]; exact hzQ
  have ht1 : ∀ k, β k (z₀ k) ∈ tile := fun k => by
    by_cases hk : k = i
    · subst hk; rw [z0i, hβi]; exact hP'
    · rw [z0k hk, hβk hk]; exact hQ'
  refine not_commutes_of_local T hε (β := β) (h := h) (z₀ := z₀) (c := -1)
    (U := {z | (∀ k, β k (z k) ∈ tile) ∧ (p : ℝ) < (z i).im ∧ (z i).im < 4 * p})
    (O := {ζ | 4 < (ζ i).im}) ?_ ?_ ?_ ht0 ht1 (neg_ne_zero.2 one_ne_zero) ?_ ?_ ?_ ?_
  · intro k
    by_cases hk : k = i
    · subst hk; rw [hβi]; exact (isSym_W g).comp (isSym_rgen p p)
    · rw [hβk hk]; exact isSym_rgen p p
  · intro k
    have hm : ContDiff ℝ 2 (mulP p) := contDiff_const.mul contDiff_id
    by_cases hk : k = i
    · subst hk
      simp only [h, Function.update_self]
      exact (contDiff_const.sub Complex.conjCLE.contDiff).comp hm
    · simp only [h, Function.update_of_ne hk]; exact hm
  · intro k w
    have hu : (rgen p p w : ℂ) = p * w := by rw [rgen, if_pos rfl]; exact coe_up p w
    by_cases hk : k = i
    · subst hk
      simp only [h, Function.update_self, hβi]
      rw [hg2, hu]; rfl
    · simp only [h, Function.update_of_ne hk, hβk hk]
      rw [hu]; rfl
  · have o1 : IsOpen {z : Fin N → ℍ | ∀ k, β k (z k) ∈ tile} := by
      have : {z : Fin N → ℍ | ∀ k, β k (z k) ∈ tile} = ⋂ k, (fun z => β k (z k)) ⁻¹' tile := by ext z; simp
      rw [this]
      exact isOpen_iInter_of_finite fun k => isOpen_tile.preimage ((hcβ k).comp (continuous_apply k))
    refine (o1.inter ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))).mem_nhds ⟨ht1, ?_, ?_⟩
    · show (p : ℝ) < (z₀ i).im
      rw [z0i, Pim]; linarith
    · show (z₀ i).im < 4 * p
      rw [z0i, Pim]; linarith
  · refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
    show 4 < (β i (z₀ i)).im
    rw [z0i, hβi]
    show 4 < P'.im
    rw [P'im]; nlinarith
  · intro F f hF hf
    filter_upwards [heckeAll_ae p F hF] with z hz hzU
    obtain ⟨h1, h3, h4⟩ := hzU
    rw [hz, heckeDiag_eq_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · have hfold : ∀ k, foldT (rgen p p (z k)) = β k (z k) := fun k => by
        have := h1 k
        by_cases hk : k = i
        · subst hk; rw [hβi] at this ⊢; exact foldT_of_mem this
        · rw [hβk hk] at this ⊢; exact foldT_tile this
      have hs : ∏ k, sgT (rgen p p (z k)) = -1 := by
        rw [Finset.prod_eq_single i]
        · have := h1 i
          rw [hβi] at this
          rw [sgT, ext_of_mem this, hg1]; norm_num
        · intro k _ hk
          have := h1 k
          rw [hβk hk] at this
          exact sgT_tile this
        · exact fun h => absurd (Finset.mem_univ i) h
      rw [extN, hs]
      simp only [hfold]
    · intro k hk
      have hk' := rgen_im_down p (Finset.mem_range.1 hk) (z i)
      refine extN_high i ?_ fun v hv => hf v ?_
      · rw [hk', lt_div_iff₀ hp0]; linarith
      · rw [hk'] at hv
        show ¬ 4 < (v i).im
        rw [hv, not_lt, div_le_iff₀ hp0]
        exact h4.le
  · have hlt : dist P' Q' < dist zP zQ := by
      refine dist_lt_of_height (by rw [Pim, Qim]) (by rw [P'im, Q'im]) ?_
      rw [P're, Q're, Pre, Qre, Pim, P'im]
      field_simp
      nlinarith [pow_pos hp0 2]
    have hstep : ∀ k, gap k (fun k => β k (z₀ k)) ≤ gap k z₀ := fun k => by
      simp only [gap]
      by_cases hk : k = i
      · subst hk
        rw [z0k (rot_ne hN _), z0i, hβi, hβk (rot_ne hN _)]
        exact hlt.le
      · by_cases hr : finRotate N k = i
        · rw [hr, z0k hk, z0i, hβi, hβk hk, dist_comm, dist_comm zQ]
          exact hlt.le
        · rw [z0k hk, z0k hr, hβk hk, hβk hr, dist_self, dist_self]
    refine ne_of_lt (Finset.sum_lt_sum (fun k _ => pow_le_pow_left₀ (gap_nonneg _ _) (hstep k) 2)
      ⟨i, Finset.mem_univ _, pow_lt_pow_left₀ ?_ (gap_nonneg _ _) two_ne_zero⟩)
    simp only [gap]
    rw [z0k (rot_ne hN _), z0i, hβi, hβk (rot_ne hN _)]
    exact hlt

end hecke

end RH.GravityLaw.ManyPoints
