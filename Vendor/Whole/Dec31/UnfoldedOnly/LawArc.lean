import Vendor.Whole.Dec31.UnfoldedOnly.Tested

/-!
# What the states follow obeys the two conservation laws, on an arc off the walls

Twenty-second file of the second half of Root II on the unfolded lattice.

* `exists_loc`: cut-offs round a path in the open table, with room for the motion.
* **`tested`**: unit states of bounded energy on `⌈ħ^(−1/49)⌉` points, whose smeared fields on an arc tend to those of a path in the open table: on a smaller arc the path obeys the two conservation laws, tested. First `ħ → 0`, then `ρ → 0` and `μ → ∞`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (dens₀ CutF Path cur dθ dt im_tileC coe_mem_tileC ptsN tendsto_ptsN ptsN_facts tendsto_riemann obsO exists_cutF)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

/-- A cut-off of the plane as a site function. -/
theorem siteF_of_cutF {χ : ℂ → ℝ} {U : Set ℂ} (h : CutF χ U) : SiteF χ {z : ℍ | (z : ℂ) ∈ tsupport χ} := by
  refine ⟨h.smooth, ?_, fun z hz => coe_mem_tileC.1 (h.inside hz), fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
  have e : UpperHalfPlane.coe '' {z : ℍ | (z : ℂ) ∈ tsupport χ} = tsupport χ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx; exact ⟨⟨x, (h.inside hx).2.2.2⟩, hx, rfl⟩
  rw [isEmbedding_coe.isInducing.isCompact_iff, e]; exact h.compact

/-- **Cut-offs round a path in the open table, with room for the motion.** -/
theorem exists_loc {L σ τ : ℝ} (hL : 0 < L) (hσ : σ < τ) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (α β : ℝ) {A₀ A₁ B₀ B₁ : ℝ} (hA : Arc L A₀ A₁ B₀ B₁) {h : Test L} (hh : ∀ x ∈ Icc 0 L, x ∉ Icc B₀ B₁ → h.1 x = 0) :
    ∃ (χ χ₂ : ℂ → ℝ) (K K₂ : Set ℍ) (U : Set ℂ) (s₀ C₀ ρ₁ : ℝ), Loc L σ τ w χ χ₂ K K₂ U α β s₀ C₀ ρ₁ A₀ A₁ B₀ B₁ h := by
  have hKc : IsCompact (w '' (Icc σ τ ×ˢ Icc 0 L)) := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hw.cont.mono (prod_mono_right (subset_univ _)))
  obtain ⟨ρ₁, hρ₁, hsub⟩ := hKc.exists_cthickening_subset_open EinsteinLimit.isOpen_tileC (by rintro _ ⟨r, hr, rfl⟩; exact hw.inside r.1 hr.1 r.2)
  obtain ⟨χ, U, hχ, hUK⟩ := exists_cutF hKc.cthickening hsub
  obtain ⟨χ₂, U₂, hχ₂, hU₂⟩ := exists_cutF hχ.compact.isCompact hχ.inside
  have s2 := siteF_of_cutF hχ₂
  obtain ⟨s₀, C₀, hs₀, hC₀, room⟩ := exists_room s2.cpt s2.sub α β
  refine ⟨χ, χ₂, _, _, U, s₀, C₀, ρ₁, hL, hσ, hw, ⟨siteF_of_cutF hχ, s2, fun z hz => ?_, fun z hz => hχ₂.one _ (hU₂ hz), hχ₂.nonneg, hχ₂.le_one, room, hs₀, hC₀⟩, hχ, hρ₁, fun t ht θ z hz => ?_, hA, hh⟩
  · refine subset_tsupport χ₂ ?_
    rw [Function.mem_support, hχ₂.one _ (hU₂ hz)]; exact one_ne_zero
  · obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Ico (0 : ℝ) L, w (t, θ) = w (t, y) := by
      have hp : Function.Periodic (fun θ => w (t, θ)) L := fun θ => hw.periodic t ht θ
      exact hp.exists_mem_Ico₀ hL θ
    refine hUK (Metric.mem_cthickening_of_dist_le z (w (t, y)) ρ₁ _ ⟨(t, y), ⟨ht, Ico_subset_Icc_self hy⟩, rfl⟩ ?_)
    rw [dist_eq_norm, ← hy']; exact hz

set_option maxHeartbeats 1600000 in
/-- **What unit states of bounded energy follow on an arc off the walls obeys the two conservation laws there, tested.** -/
theorem tested {L σ τ a' b' : ℝ} (hL : 0 < L) (hσ : σ < τ) (ha' : a' < σ) (hb' : τ < b') {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n))
    {wH : ℝ × ℝ → ℍ} (hw : Path L σ τ fun r => (wH r : ℂ)) {Z₀ A₀ A₁ B₀ B₁ Z₁ : ℝ} (hA : Arc L A₀ A₁ B₀ B₁) (hZ₀ : 0 ≤ Z₀) (hZA : Z₀ < A₀) (hAZ : A₁ < Z₁) (hZ₁ : Z₁ ≤ L) {x : ∀ ħ, HU (ptsN ħ)} (hx : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc a' b', ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ t) q ≤ E)
    (hf : ∀ t ∈ Icc σ τ, ∀ (v : ℕ) (h : Test L), (∀ y ∈ Icc 0 L, y ∉ Icc Z₀ Z₁ → h.1 y = 0) → Tendsto (fun ħ => ⟪V ħ (ptsN ħ) t 0 (x ħ), UnfoldedLattice.phaseU (smear L (fun _ => obsO) (ptsN ħ) v h) (V ħ (ptsN ħ) t 0 (x ħ))⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (wH (t, θ)) : ℝ) : ℂ) * Complex.I))))
    (α β : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo σ τ) {h : Test L} (hh : ∀ y ∈ Icc 0 L, y ∉ Icc B₀ B₁ → h.1 y = 0) :
    ∫ t in σ..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (wH (t, θ)) (dt (fun r => (wH r : ℂ)) (t, θ)) =
      ∫ t in σ..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (wH (t, θ)) (dθ (fun r => (wH r : ℂ)) (t, θ)) := by
  obtain ⟨w, hwd⟩ : ∃ w : ℝ × ℝ → ℂ, w = fun r => (wH r : ℂ) := ⟨_, rfl⟩
  have hwv : ∀ r, (wH r : ℂ) = w r := fun r => by rw [hwd]
  rw [← hwd] at hw ⊢
  simp only [hwv]
  obtain ⟨χ, χ₂, K, K₂, U, s₀, C₀, ρ₁, hl⟩ := exists_loc hL hσ hw α β hA hh
  obtain ⟨b, D, hb⟩ := exists_bumpS
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = max E 0 := ⟨_, rfl⟩
  have hE₁0 : 0 ≤ E₁ := hE₁ ▸ le_max_right _ _
  obtain ⟨Kc, ρ₀, Y, hKc, hρ₀, hY, n₀, hstep⟩ := step_U hl hb hE₁0 hφ hφs
  obtain ⟨R, H, Cc, Cd, Q, I₀, hR, hH0, -, -, hQ, hI₀, hH, cst⟩ := consts hl
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = |(∫ t in σ..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))) - ∫ t in σ..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))| := ⟨_, rfl⟩
  simp only [← hX] at hstep
  have hu : uIcc σ τ = Icc σ τ := uIcc_of_le hσ.le
  have inT : ∀ z ∈ U, z ∈ EinsteinLimit.tileC := fun z hz => hl.hχ.inside (subset_tsupport χ (by rw [Function.mem_support, hl.hχ.one _ hz]; exact one_ne_zero))
  obtain ⟨p1, p2, p3⟩ := ptsN_facts
  have hħ0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  -- the unit of the energies times the number of points
  have km : Tendsto (fun ħ => kap L ħ (ptsN ħ) * ((ptsN ħ : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
    have := (p2.mul hħ0).const_mul (1 / (2 * L))
    rw [mul_zero, mul_zero] at this
    refine this.congr fun ħ => ?_
    rw [kap, dens₀]; field_simp
  have hAA : A₀ ≤ A₁ := hA.b.le.trans (hA.c.trans hA.d.le)
  have hlim : ∀ ρ μ : ℝ, 0 < ρ → ρ ≤ min ρ₀ ρ₁ → 1 ≤ μ → X ≤ Kc * ((τ - σ) * (ρ + √((E₁ + 1) / μ))) := fun ρ μ hρ hρρ hμ => by
    have ρa : ρ ≤ ρ₀ := hρρ.trans (min_le_left _ _)
    have ρb : ρ ≤ ρ₁ := hρρ.trans (min_le_right _ _)
    obtain ⟨G, hG⟩ : ∃ G, G = 2 * (Y * D * ρ⁻¹) := ⟨_, rfl⟩
    -- the point of the arc
    have jex : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), n₀ ≤ ptsN ħ := tendsto_ptsN.eventually_ge_atTop n₀
    choose! j₀ hj₀ hst using hstep
    obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ → ℝ, e = fun ħ t => ∫ z, thF b (arcJ L (ptsN ħ) A₀ A₁) (smq L (ptsN ħ) w t) ρ (j₀ (ptsN ħ)) z ^ 2 * ‖V ħ (ptsN ħ) t 0 (x ħ) z‖ ^ 2 ∂muU (ptsN ħ) := ⟨_, rfl⟩
    have e0 : ∀ ħ t, 0 ≤ e ħ t := fun ħ t => by rw [he]; exact integral_nonneg fun z => by positivity
    have nbd : ∀ n, ∀ t ∈ Icc σ τ, ∀ j ∈ arcJ L n A₀ A₁, ∀ z : ℂ, ‖z - smq L n w t j‖ ≤ ρ → z ∈ EinsteinLimit.tileC ∧ z.im ≤ R + 1 := fun n t ht j _ z hz => by
      have h1 : ‖z - w (t, pls L n j)‖ ≤ ρ := hz
      refine ⟨inT z (hl.nbhd t ht _ z (h1.trans ρb)), ?_⟩
      have h2 := norm_add_le (z - w (t, pls L n j)) (w (t, pls L n j))
      rw [sub_add_cancel] at h2
      have h3 := ((cst t ht).1 (pls L n j)).2.1
      have h4 := (le_abs_self _).trans (Complex.abs_im_le_norm z)
      have h5 : ρ ≤ 1 ∨ 1 < ρ := le_or_gt _ _
      rcases h5 with h5 | h5
      · linarith
      · -- a larger radius: compare with the point at distance one
        have h6 : z.im ≤ R + ρ := by linarith
        by_contra h7
        have h7 := not_le.1 h7
        -- the whole ball lies in the table, whose width is less than one half
        have h8 : w (t, pls L n j) + (1 : ℝ) ∈ EinsteinLimit.tileC := inT _ (hl.nbhd t ht _ _ (by rw [add_sub_cancel_left]; simp; linarith))
        have h9 := (hw.inside t ht (pls L n j)).1
        have h10 := h8.2.1
        simp at h10
        linarith
    have hec : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ContinuousOn (e ħ) (Icc σ τ) := by
      filter_upwards [self_mem_nhdsWithin, jex] with ħ hħ hn
      rw [he]
      exact cont_far hw hb hρ (by linarith : 0 ≤ R + 1) (hj₀ _ hn) (nbd _) ((hV ħ hħ (ptsN ħ)).continuous 0 (x ħ)).continuousOn
    have far1 : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, Far (thF b (arcJ L (ptsN ħ) A₀ A₁) (smq L (ptsN ħ) w t) ρ (j₀ (ptsN ħ))) (1 + 2 * ((R + 1) * D * ρ⁻¹)) := by
      filter_upwards [jex] with ħ hn t ht using (far_th hb hρ (nbd _ t ht) (hj₀ _ hn) (by linarith)).1
    have hnx : ∀ ħ, ‖x ħ‖ = 1 → ∀ t, ‖V ħ (ptsN ħ) t 0 (x ħ)‖ = 1 := fun ħ h t => by rw [LinearIsometryEquiv.norm_map, h]
    have e1 : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, e ħ t ≤ 1 := by
      filter_upwards [hx, far1] with ħ hħ hF t ht
      have iy := integrable_sq (V ħ (ptsN ħ) t 0 (x ħ))
      have h1 : ∫ z, ‖V ħ (ptsN ħ) t 0 (x ħ) z‖ ^ 2 ∂muU (ptsN ħ) = 1 := by rw [← norm_sq_ae (EventuallyEq.refl _ _), hnx ħ hħ, one_pow]
      rw [he, ← h1]
      refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) iy (ae_of_all _ fun z => ?_)
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ((hF t ht).nonneg z) ((hF t ht).le_one z))
    -- at each time what is far tends to zero
    have elim : ∀ t ∈ Icc σ τ, Tendsto (fun ħ => e ħ t) (𝓝[>] 0) (𝓝 0) := fun t ht => by
      have hcw : Continuous fun θ => wH (t, θ) := by
        rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff]
        have := hw.cont.comp (f := fun θ : ℝ => (t, θ)) (by fun_prop : Continuous fun θ : ℝ => (t, θ)).continuousOn (s := univ) fun θ _ => ⟨ht, mem_univ _⟩
        rw [hwd] at this
        exact continuousOn_univ.1 this
      have hEt : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 (x ħ) ∧ ((ptsN ħ : ℝ) + 1) * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2 ≤ 2 * L * Real.exp (2 * t) * E₁ := by
        filter_upwards [self_mem_nhdsWithin, hE] with ħ hħ h1
        have hħ : 0 < ħ := hħ
        obtain ⟨q, q1, q2⟩ := h1 t ⟨ha'.le.trans ht.1, ht.2.trans hb'.le⟩
        refine ⟨q, q1, ?_⟩
        have h2 : dens₀ L (ptsN ħ) * Real.exp (-2 * t) * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2 ≤ E₁ := by
          rw [← kap_epl hħ]
          have h3 : kap L ħ (ptsN ħ) * en (epl ħ t) q = kap L ħ (ptsN ħ) * ∑ i, ∑ b, ‖gradU i b q‖ ^ 2 + kap L ħ (ptsN ħ) * epl ħ t * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2 := by rw [en]; ring
          have h4 := mul_nonneg (kap_pos hL hħ (ptsN ħ)).le (grad_nonneg q)
          have h5 : E ≤ E₁ := hE₁ ▸ le_max_left _ _
          linarith
        have h6 : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
        have h7 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * L * Real.exp (2 * t) by positivity)
        refine le_trans (le_of_eq ?_) h7
        rw [dens₀]
        have h8 : 2 * L * Real.exp (2 * t) * (((ptsN ħ : ℝ) + 1) / (2 * L) * Real.exp (-2 * t) * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2) = (Real.exp (2 * t) * Real.exp (-2 * t)) * (((ptsN ħ : ℝ) + 1) * ∑ i, ‖gapC (ptsN ħ) i q‖ ^ 2) := by
          generalize Real.exp (2 * t) = a
          generalize Real.exp (-2 * t) = c
          field_simp
        rw [h8, h6, one_mul]
      have key := conc hL hcw hZ₀ hZA hAA hAZ hZ₁ (fun θ _ => coe_mem_tileC.1 (by have := hw.inside t ht θ; rw [hwd] at this; exact this)) tendsto_ptsN (y := fun ħ => V ħ (ptsN ħ) t 0 (x ħ))
        (by filter_upwards [hx] with ħ hħ using hnx ħ hħ t) hEt (fun v h hh => hf t ht v h hh) hρ (fun θ _ z hz => inT z (hl.nbhd t ht θ z (by rw [hwd]; exact hz.trans ρb)))
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [key (ε / 2) (by positivity), far1, jex] with ħ h1 hF hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (e0 ħ t), he]
      have hFt := hF t ht
      refine (h1 _ ((Complex.continuous_re.comp hFt.inv.smooth.c1.continuous).congr fun z => Complex.ofReal_re _) hFt.nonneg hFt.le_one fun z g hz => ?_).trans_lt (by linarith)
      refine th_zero hb hρ (nbd _ t ht) (hj₀ _ hn) (g := g) fun j hj => ?_
      have := hz j hj
      show ‖((g • z j : ℍ) : ℂ) - w (t, pls L (ptsN ħ) j)‖ ≤ ρ / 2
      rw [hwd]; exact this
    -- the error of the sum over the arc tends to zero
    have rlim : ∀ t ∈ Icc σ τ, Tendsto (fun ħ => rie L (ptsN ħ) h α β w t) (𝓝[>] 0) (𝓝 0) := fun t ht => by
      have c1 : Continuous fun θ => h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) := h.2.1.continuous.mul (continuousOn_univ.1 ((hw.cont_cur α β (1, 0)).comp (f := fun θ : ℝ => (t, θ)) (by fun_prop) fun θ _ => ⟨ht, mem_univ _⟩))
      have t1 := ((tendsto_riemann hL c1).comp tendsto_ptsN).const_sub (∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)))
      rw [sub_self] at t1
      have t2 := t1.abs
      rw [abs_zero] at t2
      exact t2
    have rbd : ∀ ħ, ∀ t ∈ Icc σ τ, rie L (ptsN ħ) h α β w t ≤ I₀ + L * H * Q := fun ħ t ht => by
      obtain ⟨c1, -, c3⟩ := cst t ht
      have h1 : |∑ j : Fin (ptsN ħ + 1), L / ((ptsN ħ : ℝ) + 1) * (h.1 (pls L (ptsN ħ) j) * cur α β (w (t, pls L (ptsN ħ) j)) (dt w (t, pls L (ptsN ħ) j)))| ≤ L * H * Q := by
        rw [← Finset.mul_sum]
        exact sum_pl hL hH0 (fun j => hH _) (fun j _ => (c1 _).2.2.2.2) hQ
      exact (abs_sub _ _).trans (add_le_add c3 h1)
    -- the integral of the error
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ, F = fun ħ t => farN L ħ (ptsN ħ) μ G (e ħ t) := ⟨_, rfl⟩
    have F0 : ∀ ħ, 0 < ħ → ∀ t, 0 ≤ F ħ t := fun ħ hħ t => by
      have := kap_pos hL hħ (ptsN ħ)
      have := e0 ħ t
      rw [hF]; simp only [farN]; positivity
    have Flim : ∀ t ∈ Icc σ τ, Tendsto (fun ħ => F ħ t) (𝓝[>] 0) (𝓝 0) := fun t ht => by
      have := ((elim t ht).const_mul (2 * μ)).add (km.const_mul (1 + 12 * G ^ 2))
      rw [mul_zero, mul_zero, add_zero] at this
      rw [hF]; exact this
    have hint : Tendsto (fun ħ => ∫ t in σ..τ, (√(F ħ t) + √(F ħ t) ^ 2 + rie L (ptsN ħ) h α β w t)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ∫ _ in σ..τ, (0 : ℝ) = 0 := by simp
      suffices hs : Tendsto (fun ħ => ∫ t in σ..τ, (√(F ħ t) + √(F ħ t) ^ 2 + rie L (ptsN ħ) h α β w t)) (𝓝[>] 0) (𝓝 (∫ _ in σ..τ, (0 : ℝ))) by rwa [h0] at hs
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => √(2 * μ + (1 + 12 * G ^ 2)) + (2 * μ + (1 + 12 * G ^ 2)) + (I₀ + L * H * Q)) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hec] with ħ hc
        have c1 : ContinuousOn (F ħ) (Icc σ τ) := by rw [hF]; exact (continuousOn_const.mul hc).add continuousOn_const
        have c2 := Real.continuous_sqrt.comp_continuousOn c1
        have c3 := (c2.add (c2.pow 2)).add (cont_rie (h := h) (α := α) (β := β) hL hw (ptsN ħ))
        exact (c3.mono (by rw [uIoc_of_le hσ.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [self_mem_nhdsWithin, e1, km.eventually (gt_mem_nhds one_pos)] with ħ hħ he1 hk
        refine ae_of_all _ fun t ht => ?_
        rw [uIoc_of_le hσ.le] at ht
        have ht := Ioc_subset_Icc_self ht
        have f1 : F ħ t ≤ 2 * μ + (1 + 12 * G ^ 2) := by
          rw [hF]
          simp only [farN]
          have a1 := mul_le_mul_of_nonneg_left (he1 t ht) (show 0 ≤ 2 * μ by positivity)
          have a2 := mul_le_mul_of_nonneg_left hk.le (show 0 ≤ 1 + 12 * G ^ 2 by positivity)
          linarith
        have f2 : 0 ≤ rie L (ptsN ħ) h α β w t := abs_nonneg _
        rw [Real.norm_of_nonneg (by positivity), Real.sq_sqrt (F0 ħ hħ t)]
        exact add_le_add (add_le_add (Real.sqrt_le_sqrt f1) f1) (rbd ħ t ht)
      · refine ae_of_all _ fun t ht => ?_
        rw [uIoc_of_le hσ.le] at ht
        have ht := Ioc_subset_Icc_self ht
        have a1 := (Real.continuous_sqrt.tendsto 0).comp (Flim t ht)
        rw [Real.sqrt_zero] at a1
        have := (a1.add (a1.pow 2)).add (rlim t ht)
        simpa using this
    obtain ⟨Rb, hRb⟩ : ∃ Rb : ℝ → ℝ, Rb = fun ħ => Kc * ((τ - σ) * (ρ + 1 / ((ptsN ħ : ℝ) + 1) + √((E₁ + 1) / μ)) + ∫ t in σ..τ, (√(F ħ t) + √(F ħ t) ^ 2 + rie L (ptsN ħ) h α β w t)) := ⟨_, rfl⟩
    have hRlim : Tendsto Rb (𝓝[>] 0) (𝓝 (Kc * ((τ - σ) * (ρ + √((E₁ + 1) / μ))))) := by
      have := (((((tendsto_const_nhds (x := ρ)).add p1).add_const √((E₁ + 1) / μ)).const_mul (τ - σ)).add hint).const_mul Kc
      rw [hRb]
      simpa using this
    refine ge_of_tendsto hRlim ?_
    filter_upwards [self_mem_nhdsWithin, hE, hec, jex, km.eventually (gt_mem_nhds one_pos), hx] with ħ hħ hEh hc hn hk hx1
    have hħ : 0 < ħ := hħ
    obtain ⟨q, c, hq, hc1, hq1⟩ := sol_of_flow hL hħ (hV ħ hħ (ptsN ħ)) hx1 hEh
    have hsub : ∀ t ∈ Icc σ τ, t ∈ Icc a' b' := fun t ht => ⟨ha'.le.trans ht.1, ht.2.trans hb'.le⟩
    have hk1 : kap L ħ (ptsN ħ) ≤ 1 := by
      have h1 := kap_pos hL hħ (ptsN ħ)
      have h2 : kap L ħ (ptsN ħ) * 1 ≤ kap L ħ (ptsN ħ) * ((ptsN ħ : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (ptsN ħ)]) h1.le
      linarith
    have h2 := hst _ hn hħ (q := q) (e := e ħ) (μ := μ) (ρ := ρ) hk1 hμ hρ ρa ha' hb' hq (fun t ht => by rw [(hq1 t (hsub t ht)).1, norm_smul, hc1, one_mul, hnx ħ hx1]) (fun t ht => (hq1 t (hsub t ht)).2.trans (hE₁ ▸ le_max_left _ _)) hc (fun t _ => e0 ħ t) fun t ht => by
      rw [he]
      refine le_of_eq (integral_congr_ae ?_)
      rw [(hq1 t (hsub t ht)).1]
      filter_upwards [Lp.coeFn_smul (c t) (V ħ (ptsN ħ) t 0 (x ħ))] with z hz
      rw [hz, Pi.smul_apply, norm_smul, hc1, one_mul]
    rw [← hG] at h2
    refine h2.trans (le_of_eq ?_)
    rw [hRb]
    congr 1
    have c1 : ContinuousOn (F ħ) (Icc σ τ) := by rw [hF]; exact (continuousOn_const.mul hc).add continuousOn_const
    have c2 := Real.continuous_sqrt.comp_continuousOn c1
    have c3 := (c2.add (c2.pow 2)).add (cont_rie (h := h) (α := α) (β := β) hL hw (ptsN ħ))
    have i1 : IntervalIntegrable (fun t => √(F ħ t) + √(F ħ t) ^ 2 + rie L (ptsN ħ) h α β w t) volume σ τ := ContinuousOn.intervalIntegrable (hu ▸ c3)
    have e2 : (fun t => err (ptsN ħ) ρ √(farN L ħ (ptsN ħ) μ G (e ħ t)) (rie L (ptsN ħ) h α β w t) √((E₁ + 1) / μ)) = fun t => (ρ + 1 / ((ptsN ħ : ℝ) + 1) + √((E₁ + 1) / μ)) + (√(F ħ t) + √(F ħ t) ^ 2 + rie L (ptsN ħ) h α β w t) := funext fun t => by rw [err, hF]; ring
    rw [e2, intervalIntegral.integral_add intervalIntegrable_const i1, intervalIntegral.integral_const, smul_eq_mul]
  -- the two numbers tend to their limits
  have hzero : X ≤ 0 := by
    have hρm : 0 < min ρ₀ ρ₁ := lt_min hρ₀ hl.hρ
    obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun k : ℕ => Kc * ((τ - σ) * (min (min ρ₀ ρ₁) (1 / ((k : ℝ) + 1)) + √((E₁ + 1) / ((k : ℝ) + 1)))) := ⟨_, rfl⟩
    have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have t1 : Tendsto (fun k : ℕ => min (min ρ₀ ρ₁) (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := min ρ₀ ρ₁)).min t0
      rwa [min_eq_right hρm.le] at this
    have t2 : Tendsto (fun k : ℕ => √((E₁ + 1) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp (by have := t0.const_mul (E₁ + 1); rw [mul_zero] at this; exact this)
      rw [Real.sqrt_zero] at this
      refine this.congr fun k => ?_
      show √((E₁ + 1) * (1 / ((k : ℝ) + 1))) = _
      rw [mul_one_div]
    have t3 : Tendsto s atTop (𝓝 0) := by
      have := ((t1.add t2).const_mul (τ - σ)).const_mul Kc
      rw [hs]; simpa using this
    refine ge_of_tendsto' t3 fun k => ?_
    rw [hs]
    exact hlim _ _ (lt_min hρm (by positivity)) (min_le_left _ _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h0 : X = 0 := le_antisymm hzero (hX ▸ abs_nonneg _)
  rw [hX, abs_eq_zero, sub_eq_zero] at h0
  exact h0

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.exists_loc
#print axioms RH.GravityLaw.UnfoldedOnly.tested
