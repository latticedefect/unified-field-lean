import Vendor.Whole.Jan01.OnTheWall.Walls
import Vendor.Whole.Dec31.UnfoldedOnly.Joint

/-!
# The second half of Root II on the lattice relabelled together, with no condition on the walls

Last file of the second half on universes that lie on a wall. `onlySolutionsU` (`UnfoldedOnly/Only.lean`) asks that no open piece of space and time lies on a wall. Here that is removed.

**In plain words.** A universe on a wall is one that its own reflection does not change, a polarised one. The states of the lattice change sign under that reflection, and every field sees a point only up to a relabelling, so across the wall nothing is seen. Along the wall `log|z − c|` is seen, and its current is conserved because the scaling along the wall commutes with the reflection. Across the wall there is nothing to prove: a wall is straight, so a universe on it obeys the other equation by itself.

* `waveAt_wall`: the equation at a point on one wall, near which the universe lies on that wall.
* `waveAt_all`: the equation everywhere: off the walls by `waveAt_off`, at limits of such points by `waveAt_closure`; on one wall by `waveAt_wall`; where several walls meet, the universe is at rest or a limit of points on one wall.
* `OnlySolutionsAll`, **`onlySolutionsAll`**: **what unit states of bounded energy follow solves Einstein's field equations for `P` and `P'`.** No condition on the walls, no hypothesis.
* **`polarised_wave`**: a polarised universe that is followed obeys `P_tt = e^{−2t} P_θθ`.
* `rootIIAllWalls`: with the first half as it was.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.OnTheWall

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.UnfoldedLimit (FollowsU)
open RH.GravityLaw.EinsteinLimit (dd io io_eq ptsN ptsN_ge obsO obsO_separating WaveAt continuousOn_partial slab_line parts_t parts_θ swap_slab waveAt_smul contDiffAt_smul contDiffAt_gowdyPt field_of_waveAt)
open RH.GravityLaw.Gowdy (FieldEquations)
open RH.GravityLaw.HoleTable (noCopy)
open RH.GravityLaw.WallCrossing (noCopy_iff_swap)

open scoped Topology InnerProductSpace ContDiff

/-- The observable along a smooth universe is smooth. -/
theorem contDiffAt_rt {c : ℝ} {σ : W} {D : Set ℍ} (w : Wl c σ D) {ψ : ℂ → ℝ} {K : Set ℍ} (hψ : SiteW σ D ψ K) {u : ℝ × ℝ → ℍ} {r : ℝ × ℝ} (hu : ContDiffAt ℝ 2 (fun r => (u r : ℂ)) r) : ContDiffAt ℝ 2 (fun r => rt D ψ (u r)) r := by
  have cu : ContinuousAt u r := isOpenEmbedding_coe.toIsInducing.continuousAt_iff.2 hu.continuousAt
  by_cases h : ∃ g : W, g • u r ∈ D
  · obtain ⟨g, hg⟩ := h
    have h1 : ContDiffAt ℝ 2 (fun r => ψ ((g • u r : ℍ) : ℂ)) r := ((contDiff_infty.1 hψ.smooth 2).contDiffAt).comp r (contDiffAt_smul g hu)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [((continuous_const_smul g).continuousAt.comp cu).eventually_mem (w.op.mem_nhds hg)] with s hs using rt_of w hψ hs
  · have h2 := site_near (N := 0) hψ.cpt 0 (fun _ => u r) fun g hg => h ⟨g, hψ.sub hg⟩
    have h3 : ContinuousAt (fun s => (fun _ : Fin (0 + 1) => u s)) r := tendsto_pi_nhds.2 fun _ => cu
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h3.eventually h2] with s hs
    by_cases h4 : ∃ g : W, g • u s ∈ D
    · obtain ⟨g, hg⟩ := h4
      rw [rt_of w hψ hg, hψ.off _ (hs g)]
    · exact rt_not h4

/-- **From the wave equation along the line to the equation of the universe.** -/
theorem waveAt_line {c : ℝ} {Z : ℝ × ℝ → ℂ} {F : ℝ × ℝ → ℝ} {r : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F r) (hZ : Z =ᶠ[𝓝 r] fun s => (c : ℂ) + Complex.I * ((Real.exp (F s) : ℝ) : ℂ))
    (e : fderiv ℝ (fun s => fderiv ℝ F s (1, 0)) r (1, 0) = Real.exp (-2 * r.1) * fderiv ℝ (fun s => fderiv ℝ F s (0, 1)) r (0, 1)) : WaveAt Z r := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℂ, G = fun s => (c : ℂ) + Complex.I * ((Real.exp (F s) : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hG] at hZ
  have d1 : ∀ s, DifferentiableAt ℝ F s → ∀ v, fderiv ℝ G s v = Complex.I * ((Real.exp (F s) * fderiv ℝ F s v : ℝ) : ℂ) := fun s hs v => by
    have h0 : HasFDerivAt (fun s => ((Real.exp (F s) : ℝ) : ℂ)) (Complex.ofRealCLM ∘L (Real.exp (F s) • fderiv ℝ F s)) s := Complex.ofRealCLM.hasFDerivAt.comp s hs.hasFDerivAt.exp
    have h1 := (h0.const_mul Complex.I).const_add (c : ℂ)
    rw [hG, h1.fderiv]; simp
  have near : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ F s := by
    have h1 := hF.eventually (by simp)
    exact h1.mono fun s hs => hs.differentiableAt two_ne_zero
  have dF := hF.differentiableAt two_ne_zero
  have d2 : ∀ v, dd v G r = Complex.I * ((Real.exp (F r) * (fderiv ℝ F r v ^ 2 + fderiv ℝ (fun s => fderiv ℝ F s v) r v) : ℝ) : ℂ) := fun v => by
    have h1 : (fun s => fderiv ℝ G s v) =ᶠ[𝓝 r] fun s => Complex.I * ((Real.exp (F s) * fderiv ℝ F s v : ℝ) : ℂ) := near.mono fun s hs => d1 s hs v
    have h2 : DifferentiableAt ℝ (fun s => fderiv ℝ F s v) r := (((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero)
    have h3 := (Complex.ofRealCLM.hasFDerivAt.comp r (dF.hasFDerivAt.exp.mul h2.hasFDerivAt)).const_mul Complex.I
    rw [dd, h1.fderiv_eq]
    refine (congrArg (fun T : ℝ × ℝ →L[ℝ] ℂ => T v) h3.fderiv).trans ?_
    simp; ring
  have hy : (G r).im = Real.exp (F r) := by rw [hG]; simp only [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
  have sG : ContDiffAt ℝ 2 G r := by
    rw [hG]
    exact contDiffAt_const.add (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp r hF.exp))
  refine waveAt_congr (F := G) ⟨sG, by rw [hy]; exact Real.exp_pos _, ?_⟩ hZ.symm
  rw [d2, d2, d1 r dF, d1 r dF, hy, e]
  have hE : ((Real.exp (F r) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (F r)).ne'
  have hx : (Real.exp (-r.1) : ℂ) ^ 2 = ((Real.exp (-2 * r.1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [hx]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp
  ring_nf
  rw [hI]; ring

section wall

variable {L τ₀ τ₁ : ℝ} (hL : 0 < L) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n))
    {x : ∀ ħ, HU (ptsN ħ)} (hx : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc τ₀ τ₁, ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ t) q ≤ E)
    {u : ℝ × ℝ → ℍ} (hu : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (fun r => (u r : ℂ)) r) (pu : ∀ t θ, u (t, θ + L) = u (t, θ))
    (hf : ∀ t ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪V ħ (ptsN ħ) t 0 (x ħ), UnfoldedLattice.phaseU (smear L (fun _ => obsO) (ptsN ħ) v h) (V ħ (ptsN ħ) t 0 (x ħ))⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (u (t, θ)) : ℝ) : ℂ) * Complex.I))))
include hL hV hx hE hu pu hf

set_option maxHeartbeats 1600000 in
/-- **The equation at a point of a wall**, near which the universe lies on that wall. -/
theorem waveAt_wall {c : ℝ} {σ : W} {D : Set ℍ} (w : Wl c σ D) {t₀ θ₀ : ℝ} (ht₀ : t₀ ∈ Ioo τ₀ τ₁) (hθ₀ : θ₀ ∈ Ioo 0 L) (hD : u (t₀, θ₀) ∈ D) (hfix : ∀ᶠ s in 𝓝 (t₀, θ₀), σ • u s = u s) : WaveAt (fun r => (u r : ℂ)) (t₀, θ₀) := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = u (t₀, θ₀) := ⟨_, rfl⟩
  have cu : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContinuousAt u r := fun r hr => isOpenEmbedding_coe.toIsInducing.continuousAt_iff.2 (hu r hr).continuousAt
  have f0 : σ • w₀ = w₀ := hw₀ ▸ hfix.self_of_nhds
  rw [← hw₀] at hD
  have cc := UpperHalfPlane.continuous_coe
  -- the cut-offs
  obtain ⟨η, K₃, U₃, hη, hK₃⟩ := exists_cut w (K₀ := {w₀}) isCompact_singleton (singleton_subset_iff.2 hD)
  have i3 : (w₀ : ℂ) ∈ U₃ := hK₃ ⟨w₀, rfl, rfl⟩
  obtain ⟨χ, K, U₁, hχ, hK₁, hKO⟩ := exists_small w (O := UpperHalfPlane.coe ⁻¹' U₃) (hη.op.preimage cc) (K₀ := {w₀}) isCompact_singleton (singleton_subset_iff.2 hD) (singleton_subset_iff.2 i3) (fun z hz => by rw [mem_singleton_iff.1 hz, f0]; exact i3)
  have i1 : (w₀ : ℂ) ∈ U₁ := hK₁ ⟨w₀, rfl, rfl⟩
  obtain ⟨χ₂, K₂, U₂, hχ₂, hK₂⟩ := exists_cut w hχ.site.cpt hχ.site.sub
  obtain ⟨s₀, C, K', rm⟩ := exists_rm w hχ₂.site.cpt hχ₂.site.sub
  have one2 : ∀ z ∈ K, χ₂ (z : ℍ) = 1 := fun z hz => hχ₂.one _ (hK₂ ⟨z, hz, rfl⟩)
  have S : Sit c σ D χ χ₂ η K K₂ K₃ s₀ C K' U₁ U₃ := ⟨⟨w, hχ.site, hχ₂.site, fun z hz => by
    by_contra h; have := one2 z hz; rw [hχ₂.site.off z h] at this; exact zero_ne_one this, one2, hχ₂.nonneg, hχ₂.le_one, rm⟩, hχ, hη, by rintro _ ⟨z, hz, rfl⟩; exact hKO hz⟩
  have sf := site_lg w hη
  -- a small rectangle
  have good : ∀ᶠ s in 𝓝 (t₀, θ₀), σ • u s = u s ∧ u s ∈ D ∧ (u s : ℂ) ∈ U₁ ∧ (u s : ℂ) ∈ U₃ ∧ dist (u s) w₀ < 1 / 2 := by
    have c0 := cu (t₀, θ₀) ht₀
    have o : IsOpen (D ∩ (UpperHalfPlane.coe ⁻¹' U₁ ∩ (UpperHalfPlane.coe ⁻¹' U₃ ∩ Metric.ball w₀ (1 / 2)))) := w.op.inter ((hχ.op.preimage cc).inter ((hη.op.preimage cc).inter Metric.isOpen_ball))
    filter_upwards [hfix, c0.eventually_mem (o.mem_nhds (by rw [← hw₀]; exact ⟨hD, i1, i3, Metric.mem_ball_self (by norm_num)⟩))] with s h1 h2
    exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, Metric.mem_ball.1 h2.2.2.2⟩
  obtain ⟨δ₁, hδ₁, hg⟩ := Metric.eventually_nhds_iff.1 good
  have q1 : 0 < t₀ - τ₀ := sub_pos.2 ht₀.1
  have q2 : 0 < τ₁ - t₀ := sub_pos.2 ht₀.2
  have q3 : 0 < θ₀ := hθ₀.1
  have q4 : 0 < L - θ₀ := sub_pos.2 hθ₀.2
  obtain ⟨δ, hδ, d1, d2, d3, d4, d5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ t₀ - τ₀ ∧ δ ≤ τ₁ - t₀ ∧ δ ≤ θ₀ ∧ δ ≤ L - θ₀ :=
    ⟨min δ₁ (min (t₀ - τ₀) (min (τ₁ - t₀) (min θ₀ (L - θ₀)))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hst : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ∈ Ioo τ₀ τ₁ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have rect : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ), σ • u (t, θ) = u (t, θ) ∧ u (t, θ) ∈ D ∧ (u (t, θ) : ℂ) ∈ U₁ ∧ (u (t, θ) : ℂ) ∈ U₃ ∧ dist (u (t, θ)) w₀ < 1 / 2 := fun t ht θ hθ => by
    refine hg ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨(abs_lt.2 ⟨by show -δ < t - t₀; linarith [ht.1], by show t - t₀ < δ; linarith [ht.2]⟩).trans_le d1, (abs_lt.2 ⟨by show -δ < θ - θ₀; linarith [hθ.1], by show θ - θ₀ < δ; linarith [hθ.2]⟩).trans_le d1⟩
  -- the position along the wall
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun r => fO c D η (u r) := ⟨_, rfl⟩
  have sF : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 F r := fun r hr => by rw [hF]; exact contDiffAt_rt w sf (hu r hr)
  have sF1 : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 F r := fun r hr => (sF r hr).of_le (by norm_num)
  have dF : ∀ v : ℝ × ℝ, ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 (fun r => fderiv ℝ F r v) r := fun v r hr => ((sF r hr).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have pF : ∀ t θ, F (t, θ + L) = F (t, θ) := fun t θ => by rw [hF]; simp only [pu]
  have pdF : ∀ (v : ℝ × ℝ) (t θ : ℝ), fderiv ℝ F (t, θ + L) v = fderiv ℝ F (t, θ) v := fun v t θ => by
    have e : (fun r : ℝ × ℝ => F (r + (0, L))) = F := funext fun r => by rw [show r + (0, L) = (r.1, r.2 + L) by ext <;> simp]; exact pF r.1 r.2
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (t, θ)) (0, L)
    rw [e] at h1
    rw [h1]; simp
  have cF : ContinuousOn F (Ioo τ₀ τ₁ ×ˢ univ) := fun r hr => (sF r hr.1).continuousAt.continuousWithinAt
  have sub' : ∀ r : ℝ × ℝ, r.1 ∈ Ioo (t₀ - δ) (t₀ + δ) → r.1 ∈ Ioo τ₀ τ₁ := fun r hr => hst r.1 hr
  have law := law_on_arc (τ₀ := t₀ - δ) (τ₁ := t₀ + δ) (A := fun r => fderiv ℝ F r (1, 0)) (B := fun r => fderiv ℝ F r (0, 1)) hL (fun r hr => dF _ r (sub' r hr)) (fun r hr => dF _ r (sub' r hr)) (fun t θ => pdF _ t θ) (fun t θ => pdF _ t θ)
    (q := θ₀) (s := δ / 4) (by positivity) (by linarith) (by linarith) (fun σ' τ h0 h01 h1 φ hφ hs h hh => by
      have hI : ∀ t ∈ Icc σ' τ, t ∈ Ioo (t₀ - δ) (t₀ + δ) := fun t ht => ⟨h0.trans_le ht.1, ht.2.trans_lt h1⟩
      have hJ : ∀ t ∈ Icc σ' τ, t ∈ Ioo τ₀ τ₁ := fun t ht => hst t (hI t ht)
      have hu' : uIcc σ' τ = Icc σ' τ := uIcc_of_le h01.le
      have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
      have hs' : tsupport (deriv φ) ⊆ Ioo σ' τ := tsupport_deriv_subset.trans hs
      have cφ' := hφ'.continuous
      have cφ'' : Continuous (deriv (deriv φ)) := (contDiff_infty_iff_deriv.1 hφ').2.continuous
      have ch := h.2.1.continuous
      have key := weak_wave S hL h01 (a' := τ₀) (b' := τ₁) (hJ σ' (left_mem_Icc.2 h01.le)).1 (hJ τ (right_mem_Icc.2 h01.le)).2 hV (u := u) (fun r hr => (cu r (hJ r.1 hr.1)).continuousWithinAt) (A₀ := θ₀ - δ / 2) (A₁ := θ₀ + δ / 2) (B₀ := θ₀ - δ / 4) (B₁ := θ₀ + δ / 4)
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩ (w₀ := w₀) (fun t ht θ hθ => rect t (hI t ht) θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) hx hE (fun t ht => hf t (Ioo_subset_Icc_self (hJ t ht))) hφ hs hh
      have eF : ∀ r, fO c D η (u r) = F r := fun r => by rw [hF]
      simp only [eF] at key
      have s1 : Icc σ' τ ×ˢ (univ : Set ℝ) ⊆ Ioo τ₀ τ₁ ×ˢ univ := prod_mono hJ le_rfl
      have c1 : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv φ) p.1 * (h.1 p.2 * F p)) (Icc σ' τ ×ˢ univ) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ => deriv (deriv φ) p.1).continuousOn.mul ((by fun_prop : Continuous fun p : ℝ × ℝ => h.1 p.2).continuousOn.mul (cF.mono s1))
      have c2 : ContinuousOn (fun p : ℝ × ℝ => deriv φ p.1 * (h.1 p.2 * fderiv ℝ F p (1, 0))) (Icc σ' τ ×ˢ univ) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ => deriv φ p.1).continuousOn.mul ((by fun_prop : Continuous fun p : ℝ × ℝ => h.1 p.2).continuousOn.mul ((continuousOn_partial sF1 (1, 0)).mono s1))
      have l1 : ∫ t in σ'..τ, deriv (deriv φ) t * ∫ θ in (0 : ℝ)..L, h.1 θ * F (t, θ) = -∫ t in σ'..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ F (t, θ) (1, 0) := by
        simp only [← intervalIntegral.integral_const_mul]
        rw [swap_slab h01.le hL.le c1, swap_slab h01.le hL.le c2, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have e2 := parts_t sF1 (hJ σ' (left_mem_Icc.2 h01.le)).1 h01 (hJ τ (right_mem_Icc.2 h01.le)).2 hφ' hs' θ
        have e3 : ∀ (a : ℝ → ℝ) (b : ℝ → ℝ), ∫ s in σ'..τ, a s * (h.1 θ * b s) = h.1 θ * ∫ s in σ'..τ, a s * b s := fun a b => by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun s _ => by ring
        show ∫ s in σ'..τ, deriv (deriv φ) s * (h.1 θ * F (s, θ)) = -∫ s in σ'..τ, deriv φ s * (h.1 θ * fderiv ℝ F (s, θ) (1, 0))
        rw [e3 (deriv (deriv φ)) fun s => F (s, θ), e3 (deriv φ) fun s => fderiv ℝ F (s, θ) (1, 0), e2, mul_neg]
      have l2 : ∫ t in σ'..τ, φ t * (Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D (Test.D h)).1 θ * F (t, θ)) = -∫ t in σ'..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * fderiv ℝ F (t, θ) (0, 1) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [hu'] at ht
        show φ t * (Real.exp (-2 * t) * _) = -(φ t * Real.exp (-2 * t) * _)
        rw [parts_θ sF1 pF (Test.D h) (hJ t ht)]; ring
      rw [l1, l2, neg_inj] at key
      exact key) (t := t₀) ⟨by linarith, by linarith⟩
  -- near the point the universe is `c + i e^F`
  refine waveAt_line (c := c) (F := F) (sF _ ht₀) ?_ law
  filter_upwards [good] with s hs
  obtain ⟨h1, h2, -, h4, -⟩ := hs
  have hre : (u s).re = c := by
    have := congrArg Complex.re (w.refl (u s))
    rw [h1] at this
    have r : (u s : ℂ).re = (u s).re := rfl
    simp at this; linarith
  have e1 : F s = lgp c (u s) := by
    rw [hF]; simp only
    rw [fO, rt_of (g := 1) w sf (by rwa [one_smul]), one_smul, hη.one _ h4, one_mul]
  have e2 : Real.exp (F s) = (u s).im := by
    have h5 : Real.exp (F s) ^ 2 = (u s).im ^ 2 := by
      rw [← Real.exp_nat_mul, e1]
      have := exp_lg (c := c) (u s)
      push_cast; rw [this, nc, show (u s : ℂ).re = (u s).re from rfl, show (u s : ℂ).im = (u s).im from rfl, hre, sub_self]; ring
    exact (pow_left_inj₀ (Real.exp_pos _).le (u s).im_pos.le two_ne_zero).1 h5
  rw [e2]
  refine Complex.ext ?_ ?_
  · simp [hre]
  · simp

/-- **The equation at every point of `(τ₀, τ₁) × (0, L)`**, whatever walls the universe crosses or lies on. -/
theorem waveAt_all {t₀ θ₀ : ℝ} (ht₀ : t₀ ∈ Ioo τ₀ τ₁) (hθ₀ : θ₀ ∈ Ioo 0 L) : WaveAt (fun r => (u r : ℂ)) (t₀, θ₀) := by
  have cu : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContinuousAt u r := fun r hr => isOpenEmbedding_coe.toIsInducing.continuousAt_iff.2 (hu r hr).continuousAt
  have inn : ∀ᶠ s : ℝ × ℝ in 𝓝 (t₀, θ₀), s ∈ Ioo τ₀ τ₁ ×ˢ Ioo 0 L := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ht₀, hθ₀⟩
  by_cases h1 : ∃ᶠ s in 𝓝 (t₀, θ₀), ∃ g : W, g • u s ∈ tile
  · -- a limit of points off the walls
    refine waveAt_closure (hu _ ht₀) (u _).im_pos ((h1.and_eventually inn).mono ?_)
    rintro ⟨s, y⟩ ⟨⟨g, hg⟩, hs, hy⟩
    exact waveAt_off hL hV hx hE hu pu hf hs hy hg
  have wallN : ∀ᶠ s in 𝓝 (t₀, θ₀), u s ∈ noCopy := (not_frequently.1 h1).mono fun s hs g hg => hs ⟨g, hg⟩
  by_cases h2 : ∃ᶠ s in 𝓝 (t₀, θ₀), u s ≠ u (t₀, θ₀)
  · -- a limit of points on one wall
    obtain ⟨r, hr, hst⟩ := near_stab (u (t₀, θ₀))
    have nr : ∀ᶠ s in 𝓝 (t₀, θ₀), dist (u s) (u (t₀, θ₀)) < r := (cu _ ht₀).eventually (Metric.ball_mem_nhds _ hr)
    refine waveAt_closure (hu _ ht₀) (u _).im_pos ((h2.and_eventually (inn.and (wallN.eventually_nhds.and nr))).mono ?_)
    rintro ⟨s, y⟩ ⟨hne, ⟨hs, hy⟩, hw, hd⟩
    obtain ⟨g₀, hg₀, f₀⟩ := (noCopy_iff_swap _).1 hw.self_of_nhds
    have one := one_swap (Ne.symm hne) hg₀ f₀ fun h hh => hst h _ hd (by rw [hh]; exact hd)
    obtain ⟨c, σ, D, g, w, hgD, eσ⟩ := exists_wl hg₀ f₀ one
    -- near this point the universe lies on the same wall
    obtain ⟨r', hr', hst'⟩ := near_stab (u (s, y))
    have nr' : ∀ᶠ s' in 𝓝 (s, y), dist (u s') (u (s, y)) < r' := (cu _ hs).eventually (Metric.ball_mem_nhds _ hr')
    have fx : ∀ᶠ s' in 𝓝 (s, y), σ • g • u s' = g • u s' := by
      filter_upwards [hw, nr'] with s' h3 h4
      obtain ⟨g₁, hg₁, f₁⟩ := (noCopy_iff_swap _).1 h3
      have h5 := hst' g₁ _ h4 (by rw [f₁]; exact h4)
      have h6 : g₁ = g₀ := (one g₁ h5).resolve_left fun e => by rw [e, chi_one] at hg₁; norm_num at hg₁
      rw [eσ, mul_smul, mul_smul, inv_smul_smul, ← h6, f₁]
    have k := waveAt_wall hL hV hx hE (u := fun r => g • u r) (fun r hr => contDiffAt_smul g (hu r hr)) (fun t θ => by simp only [pu]) (fun t ht v h => by
      have e : ∀ θ, (obsO v).1 (g • u (t, θ)) = (obsO v).1 (u (t, θ)) := fun θ => (obsO v).2 g _
      simp only [e]; exact hf t ht v h) w hs hy hgD fx
    have k2 := waveAt_smul g⁻¹ (w := fun r => g • u r) k
    simpa only [inv_smul_smul] using k2
  · -- at rest
    have cst : (fun r => (u r : ℂ)) =ᶠ[𝓝 (t₀, θ₀)] fun _ => (u (t₀, θ₀) : ℂ) := (not_frequently.1 h2).mono fun s hs => congrArg _ (not_not.1 hs)
    refine waveAt_congr (F := fun _ => (u (t₀, θ₀) : ℂ)) ⟨contDiffAt_const, (u _).im_pos, ?_⟩ cst.symm
    have e : ∀ v : ℝ × ℝ, dd v (fun _ : ℝ × ℝ => (u (t₀, θ₀) : ℂ)) (t₀, θ₀) = 0 := fun v => by
      have : (fun x : ℝ × ℝ => fderiv ℝ (fun _ : ℝ × ℝ => (u (t₀, θ₀) : ℂ)) x v) = fun _ => 0 := funext fun x => by simp
      rw [dd, this]; simp
    rw [e, e]; simp

end wall

/-- **What states of bounded energy of this lattice follow solves Einstein's field equations for `P` and `P'`**, with no condition on the walls. -/
def OnlySolutionsAll (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) : Prop := ∀ (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (x : ∀ ħ, HU (N ħ)),
  (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) →
  (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  FollowsU L f V N x P P' τ₀ τ₁ → FieldEquations P P' {r | r 0 ∈ Ioo τ₀ τ₁}

/-- It has the old second half in it. -/
theorem OnlySolutionsAll.old {L : ℝ} {f : ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} {N : ℝ → ℕ} (h : OnlySolutionsAll L f V N) : OnlySolutionsU L f V N := fun P P' τ₀ τ₁ x a b c d _ e => h P P' τ₀ τ₁ x a b c d e

/-- **The second half of Root II on the lattice relabelled together, with no condition on the walls.** -/
theorem onlySolutionsAll {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : OnlySolutionsAll L obsO V ptsN := by
  intro P P' τ₀ τ₁ x hP hP' pP pP' hF
  obtain ⟨E, hE⟩ := hF.energy
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ → ℍ, u = fun r => gowdyPt P P' (Gowdy.pt r.1 r.2) := ⟨_, rfl⟩
  have hm : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → io r 0 ∈ Ioo τ₀ τ₁ := fun r hr => by rw [io_eq]; exact hr
  have su : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (fun r => (u r : ℂ)) r := fun r hr => by rw [hu]; exact contDiffAt_gowdyPt (hP _ (hm r hr)) (hP' _ (hm r hr))
  have pu : ∀ t θ, u (t, θ + L) = u (t, θ) := fun t θ => by rw [hu]; simp only [gowdyPt, pP, pP']
  have hf : ∀ t ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪V ħ (ptsN ħ) t 0 (x ħ), UnfoldedLattice.phaseU (smear L (fun _ => obsO) (ptsN ħ) v h) (V ħ (ptsN ħ) t 0 (x ħ))⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (u (t, θ)) : ℝ) : ℂ) * Complex.I))) := fun t ht v h => by
    rw [hu]
    refine (hF.fields t ht v h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ħ hħ using latFieldU_expect (hV ħ hħ _) obsO (x ħ) t v h
  have all : ∀ t ∈ Ioo τ₀ τ₁, ∀ θ, WaveAt (fun r => (u r : ℂ)) (t, θ) := fun t ht θ => by
    refine waveAt_closure (su _ ht) (u _).im_pos ?_
    have h1 : ∃ᶠ y in 𝓝 θ, ¬∃ k : ℤ, y = k * L := by
      have hd : Dense (range fun k : ℤ => (k : ℝ) * L)ᶜ := (countable_range _).dense_compl ℝ
      refine (mem_closure_iff_frequently.1 (hd θ)).mono fun y hy h => hy ?_
      obtain ⟨k, hk⟩ := h
      exact ⟨k, hk.symm⟩
    have h2 : ∃ᶠ y in 𝓝 θ, WaveAt (fun r => (u r : ℂ)) (t, y) := h1.mono fun y hy => by
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hL y 0
      have hk' : y + k * L ∈ Ico (0 : ℝ) L := by simpa [zsmul_eq_mul] using hk
      refine waveAt_shift (a := k * L) (fun t θ => ?_) (waveAt_all hL hV hF.unit hE su pu hf ht ⟨lt_of_le_of_ne hk'.1 fun h => hy ⟨-k, ?_⟩, hk'.2⟩)
      · have hp : Function.Periodic (fun θ => u (t, θ)) L := fun θ => pu t θ
        exact congrArg _ (hp.int_mul k θ)
      · push_cast; linarith
    exact ((by fun_prop : Continuous fun y : ℝ => (t, y)).tendsto θ).frequently h2
  intro q hq
  obtain ⟨r, rfl⟩ : ∃ r : ℝ × ℝ, io r = q := ⟨(q 0, q 1), by rw [io_eq]; funext i; fin_cases i <;> rfl⟩
  have hr : r.1 ∈ Ioo τ₀ τ₁ := by have := hq; rw [io_eq] at this; exact this
  refine field_of_waveAt (hP _ hq) (hP' _ hq) ?_
  have := all r.1 hr r.2
  rw [hu] at this
  exact this

/-- **A polarised universe that is followed obeys the linear wave equation** `P_tt = e^{−2t} P_θθ`. It lies on the wall `Re = a` if `a` is `0` or `1/2`. -/
theorem polarised_wave {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n))
    {P : Coord 2 → ℝ} {a τ₀ τ₁ : ℝ} {x : ∀ ħ, HU (ptsN ħ)} (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (hF : FollowsU L obsO V ptsN x P (fun _ => a) τ₀ τ₁)
    {r : Coord 2} (hr : r 0 ∈ Ioo τ₀ τ₁) : coordPartial 0 (coordPartial 0 P) r = Real.exp (-2 * r 0) * coordPartial 1 (coordPartial 1 P) r := by
  have h := (onlySolutionsAll hL V hV P (fun _ => a) τ₀ τ₁ x hP (fun _ _ => contDiffAt_const) pP (fun _ _ => rfl) hF r hr).1
  have e : ∀ i, coordPartial i (fun _ : Coord 2 => a) r = 0 := fun i => by simp [coordPartial]
  rw [Gowdy.waveP, e, e] at h
  linarith

/-- **Root II on the lattice relabelled together**, the second half with no condition on the walls. -/
def RootIIAllWalls : Prop := ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ),
  Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧
  (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧ EveryFollowedU L f V N ∧ OnlySolutionsAll L f V N

theorem rootIIAllWalls : RootIIAllWalls := fun L hL => by
  obtain ⟨V, hV, hF⟩ := exists_falling hL
  exact ⟨obsO, V, ptsN, obsO_separating, hV, ⟨1 / 49, by norm_num, .of_forall ptsN_ge⟩, everyFollowedU hL obsO V hV hF, onlySolutionsAll hL V hV⟩

end RH.GravityLaw.OnTheWall

#print axioms RH.GravityLaw.OnTheWall.waveAt_wall
#print axioms RH.GravityLaw.OnTheWall.onlySolutionsAll
#print axioms RH.GravityLaw.OnTheWall.rootIIAllWalls
#print axioms RH.GravityLaw.OnTheWall.polarised_wave
