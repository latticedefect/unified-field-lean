import Vendor.Whole.Dec31.UnfoldedOnly.LawArc
import Vendor.Whole.Dec31.UnfoldedLimit.Limit

/-!
# The second half of Root II on the lattice relabelled together: what bounded-energy states follow solves Einstein's field equations

Tom, 2026-12-31: "Go after it". Last file of the second half of Root II on the unfolded lattice.

**In plain words.** `everySolutionU` says that the lattice whose points carry one common set of labels follows every Gowdy universe, whatever walls it crosses. Here is the converse: if unit states of bounded energy follow a periodic metric of class `C²`, then the metric solves Einstein's field equations for `P` and `P'`.
The metric may cross walls. What is asked is that no open piece of space and time lies on the walls.

* `waveAt_off`: the equation at a point that some relabelling puts in the open table. Near the point the universe is blended into a constant one inside the table; on a small arc nothing is changed, and there `tested` gives the two conservation laws.
* `waveAt_closure`: the equation at the limits of such points.
* `FollowsU`, `OffWalls`, `OnlySolutionsU`, **`onlySolutionsU`**: the second half of Root II on this lattice, for every family of evolutions, no hypothesis.

**What it teaches.** The equations are local, and so is the proof: a smeared field sees each point only up to its own relabelling, and off the walls that is enough to read the universe. The walls carry no matter and no force: the equations pass through them by continuity.

**What it is not.** Metrics that lie on a wall over an open piece of space and time, the polarised ones (`P' = 0`) among them. The equations for `λ`, with the momentum constraint. Any statement at a fixed `ħ`.

Used by name: `tested` (`LawArc.lean`); `cur_line`, `waveAt_of_laws`, `waveAt_smul`, `contDiffAt_smul`, `contDiffAt_gowdyPt`, `field_of_waveAt`, `swap_slab`, `parts_t`, `parts_θ`, `eq_zero_of_tests` (`Dec30/EinsteinLimit/OnlyPde.lean`); `cos_circ`, `bump` (`ManyPoints/FreeFourier.lean`).
`law_tested` is the step `key` inside `EinsteinLimit.law_of_weak`, for one test function instead of all.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow
open RH.GravityLaw.UnfoldedLimit (FollowsU Moves EverySolutionU exists_follow)
open RH.GravityLaw.EinsteinLimit (Path cur dθ dt dd io io_eq im_tileC coe_mem_tileC ptsN obsO WaveAt continuousOn_partial slab_line parts_t parts_θ swap_slab eq_zero_of_tests cur_line waveAt_of_laws waveAt_smul contDiffAt_smul contDiffAt_gowdyPt field_of_waveAt differentiableAt_first₂)
open RH.GravityLaw.Gowdy (FieldEquations)

open scoped Topology InnerProductSpace ContDiff

/-! ## 1. Functions on an arc of the circle -/

theorem circ_near {L q s x : ℝ} (hL : 0 < L) (h1 : s ≤ q) (h2 : s ≤ L - q) (hx : x ∈ Icc 0 L) (h : circDist L x q < s) : |x - q| < s := by
  rw [circDist, AddCircle.norm_eq] at h
  generalize round (L⁻¹ * (x - q)) = k at h
  have h3 := abs_lt.1 h
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    nlinarith [hx.1]
  · rw [hk, Int.cast_zero, zero_mul, sub_zero] at h; exact h
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [hx.2]

/-- A smooth function on the circle that is `1` near `q` and `0` at the distance `r`. -/
theorem exists_plateau {L : ℝ} (hL : 0 < L) (q : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ L / 2) :
    ∃ b : Test L, (∀ x, 0 ≤ b.1 x ∧ b.1 x ≤ 1) ∧ (∀ x, circDist L x q ≤ r / 2 → b.1 x = 1) ∧ ∀ x, r ≤ circDist L x q → b.1 x = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.cos (2 * Real.pi * (r / 2) / L) - Real.cos (2 * Real.pi * r / L) := ⟨_, rfl⟩
  have k : ∀ d : ℝ, 0 ≤ d → d ≤ L / 2 → 2 * Real.pi * d / L ∈ Icc 0 Real.pi := fun d h1 h2 => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hL]
    nlinarith [Real.pi_pos]
  have mono : ∀ {d e : ℝ}, 0 ≤ d → d ≤ e → e ≤ L / 2 → Real.cos (2 * Real.pi * e / L) ≤ Real.cos (2 * Real.pi * d / L) := fun {d e} h0 h1 h2 =>
    Real.strictAntiOn_cos.antitoneOn (k d h0 (h1.trans h2)) (k e (h0.trans h1) h2) (by gcongr)
  have hc0 : 0 < c := by
    rw [hc, sub_pos]
    exact Real.strictAntiOn_cos (k _ (by positivity) (by linarith)) (k r hr.le hr') (by gcongr; linarith)
  have hd : ∀ x, 0 ≤ circDist L x q ∧ circDist L x q ≤ L / 2 := fun x => ⟨norm_nonneg _, by
    have := AddCircle.norm_le_half_period L (x := ((x - q : ℝ) : AddCircle L)) hL.ne'
    rwa [abs_of_pos hL] at this⟩
  refine ⟨⟨fun x => Real.smoothTransition ((Real.cos (2 * Real.pi * (x - q) / L) - Real.cos (2 * Real.pi * r / L)) / c), Real.smoothTransition.contDiff.comp (by fun_prop), fun x => ?_⟩, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have e : 2 * Real.pi * (x + L - q) / L = 2 * Real.pi * (x - q) / L + 2 * Real.pi := by field_simp; ring
    show Real.smoothTransition _ = Real.smoothTransition _
    rw [e, Real.cos_add_two_pi]
  · refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div hc0, hc, cos_circ hL]
    exact sub_le_sub_right (mono (hd x).1 hx (by linarith)) _
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hc0.le)
    rw [cos_circ hL, sub_nonpos]
    exact mono hr.le hx (hd x).2

/-! ## 2. From the law tested on an arc to the law at a point -/

section weak
variable {L τ₀ τ₁ : ℝ} {A B : ℝ × ℝ → ℝ}

/-- **The law tested with one function on the circle, at every time.** -/
theorem law_tested (hL : 0 < L) (hA : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 A r) (hB : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 B r) (pB : ∀ t θ, B (t, θ + L) = B (t, θ)) (h : Test L)
    (H : ∀ σ τ, τ₀ < σ → σ < τ → τ < τ₁ → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo σ τ →
      ∫ t in σ..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * A (t, θ) = ∫ t in σ..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * B (t, θ))
    {t : ℝ} (ht : t ∈ Ioo τ₀ τ₁) : ∫ θ in (0 : ℝ)..L, h.1 θ * (fderiv ℝ A (t, θ) (1, 0) - Real.exp (-2 * t) * fderiv ℝ B (t, θ) (0, 1)) = 0 := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → ℝ, D = fun r => fderiv ℝ A r (1, 0) - Real.exp (-2 * r.1) * fderiv ℝ B r (0, 1) := ⟨_, rfl⟩
  have cA := continuousOn_partial hA (1, 0)
  have cB := continuousOn_partial hB (0, 1)
  have cD : ContinuousOn D (Ioo τ₀ τ₁ ×ˢ univ) := by rw [hD]; exact cA.sub ((by fun_prop : Continuous fun r : ℝ × ℝ => Real.exp (-2 * r.1)).continuousOn.mul cB)
  suffices hs : ∫ θ in (0 : ℝ)..L, h.1 θ * D (t, θ) = 0 by rw [hD] at hs; exact hs
  obtain ⟨σ, h0, h01⟩ := exists_between ht.1
  obtain ⟨τ, h12, h1⟩ := exists_between ht.2
  have hστ := h01.trans h12
  have hsub : Icc σ τ ⊆ Ioo τ₀ τ₁ := fun s hs => ⟨h0.trans_le hs.1, hs.2.trans_lt h1⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => ∫ θ in (0 : ℝ)..L, h.1 θ * D (max σ (min τ t), θ) := ⟨_, rfl⟩
  have hcl : ∀ s, max σ (min τ s) ∈ Icc σ τ := fun s => ⟨le_max_left _ _, max_le hστ.le (min_le_left _ _)⟩
  have hcl' : ∀ s ∈ Icc σ τ, max σ (min τ s) = s := fun s hs => by rw [min_eq_right hs.2, max_eq_right hs.1]
  have cG : Continuous G := by
    rw [hG]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s θ => h.1 θ * D (max σ (min τ s), θ)) ?_ 0 L
    exact (h.2.1.continuous.comp continuous_snd).mul (cD.comp_continuous (f := fun p : ℝ × ℝ => (max σ (min τ p.1), p.2)) (by fun_prop) fun p => ⟨hsub (hcl p.1), mem_univ _⟩)
  have hz : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo σ τ → ∫ s, φ s • G s = 0 := by
    intro φ hφ _ hs
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := σ) (b := τ) fun s hsG => Ioo_subset_Ioc_self (hs (subset_tsupport _ fun e => hsG (by simp [e])))]
    have e1 : ∫ s in σ..τ, deriv φ s * ∫ θ in (0 : ℝ)..L, h.1 θ * A (s, θ) = -∫ s in σ..τ, φ s * ∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ A (s, θ) (1, 0) := by
      have c1 : ContinuousOn (fun p : ℝ × ℝ => deriv φ p.1 * (h.1 p.2 * A p)) (Icc σ τ ×ˢ univ) := by
        have := (hφ.continuous_deriv (by simp)); have := h.2.1.continuous
        exact (by fun_prop : Continuous fun p : ℝ × ℝ => deriv φ p.1).continuousOn.mul ((by fun_prop : Continuous fun p : ℝ × ℝ => h.1 p.2).continuousOn.mul
          fun p hp => (hA p (hsub hp.1)).continuousAt.continuousWithinAt)
      have c2 : ContinuousOn (fun p : ℝ × ℝ => φ p.1 * (h.1 p.2 * fderiv ℝ A p (1, 0))) (Icc σ τ ×ˢ univ) := by
        have := hφ.continuous; have := h.2.1.continuous
        exact (by fun_prop : Continuous fun p : ℝ × ℝ => φ p.1).continuousOn.mul ((by fun_prop : Continuous fun p : ℝ × ℝ => h.1 p.2).continuousOn.mul (cA.mono (prod_mono hsub le_rfl)))
      simp only [← intervalIntegral.integral_const_mul]
      rw [swap_slab hστ.le hL.le c1, swap_slab hστ.le hL.le c2, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have e2 := parts_t hA h0 hστ h1 hφ hs θ
      have e3 : ∀ (a : ℝ → ℝ) (b : ℝ → ℝ), ∫ s in σ..τ, a s * (h.1 θ * b s) = h.1 θ * ∫ s in σ..τ, a s * b s := fun a b => by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ => by ring
      show ∫ s in σ..τ, deriv φ s * (h.1 θ * A (s, θ)) = -∫ s in σ..τ, φ s * (h.1 θ * fderiv ℝ A (s, θ) (1, 0))
      rw [e3 (deriv φ) fun s => A (s, θ), e3 φ fun s => fderiv ℝ A (s, θ) (1, 0), e2, mul_neg]
    have e4 := H σ τ h0 hστ h1 φ hφ hs
    rw [e1] at e4
    have cc : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F (Ioo τ₀ τ₁ ×ˢ univ) → ContinuousOn (fun s => ∫ θ in (0 : ℝ)..L, h.1 θ * F (s, θ)) (uIcc σ τ) := fun {F} hF => by
      have c3 : Continuous fun s => ∫ θ in (0 : ℝ)..L, h.1 θ * F (max σ (min τ s), θ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s θ => h.1 θ * F (max σ (min τ s), θ))
          ((h.2.1.continuous.comp continuous_snd).mul (hF.comp_continuous (f := fun p : ℝ × ℝ => (max σ (min τ p.1), p.2)) (by fun_prop) fun p => ⟨hsub (hcl p.1), mem_univ _⟩)) 0 L
      refine c3.continuousOn.congr fun s hs => ?_
      rw [uIcc_of_le hστ.le] at hs
      simp only [hcl' s hs]
    have i1 : IntervalIntegrable (fun s => φ s * ∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ A (s, θ) (1, 0)) volume σ τ := (hφ.continuous.continuousOn.mul (cc cA)).intervalIntegrable
    have i2 : IntervalIntegrable (fun s => φ s * Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ B (s, θ) (0, 1)) volume σ τ :=
      ((hφ.continuous.mul (by fun_prop)).continuousOn.mul (cc cB)).intervalIntegrable
    have e5 : ∫ s in σ..τ, φ s * Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * B (s, θ) = -∫ s in σ..τ, φ s * Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, h.1 θ * fderiv ℝ B (s, θ) (0, 1) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hστ.le] at hs
      show _ * _ = -(_ * _)
      rw [parts_θ hB pB h (hsub hs), mul_neg]
    rw [e5, neg_inj, ← sub_eq_zero, ← intervalIntegral.integral_sub i1 i2] at e4
    rw [← e4]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hστ.le] at hs
    have hs' := hsub hs
    have j1 : IntervalIntegrable (fun θ => h.1 θ * fderiv ℝ A (s, θ) (1, 0)) volume 0 L := (h.2.1.continuous.mul (slab_line cA hs')).intervalIntegrable 0 L
    have j2 : IntervalIntegrable (fun θ => Real.exp (-2 * s) * (h.1 θ * fderiv ℝ B (s, θ) (0, 1))) volume 0 L := (continuous_const.mul (h.2.1.continuous.mul (slab_line cB hs'))).intervalIntegrable 0 L
    show φ s * G s = φ s * _ - φ s * Real.exp (-2 * s) * _
    rw [mul_assoc, ← mul_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub j1 j2]
    simp only [hG, hcl' s hs, hD]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ => by ring
  have h2 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (cG.locallyIntegrable.locallyIntegrableOn (Ioo σ τ)) hz
  have h3 := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 h2 : G =ᵐ[volume.restrict (Ioo σ τ)] fun _ => 0) isOpen_Ioo cG.continuousOn continuousOn_const ⟨h01, h12⟩
  simpa only [hG, hcl' t ⟨h01.le, h12.le⟩] using h3

/-- **A conservation law tested on an arc holds at the middle of the arc.** -/
theorem law_on_arc (hL : 0 < L) (hA : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 A r) (hB : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 1 B r) (pA : ∀ t θ, A (t, θ + L) = A (t, θ)) (pB : ∀ t θ, B (t, θ + L) = B (t, θ))
    {q s : ℝ} (hs : 0 < s) (h1 : s ≤ q) (h2 : s ≤ L - q)
    (H : ∀ σ τ, τ₀ < σ → σ < τ → τ < τ₁ → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo σ τ → ∀ h : Test L, (∀ y ∈ Icc 0 L, y ∉ Icc (q - s) (q + s) → h.1 y = 0) →
      ∫ t in σ..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * A (t, θ) = ∫ t in σ..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * B (t, θ))
    {t : ℝ} (ht : t ∈ Ioo τ₀ τ₁) : fderiv ℝ A (t, q) (1, 0) = Real.exp (-2 * t) * fderiv ℝ B (t, q) (0, 1) := by
  have per : ∀ {F : ℝ × ℝ → ℝ}, (∀ t θ, F (t, θ + L) = F (t, θ)) → ∀ (v : ℝ × ℝ) (t θ : ℝ), fderiv ℝ F (t, θ + L) v = fderiv ℝ F (t, θ) v := fun {F} hF v t θ => by
    have e : (fun r : ℝ × ℝ => F (r + (0, L))) = F := funext fun r => by rw [show r + (0, L) = (r.1, r.2 + L) by ext <;> simp]; exact hF r.1 r.2
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (t, θ)) (0, L)
    rw [e] at h1
    rw [h1]; simp
  obtain ⟨k, -, hk1, hk0⟩ := exists_plateau hL q hs (by linarith)
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun θ => fderiv ℝ A (t, θ) (1, 0) - Real.exp (-2 * t) * fderiv ℝ B (t, θ) (0, 1) := ⟨_, rfl⟩
  have cD : Continuous D := by rw [hD]; exact (slab_line (continuousOn_partial hA (1, 0)) ht).sub (continuous_const.mul (slab_line (continuousOn_partial hB (0, 1)) ht))
  have key := eq_zero_of_tests hL (D := fun θ => k.1 θ * D θ) (k.2.1.continuous.mul cD) (fun θ => by show k.1 (θ + L) * D (θ + L) = _; rw [k.2.2, hD]; simp only [per pA, per pB]) (fun h => by
    have h3 := law_tested hL hA hB pB (⟨fun x => h.1 x * k.1 x, h.2.1.mul k.2.1, fun x => by show h.1 (x + L) * k.1 (x + L) = _; rw [h.2.2, k.2.2]⟩ : Test L) (fun σ τ a b c φ hφ hφs => H σ τ a b c φ hφ hφs _ fun y hy hy' => by
      show h.1 y * k.1 y = 0
      rw [hk0 y (not_lt.1 fun hc => hy' ?_), mul_zero]
      have h4 := abs_lt.1 (circ_near hL h1 h2 hy hc)
      exact ⟨by linarith, by linarith⟩) ht
    refine Eq.trans ?_ h3
    rw [hD]
    exact intervalIntegral.integral_congr fun θ _ => (mul_assoc _ _ _).symm) q
  have h5 : k.1 q = 1 := hk1 q (by rw [circDist, sub_self]; simp; positivity)
  simp only [h5, one_mul, hD] at key
  exact sub_eq_zero.1 key

end weak

/-! ## 3. The equation at a point, near a point, and at limits of points -/

/-- The equation at a point depends on the map near the point only. -/
theorem waveAt_congr {F G : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (h : WaveAt F r) (e : F =ᶠ[𝓝 r] G) : WaveAt G r := by
  have e1 : ∀ v, fderiv ℝ F r v = fderiv ℝ G r v := fun v => by rw [e.fderiv_eq]
  have e2 : ∀ v, dd v F r = dd v G r := fun v => by
    have : (fun x => fderiv ℝ F x v) =ᶠ[𝓝 r] fun x => fderiv ℝ G x v := e.fderiv.mono fun x hx => by show fderiv ℝ F x v = fderiv ℝ G x v; rw [hx]
    rw [dd, dd, this.fderiv_eq]
  have e3 := e.self_of_nhds
  exact ⟨h.smooth.congr_of_eventuallyEq e.symm, e3 ▸ h.upper, by rw [← e2, ← e2, ← e1, ← e1, ← e3]; exact h.eqn⟩

/-- A shift along the circle that keeps the map keeps the equation. -/
theorem waveAt_shift {Z : ℝ × ℝ → ℂ} {a : ℝ} (hp : ∀ t θ, Z (t, θ + a) = Z (t, θ)) {t θ : ℝ} (h : WaveAt Z (t, θ + a)) : WaveAt Z (t, θ) := by
  have e0 : ∀ {F : ℝ × ℝ → ℂ}, (∀ t θ, F (t, θ + a) = F (t, θ)) → (fun r : ℝ × ℝ => F (r + (0, a))) = F := fun {F} hF => funext fun r => by
    rw [show r + (0, a) = (r.1, r.2 + a) by ext <;> simp]; exact hF r.1 r.2
  have ea : ((t, θ) : ℝ × ℝ) + (0, a) = (t, θ + a) := by ext <;> simp
  have per : ∀ {F : ℝ × ℝ → ℂ}, (∀ t θ, F (t, θ + a) = F (t, θ)) → ∀ (v : ℝ × ℝ) (t θ : ℝ), fderiv ℝ F (t, θ + a) v = fderiv ℝ F (t, θ) v := fun {F} hF v t θ => by
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (t, θ)) (0, a)
    rw [e0 hF] at h1
    rw [h1]; simp
  have e2 : ∀ v, dd v Z (t, θ + a) = dd v Z (t, θ) := fun v => per (F := fun r => fderiv ℝ Z r v) (fun t θ => per hp v t θ) v t θ
  have he := h.eqn
  have hs : ContDiffAt ℝ 2 Z (t, θ) := by
    have h1 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ => Z (r + (0, a))) (t, θ) := ContDiffAt.comp (t, θ) (by rw [ea]; exact h.smooth) (by fun_prop)
    rwa [e0 hp] at h1
  rw [e2, e2, per hp, per hp, hp] at he
  exact ⟨hs, by have := h.upper; rwa [hp] at this, he⟩

theorem continuousAt_dd {Z : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (h : ContDiffAt ℝ 2 Z r) (v : ℝ × ℝ) : ContinuousAt (fun r => dd v Z r) r ∧ ContinuousAt (fun r => fderiv ℝ Z r v) r := by
  have h1 : ContDiffAt ℝ 1 (fun r => fderiv ℝ Z r v) r := (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact ⟨((h1.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const, h1.continuousAt⟩

/-- **The equation passes to limits of points.** -/
theorem waveAt_closure {Z : ℝ × ℝ → ℂ} {r : ℝ × ℝ} (h : ContDiffAt ℝ 2 Z r) (hu : 0 < (Z r).im) (hf : ∃ᶠ s in 𝓝 r, WaveAt Z s) : WaveAt Z r := by
  refine ⟨h, hu, sub_eq_zero.1 ?_⟩
  have c0 : ContinuousAt (fun r => ((Z r).im : ℂ)) r := (Complex.continuous_ofReal.comp Complex.continuous_im).continuousAt.comp h.continuousAt
  have hy : ((Z r).im : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have ce : ContinuousAt (fun r : ℝ × ℝ => (Real.exp (-r.1) : ℂ) ^ 2) r := by fun_prop
  have cG : ContinuousAt (fun r => dd (1, 0) Z r - ((Real.exp (-r.1) : ℂ) ^ 2 * dd (0, 1) Z r - Complex.I / ((Z r).im : ℂ) * (fderiv ℝ Z r (1, 0) ^ 2 - (Real.exp (-r.1) : ℂ) ^ 2 * fderiv ℝ Z r (0, 1) ^ 2))) r :=
    (continuousAt_dd h _).1.sub ((ce.mul (continuousAt_dd h _).1).sub ((continuousAt_const.div c0 hy).mul (((continuousAt_dd h _).2.pow 2).sub (ce.mul ((continuousAt_dd h _).2.pow 2)))))
  exact isClosed_singleton.mem_of_frequently_of_tendsto (hf.mono fun s hs => by rw [mem_singleton_iff]; exact sub_eq_zero.2 hs.eqn) cG

/-! ## 4. A point off the walls -/

set_option maxHeartbeats 1000000 in
/-- **At a point that some relabelling puts in the open table, what states of bounded energy follow solves the wave map equation.** -/
theorem waveAt_off {L τ₀ τ₁ : ℝ} (hL : 0 < L) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n))
    {x : ∀ ħ, HU (ptsN ħ)} (hx : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc τ₀ τ₁, ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ t) q ≤ E)
    {u : ℝ × ℝ → ℍ} (hu : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 (fun r => (u r : ℂ)) r) (pu : ∀ t θ, u (t, θ + L) = u (t, θ))
    (hf : ∀ t ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪V ħ (ptsN ħ) t 0 (x ħ), UnfoldedLattice.phaseU (smear L (fun _ => obsO) (ptsN ħ) v h) (V ħ (ptsN ħ) t 0 (x ħ))⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (u (t, θ)) : ℝ) : ℂ) * Complex.I))))
    {t₀ θ₀ : ℝ} (ht₀ : t₀ ∈ Ioo τ₀ τ₁) (hθ₀ : θ₀ ∈ Ioo 0 L) {g : W} (hg : g • u (t₀, θ₀) ∈ tile) : WaveAt (fun r => (u r : ℂ)) (t₀, θ₀) := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ × ℝ → ℂ, U = fun r => ((g • u r : ℍ) : ℂ) := ⟨_, rfl⟩
  have sU : ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 U r := fun r hr => by rw [hU]; exact contDiffAt_smul g (hu r hr)
  have pU : ∀ t, Function.Periodic (fun θ => U (t, θ)) L := fun t θ => by simp only [hU, pu]
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = U (t₀, θ₀) := ⟨_, rfl⟩
  have hin : w₀ ∈ EinsteinLimit.tileC := by rw [hw₀, hU]; exact coe_mem_tileC.2 hg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 EinsteinLimit.isOpen_tileC w₀ hin
  obtain ⟨δ₁, hδ₁, hc⟩ := Metric.continuousAt_iff.1 (sU (t₀, θ₀) ht₀).continuousAt r hr
  rw [← hw₀] at hc
  have q1 : 0 < t₀ - τ₀ := sub_pos.2 ht₀.1
  have q2 : 0 < τ₁ - t₀ := sub_pos.2 ht₀.2
  have q3 : 0 < θ₀ := hθ₀.1
  have q4 : 0 < L - θ₀ := sub_pos.2 hθ₀.2
  obtain ⟨δ, hδ, d1, d2, d3, d4, d5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ t₀ - τ₀ ∧ δ ≤ τ₁ - t₀ ∧ δ ≤ θ₀ ∧ δ ≤ L - θ₀ :=
    ⟨min δ₁ (min (t₀ - τ₀) (min (τ₁ - t₀) (min θ₀ (L - θ₀)))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hst : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ∈ Ioo τ₀ τ₁ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have near : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ θ, circDist L θ θ₀ < δ → ‖U (t, θ) - w₀‖ < r := fun t ht θ hθ => by
    rw [circDist, AddCircle.norm_eq] at hθ
    have h1 : U (t, θ - (round (L⁻¹ * (θ - θ₀)) : ℤ) * L) = U (t, θ) := (pU t).sub_int_mul_eq _
    rw [← h1, ← dist_eq_norm]
    refine hc ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨(abs_lt.2 ⟨by show -δ < t - t₀; linarith [ht.1], by show t - t₀ < δ; linarith [ht.2]⟩).trans_le d1, ?_⟩
    show |θ - (round (L⁻¹ * (θ - θ₀)) : ℤ) * L - θ₀| < δ₁
    rw [show θ - (round (L⁻¹ * (θ - θ₀)) : ℤ) * L - θ₀ = θ - θ₀ - (round (L⁻¹ * (θ - θ₀)) : ℤ) * L by ring]
    exact hθ.trans_le d1
  -- the universe blended into a constant one
  obtain ⟨b, hb01, hb1, hb0⟩ := exists_plateau hL θ₀ hδ (by linarith)
  obtain ⟨y, hy⟩ : ∃ y : ℝ × ℝ → ℂ, y = fun r => w₀ + (b.1 r.2 : ℂ) * (U r - w₀) := ⟨_, rfl⟩
  have iny : ∀ r : ℝ × ℝ, r.1 ∈ Ioo (t₀ - δ) (t₀ + δ) → y r ∈ EinsteinLimit.tileC := fun p hp => hball (by
    rw [Metric.mem_ball, dist_eq_norm, hy]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb01 p.2).1]
    rcases lt_or_ge (circDist L p.2 θ₀) δ with h | h
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hb01 p.2).2).trans_lt (near p.1 hp p.2 h)
    · rw [hb0 p.2 h, zero_mul]; exact hr)
  obtain ⟨wH, hwH⟩ : ∃ wH : ℝ × ℝ → ℍ, wH = fun r => UpperHalfPlane.ofComplex (y r) := ⟨_, rfl⟩
  have cwH : ∀ r : ℝ × ℝ, r.1 ∈ Ioo (t₀ - δ) (t₀ + δ) → (wH r : ℂ) = y r := fun p hp => by
    rw [hwH]; simp only [UpperHalfPlane.ofComplex_apply_of_im_pos (iny p hp).2.2.2]
  have strip : ∀ r : ℝ × ℝ, r.1 ∈ Ioo (t₀ - δ) (t₀ + δ) → ∀ᶠ s in 𝓝 r, s.1 ∈ Ioo (t₀ - δ) (t₀ + δ) := fun p hp => continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)
  have sw : ∀ r : ℝ × ℝ, r.1 ∈ Ioo (t₀ - δ) (t₀ + δ) → ContDiffAt ℝ 2 (fun r => (wH r : ℂ)) r := fun p hp => by
    have h1 : ContDiffAt ℝ 2 y p := by
      rw [hy]
      exact contDiffAt_const.add (((Complex.ofRealCLM.contDiff.comp ((by exact_mod_cast contDiff_infty.1 b.2.1 2 : ContDiff ℝ 2 b.1).comp contDiff_snd)).contDiffAt).mul ((sU p (hst _ hp)).sub contDiffAt_const))
    exact h1.congr_of_eventuallyEq ((strip p hp).mono fun s hs => cwH s hs)
  have pw : ∀ t θ, wH (t, θ + L) = wH (t, θ) := fun t θ => by
    have h1 : U (t, θ + L) = U (t, θ) := pU t θ
    rw [hwH, hy]; simp only [h1, show b.1 (θ + L) = b.1 θ from b.2.2 θ]
  have pwc : ∀ t θ, (wH (t, θ + L) : ℂ) = wH (t, θ) := fun t θ => by rw [pw]
  have pd : ∀ (v : ℝ × ℝ) (t θ : ℝ), fderiv ℝ (fun r => (wH r : ℂ)) (t, θ + L) v = fderiv ℝ (fun r => (wH r : ℂ)) (t, θ) v := fun v t θ => by
    have e : (fun r : ℝ × ℝ => (wH (r + (0, L)) : ℂ)) = fun r => (wH r : ℂ) := funext fun r => by rw [show r + (0, L) = (r.1, r.2 + L) by ext <;> simp]; exact pwc r.1 r.2
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun r => (wH r : ℂ)) (x := (t, θ)) (0, L)
    rw [e] at h1
    rw [h1]; simp
  have same : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ θ, circDist L θ θ₀ ≤ δ / 2 → wH (t, θ) = g • u (t, θ) := fun t ht θ hθ => UpperHalfPlane.ext (by
    have h1 := cwH (t, θ) ht
    rw [hy] at h1
    simp only [hb1 θ hθ, Complex.ofReal_one, one_mul, add_sub_cancel] at h1
    have h2 : U (t, θ) = ((g • u (t, θ) : ℍ) : ℂ) := by rw [hU]
    exact h1.trans h2)
  have circle : ∀ θ, |θ - θ₀| ≤ δ / 2 → circDist L θ θ₀ ≤ δ / 2 := fun θ h => by
    rw [circDist]
    exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L) (m := θ - θ₀)).trans (by rwa [Real.norm_eq_abs])
  have mid : (t₀ : ℝ) ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  -- the two laws at the point
  have wave : WaveAt (fun r => (wH r : ℂ)) (t₀, θ₀) := waveAt_of_laws (sw _ mid) (wH _).im_pos fun α β =>
    law_on_arc (A := fun r => cur α β (wH r) (dt (fun r => (wH r : ℂ)) r)) (B := fun r => cur α β (wH r) (dθ (fun r => (wH r : ℂ)) r)) hL
      (fun p hp => (cur_line (sw p hp) (wH p).im_pos.ne' α β (1, 0)).1) (fun p hp => (cur_line (sw p hp) (wH p).im_pos.ne' α β (0, 1)).1)
      (fun t θ => by simp only [dt, pw, pd]) (fun t θ => by simp only [dθ, pw, pd]) (q := θ₀) (s := δ / 4) (by positivity) (by linarith) (by linarith)
      (fun σ τ h0 h01 h1 φ hφ hs h hh => by
        have hI : ∀ t ∈ Icc σ τ, t ∈ Ioo (t₀ - δ) (t₀ + δ) := fun t ht => ⟨h0.trans_le ht.1, ht.2.trans_lt h1⟩
        have hJ : ∀ t ∈ Icc σ τ, t ∈ Icc τ₀ τ₁ := fun t ht => Ioo_subset_Icc_self (hst t (hI t ht))
        refine tested (Z₀ := θ₀ - δ / 2) (A₀ := θ₀ - 3 * δ / 8) (A₁ := θ₀ + 3 * δ / 8) (Z₁ := θ₀ + δ / 2) (a' := τ₀) (b' := τ₁) hL h01 (by linarith) (by linarith) hV
          ⟨fun p hp => sw p (hI _ hp), fun t _ θ => pwc t θ, fun t ht θ => by rw [cwH (t, θ) (hI t ht)]; exact iny _ (hI t ht)⟩
          ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith) (by linarith) hx hE (fun t ht v h hh => ?_) α β hφ hs hh
        have e : (∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (wH (t, θ))) = ∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (u (t, θ)) := intervalIntegral.integral_congr fun θ hθ => by
          rw [uIcc_of_le hL.le] at hθ
          show _ * _ = _ * _
          by_cases h3 : θ ∈ Icc (θ₀ - δ / 2) (θ₀ + δ / 2)
          · rw [same t (hI t ht) θ (circle θ (abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩)), (obsO v).2 g]
          · rw [hh θ hθ h3, zero_mul, zero_mul]
        rw [e]
        exact hf t (hJ t ht) v h) mid
  have h5 : (fun r => (wH r : ℂ)) =ᶠ[𝓝 (t₀, θ₀)] fun r => ((g • u r : ℍ) : ℂ) := by
    have h6 : ∀ᶠ s : ℝ × ℝ in 𝓝 (t₀, θ₀), |s.2 - θ₀| < δ / 2 := (by fun_prop : Continuous fun s : ℝ × ℝ => |s.2 - θ₀|).continuousAt.eventually (gt_mem_nhds (by simp; positivity))
    filter_upwards [strip (t₀, θ₀) mid, h6] with s h7 h8
    exact congrArg _ (same s.1 h7 s.2 (circle s.2 h8.le))
  have h9 := waveAt_smul g⁻¹ (w := fun r => g • u r) (waveAt_congr wave h5)
  simpa only [inv_smul_smul] using h9

/-! ## 5. The second half of Root II on this lattice -/

/-- **No open piece of space and time lies on the walls**: every event is a limit of events whose point some relabelling puts in the open table. -/
def OffWalls (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop := ∀ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → r ∈ closure {s : ℝ × ℝ | ∃ g : W, g • gowdyPt P P' (Gowdy.pt s.1 s.2) ∈ tile}

/-- **What states of bounded energy of this lattice follow solves Einstein's field equations for `P` and `P'`.** -/
def OnlySolutionsU (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) : Prop := ∀ (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (x : ∀ ħ, HU (N ħ)),
  (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) →
  (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  OffWalls P P' τ₀ τ₁ → FollowsU L f V N x P P' τ₀ τ₁ → FieldEquations P P' {r | r 0 ∈ Ioo τ₀ τ₁}

/-- The field at the time `τ`, in the state at the time `τ`. -/
theorem latFieldU_expect {L ħ : ℝ} {n : ℕ} {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) (f : ℕ → Obs) (x : HU n) (τ : ℝ) (v : ℕ) (h : Test L) :
    ⟪x, latFieldU n (fun _ _ => f) V (τ, v, h) x⟫_ℂ = ⟪V τ 0 x, UnfoldedLattice.phaseU (smear L (fun _ => f) n v h) (V τ 0 x)⟫_ℂ := by
  have e2 : V 0 τ (V τ 0 x) = x := by
    have := congrArg (fun S : HU n ≃ₗᵢ[ℂ] HU n => S x) (hV.comp 0 τ 0)
    rw [hV.refl] at this
    exact this
  have e3 := (V 0 τ).inner_map_map (V τ 0 x) (UnfoldedLattice.phaseU (smear L (fun _ => f) n v h) (V τ 0 x))
  rw [e2] at e3
  exact e3

/-- **The second half of Root II on the lattice relabelled together**, on `⌈ħ^(−1/49)⌉` points, for every family of evolutions: if unit states of bounded energy follow a periodic metric of class `C²` with no open piece on the walls, then the metric solves Einstein's field equations for `P` and `P'`. It may cross any walls. No hypothesis. -/
theorem onlySolutionsU {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : OnlySolutionsU L obsO V ptsN := by
  intro P P' τ₀ τ₁ x hP hP' pP pP' hoff hF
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
  have inner : ∀ t ∈ Ioo τ₀ τ₁, ∀ θ ∈ Ioo 0 L, WaveAt (fun r => (u r : ℂ)) (t, θ) := fun t ht θ hθ => by
    refine waveAt_closure (su _ ht) (u _).im_pos ?_
    have h1 := mem_closure_iff_frequently.1 (hoff (t, θ) ht)
    have h2 : ∀ᶠ s : ℝ × ℝ in 𝓝 (t, θ), s ∈ Ioo τ₀ τ₁ ×ˢ Ioo 0 L := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ht, hθ⟩
    refine (h1.and_eventually h2).mono ?_
    rintro ⟨s, y⟩ ⟨⟨g, hg⟩, hs, hy⟩
    exact waveAt_off hL hV hF.unit hE su pu hf hs hy (g := g) (by rw [hu]; exact hg)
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
      refine waveAt_shift (a := k * L) (fun t θ => ?_) (inner t ht _ ⟨lt_of_le_of_ne hk'.1 fun h => hy ⟨-k, ?_⟩, hk'.2⟩)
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

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.waveAt_off
#print axioms RH.GravityLaw.UnfoldedOnly.onlySolutionsU
