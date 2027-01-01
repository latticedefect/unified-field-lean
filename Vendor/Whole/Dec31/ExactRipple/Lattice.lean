import Vendor.Whole.Dec30.EinsteinLimit.VacLater

/-!
# The ripples of the quantum lattice: they are never made, and they never die

Tom, 2026-12-31, on the ripples: "the geometry might force it". `RH.ExactRipple.forced_le` has it for classical ripples on a flat table: their energy falls as `e^(−t)`, that of light. Here are the states of the interacting lattice, on the curved table.

States follow a solution `w` of the field equations (`Fw`: the smeared fields tend to those of `w`, the energy is bounded). Their energy is in the limit at least that of `w` (`Fw.form_limit`). What is more, `exE`, is the energy of ripples that the fields do not see.

* `Fw.bond_ge`, **`Fw.kin_low`**: each half of the energy, the bonds and the motion, is in the limit at least its half in `w`.
* **`Fw.ripple_le`**: the energy of the ripples does not grow. **`Fw.ripple_ge`**: it does not fall faster than `e^(−2t)`. The first law takes `2 ×` the bonds from the energy, and the bonds of the ripples are between nothing and all of it.
* **`Fw.ripple_between`**: if it has limits `A` at `s` and `B` at `t ≥ s`, then `e^(−2(t − s)) A ≤ B ≤ A`. Light, `e^(−(t − s)) A`, is the geometric mean of the two ends.
* **`Fw.no_ripple_iff`**: so states without ripples at one time have none at any time, earlier or later. `Fw.later` is the half for later times.

**Not here: the rate of light itself.** It needs as much motion as bonds in the ripples, in the mean over the time. For states of bounded energy that is not to be expected: a part of the state of vanishing weight can carry a finite energy far from `w`, all of it motion, and no field sees it. So a condition that the energy stays near `w` has to enter
(for instance `H` of bounded norm on the states), and then the virial law of the field `z − w(t, θ_j)`, which is not the field of a motion of the half plane.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

/-! ## 1. A rate that is not negative in the limit -/

/-- If the rate is bounded below, and at every time in the limit not negative, then the function does not fall in the limit. -/
theorem rise_limit {D d : ℝ → ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hd : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b, HasDerivAt (D ħ) (d ħ s) s ∧ -C ≤ d ħ s)
    (h : ∀ s ∈ Ico a b, ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), -η ≤ d ħ s) {η : ℝ} (hη : 0 < η) : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), D ħ a - η ≤ D ħ b := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ → ℝ, p = fun ħ s => min C (max 0 (-deriv (D ħ) s)) := ⟨_, rfl⟩
  have pm : ∀ ħ, Measurable (p ħ) := fun ħ => by rw [hp]; exact measurable_const.min (measurable_const.max (measurable_deriv (D ħ)).neg)
  have p0 : ∀ ħ s, 0 ≤ p ħ s := fun ħ s => by rw [hp]; exact le_min hC (le_max_left _ _)
  have pC : ∀ ħ s, p ħ s ≤ C := fun ħ s => by rw [hp]; exact min_le_left _ _
  have pi : ∀ ħ, IntervalIntegrable (p ħ) volume a b := fun ħ =>
    (intervalIntegrable_const (c := C)).mono_fun (pm ħ).aestronglyMeasurable (ae_of_all _ fun s => by show ‖p ħ s‖ ≤ ‖C‖; rw [Real.norm_of_nonneg (p0 ħ s), Real.norm_of_nonneg hC]; exact pC ħ s)
  have hlim : Tendsto (fun ħ => ∫ s in a..b, p ħ s) (𝓝[>] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := a) (b := b) (F := p) (f := fun _ => 0) (l := 𝓝[>] (0 : ℝ)) (fun _ => C)
      (.of_forall fun ħ => (pm ħ).aestronglyMeasurable) (.of_forall fun ħ => ae_of_all _ fun s _ => by rw [Real.norm_of_nonneg (p0 ħ s)]; exact pC ħ s) intervalIntegrable_const
      (by
        have hb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hb] with s hs hs'
        rw [uIoc_of_le hab] at hs'
        have hs1 : s ∈ Ico a b := ⟨hs'.1.le, lt_of_le_of_ne hs'.2 hs⟩
        refine Metric.tendsto_nhds.2 fun η hη => ?_
        filter_upwards [hd, h s hs1 (η / 2) (by positivity)] with ħ h1 h2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (p0 ħ s), hp]
        refine (min_le_right _ _).trans_lt ?_
        rw [(h1 s (Ico_subset_Icc_self hs1)).1.deriv]
        exact (max_le (by positivity) (by linarith : -d ħ s ≤ η / 2)).trans_lt (by linarith))
    simpa using this
  filter_upwards [hd, hlim.eventually (gt_mem_nhds hη)] with ħ h1 h2
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (a := a) (b := b) hab (g := fun s => -D ħ s) (g' := fun s => -d ħ s) (φ := p ħ)
    (fun s hs => (h1 s hs).1.neg.continuousAt.continuousWithinAt) (fun s hs => (h1 s (Ioo_subset_Icc_self hs)).1.neg.hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (pi ħ)) fun s hs => by
      have h3 := h1 s (Ioo_subset_Icc_self hs)
      rw [hp]
      show -d ħ s ≤ min C (max 0 (-deriv (D ħ) s))
      rw [h3.1.deriv]
      exact le_min (by linarith [h3.2]) (le_max_right _ _)
  linarith

/-! ## 2. The two halves of the energy -/

universe u

variable {κ : Type u} {T : WaveSystem κ} {L σ τ : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {wH : ℝ × ℝ → ℍ} {x : ∀ ħ, HN (ptsN ħ + 1)} {E : ℝ}

/-- The energy of the motion of a vector of the form domain, in the units of the classical lattice. -/
def motE (L ħ : ℝ) {n : ℕ} (q : QN (n + 1)) : ℝ := ħ ^ 2 * dens₀ L n * energyN (n + 1) 0 q

/-- The energy of the bonds. -/
def bonE (L s : ℝ) {n : ℕ} (y : HN (n + 1)) : ℝ := Real.exp (-2 * s) * (dens₀ L n * meanV y)

/-- The energy is that of the motion and that of the bonds. -/
theorem totE_split (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) {n : ℕ} (q : QN (n + 1)) : totE L ħ s q = motE L ħ q + bonE L s (embN (n + 1) q) := by
  have hε : eps (gRen (fun _ _ => 1) ħ) n s = Real.exp (-2 * s) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s = ħ ^ 2 * dens₀ L n := by rw [gRen_rate n (by simpa using hħ) hL, dens₀]; ring
  rw [totE, hr, hε, motE, bonE, energyN, energyN, meanV]
  field_simp
  ring

theorem motE_nonneg (hL : 0 < L) (ħ : ℝ) {n : ℕ} (q : QN (n + 1)) : 0 ≤ motE L ħ q := by
  refine mul_nonneg (mul_nonneg (sq_nonneg _) (dens₀_nonneg hL n)) ?_
  rw [energyN, zero_mul, add_zero]
  exact Finset.sum_nonneg fun i _ => by positivity

theorem bonE_nonneg (hL : 0 < L) (s : ℝ) {n : ℕ} (y : HN (n + 1)) : 0 ≤ bonE L s y := mul_nonneg (Real.exp_pos _).le (mul_nonneg (dens₀_nonneg hL n) (meanV_nonneg _))

/-- **The bonds of the states have in the limit at least the energy of the slope of the path.** -/
theorem Fw.bond_ge (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {s : ℝ} (hs : s ∈ Icc σ τ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 / 2 * (Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, pair (cw wH (s, θ)) (dθ (cw wH) (s, θ)) (dθ (cw wH) (s, θ))) - η ≤ bonE L s (V ħ (ptsN ħ) s 0 (x ħ)) := by
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := h.path.exists_cut hL
  have hU' : ∀ t ∈ Icc σ τ, ∀ θ, cw wH (t, θ) ∈ U := fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  obtain ⟨C, r₁, hC, hr₁, H1⟩ := bond_square hL hστ.le h.path hχ hU'
  obtain ⟨E₁, hE₁, htot, hfar⟩ := follow_prelim T hL h.flow h.path h.unit h.energy h.fields
  obtain ⟨p1, -, p3⟩ := ptsN_facts
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (-2 * s) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact Real.exp_pos _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ θ in (0 : ℝ)..L, pair (cw wH (s, θ)) (dθ (cw wH) (s, θ)) (dθ (cw wH) (s, θ)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = C * (W + E₁) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  obtain ⟨ρ, hρ0, hρ1, hρS⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r₁ ∧ S * ρ ≤ η / 2 := by
    refine ⟨min r₁ (η / (2 * (S + 1))), by positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hS0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hR : Tendsto (fun ħ => S * (ρ + 1 / ((ptsN ħ : ℝ) + 1)) + W * C * ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) s)) (V ħ (ptsN ħ) s 0 (x ħ))‖ ^ 2) (𝓝[>] 0) (𝓝 (S * ρ)) := by
    simpa using ((p1.const_add ρ).const_mul S).add (((hfar s hs ρ hρ0).pow 2).const_mul (W * C))
  filter_upwards [self_mem_nhdsWithin, htot, p3, hR.eventually (gt_mem_nhds (show S * ρ < η by linarith))] with ħ hħ htot hn hRħ
  have hħ : 0 < ħ := hħ
  obtain ⟨q, hq, hqE⟩ := htot s hs
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ρ + 1 / ((ptsN ħ : ℝ) + 1) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = dens₀ L (ptsN ħ) * meanV (V ħ (ptsN ħ) s 0 (x ħ)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) s)) (V ħ (ptsN ħ) s 0 (x ħ))‖ := ⟨_, rfl⟩
  have hu : ‖embN (ptsN ħ + 1) q‖ = 1 := by rw [hq, LinearIsometryEquiv.norm_map, h.unit ħ hħ]
  have b1 := mean_point_ge q hu (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) s)) (Y := Y) (a := C * ε) (b := 2 * dens₀ L (ptsN ħ) + C * ε * dens₀ L (ptsN ħ)) (c := C) fun z => by
    have a1 := H1 s hs (ptsN ħ) z ρ hn hρ0.le hρ1
    have a2 := bsq_nonneg (χ := χ) (w := cw wH) hL (ptsN ħ) s z
    rw [← hY, ← hε] at a1
    refine le_trans ?_ (le_of_eq (by ring : 2 * (dens₀ L (ptsN ħ) * coupling z) + C * ε * (1 + dens₀ L (ptsN ħ) * coupling z) + C * (far ρ (smp' L (ptsN ħ) (cw wH) s)).indicator (fun _ => 1) z = _))
    linarith
  rw [hq, ← hA] at b1
  have b3 : W * m ≤ E₁ := by
    have c1 := bond_le_total hL hħ s q
    rw [hq, ← hm, ← hW] at c1
    exact c1.trans hqE
  have b4 : Y ≤ C * ε + 2 * m + C * ε * m + C * A ^ 2 := by rw [hm]; linarith
  have b5 := mul_le_mul_of_nonneg_left b4 hW0.le
  have c2 : C * ε * (W * m) ≤ C * ε * E₁ := mul_le_mul_of_nonneg_left b3 (by positivity)
  rw [← hε, ← hA, hS] at hRħ
  rw [bonE, ← hm, ← hW, ← hY]
  linarith

/-- **The motion of the states has in the limit at least the energy of the velocity of the path**, at the first time. -/
theorem Fw.kin_low (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {q : ∀ ħ, QN (ptsN ħ + 1)} (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), embN (ptsN ħ + 1) (q ħ) = V ħ (ptsN ħ) σ 0 (x ħ)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 / 2 * (∫ θ in (0 : ℝ)..L, pair (cw wH (σ, θ)) (dt (cw wH) (σ, θ)) (dt (cw wH) (σ, θ))) - η ≤ motE L ħ (q ħ) := by
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  have hw := h.path
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := hw.exists_cut hL
  have hU' : ∀ t ∈ Icc σ τ, ∀ θ, cw wH (t, θ) ∈ U := fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  obtain ⟨D, r₂, hD, hr₂, H2⟩ := fsq_near hL hw (hw.along_dt hστ) hχ hU'
  obtain ⟨E₁, hE₁, htot, hfar⟩ := follow_prelim T hL h.flow h.path h.unit h.energy h.fields
  obtain ⟨p1, -, -⟩ := ptsN_facts
  -- functions of the core near the states, with the energy of the motion near
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ → ℝ, δ = fun ħ => if 0 < ħ then ħ else 1 := ⟨_, rfl⟩
  have hδ0 : ∀ ħ, 0 < δ ħ := fun ħ => by
    rw [hδ]; by_cases hh : 0 < ħ
    · simp only [if_pos hh]; exact hh
    · simp only [if_neg hh]; exact one_pos
  have hδlim : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    rw [hδ]; exact (if_pos hħ).symm
  choose F f1 f2 f3 using fun ħ => exists_core_near (q ħ) 0 (ħ ^ 2 * dens₀ L (ptsN ħ)) 0 (hδ0 ħ)
  have eK : ∀ ħ, ħ ^ 2 * dens₀ L (ptsN ħ) * energyN (ptsN ħ + 1) 0 (toQ (F ħ)) = kinE L ħ (F ħ) := fun ħ => by rw [energyN_toQ, zero_mul, add_zero, kinE]
  have hF : Tendsto (fun ħ => ‖cv none (F ħ) - V ħ (ptsN ħ) σ 0 (x ħ)‖) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hq.mono fun ħ hh => ?_) hδlim
    rw [← hh]; exact f1 ħ
  have hFE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ 2 * dens₀ L (ptsN ħ) * ∑ j, ∫ z, grad2 (F ħ) j z ∂muN (ptsN ħ + 1) ≤ E₁ + 1 := by
    filter_upwards [self_mem_nhdsWithin, htot, hq, hδlim.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h2 h4
    have hħ : 0 < ħ := hħ
    obtain ⟨q', a, b⟩ := h1 σ mσ
    have e : q ħ = q' := embN_injective (h2.trans a.symm)
    have b : totE L ħ σ (q ħ) ≤ E₁ := by rw [e]; exact b
    rw [totE_split hL hħ] at b
    have b' := bonE_nonneg hL σ (embN (ptsN ħ + 1) (q ħ))
    have h3 := (abs_le.1 (f2 ħ)).2
    rw [eK] at h3
    have e2 : ħ ^ 2 * dens₀ L (ptsN ħ) * ∑ j, ∫ z, grad2 (F ħ) j z ∂muN (ptsN ħ + 1) = kinE L ħ (F ħ) := rfl
    have e3 : ħ ^ 2 * dens₀ L (ptsN ħ) * energyN (ptsN ħ + 1) 0 (q ħ) = motE L ħ (q ħ) := rfl
    rw [e2]; rw [e3] at h3; linarith
  have hJ := h.current hL hστ hχ hρ₁ hU (hw.along_dt hστ) hF hFE
  obtain ⟨J, hJd⟩ : ∃ J : ℝ → ℝ, J = fun ħ => ħ * (∫ z, conj ((F ħ).1 (cz z)) * fderiv ℝ (F ħ).1 (cz z) (fun j => siteF L (ptsN ħ) χ (cw wH) (dt (cw wH)) σ z j) ∂muN (ptsN ħ + 1)).im := ⟨_, rfl⟩
  rw [← hJd] at hJ
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ θ in (0 : ℝ)..L, pair (cw wH (σ, θ)) (dt (cw wH) (σ, θ)) (dt (cw wH) (σ, θ)) := ⟨_, rfl⟩
  rw [← hX] at hJ ⊢
  -- the radius
  obtain ⟨r, hr0, hrlim, hfr⟩ := exists_radius (g := fun ρ ħ => if 0 < ρ then ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) σ)) (V ħ (ptsN ħ) σ 0 (x ħ))‖ else 0) fun ρ hρ => by
    simp only [if_pos hρ]; exact hfar σ mσ ρ hρ
  simp only [if_pos (hr0 _)] at hfr
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ε = fun ħ => r ħ + 1 / ((ptsN ħ : ℝ) + 1) := ⟨_, rfl⟩
  have hεlim : Tendsto ε (𝓝[>] 0) (𝓝 0) := by rw [hε]; simpa using hrlim.add p1
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun ħ => ‖indV (measurableSet_far (r ħ) (smp' L (ptsN ħ) (cw wH) σ)) (cv none (F ħ))‖ := ⟨_, rfl⟩
  have hflim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    rw [hf]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun ħ => norm_indV_sub _ _ (V ħ (ptsN ħ) σ 0 (x ħ))) ?_
    simpa using hF.add hfr
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun ħ => ‖cv none (F ħ)‖ ^ 2 := ⟨_, rfl⟩
  have hslim : Tendsto s (𝓝[>] 0) (𝓝 1) := by
    have a : Tendsto (fun ħ => ‖cv none (F ħ)‖) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hF)
      filter_upwards [self_mem_nhdsWithin] with ħ hħ
      rw [Real.dist_eq, ← h.unit ħ hħ, ← (V ħ (ptsN ħ) σ 0).norm_map (x ħ)]
      exact abs_norm_sub_norm_le _ _
    rw [hs]; simpa using a.pow 2
  have hlow : Tendsto (fun ħ => J ħ - ((X + D * ε ħ) * s ħ + 2 * D * f ħ ^ 2) / 2 - δ ħ) (𝓝[>] 0) (𝓝 (1 / 2 * X)) := by
    have l := (hJ.sub (((((hεlim.const_mul D).const_add X).mul hslim).add ((hflim.pow 2).const_mul (2 * D))).div_const 2)).sub hδlim
    have e : X - ((X + D * 0) * 1 + 2 * D * 0 ^ 2) / 2 - 0 = 1 / 2 * X := by ring
    rwa [e] at l
  filter_upwards [self_mem_nhdsWithin, hlow.eventually (lt_mem_nhds (show 1 / 2 * X - η < 1 / 2 * X by linarith)), hrlim.eventually (gt_mem_nhds hr₂)] with ħ hħ h1 h2
  have hħ : 0 < ħ := hħ
  have hm : (0 : ℝ) ≤ 1 / ((ptsN ħ : ℝ) + 1) := by positivity
  have hε0 : 0 ≤ ε ħ := by rw [hε]; exact add_nonneg (hr0 ħ).le hm
  have hεe : r ħ + 1 / ((ptsN ħ : ℝ) + 1) = ε ħ := by rw [hε]
  have hA : MeasurableSet (far (r ħ) (smp' L (ptsN ħ) (cw wH) σ)) := measurableSet_far _ _
  have hse : ‖cv none (F ħ)‖ ^ 2 = s ħ := by rw [hs]
  have hfe : ‖indV hA (cv none (F ħ))‖ = f ħ := by rw [hf]
  have b2 := kin_ge hL hχ σ (fun z => ((H2 σ mσ).2 _ z).1) (F ħ) hħ
  have b3 := int_point_le (F ħ) hA (a := X + D * ε ħ) (b := 0) (c := 2 * D) (int_fsq hL hχ σ (fun z => ((H2 σ mσ).2 _ z).1) (F ħ)) fun z => by
    rw [zero_mul, add_zero]
    by_cases hz : z ∈ far (r ħ) (smp' L (ptsN ħ) (cw wH) σ)
    · rw [indicator_of_mem hz]
      have a1 := ((H2 σ mσ).2 _ z).1
      have a2 := (abs_le.1 (H2 σ mσ).1).1
      rw [← hX] at a2
      have : 0 ≤ D * ε ħ := by positivity
      linarith
    · rw [indicator_of_notMem hz]
      have a1 := (abs_le.1 (((H2 σ mσ).2 _ z).2 (r ħ) (hr0 ħ).le h2.le fun j => by
        by_contra hc
        exact hz ⟨j, (not_le.1 hc).le⟩)).2
      rw [← hX, hεe] at a1
      linarith
  rw [hse, hfe, zero_mul, add_zero] at b3
  have b4 : J ħ ≤ kinE L ħ (F ħ) + (∫ z, fsq L (ptsN ħ) χ (cw wH) (dt (cw wH)) σ z * ‖(F ħ).1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1)) / 2 := by rw [hJd]; exact b2
  have h3 := (abs_le.1 (f2 ħ)).2
  rw [eK] at h3
  have e3 : ħ ^ 2 * dens₀ L (ptsN ħ) * energyN (ptsN ħ + 1) 0 (q ħ) = motE L ħ (q ħ) := rfl
  rw [e3] at h3
  linarith

/-! ## 3. The energy of the ripples -/

/-- **The energy of the ripples**: what the state has more than the path it follows. -/
def exE (L ħ : ℝ) {n : ℕ} (w : ℝ × ℝ → ℂ) (s : ℝ) (q : QN (n + 1)) : ℝ := totE L ħ s q - waveE L w s

/-- The rates of the energy of the states and of the path. -/
theorem Fw.rates (h : Fw T L σ τ V wH x E) (hL : 0 < L) {T0 : ℝ} (hZ : IsWave L T0 (cw wH)) (h0 : T0 < σ) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc σ τ,
      HasDerivAt (fun s => exE L ħ (cw wH) s (q ħ s)) (-2 * bonE L s (V ħ (ptsN ħ) s 0 (x ħ)) + Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, pair (cw wH (s, θ)) (dθ (cw wH) (s, θ)) (dθ (cw wH) (s, θ))) s := by
  filter_upwards [self_mem_nhdsWithin, hq] with ħ hħ hq s hs
  have hħ : 0 < ħ := hħ
  have hflow := h.flow ħ hħ (ptsN ħ)
  have e1 : ∀ s, totE L ħ s (q ħ s) = ħ * (ħ * (1 : ℝ) * ((ptsN ħ : ℝ) + 1) / (2 * L) * energyN (ptsN ħ + 1) (Real.exp (-2 * s) / (ħ * 1) ^ 2) (q ħ s)) := fun s => by
    rw [totE, gRen_eps (ptsN ħ) (by simpa using hħ.le), gRen_rate (ptsN ħ) (by simpa using hħ) hL]; ring
  have hd : HasDerivAt (fun s => totE L ħ s (q ħ s)) (-2 * bonE L s (V ħ (ptsN ħ) s 0 (x ħ))) s := by
    have a := ((gowdy_first_law T (Z := fun _ _ => 1) (by simpa using hħ) hL hflow (h.unit ħ hħ) (q := q ħ) hq s).1).const_mul ħ
    rw [show (fun s => totE L ħ s (q ħ s)) = _ from funext e1]
    refine a.congr_deriv ?_
    rw [bonE, dens₀]; field_simp
  exact (hd.sub (waveE_deriv hL hZ (h0.trans_le hs.1))).congr_deriv (by ring)

/-- **The energy of the ripples does not grow.** -/
theorem Fw.ripple_le (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {T0 : ℝ} (hZ : IsWave L T0 (cw wH)) (h0 : T0 < σ) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) {s t : ℝ} (hs : σ ≤ s) (hst : s ≤ t) (ht : t ≤ τ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ħ in 𝓝[>] (0 : ℝ), exE L ħ (cw wH) t (q ħ t) ≤ exE L ħ (cw wH) s (q ħ s) + η := by
  have hw := h.path
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := hw.exists_cut hL
  obtain ⟨D, _, hD, _, hDb⟩ := fsq_near hL hw hw.along_dθ hχ fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  have hsub : Icc s t ⊆ Icc σ τ := Icc_subset_Icc hs ht
  have hW0 : 0 < Real.exp (-2 * σ) := Real.exp_pos _
  have key := rise_limit (D := fun ħ s => -exE L ħ (cw wH) s (q ħ s)) (d := fun ħ s => 2 * (bonE L s (V ħ (ptsN ħ) s 0 (x ħ)) - 1 / 2 * (Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, pair (cw wH (s, θ)) (dθ (cw wH) (s, θ)) (dθ (cw wH) (s, θ)))))
    (C := Real.exp (-2 * σ) * D) hst (by positivity) (by
      filter_upwards [h.rates hL hZ h0 hq] with ħ h1 r hr
      refine ⟨(h1 r (hsub hr)).neg.congr_deriv (by ring), ?_⟩
      have a1 := bonE_nonneg hL r (V ħ (ptsN ħ) r 0 (x ħ))
      have a2 : Real.exp (-2 * r) * ∫ θ in (0 : ℝ)..L, pair (cw wH (r, θ)) (dθ (cw wH) (r, θ)) (dθ (cw wH) (r, θ)) ≤ Real.exp (-2 * σ) * D :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hDb r (hsub hr)).1) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hr.1])) hD)
      linarith) (fun r hr η' hη' => by
      filter_upwards [h.bond_ge hL hστ (hsub (Ico_subset_Icc_self hr)) (show 0 < η' / 2 by positivity)] with ħ h1
      linarith) hη
  filter_upwards [key] with ħ h1
  linarith

/-- **The energy of the ripples does not fall faster than `e^(−2t)`.** -/
theorem Fw.ripple_ge (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {T0 : ℝ} (hZ : IsWave L T0 (cw wH)) (h0 : T0 < σ) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) {s t : ℝ} (hs : σ ≤ s) (hst : s ≤ t) (ht : t ≤ τ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Real.exp (2 * s) * exE L ħ (cw wH) s (q ħ s) - η ≤ Real.exp (2 * t) * exE L ħ (cw wH) t (q ħ t) := by
  have hw := h.path
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := hw.exists_cut hL
  obtain ⟨D, _, hD, _, hDb⟩ := fsq_near hL hw (hw.along_dt hστ) hχ fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  have hsub : Icc s t ⊆ Icc σ τ := Icc_subset_Icc hs ht
  have hE0 : 0 < Real.exp (2 * τ) := Real.exp_pos _
  refine rise_limit (D := fun ħ s => Real.exp (2 * s) * exE L ħ (cw wH) s (q ħ s)) (d := fun ħ s => 2 * Real.exp (2 * s) * (motE L ħ (q ħ s) - 1 / 2 * ∫ θ in (0 : ℝ)..L, pair (cw wH (s, θ)) (dt (cw wH) (s, θ)) (dt (cw wH) (s, θ))))
    (C := Real.exp (2 * τ) * D) hst (by positivity) ?_ (fun r hr η' hη' => ?_) hη
  · filter_upwards [self_mem_nhdsWithin, h.rates hL hZ h0 hq, hq] with ħ hħ h1 h2 r hr
    have hħ : 0 < ħ := hħ
    have he : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * r) * 2) r := by simpa using ((hasDerivAt_id r).const_mul 2).exp
    refine ⟨(he.mul (h1 r (hsub hr))).congr_deriv ?_, ?_⟩
    · rw [exE, totE_split hL hħ, h2, waveE_split hw hστ (hsub hr)]; ring
    · have a1 := motE_nonneg hL ħ (q ħ r)
      have a2 := (le_abs_self _).trans (hDb r (hsub hr)).1
      have a3 : Real.exp (2 * r) ≤ Real.exp (2 * τ) := Real.exp_le_exp.2 (by linarith [(hsub hr).2])
      have a4 : Real.exp (2 * r) * D ≤ Real.exp (2 * τ) * D := mul_le_mul_of_nonneg_right a3 hD
      have a5 := mul_le_mul_of_nonneg_left a2 (Real.exp_pos (2 * r)).le
      have a6 := mul_nonneg (Real.exp_pos (2 * r)).le a1
      linarith
  · have hr2 : r < τ := hr.2.trans_le ht
    have h3 := (h.mono (hsub (Ico_subset_Icc_self hr)).1 le_rfl).kin_low hL hr2 (q := fun ħ => q ħ r) (hq.mono fun ħ hh => hh r) (show 0 < η' / (2 * Real.exp (2 * r)) by positivity)
    filter_upwards [h3] with ħ h4
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * Real.exp (2 * r) by positivity)
    have h6 : 2 * Real.exp (2 * r) * (η' / (2 * Real.exp (2 * r))) = η' := by field_simp
    linarith

/-- **The ripples of the lattice, between two times**: `e^(−2(t − s)) A ≤ B ≤ A`. The light of the classical ripples, `e^(−(t − s)) A`, is the geometric mean of the two ends. -/
theorem Fw.ripple_between (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {T0 : ℝ} (hZ : IsWave L T0 (cw wH)) (h0 : T0 < σ) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) {s t A B : ℝ} (hs : σ ≤ s) (hst : s ≤ t) (ht : t ≤ τ)
    (hA : Tendsto (fun ħ => exE L ħ (cw wH) s (q ħ s)) (𝓝[>] 0) (𝓝 A)) (hB : Tendsto (fun ħ => exE L ħ (cw wH) t (q ħ t)) (𝓝[>] 0) (𝓝 B)) : Real.exp (-2 * (t - s)) * A ≤ B ∧ B ≤ A := by
  constructor
  · have h1 : Real.exp (2 * s) * A ≤ Real.exp (2 * t) * B := le_of_forall_pos_le_add fun η hη => by
      have := le_of_tendsto_of_tendsto ((hA.const_mul (Real.exp (2 * s))).sub_const η) (hB.const_mul (Real.exp (2 * t))) (h.ripple_ge hL hστ hZ h0 hq hs hst ht hη)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * t)).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_mul, show -2 * t + 2 * s = -2 * (t - s) by ring] at h2
    exact h2
  · exact le_of_forall_pos_le_add fun η hη => le_of_tendsto_of_tendsto hB (hA.add_const η) (h.ripple_le hL hστ hZ h0 hq hs hst ht hη)

/-- **States without ripples at one time have none at any time.** -/
theorem Fw.no_ripple_iff (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {T0 : ℝ} (hZ : IsWave L T0 (cw wH)) (h0 : T0 < σ) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) {s t : ℝ} (hs : s ∈ Ico σ τ) (ht : t ∈ Ico σ τ) :
    Tendsto (fun ħ => totE L ħ s (q ħ s)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) s)) ↔ Tendsto (fun ħ => totE L ħ t (q ħ t)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) t)) := by
  -- an upper bound of the limit is enough
  have up : ∀ r ∈ Ico σ τ, (∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), exE L ħ (cw wH) r (q ħ r) ≤ η) → Tendsto (fun ħ => totE L ħ r (q ħ r)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) r)) := fun r hr hh => by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [hh (η / 2) (by positivity), ((h.mono hr.1 le_rfl).form_limit hL hr.2 (q := fun ħ => q ħ r) (hq.mono fun ħ h => h r)).1 (η / 2) (by positivity)] with ħ h1 h2
    rw [exE] at h1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have dn : ∀ r, Tendsto (fun ħ => totE L ħ r (q ħ r)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) r)) → ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), exE L ħ (cw wH) r (q ħ r) ≤ η := fun r hr η hη => by
    filter_upwards [hr.eventually (gt_mem_nhds (show waveE L (cw wH) r < waveE L (cw wH) r + η by linarith))] with ħ h1
    rw [exE]; linarith
  have main : ∀ a b, a ∈ Ico σ τ → b ∈ Ico σ τ → a ≤ b → (Tendsto (fun ħ => totE L ħ a (q ħ a)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) a)) ↔ Tendsto (fun ħ => totE L ħ b (q ħ b)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) b))) := fun a b ha hb hab => by
    refine ⟨fun h1 => up b hb fun η hη => ?_, fun h1 => up a ha fun η hη => ?_⟩
    · filter_upwards [dn a h1 (η / 2) (by positivity), h.ripple_le hL hστ hZ h0 hq ha.1 hab hb.2.le (show 0 < η / 2 by positivity)] with ħ h2 h3
      linarith
    · obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (2 * a) := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (2 * b) := ⟨_, rfl⟩
      have hA0 : 0 < A := hA ▸ Real.exp_pos _
      have hB0 : 0 < B := hB ▸ Real.exp_pos _
      filter_upwards [dn b h1 (A * η / (2 * B)) (by positivity), h.ripple_ge hL hστ hZ h0 hq ha.1 hab hb.2.le (show 0 < A * η / 2 by positivity)] with ħ h2 h3
      rw [← hA, ← hB] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 hB0.le
      have h5 : B * (A * η / (2 * B)) = A * η / 2 := by field_simp
      rw [h5] at h4
      exact le_of_mul_le_mul_left (by linarith) hA0
  rcases le_total s t with hst | hst
  · exact main s t hs ht hst
  · exact (main t s ht hs hst).symm

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Fw.kin_low
#print axioms RH.GravityLaw.EinsteinLimit.Fw.ripple_le
#print axioms RH.GravityLaw.EinsteinLimit.Fw.ripple_ge
#print axioms RH.GravityLaw.EinsteinLimit.Fw.ripple_between
#print axioms RH.GravityLaw.EinsteinLimit.Fw.no_ripple_iff
