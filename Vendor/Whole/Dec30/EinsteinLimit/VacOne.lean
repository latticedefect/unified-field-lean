import Vendor.Whole.Dec30.EinsteinLimit.VacState

/-!
# Energy and momentum at one time, in the limit

For sections 1 and 2 of `VACUUM.md`. `Fw T L σ τ V wH x E`: the states `x ħ` follow the path `wH` on the times `[σ, τ]` with energy at most `E`.
**`Fw.core_limit`**: for functions of the core near the states at the first time `σ`, the energy is in the limit at least that of the path; and if it tends to it, the momentum tends to `∮⟨w_θ, w_t⟩`, the momentum of the path.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

/-! ## Assembly 5: at one time -/

section onetime

/-- A path of points in complex coordinates. -/
abbrev cw (wH : ℝ × ℝ → ℍ) : ℝ × ℝ → ℂ := fun r => (wH r : ℂ)

/-- **States that follow a path on `[σ, τ]`**, with the evolutions of the lattices. -/
structure Fw {κ : Type*} (T : WaveSystem κ) (L σ τ : ℝ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (wH : ℝ × ℝ → ℍ) (x : ∀ ħ, HN (ptsN ħ + 1)) (E : ℝ) : Prop where
  flow : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)
  path : Path L σ τ (cw wH)
  unit : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1
  energy : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, EnergyLe T L ħ (ptsN ħ) t E (V ħ (ptsN ħ) t 0 (x ħ))
  fields : ∀ t ∈ Icc σ τ, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪x ħ, (latGowdy T L ħ (ptsN ħ) obsO (V ħ (ptsN ħ))).W t v h (x ħ)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (wH (t, θ)) : ℝ) : ℂ) * Complex.I)))

variable {κ : Type*} {T : WaveSystem κ} {L σ τ : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {wH : ℝ × ℝ → ℍ} {x : ∀ ħ, HN (ptsN ħ + 1)} {E : ℝ}

theorem Path.mono {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {σ' τ' : ℝ} (h1 : σ ≤ σ') (h2 : τ' ≤ τ) : Path L σ' τ' w :=
  ⟨fun r hr => hw.smooth r (Icc_subset_Icc h1 h2 hr), fun t ht => hw.periodic t (Icc_subset_Icc h1 h2 ht), fun t ht => hw.inside t (Icc_subset_Icc h1 h2 ht)⟩

theorem Fw.mono (h : Fw T L σ τ V wH x E) {σ' τ' : ℝ} (h1 : σ ≤ σ') (h2 : τ' ≤ τ) : Fw T L σ' τ' V wH x E :=
  ⟨h.flow, h.path.mono h1 h2, h.unit, h.energy.mono fun _ hh t ht => hh t (Icc_subset_Icc h1 h2 ht), fun t ht => h.fields t (Icc_subset_Icc h1 h2 ht)⟩

/-- A cut-off round a path. -/
theorem Path.exists_cut (hL : 0 < L) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) : ∃ (χ : ℂ → ℝ) (U : Set ℂ) (ρ₁ : ℝ), CutF χ U ∧ 0 < ρ₁ ∧ ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U := by
  have hKc : IsCompact (w '' (Icc σ τ ×ˢ Icc 0 L)) := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hw.cont.mono (prod_mono_right (subset_univ _)))
  obtain ⟨χ, U, hχ, hUK⟩ := exists_cutF hKc (by rintro _ ⟨r, hr, rfl⟩; exact hw.inside r.1 hr.1 r.2)
  have hU : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U := fun t ht θ => by
    have hp : Function.Periodic (fun θ => w (t, θ)) L := fun θ => hw.periodic t ht θ
    obtain ⟨y, hy, hy'⟩ := hp.exists_mem_Ico₀ hL θ
    have hy' : w (t, θ) = w (t, y) := hy'
    rw [hy']
    exact hUK ⟨(t, y), ⟨ht, Ico_subset_Icc_self hy⟩, rfl⟩
  obtain ⟨R, M, ρ₁, -, -, hρ₁, h⟩ := hw.exists_bounds hL hχ.isOpen hU
  exact ⟨χ, U, ρ₁, hχ, hρ₁, fun t ht θ => (h t ht θ).2.2⟩

/-- A radius that tends to zero, at which a family of quantities that tend to zero at each radius still does. -/
theorem exists_radius {g : ℝ → ℝ → ℝ} (h : ∀ ρ : ℝ, 0 < ρ → Tendsto (g ρ) (𝓝[>] 0) (𝓝 0)) : ∃ r : ℝ → ℝ, (∀ ħ, 0 < r ħ) ∧ Tendsto r (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun ħ => g (r ħ) ħ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨N, hN, hP⟩ := diagonal_nat (P := fun i k ħ => |g (1 / ((k : ℝ) + 1)) ħ| < 1 / ((i : ℝ) + 1)) fun i => ⟨0, fun k _ => by
    have := (h (1 / ((k : ℝ) + 1)) (by positivity)).abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))⟩
  refine ⟨fun ħ => 1 / ((N ħ : ℝ) + 1), fun ħ => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp hN, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  filter_upwards [hP i] with ħ hħ
  rw [Real.dist_eq, sub_zero]
  exact hħ.trans hi

variable {χ : ℂ → ℝ} {U : Set ℂ} {ρ₁ : ℝ} {u : ℝ × ℝ → ℂ}

/-- **The current of a field along the path**, in the limit: the product of the field with the velocity. -/
theorem Fw.current (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) (hχ : CutF χ U) (hρ₁ : 0 < ρ₁) (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - cw wH (t, θ)‖ ≤ ρ₁ → z ∈ U) (hu : Along L σ τ u)
    {F : ∀ ħ, Core (ptsN ħ + 1)} (hF : Tendsto (fun ħ => ‖cv none (F ħ) - V ħ (ptsN ħ) σ 0 (x ħ)‖) (𝓝[>] 0) (𝓝 0)) {E' : ℝ} (hFE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ 2 * dens₀ L (ptsN ħ) * ∑ j, ∫ z, grad2 (F ħ) j z ∂muN (ptsN ħ + 1) ≤ E') :
    Tendsto (fun ħ => ħ * (∫ z, conj ((F ħ).1 (cz z)) * fderiv ℝ (F ħ).1 (cz z) (fun j => siteF L (ptsN ħ) χ (cw wH) u σ z j) ∂muN (ptsN ħ + 1)).im) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, pair (cw wH (σ, θ)) (u (σ, θ)) (dt (cw wH) (σ, θ)))) := by
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  have hw0 : ∀ y, (cw wH (σ, y)).im ≠ 0 := fun y => (h.path.im_pos mσ y).ne'
  have hs : ∀ {v : ℝ × ℝ → ℂ}, Along L σ τ v → Continuous fun y => v (σ, y) := fun hv => continuous_iff_continuousAt.2 fun y => (hv.smooth (σ, y) mσ).continuousAt.comp (f := fun y : ℝ => (σ, y)) (by fun_prop)
  have cu := hs hu
  have cw' := hs h.path.along
  have ct := hs (h.path.along_dt hστ)
  have cB : Continuous fun y => fB (cw wH (σ, y)) (u (σ, y)) := (Complex.continuous_im.comp cu).div (Complex.continuous_im.comp cw') hw0
  have cA : Continuous fun y => fA (cw wH (σ, y)) (u (σ, y)) := (Complex.continuous_re.comp cu).sub (cB.mul (Complex.continuous_re.comp cw'))
  have pw := h.path.periodic σ mσ
  have pA : Function.Periodic (fun y => fA (cw wH (σ, y)) (u (σ, y))) L := fun y => by simp only [pw y, hu.periodic σ mσ y]
  have pB : Function.Periodic (fun y => fB (cw wH (σ, y)) (u (σ, y))) L := fun y => by simp only [pw y, hu.periodic σ mσ y]
  have cc : ∀ α β : ℝ, Continuous fun y => cur α β (cw wH (σ, y)) (dt (cw wH) (σ, y)) := fun α β => by
    unfold cur
    exact (Complex.continuous_re.comp ((Complex.continuous_conj.comp (continuous_const.add (continuous_const.mul cw'))).mul ct)).div ((Complex.continuous_im.comp cw').pow 2) fun y => pow_ne_zero 2 (hw0 y)
  have l1 := current_at T hL hστ h.flow h.path h.unit h.energy h.fields hχ hρ₁ hU 1 0 cA pA hF hFE
  have l2 := current_at T hL hστ h.flow h.path h.unit h.energy h.fields hχ hρ₁ hU 0 1 cB pB hF hFE
  have e : (∫ θ in (0 : ℝ)..L, fA (cw wH (σ, θ)) (u (σ, θ)) * cur 1 0 (cw wH (σ, θ)) (dt (cw wH) (σ, θ))) + (∫ θ in (0 : ℝ)..L, fB (cw wH (σ, θ)) (u (σ, θ)) * cur 0 1 (cw wH (σ, θ)) (dt (cw wH) (σ, θ))) =
      ∫ θ in (0 : ℝ)..L, pair (cw wH (σ, θ)) (u (σ, θ)) (dt (cw wH) (σ, θ)) := by
    refine (intervalIntegral.integral_add ((cA.mul (cc 1 0)).intervalIntegrable 0 L) ((cB.mul (cc 0 1)).intervalIntegrable 0 L)).symm.trans (intervalIntegral.integral_congr fun y _ => ?_)
    show fA (cw wH (σ, y)) (u (σ, y)) * cur 1 0 (cw wH (σ, y)) (dt (cw wH) (σ, y)) + fB (cw wH (σ, y)) (u (σ, y)) * cur 0 1 (cw wH (σ, y)) (dt (cw wH) (σ, y)) = _
    rw [← cur_split, cur_fld (hw0 y)]
  rw [← e]
  refine (l1.add l2).congr fun ħ => ?_
  rw [(im_siteF (L := L) (w := cw wH) (u := u) hχ σ (F ħ)).2, mul_add]

/-- The energy of a wave in its two parts. -/
theorem waveE_split {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) (hστ : σ < τ) {t : ℝ} (ht : t ∈ Icc σ τ) : waveE L w t = 1 / 2 * ((∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (dt w (t, θ)) (dt w (t, θ))) + Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ))) := by
  have hw0 : ∀ y, (w (t, y)).im ≠ 0 := fun y => (hw.im_pos ht y).ne'
  have hs : ∀ {v : ℝ × ℝ → ℂ}, Along L σ τ v → Continuous fun y => v (t, y) := fun hv => continuous_iff_continuousAt.2 fun y => (hv.smooth (t, y) ht).continuousAt.comp (f := fun y : ℝ => (t, y)) (by fun_prop)
  have cp : ∀ {v : ℝ × ℝ → ℂ}, Along L σ τ v → Continuous fun y => pair (w (t, y)) (v (t, y)) (v (t, y)) := fun hv => by
    unfold pair
    exact (Complex.continuous_re.comp ((Complex.continuous_conj.comp (hs hv)).mul (hs hv))).div ((Complex.continuous_im.comp (hs hw.along)).pow 2) fun y => pow_ne_zero 2 (hw0 y)
  rw [waveE]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_add (μ := volume) ((cp (hw.along_dt hστ)).intervalIntegrable 0 L) (((cp hw.along_dθ).const_mul (Real.exp (-2 * t))).intervalIntegrable 0 L)

theorem norm_indV_sub {N : ℕ} {A : Set (Fin N → ℍ)} (hA : MeasurableSet A) (f g : HN N) : ‖indV hA f‖ ≤ ‖f - g‖ + ‖indV hA g‖ := by
  have h1 : ∀ᵐ z ∂muN N, ‖(indV hA f : HN N) z‖ ≤ ‖(f - g : HN N) z‖ + ‖(indV hA g : HN N) z‖ := by
    filter_upwards [ind_ae hA f, ind_ae hA g, Lp.coeFn_sub f g] with z a b c
    rw [c, Pi.sub_apply]
    by_cases hz : z ∈ A
    · rw [a.1 hz, b.1 hz]; exact norm_le_norm_sub_add _ _
    · rw [a.2 hz, b.2 hz, add_zero]; exact norm_nonneg _
  have n1 : MemLp (fun z => ‖(f - g : HN N) z‖) 2 (muN N) := (Lp.memLp (f - g)).norm
  have n2 : MemLp (fun z => ‖(indV hA g : HN N) z‖) 2 (muN N) := (Lp.memLp (indV hA g)).norm
  have h2 : eLpNorm (indV hA f : HN N) 2 (muN N) ≤ eLpNorm (f - g : HN N) 2 (muN N) + eLpNorm (indV hA g : HN N) 2 (muN N) := by
    refine (eLpNorm_mono_ae (g := fun z => ‖(f - g : HN N) z‖ + ‖(indV hA g : HN N) z‖) ?_).trans ((eLpNorm_add_le n1.1 n2.1 (by norm_num)).trans (le_of_eq (by rw [eLpNorm_norm, eLpNorm_norm])))
    filter_upwards [h1] with z hz
    exact hz.trans (le_abs_self _)
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_add (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top _, Lp.eLpNorm_ne_top _⟩) h2

/-- The kinetic energy of a function of the core, in the units of the classical lattice. -/
def kinE (L ħ : ℝ) {n : ℕ} (F : Core (n + 1)) : ℝ := ħ ^ 2 * dens₀ L n * ∑ j, ∫ z, grad2 F j z ∂muN (n + 1)

/-- The energy of the bonds. -/
def potE (L t : ℝ) {n : ℕ} (F : Core (n + 1)) : ℝ := dens₀ L n * Real.exp (-2 * t) * ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN (n + 1)

theorem kinE_nonneg (hL : 0 < L) (ħ : ℝ) {n : ℕ} (F : Core (n + 1)) : 0 ≤ kinE L ħ F := mul_nonneg (mul_nonneg (sq_nonneg _) (dens₀_nonneg hL n)) (sum_grad2_nonneg F)

theorem potE_nonneg (hL : 0 < L) (t : ℝ) {n : ℕ} (F : Core (n + 1)) : 0 ≤ potE L t F := mul_nonneg (mul_nonneg (dens₀_nonneg hL n) (Real.exp_pos _).le) (integral_nonneg fun z => VF_nonneg F z)

/-- The energy of the form domain in these units. -/
theorem energy_units (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) (t : ℝ) {n : ℕ} (F : Core (n + 1)) :
    ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) (toQ F) = kinE L ħ F + potE L t F := by
  rw [show eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 by rw [gRen_eps n (by simpa using hħ.le), mul_one], show ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ ^ 2 * dens₀ L n by rw [gRen_rate n (by simpa using hħ) hL, dens₀]; ring,
    energyN_toQ, kinE, potE]
  field_simp

/-- **The square of the steps minus the slope, by the excess of the energy over that of the wave.** `F` near states that follow a path, of bounded energy: the mean of the square is at most twice the excess, up to an error that tends to zero. -/
theorem Fw.excess (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) (hχ : CutF χ U) (hρ₁ : 0 < ρ₁) (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - cw wH (t, θ)‖ ≤ ρ₁ → z ∈ U)
    {F : ∀ ħ, Core (ptsN ħ + 1)} (hF : Tendsto (fun ħ => ‖cv none (F ħ) - V ħ (ptsN ħ) σ 0 (x ħ)‖) (𝓝[>] 0) (𝓝 0)) {E' : ℝ} (hFE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), kinE L ħ (F ħ) + potE L σ (F ħ) ≤ E') :
    ∃ o : ℝ → ℝ, Tendsto o (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ),
      Real.exp (-2 * σ) * ∫ z, bsq L (ptsN ħ) χ (cw wH) σ z * ‖(F ħ).1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1) ≤ 2 * (kinE L ħ (F ħ) + potE L σ (F ħ) - waveE L (cw wH) σ) + o ħ := by
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  have hw := h.path
  have hU' : ∀ t ∈ Icc σ τ, ∀ θ, cw wH (t, θ) ∈ U := fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  obtain ⟨C, r₁, hC, hr₁, H1⟩ := bond_square hL hστ.le hw hχ hU'
  obtain ⟨D, r₂, hD, hr₂, H2⟩ := fsq_near hL hw (hw.along_dt hστ) hχ hU'
  obtain ⟨D', r₃, hD', hr₃, H3⟩ := fsq_near hL hw hw.along_dθ hχ hU'
  obtain ⟨-, -, -, hfar⟩ := follow_prelim T hL h.flow h.path h.unit h.energy h.fields
  -- the radius
  obtain ⟨r, hr0, hrlim, hfr⟩ := exists_radius (g := fun ρ ħ => if 0 < ρ then ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) σ)) (V ħ (ptsN ħ) σ 0 (x ħ))‖ else 0) fun ρ hρ => by
    simp only [if_pos hρ]; exact hfar σ mσ ρ hρ
  simp only [if_pos (hr0 _)] at hfr
  obtain ⟨p1, p2, p3⟩ := ptsN_facts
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
  -- the current of the velocity
  have hkin : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ 2 * dens₀ L (ptsN ħ) * ∑ j, ∫ z, grad2 (F ħ) j z ∂muN (ptsN ħ + 1) ≤ E' := hFE.mono fun ħ hh => by
    have := potE_nonneg hL σ (F ħ)
    have e : ħ ^ 2 * dens₀ L (ptsN ħ) * ∑ j, ∫ z, grad2 (F ħ) j z ∂muN (ptsN ħ + 1) = kinE L ħ (F ħ) := rfl
    rw [e]; linarith
  have hJ := h.current hL hστ hχ hρ₁ hU (hw.along_dt hστ) hF hkin
  obtain ⟨J, hJd⟩ : ∃ J : ℝ → ℝ, J = fun ħ => ħ * (∫ z, conj ((F ħ).1 (cz z)) * fderiv ℝ (F ħ).1 (cz z) (fun j => siteF L (ptsN ħ) χ (cw wH) (dt (cw wH)) σ z j) ∂muN (ptsN ħ + 1)).im := ⟨_, rfl⟩
  rw [← hJd] at hJ
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ θ in (0 : ℝ)..L, pair (cw wH (σ, θ)) (dt (cw wH) (σ, θ)) (dt (cw wH) (σ, θ)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ θ in (0 : ℝ)..L, pair (cw wH (σ, θ)) (dθ (cw wH) (σ, θ)) (dθ (cw wH) (σ, θ)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (-2 * σ) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact Real.exp_pos _
  have hwE : waveE L (cw wH) σ = 1 / 2 * (X + W * Y) := by rw [waveE_split hw hστ mσ, hX, hY, hW]
  rw [← hX] at hJ
  refine ⟨fun ħ => -2 * J ħ + (X + D * ε ħ) * s ħ + 2 * D * f ħ ^ 2 - W * Y * s ħ + W * C * ε ħ * s ħ + C * ε ħ * |E'| + W * C * f ħ ^ 2 + X + W * Y, ?_, ?_⟩
  · have l1 := (hJ.const_mul (-2)).add ((((hεlim.const_mul D).const_add X).mul hslim).add ((hflim.pow 2).const_mul (2 * D)))
    have l2 := (hslim.const_mul (W * Y))
    have l3 := ((hεlim.const_mul (W * C)).mul hslim).add (((hεlim.const_mul C).mul_const |E'|).add ((hflim.pow 2).const_mul (W * C)))
    have l4 := ((l1.sub l2).add l3).add_const (X + W * Y)
    have e : -2 * X + ((X + D * 0) * 1 + 2 * D * 0 ^ 2) - W * Y * 1 + (W * C * 0 * 1 + (C * 0 * |E'| + W * C * 0 ^ 2)) + (X + W * Y) = 0 := by ring
    rw [e] at l4
    exact l4.congr fun ħ => by ring
  filter_upwards [self_mem_nhdsWithin, hFE, p3, hrlim.eventually (gt_mem_nhds (show 0 < min r₁ r₂ by positivity))] with ħ hħ h1 hn h2
  have hħ : 0 < ħ := hħ
  have hr1 : r ħ ≤ r₁ := h2.le.trans (min_le_left _ _)
  have hr2 : r ħ ≤ r₂ := h2.le.trans (min_le_right _ _)
  have hm : (0 : ℝ) ≤ 1 / ((ptsN ħ : ℝ) + 1) := by positivity
  have hε0 : 0 ≤ ε ħ := by rw [hε]; exact add_nonneg (hr0 ħ).le hm
  have hεe : r ħ + 1 / ((ptsN ħ : ℝ) + 1) = ε ħ := by rw [hε]
  have hA : MeasurableSet (far (r ħ) (smp' L (ptsN ħ) (cw wH) σ)) := measurableSet_far _ _
  have hse : ‖cv none (F ħ)‖ ^ 2 = s ħ := by rw [hs]
  have hfe : ‖indV hA (cv none (F ħ))‖ = f ħ := by rw [hf]
  have hc := dens₀_pos hL (ptsN ħ)
  have hK0 := kinE_nonneg hL ħ (F ħ)
  have hP0 := potE_nonneg hL σ (F ħ)
  -- the bonds
  have b1 := int_point_le (F ħ) hA (a := -Y + C * ε ħ) (b := 2 * dens₀ L (ptsN ħ) + C * ε ħ * dens₀ L (ptsN ħ)) (c := C) (int_bsq hL hn hχ σ (fun z => ((H3 σ mσ).2 _ z).1) (F ħ)) fun z => by
    have := H1 σ mσ (ptsN ħ) z (r ħ) hn (hr0 ħ).le hr1
    rw [← hY, hεe] at this
    refine this.trans (le_of_eq (by ring))
  rw [hse, hfe] at b1
  -- the velocity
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
      have a1 := (abs_le.1 (((H2 σ mσ).2 _ z).2 (r ħ) (hr0 ħ).le hr2 fun j => by
        by_contra hc
        exact hz ⟨j, (not_le.1 hc).le⟩)).2
      rw [← hX, hεe] at a1
      linarith
  rw [hse, hfe, zero_mul, add_zero] at b3
  have b4 : J ħ ≤ kinE L ħ (F ħ) + (∫ z, fsq L (ptsN ħ) χ (cw wH) (dt (cw wH)) σ z * ‖(F ħ).1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1)) / 2 := by rw [hJd]; exact b2
  have b5 := mul_le_mul_of_nonneg_left b1 hW0.le
  have b6 : potE L σ (F ħ) = W * (dens₀ L (ptsN ħ) * ∫ z, coupling z * ‖(F ħ).1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1)) := by rw [potE, hW]; ring
  have b7 : C * ε ħ * potE L σ (F ħ) ≤ C * ε ħ * |E'| := mul_le_mul_of_nonneg_left ((by linarith : potE L σ (F ħ) ≤ E').trans (le_abs_self _)) (by positivity)
  rw [← hW, hwE]
  have b8 : W * ((-Y + C * ε ħ) * s ħ + (2 * dens₀ L (ptsN ħ) + C * ε ħ * dens₀ L (ptsN ħ)) * (∫ z, coupling z * ‖(F ħ).1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1)) + C * f ħ ^ 2) =
      -(W * Y * s ħ) + W * C * ε ħ * s ħ + 2 * potE L σ (F ħ) + C * ε ħ * potE L σ (F ħ) + W * C * f ħ ^ 2 := by rw [b6]; ring
  rw [b8] at b5
  linarith

/-- **Energy and momentum in the limit, for functions of the core.** The energy is in the limit at least that of the wave; if it tends to it, the momentum tends to that of the wave. -/
theorem Fw.core_limit (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ)
    {F : ∀ ħ, Core (ptsN ħ + 1)} (hF : Tendsto (fun ħ => ‖cv none (F ħ) - V ħ (ptsN ħ) σ 0 (x ħ)‖) (𝓝[>] 0) (𝓝 0)) {E' : ℝ} (hFE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), kinE L ħ (F ħ) + potE L σ (F ħ) ≤ E') :
    (∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), waveE L (cw wH) σ - η ≤ kinE L ħ (F ħ) + potE L σ (F ħ)) ∧
      (Tendsto (fun ħ => kinE L ħ (F ħ) + potE L σ (F ħ)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) σ)) →
        Tendsto (fun ħ => ħ * (((ptsN ħ : ℝ) + 1) / L) * momQ (toQ (F ħ))) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, pair (cw wH (σ, θ)) (dθ (cw wH) (σ, θ)) (dt (cw wH) (σ, θ))))) := by
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := h.path.exists_cut hL
  have hU' : ∀ t ∈ Icc σ τ, ∀ θ, cw wH (t, θ) ∈ U := fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  obtain ⟨D, r₃, hD, hr₃, H3⟩ := fsq_near hL h.path h.path.along_dθ hχ hU'
  obtain ⟨o, ho, hex⟩ := h.excess hL hστ hχ hρ₁ hU hF hFE
  obtain ⟨-, -, p3⟩ := ptsN_facts
  have hB0 : ∀ ħ, 0 ≤ ∫ z, bsq L (ptsN ħ) χ (cw wH) σ z * ‖(F ħ).1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1) := fun ħ => integral_nonneg fun z => mul_nonneg (bsq_nonneg hL _ _ z) (by positivity)
  have hW0 : 0 < Real.exp (-2 * σ) := Real.exp_pos _
  refine ⟨fun η hη => ?_, fun hlim => ?_⟩
  · filter_upwards [hex, ho.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * η by positivity))] with ħ h1 h2
    have := mul_nonneg hW0.le (hB0 ħ)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun ħ => ∫ z, bsq L (ptsN ħ) χ (cw wH) σ z * ‖(F ħ).1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1) := ⟨_, rfl⟩
  have hBlim : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have l1 : Tendsto (fun ħ => (2 * (kinE L ħ (F ħ) + potE L σ (F ħ) - waveE L (cw wH) σ) + o ħ) / Real.exp (-2 * σ)) (𝓝[>] 0) (𝓝 0) := by
      have := (((hlim.sub_const (waveE L (cw wH) σ)).const_mul 2).add ho).div_const (Real.exp (-2 * σ))
      simpa using this
    refine squeeze_zero' (.of_forall fun ħ => by rw [hB]; exact hB0 ħ) (hex.mono fun ħ h1 => ?_) l1
    rw [le_div_iff₀ hW0, hB, mul_comm]; exact h1
  have hkin : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ 2 * dens₀ L (ptsN ħ) * ∑ j, ∫ z, grad2 (F ħ) j z ∂muN (ptsN ħ + 1) ≤ E' := hFE.mono fun ħ hh => by
    have := potE_nonneg hL σ (F ħ)
    have e : ħ ^ 2 * dens₀ L (ptsN ħ) * ∑ j, ∫ z, grad2 (F ħ) j z ∂muN (ptsN ħ + 1) = kinE L ħ (F ħ) := rfl
    rw [e]; linarith
  have hJ := h.current hL hστ hχ hρ₁ hU h.path.along_dθ hF hkin
  -- the difference
  have l2 : Tendsto (fun ħ => (√(B ħ) + ħ) * |E'| + √(B ħ)) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto (fun ħ => √(B ħ)) (𝓝[>] 0) (𝓝 0) := by simpa using hBlim.sqrt
    have b : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((a.add b).mul_const |E'|).add a
  refine tendsto_of_tendsto_of_dist hJ (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ l2)
  filter_upwards [self_mem_nhdsWithin, hkin, p3] with ħ hħ h1 hn
  have hħ : 0 < ħ := hħ
  have hs : 0 < √(B ħ) + ħ := by positivity
  have h2 := mom_close hL hn hχ σ (fun z => ((H3 σ mσ).2 _ z).1) (F ħ) hħ hs
  rw [dist_comm, Real.dist_eq]
  refine h2.trans (add_le_add (mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) hs.le) ?_)
  have e : B ħ = ∫ z, bsq L (ptsN ħ) χ (cw wH) σ z * ‖(F ħ).1 (cz z)‖ ^ 2 ∂muN (ptsN ħ + 1) := by rw [hB]
  rw [← e, div_le_iff₀ hs]
  have hBn : 0 ≤ B ħ := by rw [e]; exact hB0 ħ
  have := Real.mul_self_sqrt hBn
  nlinarith [mul_nonneg (Real.sqrt_nonneg (B ħ)) hħ.le]

end onetime

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Fw.current
#print axioms RH.GravityLaw.EinsteinLimit.Fw.excess
#print axioms RH.GravityLaw.EinsteinLimit.Fw.core_limit
