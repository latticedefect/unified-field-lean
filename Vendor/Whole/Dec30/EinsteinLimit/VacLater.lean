import Vendor.Whole.Dec30.EinsteinLimit.VacOne
import Vendor.Whole.Dec30.EinsteinLimit.VacPacket

/-!
# States without ripples, at later times

For section 4 of `VACUUM.md`. `totE`, `totM`: the whole energy and the momentum of a vector of the form domain, in the units of the classical lattice.

* **`Fw.form_limit`**: at the first time of an interval on which the states follow the path, the energy is in the limit at least that of the path, and if it tends to it, the momentum tends to that of the path.
* `lowest_tendsto`: the lowest energy of the lattice tends to zero (a map that does not move is a wave of energy zero, and `fol_sharp` follows it).
* **`Fw.later`**: if at the first time the energy is in the limit at most that of the wave, it is so at every later time: by the first law the energy falls at twice the rate of the energy of the bonds, and that is in the limit at least that of the wave.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

universe u

/-! ## Assembly 7: vectors of the form domain, and later times -/

section later

variable {κ : Type u} {T : WaveSystem κ} {L σ τ : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {wH : ℝ × ℝ → ℍ} {x : ∀ ħ, HN (ptsN ħ + 1)} {E : ℝ}

/-- The whole energy of a vector of the form domain at the time `t`, in the units of the classical lattice. -/
def totE (L ħ : ℝ) {n : ℕ} (t : ℝ) (q : QN (n + 1)) : ℝ := ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) q

/-- The momentum in the units of the classical lattice. -/
def totM (L ħ : ℝ) {n : ℕ} (q : QN (n + 1)) : ℝ := ħ * (((n : ℝ) + 1) / L) * momQ q

/-- **Energy and momentum in the limit**, at the first time of an interval on which the states follow the path. -/
theorem Fw.form_limit (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {q : ∀ ħ, QN (ptsN ħ + 1)} (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), embN (ptsN ħ + 1) (q ħ) = V ħ (ptsN ħ) σ 0 (x ħ)) :
    (∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), waveE L (cw wH) σ - η ≤ totE L ħ σ (q ħ)) ∧
      (Tendsto (fun ħ => totE L ħ σ (q ħ)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) σ)) →
        Tendsto (fun ħ => totM L ħ (q ħ)) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, pair (cw wH (σ, θ)) (dθ (cw wH) (σ, θ)) (dt (cw wH) (σ, θ))))) := by
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ → ℝ, δ = fun ħ => if 0 < ħ then ħ else 1 := ⟨_, rfl⟩
  have hδ0 : ∀ ħ, 0 < δ ħ := fun ħ => by
    rw [hδ]; by_cases hh : 0 < ħ
    · simp only [if_pos hh]; exact hh
    · simp only [if_neg hh]; exact one_pos
  have hδe : ∀ ħ, 0 < ħ → δ ħ = ħ := fun ħ hh => by rw [hδ]; exact if_pos hh
  have hδlim : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ħ hħ using (hδe ħ hħ).symm
  choose F f1 f2 f3 using fun ħ => exists_core_near (q ħ) (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) σ) (ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) σ) (ħ * (((ptsN ħ : ℝ) + 1) / L)) (hδ0 ħ)
  have hF : Tendsto (fun ħ => ‖cv none (F ħ) - V ħ (ptsN ħ) σ 0 (x ħ)‖) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hq.mono fun ħ hh => ?_) hδlim
    rw [← hh]; exact f1 ħ
  have eE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), |(kinE L ħ (F ħ) + potE L σ (F ħ)) - totE L ħ σ (q ħ)| ≤ δ ħ := by
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    have := f2 ħ
    rw [energy_units hL hħ] at this
    exact this
  obtain ⟨E₁, hE₁, htot, -⟩ := follow_prelim T hL h.flow h.path h.unit h.energy h.fields
  have hFE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), kinE L ħ (F ħ) + potE L σ (F ħ) ≤ E₁ + 1 := by
    filter_upwards [htot, hq, eE, hδlim.eventually (gt_mem_nhds one_pos)] with ħ h1 h2 h3 h4
    obtain ⟨q', a, b⟩ := h1 σ mσ
    have e : q ħ = q' := embN_injective (h2.trans a.symm)
    have b : totE L ħ σ (q ħ) ≤ E₁ := by rw [e]; exact b
    linarith [(abs_le.1 h3).2]
  obtain ⟨k1, k2⟩ := h.core_limit hL hστ hF hFE
  refine ⟨fun η hη => ?_, fun hlim => ?_⟩
  · filter_upwards [k1 (η / 2) (by positivity), eE, hδlim.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with ħ h1 h2 h3
    linarith [(abs_le.1 h2).2]
  · have l1 : Tendsto (fun ħ => kinE L ħ (F ħ) + potE L σ (F ħ)) (𝓝[>] 0) (𝓝 (waveE L (cw wH) σ)) :=
      tendsto_of_tendsto_of_dist hlim (squeeze_zero' (.of_forall fun _ => dist_nonneg) (eE.mono fun ħ hh => by rw [dist_comm, Real.dist_eq]; exact hh) hδlim)
    exact tendsto_of_tendsto_of_dist (k2 l1) (squeeze_zero (fun _ => dist_nonneg) (fun ħ => by rw [Real.dist_eq]; exact f3 ħ) hδlim)

/-! ### The lowest energy -/

/-- A map that does not move is a wave of energy zero. -/
theorem isWave_const {c : ℂ} (hc : 0 < c.im) (T0 : ℝ) : IsWave L T0 (fun _ => c) ∧ ∀ t, waveE L (fun _ => c) t = 0 := by
  have d1 : ∀ r, dt (fun _ : ℝ × ℝ => c) r = 0 := fun r => by simp [dt]
  have d2 : ∀ r, dθ (fun _ : ℝ × ℝ => c) r = 0 := fun r => by simp [dθ]
  have e1 : dt (fun _ : ℝ × ℝ => c) = fun _ => 0 := funext d1
  have e2 : dθ (fun _ : ℝ × ℝ => c) = fun _ => 0 := funext d2
  refine ⟨⟨fun _ _ => contDiffAt_const, fun _ _ _ => rfl, fun _ _ => hc, fun r _ => ?_⟩, fun t => ?_⟩
  · rw [e1, e2]; simp [dt, dθ]
  · simp [waveE, d1, d2, pair]

/-- **The lowest energy of the lattice tends to zero**, in the units of the classical lattice. -/
theorem lowest_tendsto (hL : 0 < L) (T : WaveSystem κ) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (t : ℝ) :
    Tendsto (fun ħ => ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t * lamN T (ptsN ħ + 1) 0 (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ∈ tileC := ⟨1 / 4 + 2 * Complex.I, by norm_num [tileC, Complex.normSq_apply]⟩
  obtain ⟨hW, hE0⟩ := isWave_const (L := L) (c := c) hc.2.2.2 (t - 1)
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨c₀, hc₀, n₀, H⟩ := fol_sharp.{u} hL hW (show t - 1 < t by linarith) le_rfl (fun _ _ _ => hc) (show 0 < η / 2 by positivity)
  filter_upwards [self_mem_nhdsWithin, tendsto_ptsN.eventually_ge_atTop n₀, tendsto_ptsN_small.eventually (gt_mem_nhds hc₀)] with ħ hħ h1 h2
  have hħ : 0 < ħ := hħ
  obtain ⟨y, hy, -, q, a, b⟩ := H (ptsN ħ) h1 ħ hħ h2.le T (V ħ (ptsN ħ)) (hV ħ hħ _)
  rw [hE0, zero_add] at b
  have hε : eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps (ptsN ħ) (by simpa using hħ.le), mul_one]
  have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t = ħ ^ 2 * dens₀ L (ptsN ħ) := by rw [gRen_rate (ptsN ħ) (by simpa using hħ) hL, dens₀]; ring
  have hr0 : 0 ≤ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t := by rw [hr]; exact mul_nonneg (sq_nonneg _) (dens₀_nonneg hL _)
  have hε0 : 0 ≤ eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t := by rw [hε]; positivity
  have h3 := lamN_mul_le T (ptsN ħ) hε0 q
  rw [a, LinearIsometryEquiv.norm_map, hy, one_pow, mul_one] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hr0
  have h5 := mul_nonneg hr0 (lamN_nonneg T (ptsN ħ) hε0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h5]
  linarith

/-! ### Later times -/

/-- A bound at every configuration gives a bound of the mean, for a unit state of the form domain. -/
theorem mean_point_ge {N : ℕ} (q : QN N) (h1 : ‖embN N q‖ = 1) {A : Set (Fin N → ℍ)} (hA : MeasurableSet A) {Y a b c : ℝ} (h : ∀ z, Y ≤ a + b * coupling z + c * A.indicator (fun _ => 1) z) :
    Y ≤ a + b * meanV (embN N q) + c * ‖indV hA (embN N q)‖ ^ 2 := by
  have i0 : Integrable (fun z => ‖embN N q z‖ ^ 2) (muN N) := by simpa using (Lp.memLp (embN N q)).integrable_norm_pow (p := 2) two_ne_zero
  have i1 := i0.const_mul a
  have i2 := (integrable_meanV q).const_mul b
  have i3 := (i0.indicator hA).const_mul c
  have e3 : ‖indV hA (embN N q)‖ ^ 2 = ∫ z, A.indicator (fun z => ‖embN N q z‖ ^ 2) z ∂muN N := by
    rw [← integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [ind_ae hA (embN N q)] with z hz
    by_cases hh : z ∈ A
    · rw [hz.1 hh, indicator_of_mem hh]
    · rw [hz.2 hh, indicator_of_notMem hh]; norm_num
  have e : ∫ z, (a * ‖embN N q z‖ ^ 2 + b * (coupling z * ‖embN N q z‖ ^ 2) + c * A.indicator (fun z => ‖embN N q z‖ ^ 2) z) ∂muN N = a + b * meanV (embN N q) + c * ‖indV hA (embN N q)‖ ^ 2 := by
    rw [e3, meanV, ← integral_const_mul, ← integral_const_mul]
    refine (integral_add (i1.add i2) i3).trans ?_
    congr 1
    refine (integral_add i1 i2).trans ?_
    rw [integral_const_mul, integral_norm_sq, h1, one_pow, mul_one]
  have e0 : Y = ∫ z, Y * ‖embN N q z‖ ^ 2 ∂muN N := by rw [integral_const_mul, integral_norm_sq, h1, one_pow, mul_one]
  rw [e0, ← e]
  refine integral_mono (i0.const_mul Y) ((i1.add i2).add i3) fun z => ?_
  have h0 : 0 ≤ ‖embN N q z‖ ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_right (h z) h0).trans (le_of_eq ?_)
  by_cases hz : z ∈ A
  · simp only [Pi.add_apply, indicator_of_mem hz]; ring
  · simp only [Pi.add_apply, indicator_of_notMem hz]; ring

/-- The energy of the bonds is at most the whole energy. -/
theorem bond_le_total (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) {n : ℕ} (q : QN (n + 1)) : Real.exp (-2 * s) * (dens₀ L n * meanV (embN (n + 1) q)) ≤ totE L ħ s q := by
  have h2 : eps (gRen (fun _ _ => 1) ħ) n s * meanV (embN (n + 1) q) ≤ energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n s) q :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity)
  have hε : eps (gRen (fun _ _ => 1) ħ) n s = Real.exp (-2 * s) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s = ħ ^ 2 * dens₀ L n := by rw [gRen_rate n (by simpa using hħ) hL, dens₀]; ring
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s by rw [hr]; exact mul_nonneg (sq_nonneg _) (dens₀_nonneg hL n))
  refine le_trans (le_of_eq ?_) h3
  rw [hr, hε]
  field_simp

set_option maxHeartbeats 1000000 in
/-- **States without ripples stay so.** If at the first time the energy is in the limit at most that of the wave, it is so at every later time. -/
theorem Fw.later (h : Fw T L σ τ V wH x E) (hL : 0 < L) (hστ : σ < τ) {T0 : ℝ} (hZ : IsWave L T0 (cw wH)) (h0 : T0 < σ) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ))
    (hs : ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), totE L ħ σ (q ħ σ) ≤ waveE L (cw wH) σ + η) {t : ℝ} (ht : t ∈ Icc σ τ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ħ in 𝓝[>] (0 : ℝ), totE L ħ t (q ħ t) ≤ waveE L (cw wH) t + η := by
  obtain ⟨χ, U, ρ₁, hχ, hρ₁, hU⟩ := h.path.exists_cut hL
  have hU' : ∀ t ∈ Icc σ τ, ∀ θ, cw wH (t, θ) ∈ U := fun t ht θ => hU t ht θ _ (by rw [sub_self, norm_zero]; exact hρ₁.le)
  obtain ⟨C, r₁, hC, hr₁, H1⟩ := bond_square hL hστ.le h.path hχ hU'
  obtain ⟨E₁, hE₁, htot, hfar⟩ := follow_prelim T hL h.flow h.path h.unit h.energy h.fields
  obtain ⟨p1, -, p3⟩ := ptsN_facts
  -- the radius
  obtain ⟨W, hW⟩ : ∃ W, W = Real.exp (-2 * σ) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact Real.exp_pos _
  obtain ⟨S, hS⟩ : ∃ S, S = (τ - σ) * (C * (W + E₁)) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have : 0 ≤ τ - σ := by linarith
                         positivity
  obtain ⟨ρ, hρ0, hρ1, hρS⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r₁ ∧ S * ρ ≤ η / 4 := by
    refine ⟨min r₁ (η / (4 * (S + 1))), by positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hS0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the part of the states that is far
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ → ℝ, A = fun ħ s => ‖mulOp (awayB (2 * ρ) (smp' L (ptsN ħ) (cw wH) s)) (V ħ (ptsN ħ) s 0 (x ħ))‖ := ⟨_, rfl⟩
  have hA0 : ∀ ħ s, 0 ≤ A ħ s := fun ħ s => by rw [hA]; exact norm_nonneg _
  have hA1 : ∀ ħ, 0 < ħ → ∀ s, A ħ s ≤ 1 := fun ħ hħ s => by
    rw [hA]; exact (away_le_norm _ _ _).trans (by rw [LinearIsometryEquiv.norm_map, h.unit ħ hħ])
  have hAc : ∀ ħ, 0 < ħ → ContinuousOn (A ħ) (Icc σ τ) := fun ħ hħ => by
    rw [hA]; exact continuous_away (by positivity) (h.path.cont_smp _) ((h.flow ħ hħ (ptsN ħ)).continuous 0 (x ħ)).continuousOn
  have hAp : ∀ s ∈ Icc σ τ, Tendsto (fun ħ => A ħ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
    refine squeeze_zero (fun ħ => hA0 ħ s) (fun ħ => ?_) (hfar s hs (2 * ρ / 4) (by positivity))
    rw [hA]; exact away_le_far (by positivity) _ _
  have hsub : Icc σ t ⊆ Icc σ τ := Icc_subset_Icc le_rfl ht.2
  have hint : Tendsto (fun ħ => ∫ s in σ..t, A ħ s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := σ) (b := t) (F := fun ħ s => A ħ s ^ 2) (f := fun _ => 0) (l := 𝓝[>] (0 : ℝ)) (fun _ => 1)
      (by
        filter_upwards [self_mem_nhdsWithin] with ħ hħ
        refine (((hAc ħ hħ).pow 2).mono ?_).aestronglyMeasurable measurableSet_uIoc
        rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans hsub)
      (by
        filter_upwards [self_mem_nhdsWithin] with ħ hħ
        exact ae_of_all _ fun s _ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hA0 ħ s) (hA1 ħ hħ s))
      intervalIntegrable_const
      (ae_of_all _ fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        simpa using (hAp s (hsub (Ioc_subset_Icc_self hs))).pow 2)
    simpa using this
  have hR : Tendsto (fun ħ => S * (ρ + 1 / ((ptsN ħ : ℝ) + 1)) + W * C * ∫ s in σ..t, A ħ s ^ 2) (𝓝[>] 0) (𝓝 (S * ρ)) := by
    simpa using ((p1.const_add ρ).const_mul S).add (hint.const_mul (W * C))
  filter_upwards [self_mem_nhdsWithin, hq, hs (η / 4) (by positivity), htot, p3, hR.eventually (gt_mem_nhds (show S * ρ < η / 2 by linarith))] with ħ hħ hq hs htot hn hRħ
  have hħ : 0 < ħ := hħ
  have hflow := h.flow ħ hħ (ptsN ħ)
  have hc := dens₀_pos hL (ptsN ħ)
  -- the first law
  have hcomp : ∀ s, V ħ (ptsN ħ) s 0 (V ħ (ptsN ħ) 0 0 (x ħ)) = V ħ (ptsN ħ) s 0 (x ħ) := fun s => congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) (hflow.comp 0 0 s)
  have e1 : ∀ s, totE L ħ s (q ħ s) = ħ * (ħ * (1 : ℝ) * ((ptsN ħ : ℝ) + 1) / (2 * L) * energyN (ptsN ħ + 1) (Real.exp (-2 * s) / (ħ * 1) ^ 2) (q ħ s)) := fun s => by
    rw [totE, gRen_eps (ptsN ħ) (by simpa using hħ.le), gRen_rate (ptsN ħ) (by simpa using hħ) hL]; ring
  have hd : ∀ s, HasDerivAt (fun s => totE L ħ s (q ħ s)) (-2 * (Real.exp (-2 * s) * (dens₀ L (ptsN ħ) * meanV (V ħ (ptsN ħ) s 0 (x ħ))))) s := fun s => by
    have a := ((gowdy_first_law T (Z := fun _ _ => 1) (by simpa using hħ) hL hflow (h.unit ħ hħ) (q := q ħ) hq s).1).const_mul ħ
    rw [show (fun s => totE L ħ s (q ħ s)) = _ from funext e1]
    refine a.congr_deriv ?_
    rw [dens₀]; field_simp
  have hdw : ∀ s, T0 < s → HasDerivAt (waveE L (cw wH)) (-(Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, pair (cw wH (s, θ)) (dθ (cw wH) (s, θ)) (dθ (cw wH) (s, θ)))) s := fun s hs => waveE_deriv hL hZ hs
  -- the bond energy
  have hbound : ∀ s ∈ Icc σ t, -2 * (Real.exp (-2 * s) * (dens₀ L (ptsN ħ) * meanV (V ħ (ptsN ħ) s 0 (x ħ)))) - -(Real.exp (-2 * s) * ∫ θ in (0 : ℝ)..L, pair (cw wH (s, θ)) (dθ (cw wH) (s, θ)) (dθ (cw wH) (s, θ))) ≤
      C * (W + E₁) * (ρ + 1 / ((ptsN ħ : ℝ) + 1)) + W * C * A ħ s ^ 2 := fun s hs' => by
    have hs1 := hsub hs'
    obtain ⟨ε, hε⟩ : ∃ ε, ε = ρ + 1 / ((ptsN ħ : ℝ) + 1) := ⟨_, rfl⟩
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ θ in (0 : ℝ)..L, pair (cw wH (s, θ)) (dθ (cw wH) (s, θ)) (dθ (cw wH) (s, θ)) := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = dens₀ L (ptsN ħ) * meanV (V ħ (ptsN ħ) s 0 (x ħ)) := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by rw [hm]; exact mul_nonneg hc.le (meanV_nonneg _)
    have hu : ‖embN (ptsN ħ + 1) (q ħ s)‖ = 1 := by rw [hq, LinearIsometryEquiv.norm_map, h.unit ħ hħ]
    have b1 := mean_point_ge (q ħ s) hu (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) s)) (Y := Y) (a := C * ε) (b := 2 * dens₀ L (ptsN ħ) + C * ε * dens₀ L (ptsN ħ)) (c := C) fun z => by
      have a1 := H1 s hs1 (ptsN ħ) z ρ hn hρ0.le hρ1
      have a2 := bsq_nonneg (χ := χ) (w := cw wH) hL (ptsN ħ) s z
      rw [← hY, ← hε] at a1
      refine le_trans ?_ (le_of_eq (by ring : 2 * (dens₀ L (ptsN ħ) * coupling z) + C * ε * (1 + dens₀ L (ptsN ħ) * coupling z) + C * (far ρ (smp' L (ptsN ħ) (cw wH) s)).indicator (fun _ => 1) z = _))
      linarith
    rw [hq] at b1
    have b2 : ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) (cw wH) s)) (V ħ (ptsN ħ) s 0 (x ħ))‖ ^ 2 ≤ A ħ s ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have := far_le_away (ρ := 2 * ρ) (by positivity) (smp' L (ptsN ħ) (cw wH) s) (V ħ (ptsN ħ) s 0 (x ħ))
      rw [hA]
      refine le_trans (le_of_eq ?_) this
      congr 3
      ring
    -- the energy of the bonds
    have b3 : Real.exp (-2 * s) * m ≤ E₁ := by
      obtain ⟨q', a, b⟩ := htot s hs1
      have e : q' = q ħ s := embN_injective (a.trans (hq s).symm)
      rw [e] at b
      have c1 := bond_le_total hL hħ s (q ħ s)
      rw [hq, ← hm] at c1
      exact c1.trans b
    have hWs : Real.exp (-2 * s) ≤ W := by rw [hW]; exact Real.exp_le_exp.2 (by linarith [hs'.1])
    have hWs0 : 0 < Real.exp (-2 * s) := Real.exp_pos _
    obtain ⟨w', hw'⟩ : ∃ w', w' = Real.exp (-2 * s) := ⟨_, rfl⟩
    rw [← hY, ← hm, ← hε]
    rw [← hw'] at b3 hWs hWs0 ⊢
    have b4 : Y ≤ C * ε + 2 * m + C * ε * m + C * A ħ s ^ 2 := by
      refine b1.trans ?_
      have := mul_le_mul_of_nonneg_left b2 hC
      rw [hm]; linarith
    have b5 := mul_le_mul_of_nonneg_left b4 hWs0.le
    have c1 : w' * (C * ε) ≤ W * (C * ε) := mul_le_mul_of_nonneg_right hWs (by positivity)
    have c2 : C * ε * (w' * m) ≤ C * ε * E₁ := mul_le_mul_of_nonneg_left b3 (by positivity)
    have c3 : w' * (C * A ħ s ^ 2) ≤ W * (C * A ħ s ^ 2) := mul_le_mul_of_nonneg_right hWs (by positivity)
    linarith
  have hT : ∀ s ∈ Icc σ t, T0 < s := fun s hs => h0.trans_le hs.1
  have hβ : ContinuousOn (fun s => C * (W + E₁) * (ρ + 1 / ((ptsN ħ : ℝ) + 1)) + W * C * A ħ s ^ 2) (Icc σ t) := continuousOn_const.add (continuousOn_const.mul (((hAc ħ hħ).mono hsub).pow 2))
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (a := σ) (b := t) ht.1 (g := fun s => totE L ħ s (q ħ s) - waveE L (cw wH) s)
    (fun s hs => (((hd s).sub (hdw s (hT s hs))).continuousAt).continuousWithinAt) (fun s hs => ((hd s).sub (hdw s (hT s (Ioo_subset_Icc_self hs)))).hasDerivWithinAt)
    (hβ.integrableOn_compact isCompact_Icc) (fun s hs => hbound s (Ioo_subset_Icc_self hs))
  have i2 : IntervalIntegrable (fun s => W * C * A ħ s ^ 2) volume σ t := (continuousOn_const.mul (((hAc ħ hħ).mono hsub).pow 2)).intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_add intervalIntegrable_const i2, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at key
  have k1 : (t - σ) * (C * (W + E₁) * (ρ + 1 / ((ptsN ħ : ℝ) + 1))) ≤ S * (ρ + 1 / ((ptsN ħ : ℝ) + 1)) := by
    rw [hS, ← mul_assoc]
    have : t - σ ≤ τ - σ := by linarith [ht.2]
    gcongr
  linarith

end later

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.Fw.form_limit
#print axioms RH.GravityLaw.EinsteinLimit.lowest_tendsto
#print axioms RH.GravityLaw.EinsteinLimit.Fw.later
