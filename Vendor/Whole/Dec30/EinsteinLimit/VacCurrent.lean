import Vendor.Whole.Dec30.EinsteinLimit.VacTest

/-!
# The velocity of the states is that of the path, at the first time

States that follow a path are known by their positions only. Along the lattice evolution the current `ħ Im⟨F, 𝒳 F⟩` of a motion of the half plane moves slowly (`current_law`), and its mean over a short interval of times is the mean of `∫ h ⟨k(w), w_t⟩` (`velocity_law`). So at the first time of the interval it is
`∫ h ⟨k(w), w_t⟩` already, up to the length of the interval, and that is any length.

* `follow_prelim`: states of bounded energy that follow a path have bounded whole energy and sit on the path (`lowest_le`, `energy_total`, `concentrate`).
* `slow_mean`: the bound for one slow curve at one value of `ħ`, by `mean_real`.
* `current_slow`: near the state at the first time there are functions of the core, to any accuracy, of bounded energy, whose current is that of the path.
* **`current_at`**: the same for every family of functions of the core near the states with bounded kinetic energy, and every continuous periodic weight: `𝒳` is antisymmetric and `ħ ‖𝒳 F‖` is bounded, so the current hardly sees the choice of the function (`current_diff`, `XF_scaled`), and smooth weights are dense (`exists_test_near`).

Used by name: `current_law` (`OnlyLaw.lean`), `velocity_law` (`OnlyVel.lean`), `Slow.current_deriv` (`OnlyTime.lean`), `exists_slow` (`OnlySlow.lean`), `Slow.snap`, `Path.cont_int`, `Path.cont_cur` (`OnlyStep.lean`), `awayB`, `far_le_away`, `away_le_far`, `continuous_away`, `ptsN_facts` (`Only.lean`). The proof on paper is `VACUUM.md`, section 3.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

/-! ## 1. States that follow a path -/

/-- **States of bounded energy that follow a path** have bounded whole energy, and sit on the path at every time. -/
theorem follow_prelim {κ : Type*} (T : WaveSystem κ) {L σ τ : ℝ} (hL : 0 < L) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {wH : ℝ × ℝ → ℍ} (hw : Path L σ τ fun r => (wH r : ℂ)) {x : ∀ ħ, HN (ptsN ħ + 1)} (hx : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, EnergyLe T L ħ (ptsN ħ) t E (V ħ (ptsN ħ) t 0 (x ħ)))
    (hf : ∀ t ∈ Icc σ τ, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪x ħ, (latGowdy T L ħ (ptsN ħ) obsO (V ħ (ptsN ħ))).W t v h (x ħ)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (wH (t, θ)) : ℝ) : ℂ) * Complex.I)))) :
    ∃ E' : ℝ, 0 ≤ E' ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) t 0 (x ħ) ∧
      ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t * energyN (ptsN ħ + 1) (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t) q ≤ E') ∧
      ∀ t ∈ Icc σ τ, ∀ ρ : ℝ, 0 < ρ → Tendsto (fun ħ => ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) (fun r => (wH r : ℂ)) t)) (V ħ (ptsN ħ) t 0 (x ħ))‖) (𝓝[>] 0) (𝓝 0) := by
  -- the whole energy
  obtain ⟨w, hwd⟩ : ∃ w : ℝ × ℝ → ℂ, w = fun r => (wH r : ℂ) := ⟨_, rfl⟩
  rw [← hwd] at hw ⊢
  obtain ⟨C₀, c₀, hC₀, hc₀, hfloor⟩ := lowest_le (L := L) (σ := σ) hL
  obtain ⟨E', hE'⟩ : ∃ E' : ℝ, E' = max (E + C₀) 0 := ⟨_, rfl⟩
  have hE'0 : 0 ≤ E' := hE' ▸ le_max_right _ _
  have htot : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) t 0 (x ħ) ∧
      ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t * energyN (ptsN ħ + 1) (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t) q ≤ E' := by
    filter_upwards [self_mem_nhdsWithin, hE, tendsto_ptsN_small.eventually (gt_mem_nhds hc₀)] with ħ hħ h1 h2 t ht
    have hħ : 0 < ħ := hħ
    obtain ⟨q, a, b⟩ := energy_total T (by rw [LinearIsometryEquiv.norm_map, hx ħ hħ]) (h1 t ht) (hfloor T (ptsN ħ) ħ t hħ (le_of_lt h2) ht.1)
    exact ⟨q, a, b.trans (hE' ▸ le_max_left _ _)⟩
  -- the states sit on the path
  have hconc : ∀ t ∈ Icc σ τ, ∀ ρ : ℝ, 0 < ρ → Tendsto (fun ħ => ‖indV (measurableSet_far ρ (smp' L (ptsN ħ) w t)) (V ħ (ptsN ħ) t 0 (x ħ))‖) (𝓝[>] 0) (𝓝 0) := fun t ht ρ hρ => by
    have hcw : Continuous fun θ => wH (t, θ) := by
      rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff]
      have := hw.cont.comp (f := fun θ : ℝ => (t, θ)) (by fun_prop : Continuous fun θ : ℝ => (t, θ)).continuousOn (s := univ) fun θ _ => ⟨ht, mem_univ _⟩
      rw [hwd] at this
      exact continuousOn_univ.1 this
    have hper : ∀ θ, wH (t, θ + L) = wH (t, θ) := fun θ => UpperHalfPlane.ext (by have := hw.periodic t ht θ; rw [hwd] at this; exact this)
    have hin : ∀ θ, wH (t, θ) ∈ tile := fun θ => coe_mem_tileC.1 (by have := hw.inside t ht θ; rw [hwd] at this; exact this)
    have key := concentrate hL hcw hper hin tendsto_ptsN (y := fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) (E := 2 * L * Real.exp (2 * t) * E')
      (by filter_upwards [self_mem_nhdsWithin] with ħ hħ using by rw [LinearIsometryEquiv.norm_map, hx ħ hħ])
      (by
        filter_upwards [self_mem_nhdsWithin, htot] with ħ hħ h1
        have hħ : 0 < ħ := hħ
        obtain ⟨q, a, b⟩ := h1 t ht
        refine ⟨q, a, ?_⟩
        have hε : eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps (ptsN ħ) (by simpa using hħ.le), mul_one]
        have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t = ħ ^ 2 * (((ptsN ħ : ℝ) + 1) / (2 * L)) := by rw [gRen_rate (ptsN ħ) (by simpa using hħ) hL]; ring
        have h2 : eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t * meanV (V ħ (ptsN ħ) t 0 (x ħ)) ≤ energyN (ptsN ħ + 1) (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t) q := by
          rw [← a]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity)
        have h3 := (mul_le_mul_of_nonneg_left h2 (show 0 ≤ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t by rw [hr]; positivity)).trans b
        rw [hr, hε] at h3
        have hexp : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
        have e1 : ((ptsN ħ : ℝ) + 1) * meanV (V ħ (ptsN ħ) t 0 (x ħ)) = 2 * L * Real.exp (2 * t) * (ħ ^ 2 * (((ptsN ħ : ℝ) + 1) / (2 * L)) * (Real.exp (-2 * t) / ħ ^ 2 * meanV (V ħ (ptsN ħ) t 0 (x ħ)))) := by
          have e0 : 2 * L * Real.exp (2 * t) * (ħ ^ 2 * (((ptsN ħ : ℝ) + 1) / (2 * L)) * (Real.exp (-2 * t) / ħ ^ 2 * meanV (V ħ (ptsN ħ) t 0 (x ħ)))) =
              ((ptsN ħ : ℝ) + 1) * meanV (V ħ (ptsN ħ) t 0 (x ħ)) * (Real.exp (2 * t) * Real.exp (-2 * t)) := by
            obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = Real.exp (2 * t) := ⟨_, rfl⟩
            obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ = Real.exp (-2 * t) := ⟨_, rfl⟩
            rw [← ha₁, ← ha₂]; field_simp
          rw [e0, hexp, mul_one]
        show ((ptsN ħ : ℝ) + 1) * meanV (V ħ (ptsN ħ) t 0 (x ħ)) ≤ _
        rw [e1]
        exact mul_le_mul_of_nonneg_left h3 (by positivity))
      (fun v h => by
        refine (hf t ht v h).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ħ hħ
        have hflow := hV ħ hħ (ptsN ħ)
        have e2 : V ħ (ptsN ħ) 0 t (V ħ (ptsN ħ) t 0 (x ħ)) = x ħ := by
          have := congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) (hflow.comp 0 t 0)
          rw [hflow.refl] at this
          exact this
        have e3 := (V ħ (ptsN ħ) 0 t).inner_map_map (V ħ (ptsN ħ) t 0 (x ħ)) (phaseOp (smear L (fun _ => obsO) (ptsN ħ) v h) (V ħ (ptsN ħ) t 0 (x ħ)))
        rw [e2] at e3
        exact e3) hρ
    subst hwd
    exact key
  exact ⟨E', hE'0, htot, hconc⟩

/-! ## 2. One value of `ħ` -/

/-- **The current at the first time, for one slow curve.** -/
theorem slow_mean {L σ τ E ρ₁ : ℝ} (hL : 0 < L) (hστ : σ < τ) (hE : 0 ≤ E) {w : ℝ × ℝ → ℂ} (hw : Path L σ τ w) {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (hρ₁ : 0 < ρ₁)
    (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U) (α β : ℝ) (h : Test L) :
    ∃ A C ρ₀ : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ {κ : Type*} {T : WaveSystem κ} {ħ k μ ρ s Ω : ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {y : HN (n + 1)} {F F' : ℝ → Core (n + 1)} {e : ℝ → ℝ}, 1 ≤ n → 0 < ħ →
      ħ * ((n : ℝ) + 1) ^ 2 ≤ 1 → 0 < k → k ≤ 1 → 1 ≤ μ → 0 < ρ → ρ ≤ ρ₀ → 0 ≤ s → σ + s ≤ τ → Slow T L ħ n σ τ V y k μ (slowS L ħ n σ τ) ħ E F F' → ‖y‖ = 1 → ContinuousOn e (Icc σ τ) →
        (∀ t ∈ Icc σ τ, ‖indV (measurableSet_far (ρ / 2) (smp' L n w t)) (V t σ y)‖ ≤ e t) → (∀ t ∈ Icc σ τ, e t ≤ 1) →
          (∀ t ∈ Icc σ (σ + s), |(∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ))) - ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (σ, θ)) (dt w (σ, θ))| ≤ Ω) →
            s * |ħ * (⟪cv none (F σ), XF hχ α β (wts L n h) (F σ)⟫_ℂ).im - ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (σ, θ)) (dt w (σ, θ))| ≤
              C * (errQ ħ n k μ ρ (e σ) + errQ ħ n k μ ρ (e (σ + s))) + s * (A * s + Ω) + (1 + s) * (C * ∫ t in σ..σ + s, errQ ħ n k μ ρ (e t)) := by
  obtain ⟨C₁, ρ₂, hC₁, hρ₂, h1⟩ := current_law hL hστ.le hE hw hχ hρ₁ hU α β h
  obtain ⟨C₂, ρ₃, hC₂, hρ₃, h2⟩ := velocity_law hL hE hw hχ hρ₁ hU α β h
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun t => ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ, I = fun t => ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ)) := ⟨_, rfl⟩
  have cI : ContinuousOn (fun t => Real.exp (-2 * t) * I t) (Icc σ τ) := (by fun_prop : Continuous fun t : ℝ => Real.exp (-2 * t)).continuousOn.mul (hI ▸ hw.cont_int hL α β (0, 1) (Test.D h).2.1.continuous)
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn cI
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA σ (left_mem_Icc.2 hστ.le))
  refine ⟨A, C₁ + C₂, min ρ₂ ρ₃, hA0, by positivity, by positivity, fun {κ T ħ k μ ρ s Ω n V y F F' e} hn hħ hx hk hk1 hμ hρ hρρ hs hsτ hS hy ce he he1 hΩ => ?_⟩
  have hρ₂' : ρ ≤ ρ₂ := hρρ.trans (min_le_left _ _)
  have hρ₃' : ρ ≤ ρ₃ := hρρ.trans (min_le_right _ _)
  have hsub : Icc σ (σ + s) ⊆ Icc σ τ := Icc_subset_Icc_right hsτ
  have hab : σ ≤ σ + s := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun t => errQ ħ n k μ ρ (e t) := ⟨_, rfl⟩
  have cQ : ContinuousOn Q (Icc σ (σ + s)) := (hQ ▸ continuousOn_const.add (continuousOn_const.mul (ce.add continuousOn_const)) : ContinuousOn Q (Icc σ τ)).mono hsub
  have k1 := fun t (ht : t ∈ Icc σ τ) => h1 ht hn hħ hx hk hk1 hμ hρ hρ₂' hS hy (he t ht) (he1 t ht)
  have k2 := fun t (ht : t ∈ Icc σ τ) => h2 ht hħ hx hk hk1 hμ hρ hρ₃' hS hy (he t ht) (he1 t ht)
  have Q0 : ∀ t ∈ Icc σ τ, 0 ≤ C₁ * Q t ∧ 0 ≤ C₂ * Q t := fun t ht => by
    rw [hQ]; exact ⟨(abs_nonneg _).trans (k1 t ht), (abs_nonneg _).trans (k2 t ht).1⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun s => ħ * (⟪cv none (F s), XF hχ α β (wts L n h) (F s)⟫_ℂ).im := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : ℝ → ℝ, m' = fun t => 2 * ħ * (⟪cv none (F' t), XF hχ α β (wts L n h) (F t)⟫_ℂ).im := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = velG L n χ α β h w F := ⟨_, rfl⟩
  have k3 : ∀ t ∈ Icc σ τ, ∃ G' : ℝ, HasDerivWithinAt G G' (Icc σ τ) t ∧ |G' - m t + J t| ≤ C₂ * Q t := fun t ht => by rw [hG, hm, hJ, hQ]; exact (k2 t ht).2
  have k4 : ∀ t ∈ Icc σ τ, |G t| ≤ C₂ * Q t := fun t ht => by rw [hG, hQ]; exact (k2 t ht).1
  have k5 : ∀ t ∈ Icc σ τ, |m' t + Real.exp (-2 * t) * I t| ≤ C₁ * Q t := fun t ht => by rw [hm', hI, hQ]; exact k1 t ht
  have k6 : ∀ t ∈ Icc σ τ, HasDerivWithinAt m (m' t) (Icc σ τ) t := fun t ht => by rw [hm, hm']; exact hS.current_deriv hχ α β (wts L n h) ht
  choose! G' g1 g2 using k3
  have key := mean_real (a := σ) (b := σ + s) (A := A) (Ω := Ω) (m := m) (m' := m') (G := G) (G' := G') (J := J) (q := fun t => (C₁ + C₂) * Q t) hab hA0 (fun t ht => (k6 t (hsub ht)).mono hsub) (fun t ht => (g1 t (hsub ht)).mono hsub)
    (continuousOn_const.mul cQ) (fun t ht => by have := Q0 t (hsub ht); linarith)
    (fun t ht => by
      have a1 := hA t (hsub ht)
      rw [Real.norm_eq_abs] at a1
      have a2 := abs_sub (m' t + Real.exp (-2 * t) * I t) (Real.exp (-2 * t) * I t)
      rw [add_sub_cancel_right] at a2
      linarith [k5 t (hsub ht), (Q0 t (hsub ht)).2])
    (fun t ht => by linarith [g2 t (hsub ht), (Q0 t (hsub ht)).1]) (fun t ht => by rw [hJ]; exact hΩ t ht)
  rw [show σ + s - σ = s by ring, intervalIntegral.integral_const_mul] at key
  have m1 : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  have m2 : σ + s ∈ Icc σ τ := hsub (right_mem_Icc.2 hab)
  have c1 := k4 σ m1
  have c2 := k4 (σ + s) m2
  have c3 := (Q0 σ m1).1
  have c4 := (Q0 (σ + s) m2).1
  rw [hm, hJ] at key
  rw [hQ] at c1 c2 c3 c4 key
  beta_reduce at c1 c2 c3 c4 key
  linarith

/-! ## 3. `ħ → 0` -/

/-- The errors at one time, and their mean, as `ħ → 0`. -/
theorem errQ_tendsto {k Λ ρ : ℝ} {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) : Tendsto (fun ħ => errQ ħ (ptsN ħ) k Λ ρ (e ħ)) (𝓝[>] 0) (𝓝 (ρ + √k)) := by
  obtain ⟨p1, p2, -⟩ := ptsN_facts
  have hħ0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have := (((tendsto_const_nhds (x := ρ + √k)).add p1).add (p2.div_const (ρ ^ 2))).add ((he.add hħ0).const_mul (1 + √(k * Λ)))
  simpa [errQ] using this

theorem errQ_mono {ħ k μ Λ ρ e : ℝ} {n : ℕ} (hk : 0 < k) (hμ : μ ≤ Λ) (hħ : 0 < ħ) (he : 0 ≤ e) : errQ ħ n k μ ρ e ≤ errQ ħ n k Λ ρ e := by
  have hsq : √(k * μ) ≤ √(k * Λ) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hμ hk.le)
  unfold errQ
  gcongr

theorem errQ_integral {ħ k μ ρ a b : ℝ} {n : ℕ} {e : ℝ → ℝ} (he : IntervalIntegrable e volume a b) : ∫ t in a..b, errQ ħ n k μ ρ (e t) = (b - a) * errQ ħ n k μ ρ 0 + (1 + √(k * μ)) * ∫ t in a..b, e t := by
  have : (fun t => errQ ħ n k μ ρ (e t)) = fun t => errQ ħ n k μ ρ 0 + (1 + √(k * μ)) * e t := funext fun t => by simp only [errQ]; ring
  rw [this, intervalIntegral.integral_add intervalIntegrable_const (he.const_mul _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]

/-- **Near the state at the first time there are functions of the core whose current is that of the path**, to any accuracy, with one bound of the kinetic energy. -/
theorem current_slow {κ : Type*} (T : WaveSystem κ) {L σ τ : ℝ} (hL : 0 < L) (hστ : σ < τ) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {wH : ℝ × ℝ → ℍ} (hw : Path L σ τ fun r => (wH r : ℂ)) {x : ∀ ħ, HN (ptsN ħ + 1)} (hx : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, EnergyLe T L ħ (ptsN ħ) t E (V ħ (ptsN ħ) t 0 (x ħ)))
    (hf : ∀ t ∈ Icc σ τ, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪x ħ, (latGowdy T L ħ (ptsN ħ) obsO (V ħ (ptsN ħ))).W t v h (x ħ)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (wH (t, θ)) : ℝ) : ℂ) * Complex.I))))
    {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - wH (t, θ)‖ ≤ ρ₁ → z ∈ U) (α β : ℝ) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ (h : Test L) (δ : ℝ), 0 < δ → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ v : Core (ptsN ħ + 1), ‖cv none v‖ ≤ 1 ∧ ‖cv none v - V ħ (ptsN ħ) σ 0 (x ħ)‖ ≤ δ ∧ ħ ^ 2 * dens₀ L (ptsN ħ) * ∑ j, ∫ z, grad2 v j z ∂muN (ptsN ħ + 1) ≤ E₀ ∧
      |ħ * (⟪cv none v, XF hχ α β (wts L (ptsN ħ) h) v⟫_ℂ).im - ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (wH (σ, θ)) (dt (fun r => (wH r : ℂ)) (σ, θ))| ≤ δ := by
  obtain ⟨E', hE'0, htot, hconc⟩ := follow_prelim T hL hV hw hx hE hf
  obtain ⟨w, hwd⟩ : ∃ w : ℝ × ℝ → ℂ, w = fun r => (wH r : ℂ) := ⟨_, rfl⟩
  have hU' : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - w (t, θ)‖ ≤ ρ₁ → z ∈ U := by rw [hwd]; exact hU
  have ew : ∀ r, (wH r : ℂ) = w r := fun r => by rw [hwd]
  simp only [ew] at hw hconc ⊢
  refine ⟨E' + 1, by linarith, fun h δ hδ => ?_⟩
  obtain ⟨A, C, ρ₀, hA, hC, hρ₀, hstep⟩ := slow_mean hL hστ hE'0 hw hχ hρ₁ hU' α β h
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun t => ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) := ⟨_, rfl⟩
  have cJ : ContinuousOn J (Icc σ τ) := hJ ▸ hw.cont_int hL α β (1, 0) h.2.1.continuous
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  -- the length of the interval
  obtain ⟨s, hs0, hsτ, hsA, hsJ⟩ : ∃ s : ℝ, 0 < s ∧ σ + s ≤ τ ∧ A * s ≤ δ / 8 ∧ ∀ t ∈ Icc σ (σ + s), |J t - J σ| ≤ δ / 8 := by
    obtain ⟨d, hd, hd'⟩ := Metric.continuousWithinAt_iff.1 (cJ σ mσ) (δ / 8) (by positivity)
    have hts : 0 < τ - σ := by linarith
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (τ - σ) (min (d / 2) (δ / (8 * (A + 1)))) := ⟨_, rfl⟩
    have a1 : s ≤ τ - σ := hs ▸ min_le_left _ _
    have a2 : s ≤ d / 2 := hs ▸ (min_le_right _ _).trans (min_le_left _ _)
    have a3 : s ≤ δ / (8 * (A + 1)) := hs ▸ (min_le_right _ _).trans (min_le_right _ _)
    have a0 : 0 < s := by rw [hs]; positivity
    rw [le_div_iff₀ (by positivity)] at a3
    refine ⟨s, a0, by linarith, by nlinarith, fun t ht => ?_⟩
    have := hd' (x := t) ⟨ht.1, by linarith [ht.2]⟩ (by rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
    rw [Real.dist_eq] at this
    exact this.le
  have hsub : Icc σ (σ + s) ⊆ Icc σ τ := Icc_subset_Icc_right hsτ
  have hab : σ ≤ σ + s := by linarith
  -- the distance to the path and the number `k`
  obtain ⟨r, hr0, hr1, hrρ, hrδ, hrC⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ₀ ∧ r ≤ δ / 2 ∧ C * (r + r + (r + r)) + (1 + s) * (C * (s * (r + r))) ≤ s * δ / 4 := by
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C * 4 + (1 + s) * (C * (s * 2)) := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by rw [hD]; positivity
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (min 1 ρ₀) (min (δ / 2) (s * δ / (4 * (D + 1)))) := ⟨_, rfl⟩
    have a3 : r ≤ s * δ / (4 * (D + 1)) := hr ▸ (min_le_right _ _).trans (min_le_right _ _)
    have a0 : 0 < r := by rw [hr]; positivity
    rw [le_div_iff₀ (by positivity)] at a3
    refine ⟨r, a0, hr ▸ (min_le_left _ _).trans (min_le_left _ _), hr ▸ (min_le_left _ _).trans (min_le_right _ _), hr ▸ (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have e1 : C * (r + r + (r + r)) + (1 + s) * (C * (s * (r + r))) = D * r := by rw [hD]; ring
    rw [e1]; nlinarith
  have hk : 0 < r ^ 2 := by positivity
  have hk1 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
  have hsk : √(r ^ 2) = r := Real.sqrt_sq hr0.le
  obtain ⟨Λ, hΛ, hslow⟩ := exists_slow hE'0 hk
  -- the part of the states far from the path
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℝ → ℝ, e = fun ħ t => ‖mulOp (awayB r (smp' L (ptsN ħ) w t)) (V ħ (ptsN ħ) t 0 (x ħ))‖ := ⟨_, rfl⟩
  have he0 : ∀ ħ t, 0 ≤ e ħ t := fun ħ t => he ▸ norm_nonneg _
  have he1 : ∀ ħ, 0 < ħ → ∀ t, e ħ t ≤ 1 := fun ħ hħ t => by
    rw [he]; exact (away_le_norm _ _ _).trans (by rw [LinearIsometryEquiv.norm_map, hx ħ hħ])
  have hec : ∀ ħ, 0 < ħ → ContinuousOn (e ħ) (Icc σ τ) := fun ħ hħ => by
    rw [he]; exact continuous_away hr0 (hw.cont_smp _) ((hV ħ hħ (ptsN ħ)).continuous 0 (x ħ)).continuousOn
  have hept : ∀ t ∈ Icc σ τ, Tendsto (fun ħ => e ħ t) (𝓝[>] 0) (𝓝 0) := fun t ht => by
    refine squeeze_zero (fun ħ => he0 ħ t) (fun ħ => ?_) (hconc t ht (r / 4) (by positivity))
    rw [he]; exact away_le_far hr0 _ _
  have hint : Tendsto (fun ħ => ∫ t in σ..σ + s, e ħ t) (𝓝[>] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := σ) (b := σ + s) (F := e) (f := fun _ => 0) (l := 𝓝[>] (0 : ℝ)) (fun _ => 1)
      (by
        filter_upwards [self_mem_nhdsWithin] with ħ hħ
        refine ((hec ħ hħ).mono ?_).aestronglyMeasurable measurableSet_uIoc
        rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self.trans hsub)
      (by
        filter_upwards [self_mem_nhdsWithin] with ħ hħ
        exact ae_of_all _ fun t _ => by rw [Real.norm_of_nonneg (he0 ħ t)]; exact he1 ħ hħ t)
      intervalIntegrable_const
      (ae_of_all _ fun t ht => by
        rw [uIoc_of_le hab] at ht
        exact hept t (hsub (Ioc_subset_Icc_self ht)))
    simpa using this
  -- the bound and its limit
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun ħ => C * (errQ ħ (ptsN ħ) (r ^ 2) Λ r (e ħ σ) + errQ ħ (ptsN ħ) (r ^ 2) Λ r (e ħ (σ + s))) + s * (A * s + δ / 8) +
      (1 + s) * (C * (s * errQ ħ (ptsN ħ) (r ^ 2) Λ r 0 + (1 + √(r ^ 2 * Λ)) * ∫ t in σ..σ + s, e ħ t)) := ⟨_, rfl⟩
  have hRlim : Tendsto R (𝓝[>] 0) (𝓝 (C * (r + r + (r + r)) + s * (A * s + δ / 8) + (1 + s) * (C * (s * (r + r) + (1 + √(r ^ 2 * Λ)) * 0)))) := by
    have b1 := errQ_tendsto (k := r ^ 2) (Λ := Λ) (ρ := r) (hept σ mσ)
    have b2 := errQ_tendsto (k := r ^ 2) (Λ := Λ) (ρ := r) (hept (σ + s) (hsub (right_mem_Icc.2 hab)))
    have b3 := errQ_tendsto (k := r ^ 2) (Λ := Λ) (ρ := r) (e := fun _ => 0) tendsto_const_nhds
    rw [hsk] at b1 b2 b3
    rw [hR]
    exact (((b1.add b2).const_mul C).add_const _).add ((((b3.const_mul s).add (hint.const_mul _)).const_mul C).const_mul (1 + s))
  have hlt : C * (r + r + (r + r)) + s * (A * s + δ / 8) + (1 + s) * (C * (s * (r + r) + (1 + √(r ^ 2 * Λ)) * 0)) < s * δ := by
    have : s * (A * s + δ / 8) ≤ s * (δ / 4) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
    rw [mul_zero, add_zero]
    have := mul_pos hs0 hδ
    linarith
  obtain ⟨-, p2, p3⟩ := ptsN_facts
  have hħ0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, htot, p3, p2.eventually (gt_mem_nhds one_pos), hRlim.eventually (gt_mem_nhds hlt), hħ0.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity)), hħ0.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 hn hx1 hRħ hħδ hħ1
  have hħ : 0 < ħ := hħ
  have hflow := hV ħ hħ (ptsN ħ)
  obtain ⟨q, a, b⟩ := h1 σ mσ
  have hy : ‖embN (ptsN ħ + 1) q‖ = 1 := by rw [a, LinearIsometryEquiv.norm_map, hx ħ hħ]
  obtain ⟨μ, hμ, F, F', hS⟩ := hslow T hL hħ hn hστ.le hflow q hy.le b ħ hħ
  have hcomp : ∀ t, V ħ (ptsN ħ) t σ (embN (ptsN ħ + 1) q) = V ħ (ptsN ħ) t 0 (x ħ) := fun t => by
    rw [a]; exact congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) (hflow.comp 0 σ t)
  have hfar : ∀ t ∈ Icc σ τ, ‖indV (measurableSet_far (r / 2) (smp' L (ptsN ħ) w t)) (V ħ (ptsN ħ) t σ (embN (ptsN ħ + 1) q))‖ ≤ e ħ t := fun t _ => by rw [hcomp, he]; exact far_le_away hr0 _ _
  have h2 := hstep (e := e ħ) (Ω := δ / 8) hn hħ hx1.le hk hk1 hμ.1 hr0 hrρ hs0.le hsτ hS hy (hec ħ hħ) hfar (fun t _ => he1 ħ hħ t) (by rw [hJ] at hsJ; exact hsJ)
  refine ⟨F σ, hS.unit σ mσ, ?_, ((hS.snap hL hħ mσ (smp' L (ptsN ħ) w σ) r (hfar σ mσ)).kin).trans (by linarith), ?_⟩
  · rw [← hcomp]
    refine (hS.near σ mσ).trans ?_
    have : √(r ^ 2 / μ) ≤ r := by rw [← hsk]; exact Real.sqrt_le_sqrt (by rw [hsk]; exact div_le_self hk.le hμ.1)
    linarith
  · have ie : IntervalIntegrable (e ħ) volume σ (σ + s) := ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact (hec ħ hħ).mono hsub)
    rw [errQ_integral ie, show σ + s - σ = s by ring] at h2
    have hi0 : 0 ≤ ∫ t in σ..σ + s, e ħ t := intervalIntegral.integral_nonneg hab fun t _ => he0 ħ t
    have hsq : √(r ^ 2 * μ) ≤ √(r ^ 2 * Λ) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hμ.2 hk.le)
    have c1 := errQ_mono (n := ptsN ħ) (ρ := r) hk hμ.2 hħ (he0 ħ σ)
    have c2 := errQ_mono (n := ptsN ħ) (ρ := r) hk hμ.2 hħ (he0 ħ (σ + s))
    have c3 := errQ_mono (n := ptsN ħ) (ρ := r) hk hμ.2 hħ (le_refl 0)
    have c4 : C * (errQ ħ (ptsN ħ) (r ^ 2) μ r (e ħ σ) + errQ ħ (ptsN ħ) (r ^ 2) μ r (e ħ (σ + s))) + s * (A * s + δ / 8) +
        (1 + s) * (C * (s * errQ ħ (ptsN ħ) (r ^ 2) μ r 0 + (1 + √(r ^ 2 * μ)) * ∫ t in σ..σ + s, e ħ t)) ≤ R ħ := by
      rw [hR]; beta_reduce
      gcongr
    exact (lt_of_mul_lt_mul_left ((h2.trans c4).trans_lt hRħ) hs0.le).le

/-! ## 4. The current at the first time -/

theorem ptsN_mul_le {ħ : ℝ} (hħ : 0 < ħ) (h : ħ * ((ptsN ħ : ℝ) + 1) ^ 2 ≤ 1) : ħ * ((ptsN ħ : ℝ) + 1) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (ptsN ħ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (ptsN ħ)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hħ.le) h
  nlinarith

/-- **The velocity of the states is that of the path, at the first time of an interval on which they follow it.** The current of every family of functions of the core near the states, of bounded kinetic energy, with a continuous periodic weight. -/
theorem current_at {κ : Type*} (T : WaveSystem κ) {L σ τ : ℝ} (hL : 0 < L) (hστ : σ < τ) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {wH : ℝ × ℝ → ℍ} (hw : Path L σ τ fun r => (wH r : ℂ)) {x : ∀ ħ, HN (ptsN ħ + 1)} (hx : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1)
    {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc σ τ, EnergyLe T L ħ (ptsN ħ) t E (V ħ (ptsN ħ) t 0 (x ħ)))
    (hf : ∀ t ∈ Icc σ τ, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪x ħ, (latGowdy T L ħ (ptsN ħ) obsO (V ħ (ptsN ħ))).W t v h (x ħ)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (wH (t, θ)) : ℝ) : ℂ) * Complex.I))))
    {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hU : ∀ t ∈ Icc σ τ, ∀ θ, ∀ z : ℂ, ‖z - wH (t, θ)‖ ≤ ρ₁ → z ∈ U) (α β : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g L)
    {F : ∀ ħ, Core (ptsN ħ + 1)} (hF : Tendsto (fun ħ => ‖cv none (F ħ) - V ħ (ptsN ħ) σ 0 (x ħ)‖) (𝓝[>] 0) (𝓝 0)) {E' : ℝ} (hFE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ 2 * dens₀ L (ptsN ħ) * ∑ j, ∫ z, grad2 (F ħ) j z ∂muN (ptsN ħ + 1) ≤ E') :
    Tendsto (fun ħ => ħ * (⟪cv none (F ħ), XF hχ α β (fun j : Fin (ptsN ħ + 1) => g (j * (L / ((ptsN ħ : ℝ) + 1)))) (F ħ)⟫_ℂ).im) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, g θ * cur α β (wH (σ, θ)) (dt (fun r => (wH r : ℂ)) (σ, θ)))) := by
  obtain ⟨E₀, hE₀, hslow⟩ := current_slow T hL hστ hV hw hx hE hf hχ hρ₁ hU α β
  obtain ⟨C, hC, hXF⟩ := XF_scaled hL hχ α β
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun θ => cur α β (wH (σ, θ)) (dt (fun r => (wH r : ℂ)) (σ, θ)) := ⟨_, rfl⟩
  have mσ : σ ∈ Icc σ τ := left_mem_Icc.2 hστ.le
  have hcc : Continuous c := by
    have := (hw.cont_cur α β (1, 0)).comp (f := fun θ : ℝ => (σ, θ)) (by fun_prop : Continuous fun θ : ℝ => (σ, θ)).continuousOn (s := univ) fun θ _ => ⟨mσ, mem_univ _⟩
    rw [hc]; exact continuousOn_univ.1 this
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hcc.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 hL.le))
  have ec : ∀ θ, cur α β (wH (σ, θ)) (dt (fun r => (wH r : ℂ)) (σ, θ)) = c θ := fun θ => by rw [hc]
  simp only [ec] at hslow ⊢
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = √(2 * L * E') + √(2 * L * E₀) + 2 := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  -- a smooth weight
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (2 * (C * S) + K * L) ≤ δ / 4 := by
    refine ⟨δ / (4 * (2 * (C * S) + K * L + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hC hS0.le, mul_nonneg hK0 hL.le]
  obtain ⟨h, hh⟩ := exists_test_near hL hg hp hε0
  obtain ⟨H, hH0, hH⟩ := test_bound hL h
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ 2 * d * (2 * (C * H * S)) + d ≤ δ / 4 := by
    refine ⟨δ / (4 * (4 * (C * H * S) + 1)), by positivity, ?_⟩
    have e1 : ∀ d : ℝ, 2 * d * (2 * (C * H * S)) + d = d * (4 * (C * H * S) + 1) := fun d => by ring
    rw [e1, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact le_of_eq (by ring)
  have hJ : |(∫ θ in (0 : ℝ)..L, h.1 θ * c θ) - ∫ θ in (0 : ℝ)..L, g θ * c θ| ≤ ε * (K * L) := by
    have i1 : IntervalIntegrable (fun θ => h.1 θ * c θ) volume 0 L := (h.2.1.continuous.mul hcc).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => g θ * c θ) volume 0 L := (hg.mul hcc).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * K) fun θ hθ => ?_).trans (le_of_eq (by rw [sub_zero, abs_of_pos hL, mul_assoc]))
    rw [uIoc_of_le hL.le] at hθ
    rw [← sub_mul, norm_mul]
    exact mul_le_mul (hh θ) (hK θ (Ioc_subset_Icc_self hθ)) (norm_nonneg _) hε0.le
  obtain ⟨-, p2, -⟩ := ptsN_facts
  filter_upwards [self_mem_nhdsWithin, hFE, p2.eventually (gt_mem_nhds one_pos), hslow h d hd0, hF.eventually (gt_mem_nhds hd0), hF.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h2 h3 h4 h5
  have hħ : 0 < ħ := hħ
  obtain ⟨v, v1, v2, v3, v4⟩ := h3
  have hn := ptsN_mul_le hħ h2.le
  have hu : ‖cv none (F ħ)‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' (cv none (F ħ)) (V ħ (ptsN ħ) σ 0 (x ħ))
    rw [LinearIsometryEquiv.norm_map, hx ħ hħ] at this
    linarith
  have q1 := Real.sqrt_nonneg (2 * L * E')
  have q2 := Real.sqrt_nonneg (2 * L * E₀)
  -- the two sizes
  have s1 : ħ * ‖XF hχ α β (wts L (ptsN ħ) h) (F ħ)‖ ≤ C * H * S := (hXF (ptsN ħ) ħ H E' _ (F ħ) hħ hn (fun j => hH _) h1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have s2 : ħ * ‖XF hχ α β (wts L (ptsN ħ) h) v‖ ≤ C * H * S := (hXF (ptsN ħ) ħ H E₀ _ v hħ hn (fun j => hH _) v3).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  obtain ⟨gj, hgj⟩ : ∃ gj : Fin (ptsN ħ + 1) → ℝ, gj = fun j : Fin (ptsN ħ + 1) => g (j * (L / ((ptsN ħ : ℝ) + 1))) := ⟨_, rfl⟩
  have s3 : ħ * ‖XF hχ α β gj (F ħ) - XF hχ α β (wts L (ptsN ħ) h) (F ħ)‖ ≤ C * ε * S := by
    rw [XF_sub_wts]
    refine (hXF (ptsN ħ) ħ ε E' _ (F ħ) hħ hn (fun j => ?_) h1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    rw [hgj, abs_sub_comm]; exact hh _
  rw [← hgj, Real.dist_eq]
  -- the three steps
  have t1 : |ħ * (⟪cv none (F ħ), XF hχ α β gj (F ħ)⟫_ℂ).im - ħ * (⟪cv none (F ħ), XF hχ α β (wts L (ptsN ħ) h) (F ħ)⟫_ℂ).im| ≤ 2 * (C * ε * S) := by
    rw [← mul_sub, ← Complex.sub_im, ← inner_sub_right, abs_mul, abs_of_pos hħ]
    have a1 := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (cv none (F ħ)) (XF hχ α β gj (F ħ) - XF hχ α β (wts L (ptsN ħ) h) (F ħ)))
    calc _ ≤ ħ * (‖cv none (F ħ)‖ * ‖XF hχ α β gj (F ħ) - XF hχ α β (wts L (ptsN ħ) h) (F ħ)‖) := mul_le_mul_of_nonneg_left a1 hħ.le
      _ = ‖cv none (F ħ)‖ * (ħ * ‖XF hχ α β gj (F ħ) - XF hχ α β (wts L (ptsN ħ) h) (F ħ)‖) := by ring
      _ ≤ _ := mul_le_mul hu s3 (by positivity) (by norm_num)
  have t2 : |ħ * (⟪cv none (F ħ), XF hχ α β (wts L (ptsN ħ) h) (F ħ)⟫_ℂ).im - ħ * (⟪cv none v, XF hχ α β (wts L (ptsN ħ) h) v⟫_ℂ).im| ≤ 2 * d * (2 * (C * H * S)) := by
    rw [← mul_sub, ← Complex.sub_im, abs_mul, abs_of_pos hħ]
    have a1 := (Complex.abs_im_le_norm _).trans (current_diff hχ α β (wts L (ptsN ħ) h) (F ħ) v)
    have a2 : ‖cv none (F ħ) - cv none v‖ ≤ 2 * d := by
      have := norm_sub_le_norm_sub_add_norm_sub (cv none (F ħ)) (V ħ (ptsN ħ) σ 0 (x ħ)) (cv none v)
      rw [norm_sub_rev (V ħ (ptsN ħ) σ 0 (x ħ))] at this
      linarith
    calc _ ≤ ħ * (‖cv none (F ħ) - cv none v‖ * (‖XF hχ α β (wts L (ptsN ħ) h) (F ħ)‖ + ‖XF hχ α β (wts L (ptsN ħ) h) v‖)) := mul_le_mul_of_nonneg_left a1 hħ.le
      _ = ‖cv none (F ħ) - cv none v‖ * (ħ * ‖XF hχ α β (wts L (ptsN ħ) h) (F ħ)‖ + ħ * ‖XF hχ α β (wts L (ptsN ħ) h) v‖) := by ring
      _ ≤ _ := mul_le_mul a2 (by linarith) (by positivity) (by positivity)
  have e1 : ε * (2 * (C * S) + K * L) = 2 * (C * ε * S) + ε * (K * L) := by ring
  rw [e1] at hε
  rw [abs_le] at t1 t2 v4 hJ
  rw [abs_lt]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, v4.1, v4.2, hJ.1, hJ.2]

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.slow_mean
#print axioms RH.GravityLaw.EinsteinLimit.current_slow
#print axioms RH.GravityLaw.EinsteinLimit.current_at
