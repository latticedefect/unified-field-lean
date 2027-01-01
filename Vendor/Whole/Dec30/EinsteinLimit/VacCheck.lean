import Vendor.Whole.Dec30.EinsteinLimit.Vacuum

/-!
# What `rootIIVacuum` says and what it does not: the independent check

From the independent checker of `rootIIVacuum` (2026-12-31).

* **`field_shape`**: every solution of the two field equations is followed by states whose energy tends to its wave map energy, and their momentum tends to **half its total flux**, whatever that is.
* **`momentum_forced`**: conversely, for states that follow a metric and whose energy tends to that of the metric, the limit of the momentum at an inner time is half the total flux of the metric.
* **`ripple_free_iff`**: so for such states "the momentum tends to zero" says neither more nor less than that the metric is a vacuum metric (`VacuumPair`). The evolution does not give the momentum constraint: it is asked of the states.
* **`momentum_excludes`**: a metric with total flux `−2π`: states follow it, with its energy, with momentum tending to `−π`; none do in the sense of `FollowsVacuum`; and no periodic `λ` makes it a vacuum metric. So the energy condition alone does not give a vacuum metric.
* `onlyVacuum_one_time`: the energy and the momentum at one inner time are enough.
* `vacuumPair_iff`: `VacuumPair` is the field equations with total flux zero.
* `EveryVacuum.everySolution`, `not_everyVacuum_frozen`, `onlyVacuum_met`.
* `momQ_integrable`, `abs_totM_le`: the integrals in `momQ` exist on the whole form domain, and the momentum is at most `e^t` times the energy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.Calculus

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

open RH.GravityLaw.Gowdy (late base gowdy FieldEquations gowdy_isVacuum_iff mode modeD)

universe u

/-! ## 1. Simple consequences -/

section simple

variable {κ : Type u} {T : WaveSystem κ} {L : ℝ} {f : ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {N : ℝ → ℕ}

/-- The first direction contains that of `RootIIJoint`. -/
theorem EveryVacuum.everySolution (H : EveryVacuum T L f V N) : EverySolution T L f V N := fun P P' lam T0 τ₀ τ₁ a b c d e g h i j => by
  obtain ⟨x, hx⟩ := H P P' lam T0 τ₀ τ₁ a b c d e g h i j
  exact ⟨x, hx.follows⟩

/-- With the evolution frozen the first direction fails. -/
theorem not_everyVacuum_frozen (T : WaveSystem κ) (hL : 0 < L) (hf : Separating f) (N : ℝ → ℕ) : ¬ EveryVacuum T L f (fun _ _ _ _ => 1) N :=
  fun H => not_everySolution_frozen T hL hf N H.everySolution

/-- **`VacuumPair` is the two field equations together with total flux zero**, at one time or at all times. -/
theorem vacuumPair_iff {P P' : Coord 2 → ℝ} {a b : ℝ} (hL : 0 < L) (hP : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 P' r)
    (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) {t : ℝ} (ht : t ∈ Ioo a b) :
    VacuumPair L P P' {r | r 0 ∈ Ioo a b} ↔ FieldEquations P P' {r | r 0 ∈ Ioo a b} ∧ ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt t θ) = 0 := by
  refine ⟨fun ⟨lam, hs, hp, hv⟩ => ?_, fun ⟨h1, h2⟩ => vacuumPair_of_flux hL hP hP' pP pP' h1 ht h2⟩
  obtain ⟨h1, h2⟩ := (gowdy_isVacuum_iff (isOpen_slab a b) hP hP' hs).1 hv
  refine ⟨h1, ?_⟩
  have hm : ∀ θ, Gowdy.pt t θ ∈ {r : Coord 2 | r 0 ∈ Ioo a b} := fun _ => ht
  have e : ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt t θ) = lam (Gowdy.pt t L) - lam (Gowdy.pt t 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => lam (Gowdy.pt t θ)) (fun θ _ => ?_) ((Gowdy.continuous_theta fun θ => (contDiffAt_density (hP _ (hm θ)) (hP' _ (hm θ))).2.continuousAt).intervalIntegrable _ _)
    exact (Gowdy.hasDerivAt_theta ((hs _ (hm θ)).differentiableAt (by norm_num))).congr_deriv (h2 _ (hm θ)).2
  have := hp t 0 ht
  rw [zero_add] at this
  rw [e, this, sub_self]

end simple

/-! ## 2. The momentum is that of the metric -/

section forced

variable {κ : Type u} {T : WaveSystem κ} {L : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {P P' : Coord 2 → ℝ} {τ₀ τ₁ t m : ℝ} {x : ∀ ħ, HN (ptsN ħ + 1)}

/-- **The energy condition decides the momentum**: for states that follow a metric, with energy tending to that of the metric, the limit of the momentum at an inner time is half the total flux. -/
theorem momentum_forced (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n))
    (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r)
    (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x))
    (hin : InTable P P' τ₀ τ₁) (hF : Follows T L obsO V ptsN x P P' τ₀ τ₁) (ht : t ∈ Ioo τ₀ τ₁) (hS : ShapeAt T L ptsN (fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) t (Gowdy.energy P P' L t) m) :
    m = 1 / 2 * ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt t θ) := by
  obtain ⟨g, hg⟩ := hin
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (t + τ₁) / 2 := ⟨_, rfl⟩
  have h1 : τ₀ < t := ht.1
  have h4 := ht.2
  have h2 : t < τ := by linarith
  have h3 : τ < τ₁ := by linarith
  have hw : Path L t τ (cw (mv g P P')) := path_of_metric h1 h3 hP hP' pP pP' hg
  obtain ⟨E, hFw⟩ := hF.fw hV hw h1.le h3.le
  obtain ⟨q, hq, he, hm⟩ := hS
  have hP1 : ∀ θ, ContDiffAt ℝ 1 P (Gowdy.pt t θ) := fun θ => (hP _ ht).of_le (by norm_num)
  have hP1' : ∀ θ, ContDiffAt ℝ 1 P' (Gowdy.pt t θ) := fun θ => (hP' _ ht).of_le (by norm_num)
  have he' := (enN_iff hL hV hF.unit hq).1 he
  rw [← waveE_metric hP1 hP1' g] at he'
  rw [mom_metric hP1 hP1' g, ← tendsto_nhds_unique ((hFw.form_limit hL h2 hq).2 he') hm]
  ring

/-- **For states without ripples "momentum zero" is "vacuum"**: neither more nor less. -/
theorem ripple_free_iff (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n))
    (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r)
    (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x))
    (hin : InTable P P' τ₀ τ₁) (hF : Follows T L obsO V ptsN x P P' τ₀ τ₁) (ht : t ∈ Ioo τ₀ τ₁) (hS : ShapeAt T L ptsN (fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) t (Gowdy.energy P P' L t) m) :
    m = 0 ↔ VacuumPair L P P' {r | r 0 ∈ Ioo τ₀ τ₁} := by
  have hE := onlySolutions_rate T hL V hV P P' τ₀ τ₁ x hP hP' pP pP' hin hF
  rw [vacuumPair_iff hL hP hP' pP pP' ht, momentum_forced hL hV hP hP' pP pP' hin hF ht hS]
  exact ⟨fun h => ⟨hE, by linarith⟩, fun h => by rw [h.2, mul_zero]⟩

/-- **One inner time is enough** for the second direction. -/
theorem onlyVacuum_one_time (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n))
    (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r)
    (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x))
    (hin : InTable P P' τ₀ τ₁) (hF : Follows T L obsO V ptsN x P P' τ₀ τ₁) (ht : t ∈ Ioo τ₀ τ₁) (hS : ShapeAt T L ptsN (fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) t (Gowdy.energy P P' L t) 0) :
    VacuumPair L P P' {r | r 0 ∈ Ioo τ₀ τ₁} := (ripple_free_iff hL hV hP hP' pP pP' hin hF ht hS).1 rfl

end forced

/-! ## 3. Every solution of the field equations is followed without ripples -/

/-- **Every solution of the two field equations is followed without ripples, and the momentum tends to half its total flux.** Nothing is asked of `λ`. The proof is that of `everyVacuum_rate`. -/
theorem field_shape {κ : Type u} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {P P' : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ} (hP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (hP' : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r)
    (pP : ∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) (hF : FieldEquations P P' (late T0))
    (h0 : T0 < τ₀) (hle : τ₀ ≤ τ₁) (hin : InTable P P' τ₀ τ₁) : ∃ x, Follows T L obsO V ptsN x P P' τ₀ τ₁ ∧
      ∀ t ∈ Icc τ₀ τ₁, ShapeAt T L ptsN (fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) t (Gowdy.energy P P' L t) (1 / 2 * ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt t θ)) := by
  obtain ⟨g, hg⟩ := hin
  have hW : IsWave L T0 (cw (mv g P P')) := isWave_smul g (isWave_of_field hP hP' pP pP' hF)
  obtain ⟨δ, hδ, -, hin⟩ := exists_longer hL hW h0 fun t ht θ => coe_mem_tileC.2 (hg t ht θ)
  obtain ⟨b, hb⟩ : ∃ b, b = τ₁ + δ := ⟨_, rfl⟩
  have hb1 : τ₁ < b := by linarith
  have hin : ∀ t ∈ Icc τ₀ b, ∀ θ, cw (mv g P P') (t, θ) ∈ tileC := fun t ht θ => hin t ⟨by linarith [ht.1], hb ▸ ht.2⟩ θ
  obtain ⟨m, hm, hmP⟩ := diagonal_nat (P := fun _ k ħ => ∃ x : HN (ptsN ħ + 1), ‖x‖ = 1 ∧ (∀ t ∈ Icc τ₀ b, ‖indV (measurableSet_far (1 / ((k : ℝ) + 1)) (smp L (ptsN ħ) (cw (mv g P P')) t)) (V ħ (ptsN ħ) t 0 x)‖ ≤ 1 / ((k : ℝ) + 1)) ∧
      ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) τ₀ 0 x ∧ totE L ħ τ₀ q ≤ waveE L (cw (mv g P P')) τ₀ + 1 / ((k : ℝ) + 1)) fun _ => ⟨0, fun k _ => by
    obtain ⟨c, hc, n₀, H⟩ := fol_sharp.{u} hL hW h0 (hle.trans hb1.le) hin (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    filter_upwards [self_mem_nhdsWithin, tendsto_ptsN.eventually_ge_atTop n₀, tendsto_ptsN_small.eventually (gt_mem_nhds hc)] with ħ hħ h1 h2
    exact H (ptsN ħ) h1 ħ hħ h2.le T (V ħ (ptsN ħ)) (hV ħ hħ _)⟩
  have hmP := hmP 0
  have hm0 : Tendsto (fun ħ => 1 / ((m ħ : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  obtain ⟨x, hx, hgood, hfields⟩ := states_of_metric hL tendsto_ptsN T obsO V hV hW h0 (τ₁ := b)
    (fun ħ x => ∃ q : QN (ptsN ħ + 1), embN (ptsN ħ + 1) q = V ħ (ptsN ħ) τ₀ 0 x ∧ totE L ħ τ₀ q ≤ waveE L (cw (mv g P P')) τ₀ + 1 / ((m ħ : ℝ) + 1)) fun η hη => by
      filter_upwards [hmP, hm0.eventually (gt_mem_nhds hη)] with ħ h1 h2
      obtain ⟨x, a, c, d⟩ := h1
      refine ⟨x, a, fun t ht => ((norm_indV_mono _ (measurableSet_far _ _) (far_mono h2.le _) _).trans (c t ht)).trans h2.le, d⟩
  obtain ⟨q, hq⟩ := exists_fun_of_eventually (α := fun ħ => ℝ → QN (ptsN ħ + 1)) (Q := fun ħ p => (∀ t, embN (ptsN ħ + 1) (p t) = V ħ (ptsN ħ) t 0 (x ħ)) ∧ totE L ħ τ₀ (p τ₀) ≤ waveE L (cw (mv g P P')) τ₀ + 1 / ((m ħ : ℝ) + 1)) (by
    filter_upwards [self_mem_nhdsWithin, hgood] with ħ hħ h1
    have hħ : 0 < ħ := hħ
    obtain ⟨q₀, a, b⟩ := h1
    obtain ⟨p, hp⟩ := gowdy_path T (Z := fun _ _ => 1) (ħ := ħ) (n := ptsN ħ) (by simpa using hħ) hL (hV ħ hħ _) τ₀ q₀
    have hp' : ∀ t, embN (ptsN ħ + 1) (p t) = V ħ (ptsN ħ) t 0 (x ħ) := fun t => by
      rw [hp, a]
      exact congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) ((hV ħ hħ (ptsN ħ)).comp 0 τ₀ t)
    refine ⟨p, hp', ?_⟩
    rw [show p τ₀ = q₀ from embN_injective ((hp' τ₀).trans a.symm)]
    exact b)
  have hq1 : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ) := hq.mono fun _ hh => hh.1
  have hen : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc τ₀ b, EnergyLe T L ħ (ptsN ħ) t (waveE L (cw (mv g P P')) τ₀ + 1) (V ħ (ptsN ħ) t 0 (x ħ)) := by
    filter_upwards [self_mem_nhdsWithin, hq, hm0.eventually (gt_mem_nhds one_pos)] with ħ hħ h1 h2 t ht
    exact later_energy T hL hħ (hV ħ hħ _) (hx ħ) h1.1 (h1.2.trans (by linarith)) ht.1
  have hpath : Path L τ₀ b (cw (mv g P P')) := ⟨fun r hr => (hW.smooth r (h0.trans_le hr.1)).of_le (by norm_num), fun t ht θ => hW.per t θ (h0.trans_le ht.1), hin⟩
  have hFw : Fw T L τ₀ b V (mv g P P') x (waveE L (cw (mv g P P')) τ₀ + 1) := ⟨hV, hpath, fun ħ _ => hx ħ, hen, fun t ht v h => by rw [int_mv]; exact hfields t ht v h⟩
  have hs : ∀ η : ℝ, 0 < η → ∀ᶠ ħ in 𝓝[>] (0 : ℝ), totE L ħ τ₀ (q ħ τ₀) ≤ waveE L (cw (mv g P P')) τ₀ + η := fun η hη => by
    filter_upwards [hq, hm0.eventually (gt_mem_nhds hη)] with ħ h1 h2
    exact h1.2.trans (by linarith)
  have hsub : Icc τ₀ τ₁ ⊆ Icc τ₀ b := Icc_subset_Icc le_rfl hb1.le
  refine ⟨x, ⟨fun ħ _ => hx ħ, ⟨_, hen.mono fun ħ hh t ht => hh t (hsub ht)⟩, fun t ht => hfields t (hsub ht)⟩, fun t ht => ?_⟩
  have hT : T0 < t := h0.trans_le ht.1
  have hP1 : ∀ θ, ContDiffAt ℝ 1 P (Gowdy.pt t θ) := fun θ => (hP _ hT).of_le (by norm_num)
  have hP1' : ∀ θ, ContDiffAt ℝ 1 P' (Gowdy.pt t θ) := fun θ => (hP' _ hT).of_le (by norm_num)
  have htb : t < b := ht.2.trans_lt hb1
  have hqt : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ) := hq1.mono fun _ hh => hh t
  obtain ⟨k1, k2⟩ := (hFw.mono ht.1 le_rfl).form_limit hL htb hqt
  have hlim : Tendsto (fun ħ => totE L ħ t (q ħ t)) (𝓝[>] 0) (𝓝 (waveE L (cw (mv g P P')) t)) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [k1 (η / 2) (by positivity), hFw.later hL (ht.1.trans_lt htb) hW h0 hq1 hs (hsub ht) (show 0 < η / 2 by positivity)] with ħ h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨fun ħ => q ħ t, hqt, ?_, ?_⟩
  · rw [enN_iff hL hV (fun ħ _ => hx ħ) hqt, ← waveE_metric hP1 hP1' g]; exact hlim
  · have := k2 hlim
    rwa [show (∫ θ in (0 : ℝ)..L, pair (cw (mv g P P') (t, θ)) (dθ (cw (mv g P P')) (t, θ)) (dt (cw (mv g P P')) (t, θ))) = 1 / 2 * ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt t θ) by rw [mom_metric hP1 hP1' g]; ring] at this

/-! ## 4. What the momentum condition excludes -/

/-- The total flux of `pp C` is `−2π` at every time after `0`. -/
theorem flux_pp (C : ℝ) {t : ℝ} (ht : 0 < t) : ∫ θ in (0 : ℝ)..(2 * Real.pi), Gowdy.flux (pp C) (fun _ => 1 / 4) (Gowdy.pt t θ) = -(2 * Real.pi) := by
  have hm : mode t ≠ 0 := (mode_pos ht.le).ne'
  have hw : mode t * bD t - bb t * modeD t = 1 := by rw [bD, bb]; field_simp; ring
  obtain ⟨a, ha⟩ : ∃ a, a = mode t := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a, a = modeD t := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = bb t := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ a, a = bD t := ⟨_, rfl⟩
  have e : ∀ θ, Gowdy.flux (pp C) (fun _ => 1 / 4) (Gowdy.pt t θ) = 2 * ((-(a * Real.sin θ) + b * Real.cos θ) * (-C + a' * Real.cos θ + b' * Real.sin θ)) := fun θ => by
    have e := dpp C (r := Gowdy.pt t θ) ht
    have p0 : Gowdy.pt t θ 0 = t := rfl
    have p1 : Gowdy.pt t θ 1 = θ := rfl
    simp only [Gowdy.flux, dconst, e.1, e.2, p0, p1, ha, ha', hb, hb']
    ring
  rw [← ha, ← ha', ← hb, ← hb'] at hw
  have hF : ∀ θ, HasDerivAt (fun θ => 2 * (-C * (a * Real.cos θ + b * Real.sin θ) - (a * a') * (Real.sin θ ^ 2 / 2) + (b * b') * (Real.sin θ ^ 2 / 2) -
      a * b' * ((θ - Real.sin θ * Real.cos θ) / 2) + b * a' * ((θ + Real.sin θ * Real.cos θ) / 2)))
      (Gowdy.flux (pp C) (fun _ => 1 / 4) (Gowdy.pt t θ)) θ := fun θ => by
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have hi := hasDerivAt_id' θ
    refine (((((((hc.const_mul a).fun_add (hs.const_mul b)).const_mul (-C)).fun_sub (((hs.fun_pow 2).div_const 2).const_mul (a * a'))).fun_add (((hs.fun_pow 2).div_const 2).const_mul (b * b'))).fun_sub
      (((hi.fun_sub (hs.fun_mul hc)).div_const 2).const_mul (a * b'))).fun_add (((hi.fun_add (hs.fun_mul hc)).div_const 2).const_mul (b * a'))).const_mul 2 |>.congr_deriv ?_
    rw [e]
    have sc := Real.sin_sq_add_cos_sq θ
    push_cast
    linear_combination (a * b' - b * a') * sc
  have hcont : Continuous fun θ => Gowdy.flux (pp C) (fun _ => 1 / 4) (Gowdy.pt t θ) := by
    rw [funext e]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hF θ) (hcont.intervalIntegrable _ _)]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  linear_combination (-(2 * Real.pi)) * hw

/-- For large `C` the points of `pp C` are in the table on `[1, 2]`. -/
theorem exists_pp_in_table : ∃ C : ℝ, ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ, gowdyPt (pp C) (fun _ => 1 / 4) (Gowdy.pt t θ) ∈ tile := by
  have cb : ContinuousOn (fun t => |mode t| + |bb t|) (Icc 1 2) := fun t ht =>
    (Gowdy.contDiff_mode.1.continuous.continuousAt.abs.add (hbb (by linarith [ht.1])).continuousAt.abs).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨le_rfl, by norm_num⟩)
  refine ⟨M + 1, fun t ht θ => ?_⟩
  have h1 := (le_abs_self _).trans (hM t ht)
  have h2 : mode t * Real.cos θ ≤ |mode t| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ))
  have h3 : bb t * Real.sin θ ≤ |bb t| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ))
  have hP : pp (M + 1) (Gowdy.pt t θ) < 0 := by
    show -(M + 1) * t + mode t * Real.cos θ + bb t * Real.sin θ < 0
    nlinarith [ht.1]
  have hy : 1 < Real.exp (-pp (M + 1) (Gowdy.pt t θ)) := Real.one_lt_exp_iff.2 (neg_pos.2 hP)
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℝ) < 1 / 4; norm_num
  · show (1 / 4 : ℝ) < 1 / 2; norm_num
  · show 1 < Complex.normSq ⟨1 / 4, Real.exp (-pp (M + 1) (Gowdy.pt t θ))⟩
    rw [Complex.normSq_mk]; nlinarith

/-- **The momentum condition is what excludes a metric with flux.** `P = −Cτ + f(τ) cos θ + b(τ) sin θ`, `P' = 1/4` (`Flux.lean`), on the data of `rootIIVacuum`: it solves the two field equations; states follow it on `[1, 2]`, with energy tending to its energy at every time, and their momentum
tends to `−π`, half its total flux; no states follow it in the sense of `FollowsVacuum`; and it is not a vacuum metric, whatever periodic `λ` one takes. -/
theorem momentum_excludes {κ : Type u} (T : WaveSystem κ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) :
    ∃ P : Coord 2 → ℝ, FieldEquations P (fun _ => 1 / 4) (late 0) ∧ InTable P (fun _ => 1 / 4) 1 2 ∧
      (∃ x, Follows T (2 * Real.pi) obsO V ptsN x P (fun _ => 1 / 4) 1 2 ∧
        ∀ t ∈ Icc (1 : ℝ) 2, ShapeAt T (2 * Real.pi) ptsN (fun ħ => V ħ (ptsN ħ) t 0 (x ħ)) t (Gowdy.energy P (fun _ => 1 / 4) (2 * Real.pi) t) (-Real.pi)) ∧
      (¬ ∃ x, FollowsVacuum T (2 * Real.pi) obsO V ptsN x P (fun _ => 1 / 4) 1 2) ∧ ¬ VacuumPair (2 * Real.pi) P (fun _ => 1 / 4) {r | r 0 ∈ Ioo (1 : ℝ) 2} := by
  have hL : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨C, hC⟩ := exists_pp_in_table
  have hin : InTable (pp C) (fun _ => 1 / 4) 1 2 := ⟨1, fun τ hτ θ => by rw [one_smul]; exact hC τ hτ θ⟩
  have h32 : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := by norm_num
  have hsm : ∀ r : Coord 2, r 0 ∈ Ioo (1 : ℝ) 2 → ContDiffAt ℝ 2 (pp C) r := fun r hr => (smpp C (one_pos.trans hr.1)).of_le (by norm_num)
  have hno : ¬ VacuumPair (2 * Real.pi) (pp C) (fun _ => 1 / 4) {r | r 0 ∈ Ioo (1 : ℝ) 2} := fun h => by
    have := ((vacuumPair_iff hL hsm (fun _ _ => contDiffAt_const) (fun t x => perpp C t x) (fun _ _ => rfl) h32).1 h).2
    rw [flux_pp C (by norm_num)] at this
    linarith [Real.pi_pos]
  refine ⟨pp C, fieldpp C, hin, ?_, fun ⟨x, hx⟩ => hno ?_, hno⟩
  · obtain ⟨x, h1, h2⟩ := field_shape T hL V hV (T0 := 0) (fun r hr => smpp C hr) (fun _ _ => contDiffAt_const) (fun t x _ => perpp C t x) (fun _ _ _ => rfl) (fieldpp C) one_pos (by norm_num) hin
    refine ⟨x, h1, fun t ht => ?_⟩
    have := h2 t ht
    rwa [flux_pp C (one_pos.trans_le ht.1), show 1 / 2 * -(2 * Real.pi) = -Real.pi by ring] at this
  · exact onlyVacuum_rate T hL V hV (pp C) (fun _ => 1 / 4) 1 2 x hsm (fun _ _ => contDiffAt_const) (fun t x => perpp C t x) (fun _ _ => rfl) hin hx

/-! ## 5. The hypotheses of both directions are met -/

/-- **Both directions are met on the data of `rootIIVacuum`** by a vacuum metric that depends on `θ` and moves. -/
theorem onlyVacuum_met : ∃ (T : WaveSystem ℕ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (x : ∀ ħ, HN (ptsN ħ + 1)),
    (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ EveryVacuum T (2 * Real.pi) obsO V ptsN ∧ OnlyVacuum T (2 * Real.pi) obsO V ptsN ∧
      InTable (Gowdy.wavyP (-1)) (fun _ => 1 / 4) 7 8 ∧ FollowsVacuum T (2 * Real.pi) obsO V ptsN x (Gowdy.wavyP (-1)) (fun _ => 1 / 4) 7 8 ∧
        gowdyPt (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.pt 7 0) ≠ gowdyPt (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.pt 7 Real.pi) ∧
          ∃ θ, gowdyPt (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.pt 7 θ) ≠ gowdyPt (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.pt 8 θ) := by
  obtain ⟨T⟩ := exists_waveSystem
  have hL : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨-, V, -, hV⟩ := exists_obs_flows T hL
  have h7 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := wavy_vacuum_in_table 0 7 8 h7
  obtain ⟨x, hx⟩ := everyVacuum_rate T hL V hV (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.wavyL (-1)) 0 7 8 a1 a2 a3 a4 (fun _ _ _ => rfl) a5 a6 (by norm_num) a7
  refine ⟨T, V, x, hV, everyVacuum_rate T hL V hV, onlyVacuum_rate T hL V hV, a7, hx, a8 7 ⟨le_rfl, by norm_num⟩, ?_⟩
  by_contra hn
  push Not at hn
  have h1 : ∀ θ, Gowdy.wavyP (-1) (Gowdy.pt 7 θ) = Gowdy.wavyP (-1) (Gowdy.pt 8 θ) := fun θ => by
    have h := congrArg UpperHalfPlane.im (hn θ)
    have h : Real.exp (-Gowdy.wavyP (-1) (Gowdy.pt 7 θ)) = Real.exp (-Gowdy.wavyP (-1) (Gowdy.pt 8 θ)) := h
    linarith [Real.exp_injective h]
  have e1 := h1 0
  have e2 := h1 Real.pi
  have p0 : ∀ t θ, Gowdy.wavyP (-1) (Gowdy.pt t θ) = -1 * t + mode t * Real.cos θ := fun _ _ => rfl
  rw [p0, p0, Real.cos_zero] at e1
  rw [p0, p0, Real.cos_pi] at e2
  linarith

/-! ## 6. The momentum on the form domain -/

/-- **The integrals in `momQ` exist** for every vector of the form domain: no value `0` from an integral that does not exist. -/
theorem momQ_integrable {N : ℕ} (q : QN N) (j : Fin N) :
    Integrable (fun z => conj ((q : GS N) none z) * ((dB j j 1 z : ℂ) * (q : GS N) (some (j, true)) z + (dB j j Complex.I z : ℂ) * (q : GS N) (some (j, false)) z)) (muN N) := by
  have e : ∀ (v : ℂ) (hv : v = 1 ∨ v = Complex.I) (c : Comp N), Integrable (fun z => conj ((q : GS N) none z) * ((dB j j v z : ℂ) * (q : GS N) c z)) (muN N) := fun v hv c => by
    refine ((Lp.memLp (stepL j v hv q)).star.integrable_mul (Lp.memLp ((q : GS N) c))).congr ?_
    filter_upwards [(memLp_step j v hv q).coeFn_toLp] with z a
    show conj (stepL j v hv q z) * _ = _
    rw [show stepL j v hv q z = _ from a, map_mul, Complex.conj_ofReal]; ring
  exact ((e 1 (Or.inl rfl) _).add (e Complex.I (Or.inr rfl) _)).congr (ae_of_all _ fun z => (mul_add _ _ _).symm)

/-- **The momentum is at most `e^t` times the energy**, on the whole form domain, at every number of points and every `ħ > 0`. It is the inequality `|flux| ≤ e^t · density` of the metric. -/
theorem abs_totM_le {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ} (t : ℝ) (q : QN (n + 1)) : |totM L ħ q| ≤ Real.exp t * totE L ħ t q := by
  obtain ⟨S, hS⟩ : ∃ S : Fin (n + 1) → ℝ, S = fun j => ∫ z, ManyPoints.gap j z ^ 2 * ‖(q : GS (n + 1)) none z‖ ^ 2 ∂muN (n + 1) := ⟨_, rfl⟩
  have hint : ∀ j, Integrable (fun z => ManyPoints.gap j z ^ 2 * ‖(q : GS (n + 1)) none z‖ ^ 2) (muN (n + 1)) := fun j => by
    have := (memLp_couple q j).integrable_norm_pow (p := 2) two_ne_zero
    refine this.congr (ae_of_all _ fun z => ?_)
    show ‖((ManyPoints.gap j z : ℝ) : ℂ) * (q : GS (n + 1)) none z‖ ^ (2 : ℕ) = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  -- the two components of the step
  have hs : ∀ j, ‖stepL j 1 (Or.inl rfl) q‖ ^ 2 ≤ 4 * S j ∧ ‖stepL j Complex.I (Or.inr rfl) q‖ ^ 2 ≤ 4 * S j ∧
      ‖stepL j 1 (Or.inl rfl) q‖ ^ 2 + ‖stepL j Complex.I (Or.inr rfl) q‖ ^ 2 ≤ 4 * S j := fun j => by
    have hsq : ∀ (v : ℂ) (hv : v = 1 ∨ v = Complex.I), ‖stepL j v hv q‖ ^ 2 = ∫ z, dB j j v z ^ 2 * ‖(q : GS (n + 1)) none z‖ ^ 2 ∂muN (n + 1) ∧ Integrable (fun z => dB j j v z ^ 2 * ‖(q : GS (n + 1)) none z‖ ^ 2) (muN (n + 1)) := fun v hv => by
      have h1 : ∀ᵐ z ∂muN (n + 1), ‖stepL j v hv q z‖ ^ 2 = dB j j v z ^ 2 * ‖(q : GS (n + 1)) none z‖ ^ 2 := by
        filter_upwards [(memLp_step j v hv q).coeFn_toLp] with z a
        rw [show stepL j v hv q z = _ from a, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      refine ⟨by rw [← integral_norm_sq]; exact integral_congr_ae h1, ?_⟩
      have := (Lp.memLp (stepL j v hv q)).integrable_norm_pow (p := 2) two_ne_zero
      exact this.congr h1
    obtain ⟨a1, i1⟩ := hsq 1 (Or.inl rfl)
    obtain ⟨a2, i2⟩ := hsq Complex.I (Or.inr rfl)
    have h3 : ‖stepL j 1 (Or.inl rfl) q‖ ^ 2 + ‖stepL j Complex.I (Or.inr rfl) q‖ ^ 2 ≤ 4 * S j := by
      rw [a1, a2, ← integral_add i1 i2, hS, ← integral_const_mul]
      refine integral_mono (i1.add i2) ((hint j).const_mul 4) fun z => ?_
      show dB j j 1 z ^ 2 * _ + dB j j Complex.I z ^ 2 * _ ≤ 4 * (ManyPoints.gap j z ^ 2 * _)
      have : dB j j 1 z ^ 2 + dB j j Complex.I z ^ 2 ≤ 4 * ManyPoints.gap j z ^ 2 := by
        by_cases hj : finRotate (n + 1) j = j
        · have h0 : ∀ u : Fin (n + 1) → ℂ, fderiv ℝ (sB j) (cz z) u = 0 := fun u => by
            have : sB j = fun _ : Fin (n + 1) → ℂ => (0 : ℝ) := funext fun ζ => by
              rw [sB, hj]
              simp only [sqd]
              have : cc (ζ j, ζ j) = 1 := by simp [cc]
              rw [this]; simp
            rw [this]; simp
          rw [dB, dB, h0, h0]; nlinarith [sq_nonneg (ManyPoints.gap j z)]
        · rw [dB_near hj (Or.inl rfl) z]; exact le_of_eq (by ring)
      have h0 : 0 ≤ ‖(q : GS (n + 1)) none z‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this h0]
    exact ⟨by nlinarith [sq_nonneg ‖stepL j Complex.I (Or.inr rfl) q‖], by nlinarith [sq_nonneg ‖stepL j 1 (Or.inl rfl) q‖], h3⟩
  obtain ⟨K, hK⟩ : ∃ K : Fin (n + 1) → ℝ, K = fun j => ‖(q : GS (n + 1)) (some (j, true))‖ ^ 2 + ‖(q : GS (n + 1)) (some (j, false))‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Real.exp (-t) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ Real.exp_pos _
  -- one point
  have h1 : ∀ j, w * ħ * |(⟪stepL j 1 (Or.inl rfl) q, (q : GS (n + 1)) (some (j, true))⟫_ℂ + ⟪stepL j Complex.I (Or.inr rfl) q, (q : GS (n + 1)) (some (j, false))⟫_ℂ).im| ≤ ħ ^ 2 * K j + w ^ 2 * S j := fun j => by
    obtain ⟨-, -, h3⟩ := hs j
    have a1 := norm_inner_le_norm (𝕜 := ℂ) (stepL j 1 (Or.inl rfl) q) ((q : GS (n + 1)) (some (j, true)))
    have a2 := norm_inner_le_norm (𝕜 := ℂ) (stepL j Complex.I (Or.inr rfl) q) ((q : GS (n + 1)) (some (j, false)))
    have a3 := (Complex.abs_im_le_norm (⟪stepL j 1 (Or.inl rfl) q, (q : GS (n + 1)) (some (j, true))⟫_ℂ + ⟪stepL j Complex.I (Or.inr rfl) q, (q : GS (n + 1)) (some (j, false))⟫_ℂ)).trans ((norm_add_le _ _).trans (add_le_add a1 a2))
    rw [hK]
    simp only
    obtain ⟨s, hs'⟩ : ∃ s, s = ‖stepL j 1 (Or.inl rfl) q‖ := ⟨_, rfl⟩
    obtain ⟨s', hs''⟩ : ∃ s, s = ‖stepL j Complex.I (Or.inr rfl) q‖ := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ s, s = ‖(q : GS (n + 1)) (some (j, true))‖ := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ s, s = ‖(q : GS (n + 1)) (some (j, false))‖ := ⟨_, rfl⟩
    rw [← hs', ← hs''] at h3
    rw [← hs', ← hs'', ← hp, ← hp'] at a3
    rw [← hp, ← hp']
    have a4 := mul_le_mul_of_nonneg_left a3 (mul_pos hw0 hħ).le
    nlinarith [sq_nonneg (w * s - 2 * (ħ * p)), sq_nonneg (w * s' - 2 * (ħ * p')), mul_le_mul_of_nonneg_left h3 (sq_nonneg w)]
  -- the sum
  have h2 : w * ħ * |∑ j, (⟪stepL j 1 (Or.inl rfl) q, (q : GS (n + 1)) (some (j, true))⟫_ℂ + ⟪stepL j Complex.I (Or.inr rfl) q, (q : GS (n + 1)) (some (j, false))⟫_ℂ).im| ≤ ħ ^ 2 * ∑ j, K j + w ^ 2 * ∑ j, S j := by
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (mul_pos hw0 hħ).le).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => h1 j
  have h3 : energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) q = ∑ j, K j + w ^ 2 / ħ ^ 2 * ∑ j, S j := by
    rw [energyN, gRen_eps n (by simpa using hħ.le), mul_one, hK, hS, ← integral_finsetSum _ fun j _ => hint j, hw, ← Real.exp_nat_mul]
    congr 2
    · congr 2; push_cast; ring
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show coupling z * _ = _
      rw [coupling, Finset.sum_mul]; rfl
  have h4 : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ ^ 2 * (((n : ℝ) + 1) / (2 * L)) := by rw [gRen_rate n (by simpa using hħ) hL]; ring
  have hc : 0 < ((n : ℝ) + 1) / (2 * L) := by positivity
  have h5 : totE L ħ t q = ((n : ℝ) + 1) / (2 * L) * (ħ ^ 2 * ∑ j, K j + w ^ 2 * ∑ j, S j) := by
    rw [totE, h3, h4]; field_simp
  have h6 : Real.exp t * w = 1 := by rw [hw, ← Real.exp_add]; simp
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ j, (⟪stepL j 1 (Or.inl rfl) q, (q : GS (n + 1)) (some (j, true))⟫_ℂ + ⟪stepL j Complex.I (Or.inr rfl) q, (q : GS (n + 1)) (some (j, false))⟫_ℂ).im := ⟨_, rfl⟩
  rw [← hM] at h2
  have h7 : |totM L ħ q| = ((n : ℝ) + 1) / (2 * L) * (ħ * |M|) := by
    rw [totM, momQ_eq, ← hM, show ħ * (((n : ℝ) + 1) / L) * (-(1 / 2) * M) = -(((n : ℝ) + 1) / (2 * L) * (ħ * M)) by field_simp, abs_neg, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hħ]
  rw [h7, h5]
  calc ((n : ℝ) + 1) / (2 * L) * (ħ * |M|) = Real.exp t * (((n : ℝ) + 1) / (2 * L) * (w * ħ * |M|)) := by linear_combination (-(((n : ℝ) + 1) / (2 * L) * (ħ * |M|))) * h6
    _ ≤ _ := by gcongr

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.not_everyVacuum_frozen
#print axioms RH.GravityLaw.EinsteinLimit.vacuumPair_iff
#print axioms RH.GravityLaw.EinsteinLimit.momentum_forced
#print axioms RH.GravityLaw.EinsteinLimit.ripple_free_iff
#print axioms RH.GravityLaw.EinsteinLimit.onlyVacuum_one_time
#print axioms RH.GravityLaw.EinsteinLimit.field_shape
#print axioms RH.GravityLaw.EinsteinLimit.momentum_excludes
#print axioms RH.GravityLaw.EinsteinLimit.onlyVacuum_met
#print axioms RH.GravityLaw.EinsteinLimit.momQ_integrable
#print axioms RH.GravityLaw.EinsteinLimit.abs_totM_le
