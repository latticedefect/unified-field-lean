import Vendor.Whole.Dec30.EinsteinLimit.VacLater

/-!
# The quantum circle of tables and all of Einstein's vacuum equations

`rootIIJoint` has Einstein's equations for `P` and `P'`; the equations for `λ`, with the momentum constraint, are not in it (`followed_not_vacuum`). Here they are. The statement is on states: `FollowsVacuum` (`VacDefs.lean`) asks that the states follow the metric (`Follows`: unit, of bounded energy, with its fields in the limit) and that at every time
their energy above the lowest one tends to the energy of the waves of the metric (no ripples that the fields do not see) and their total momentum round the circle to zero.

* `EveryVacuum`, **`everyVacuum_rate`**: every Gowdy solution of Einstein's vacuum equations in the table is followed so.
* `OnlyVacuum`, **`onlyVacuum_rate`**: what is followed so is a vacuum metric: with some periodic `λ` it solves all of Einstein's vacuum equations.
* **`rootIIVacuum`**: both, on `⌈ħ^(−1/49)⌉ + 1` points, for every wave system and every length of the circle. No hypothesis.

On paper: `VACUUM.md`. The parts: `VacClass` (zero flux gives `λ`), `VacBond`, `VacSquare`, `VacState`, `VacOne` (the energy is in the limit at least that of the wave, and when it tends to it the momentum tends to that of the metric), `VacCurrent` (the velocity at one time), `VacPacket` (states that start with the energy of the wave),
`VacLater` (states without ripples stay so).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

open RH.GravityLaw.Gowdy (late base gowdy FieldEquations gowdy_isVacuum_iff)

universe u

/-! ## 1. The statement -/

section
variable {κ : Type u} (T : WaveSystem κ) (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ)

/-- **Every vacuum metric is followed without ripples.** The hypotheses are those of `EverySolution`. -/
def EveryVacuum : Prop := ∀ (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ),
  (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) →
  (∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  (∀ t x, T0 < t → lam (Gowdy.pt t (x + L)) = lam (Gowdy.pt t x)) →
  IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0) → T0 < τ₀ → InTable P P' τ₀ τ₁ → ∃ x, FollowsVacuum T L f V N x P P' τ₀ τ₁

/-- **What is followed without ripples, with total momentum zero, is a vacuum metric**: some periodic `λ` makes it a solution of all of Einstein's vacuum equations. The hypotheses are those of `OnlySolutions`. -/
def OnlyVacuum : Prop := ∀ (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (x : ∀ ħ, HN (N ħ + 1)),
  (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) →
  (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  InTable P P' τ₀ τ₁ → FollowsVacuum T L f V N x P P' τ₀ τ₁ → VacuumPair L P P' {r | r 0 ∈ Ioo τ₀ τ₁}

end

/-- **Root II with all of Einstein's vacuum equations.** -/
def RootIIVacuum : Prop := ∀ (T : WaveSystem ℕ) (L : ℝ), 0 < L → ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
  Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧
  (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧ EveryVacuum T L f V N ∧ OnlyVacuum T L f V N

/-! ## 2. The energy and the momentum of the metric -/

section metric

variable {κ : Type u} {T : WaveSystem κ} {L : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {P P' : Coord 2 → ℝ}

/-- The points of a metric, moved by a motion of the table. -/
abbrev mv (g : W) (P P' : Coord 2 → ℝ) : ℝ × ℝ → ℍ := fun r => g • gowdyPt P P' (Gowdy.pt r.1 r.2)

theorem waveE_metric {t : ℝ} (hP : ∀ θ, ContDiffAt ℝ 1 P (Gowdy.pt t θ)) (hP' : ∀ θ, ContDiffAt ℝ 1 P' (Gowdy.pt t θ)) (g : W) : waveE L (cw (mv g P P')) t = Gowdy.energy P P' L t := by
  rw [waveE, Gowdy.energy]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ => (pair_metric (hP θ) (hP' θ) g (w := cw (mv g P P')) rfl).1

theorem mom_metric {t : ℝ} (hP : ∀ θ, ContDiffAt ℝ 1 P (Gowdy.pt t θ)) (hP' : ∀ θ, ContDiffAt ℝ 1 P' (Gowdy.pt t θ)) (g : W) :
    ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt t θ) = 2 * ∫ θ in (0 : ℝ)..L, pair (cw (mv g P P') (t, θ)) (dθ (cw (mv g P P')) (t, θ)) (dt (cw (mv g P P')) (t, θ)) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ => (pair_metric (hP θ) (hP' θ) g (w := cw (mv g P P')) rfl).2.symm

/-- The fields do not see the motion. -/
theorem int_mv (g : W) (t : ℝ) (v : ℕ) (h : Test L) : (∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (mv g P P' (t, θ))) = ∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (gowdyPt P P' (Gowdy.pt t θ)) :=
  intervalIntegral.integral_congr fun θ _ => by show _ * _ = _ * _; rw [(obsO v).2 g]

theorem Follows.fw {x : ∀ ħ, HN (ptsN ħ + 1)} {τ₀ τ₁ σ τ : ℝ} (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (h : Follows T L obsO V ptsN x P P' τ₀ τ₁) {g : W} (hw : Path L σ τ (cw (mv g P P')))
    (h1 : τ₀ ≤ σ) (h2 : τ ≤ τ₁) : ∃ E, Fw T L σ τ V (mv g P P') x E := by
  obtain ⟨E, hE⟩ := h.energy
  have hsub : Icc σ τ ⊆ Icc τ₀ τ₁ := Icc_subset_Icc h1 h2
  refine ⟨E, hV, hw, h.unit, hE.mono fun ħ hh t ht => hh t (hsub ht), fun t ht v k => ?_⟩
  rw [int_mv]
  exact h.fields t (hsub ht) v k

/-- The energy above the lowest one and the whole energy have the same limit. -/
theorem enN_iff (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {x : ∀ ħ, HN (ptsN ħ + 1)} (hx : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1) {t e : ℝ} {q : ∀ ħ, QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), embN (ptsN ħ + 1) (q ħ) = V ħ (ptsN ħ) t 0 (x ħ)) :
    Tendsto (fun ħ => ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t * enN T (ptsN ħ) (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t) (q ħ)) (𝓝[>] 0) (𝓝 e) ↔ Tendsto (fun ħ => totE L ħ t (q ħ)) (𝓝[>] 0) (𝓝 e) := by
  have hlow := lowest_tendsto hL T hV t
  have e1 : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), totE L ħ t (q ħ) = ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t * enN T (ptsN ħ) (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t) (q ħ) +
      ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (ptsN ħ) t * lamN T (ptsN ħ + 1) 0 (eps (gRen (fun _ _ => 1) ħ) (ptsN ħ) t) := by
    filter_upwards [self_mem_nhdsWithin, hq] with ħ hħ h1
    rw [enN, h1, LinearIsometryEquiv.norm_map, hx ħ hħ, totE]; ring
  constructor <;> intro h
  · have := h.add hlow
    rw [add_zero] at this
    exact this.congr' (e1.mono fun ħ hh => hh.symm)
  · have := h.sub hlow
    rw [sub_zero] at this
    exact this.congr' (e1.mono fun ħ hh => by rw [hh]; ring)

end metric

/-! ## 3. What is followed without ripples is a vacuum metric -/

/-- **What is followed without ripples and with total momentum zero solves all of Einstein's vacuum equations.** -/
theorem onlyVacuum_rate {κ : Type u} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : OnlyVacuum T L obsO V ptsN := by
  intro P P' τ₀ τ₁ x hP hP' pP pP' hin hF
  have hE := onlySolutions_rate T hL V hV P P' τ₀ τ₁ x hP hP' pP pP' hin hF.follows
  by_cases hlt : τ₀ < τ₁
  swap
  · have he : {r : Coord 2 | r 0 ∈ Ioo τ₀ τ₁} = ∅ := by rw [Ioo_eq_empty hlt]; rfl
    rw [he]
    exact ⟨fun _ => 0, fun r hr => absurd hr (notMem_empty r), fun _ _ _ => rfl, fun p hp => absurd hp (notMem_empty _)⟩
  obtain ⟨g, hg⟩ := hin
  obtain ⟨t, ht⟩ : ∃ t, t = (τ₀ + τ₁) / 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (t + τ₁) / 2 := ⟨_, rfl⟩
  have h1 : τ₀ < t := by linarith
  have h2 : t < τ := by linarith
  have h3 : τ < τ₁ := by linarith
  have mt : t ∈ Ioo τ₀ τ₁ := ⟨h1, h2.trans h3⟩
  have hw : Path L t τ (cw (mv g P P')) := path_of_metric h1 h3 hP hP' pP pP' hg
  obtain ⟨E, hFw⟩ := hF.follows.fw hV hw h1.le h3.le
  obtain ⟨q, hq, he, hm⟩ := hF.shape t (Ioo_subset_Icc_self mt)
  have hP1 : ∀ θ, ContDiffAt ℝ 1 P (Gowdy.pt t θ) := fun θ => (hP _ mt).of_le (by norm_num)
  have hP1' : ∀ θ, ContDiffAt ℝ 1 P' (Gowdy.pt t θ) := fun θ => (hP' _ mt).of_le (by norm_num)
  have he' := (enN_iff hL hV hF.follows.unit hq).1 he
  rw [← waveE_metric hP1 hP1' g] at he'
  have hm' := (hFw.form_limit hL h2 hq).2 he'
  have h0 := tendsto_nhds_unique hm' hm
  exact vacuumPair_of_flux hL hP hP' pP pP' hE mt (by rw [mom_metric hP1 hP1' g, h0, mul_zero])

/-! ## 4. Every vacuum metric is followed without ripples -/

theorem exists_fun_of_eventually {α : ℝ → Type*} [∀ ħ, Nonempty (α ħ)] {Q : ∀ ħ, α ħ → Prop} (h : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ a, Q ħ a) : ∃ F : ∀ ħ, α ħ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), Q ħ (F ħ) :=
  ⟨fun ħ => Classical.epsilon (Q ħ), h.mono fun _ hh => Classical.epsilon_spec hh⟩

/-- A state that starts with energy `E'` has at most this energy above the lowest one at all later times. -/
theorem later_energy {κ : Type u} (T : WaveSystem κ) {L ħ : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) {x : HN (n + 1)} (hx : ‖x‖ = 1)
    {q : ℝ → QN (n + 1)} (hq : ∀ t, embN (n + 1) (q t) = V t 0 x) {t₀ E' : ℝ} (hE : totE L ħ t₀ (q t₀) ≤ E') {t : ℝ} (ht : t₀ ≤ t) : EnergyLe T L ħ n t E' (V t 0 x) := by
  have hn : 0 < ħ * (fun _ _ => (1 : ℝ)) ħ n := by simpa using hħ
  have hanti := mul_le_mul_of_nonneg_left (gowdy_energy_antitone T (Z := fun _ _ => 1) hn hL hV hx hq ht) hħ.le
  have e1 : ∀ s, totE L ħ s (q s) = ħ * (ħ * (1 : ℝ) * ((n : ℝ) + 1) / (2 * L) * energyN (n + 1) (Real.exp (-2 * s) / (ħ * 1) ^ 2) (q s)) := fun s => by
    rw [totE, gRen_eps n (by simpa using hħ.le), gRen_rate n (by simpa using hħ) hL]; ring
  refine ⟨q t, hq t, ?_⟩
  have hr0 : 0 ≤ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t := by rw [gRen_rate n (by simpa using hħ) hL]; positivity
  have hε0 : 0 ≤ eps (gRen (fun _ _ => 1) ħ) n t := by rw [gRen_eps n (by simpa using hħ.le)]; positivity
  have h1 : enN T n (eps (gRen (fun _ _ => 1) ħ) n t) (q t) ≤ energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) (q t) := by
    rw [enN]
    have := mul_nonneg (lamN_nonneg T n hε0) (sq_nonneg ‖embN (n + 1) (q t)‖)
    linarith
  refine (mul_le_mul_of_nonneg_left h1 hr0).trans ?_
  show totE L ħ t (q t) ≤ E'
  rw [e1] at hE ⊢
  exact hanti.trans hE

/-- **Every vacuum metric in the table is followed without ripples and with total momentum zero.** -/
theorem everyVacuum_rate {κ : Type u} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : EveryVacuum T L obsO V ptsN := by
  intro P P' lam T0 τ₀ τ₁ hP hP' hl pP pP' pl hvac h0 ⟨g, hg⟩
  by_cases hle : τ₀ ≤ τ₁
  swap
  · have hno : ∀ t, t ∉ Icc τ₀ τ₁ := fun t ht => hle (ht.1.trans ht.2)
    exact ⟨fun ħ => vac T (ptsN ħ + 1) (eps_nonneg (gRen (fun _ _ => 1) ħ) (ptsN ħ) 0), ⟨fun ħ _ => norm_vac T _ _, ⟨0, .of_forall fun ħ t ht => absurd ht (hno t)⟩, fun t ht => absurd ht (hno t)⟩, fun t ht => absurd ht (hno t)⟩
  have hW : IsWave L T0 (cw (mv g P P')) := isWave_smul g (isWave_of_vacuum hP hP' hl pP pP' hvac)
  obtain ⟨δ, hδ, -, hin⟩ := exists_longer hL hW h0 fun t ht θ => coe_mem_tileC.2 (hg t ht θ)
  obtain ⟨b, hb⟩ : ∃ b, b = τ₁ + δ := ⟨_, rfl⟩
  have hb1 : τ₁ < b := by linarith
  have hin : ∀ t ∈ Icc τ₀ b, ∀ θ, cw (mv g P P') (t, θ) ∈ tileC := fun t ht θ => hin t ⟨by linarith [ht.1], hb ▸ ht.2⟩ θ
  -- states that start with the energy of the wave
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
  -- the paths of the states in the form domain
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
  · have hz := mom_metric (L := L) hP1 hP1' g
    have hfl := ((gowdy_isVacuum_iff (Gowdy.isOpen_late T0) (fun r hr => (hP r hr).of_le (by norm_num)) (fun r hr => (hP' r hr).of_le (by norm_num)) hl).1 hvac).2
    rw [total_flux_zero hl pl hfl hT] at hz
    have := k2 hlim
    rwa [show (∫ θ in (0 : ℝ)..L, pair (cw (mv g P P') (t, θ)) (dθ (cw (mv g P P')) (t, θ)) (dt (cw (mv g P P')) (t, θ))) = 0 by linarith] at this

/-! ## 5. The theorem -/

/-- **Root II with all of Einstein's vacuum equations.** For every wave system and every length of the circle the quantum lattices of tables, with Planck's constant `ħ`, not renormalised, on `⌈ħ^(−1/49)⌉ + 1` points: as `ħ → 0`, unit states of bounded energy whose energy tends to that of the waves of the
metric and whose total momentum tends to zero follow every Gowdy solution of Einstein's vacuum equations in the table; and every metric that such states follow is, with some periodic `λ`, a solution of all of Einstein's vacuum equations. No hypothesis. -/
theorem rootIIVacuum : RootIIVacuum := fun T L hL => by
  obtain ⟨-, V, -, hV⟩ := exists_obs_flows T hL
  exact ⟨obsO, V, ptsN, obsO_separating, hV, ⟨1 / 49, by norm_num, .of_forall ptsN_ge⟩, everyVacuum_rate T hL V hV, onlyVacuum_rate T hL V hV⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.onlyVacuum_rate
#print axioms RH.GravityLaw.EinsteinLimit.everyVacuum_rate
#print axioms RH.GravityLaw.EinsteinLimit.rootIIVacuum
