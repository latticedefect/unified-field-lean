import Vendor.Whole.Dec30.EinsteinLimit.Only

/-!
# What `rootIIJoint` says and what it does not: the independent check

From the independent checker of `rootIIJoint` (2026-12-31), installed with the proofs unchanged; `follow_field` puts two of the statements together.

* **`follow_field`**: the two directions for one and the same pair `(P, P')`: if it solves the two field equations, states of bounded energy follow it; if states of bounded energy follow it, it solves the two field equations. `field_followed` is the first direction, with nothing asked of `λ`.
* **`followed_not_vacuum`**: a metric that is followed need not be a vacuum metric. The equations for `λ`, among them the momentum constraint, are not in the theorem.
* **`frozen_onlySolutions_fails`**: with the evolution replaced by the identity the third demand is false, for all observables. So it does test the evolution.
* `onlySolutions_met`: its hypotheses are met by a moving vacuum metric.
* `ham_indep`, `lam_indep`: the Hamiltonian and its lowest energy are the same for every wave system. So "for every wave system" adds nothing here, and nothing of the arithmetic of the waves is in the theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.Calculus

open RH.GravityLaw.Gowdy (late base gowdy coordPartial_of_lines mode modeD)

open scoped Topology InnerProductSpace

/-- The Hamiltonian does not depend on the wave system. -/
theorem ham_indep {κ κ' : Type*} (T : WaveSystem κ) (T' : WaveSystem κ') (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : ham T N hε = ham T' N hε := rfl

/-- Nor does its lowest eigenvalue. -/
theorem lam_le {κ κ' : Type} (T : WaveSystem κ) (T' : WaveSystem κ') (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : lamN T (n + 1) 0 ε ≤ lamN T' (n + 1) 0 ε := by
  obtain ⟨q, h1, h2⟩ := enN_vac T' n hε
  have h3 := lamN_mul_le T n hε q
  have h4 : energyN (n + 1) ε q - lamN T' (n + 1) 0 ε * ‖embN (n + 1) q‖ ^ 2 = 0 := h2
  have h5 : ‖embN (n + 1) q‖ = 1 := by rw [h1]; exact norm_vac _ _ _
  rw [h5] at h3 h4
  linarith
theorem lam_indep {κ κ' : Type} (T : WaveSystem κ) (T' : WaveSystem κ') (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : lamN T (n + 1) 0 ε = lamN T' (n + 1) 0 ε :=
  le_antisymm (lam_le T T' n hε) (lam_le T' T n hε)

/-- **The hypotheses of the third demand are met** by a moving, inhomogeneous vacuum metric, on the data of `rootIIJoint`. -/
theorem onlySolutions_met : ∃ (T : WaveSystem ℕ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (x : ∀ ħ, HN (ptsN ħ + 1)),
    (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ OnlySolutions T (2 * Real.pi) obsO V ptsN ∧
      InTable (Gowdy.wavyP (-1)) (fun _ => 1 / 4) 7 8 ∧ Follows T (2 * Real.pi) obsO V ptsN x (Gowdy.wavyP (-1)) (fun _ => 1 / 4) 7 8 ∧
        gowdyPt (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.pt 7 0) ≠ gowdyPt (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.pt 7 Real.pi) := by
  obtain ⟨T⟩ := exists_waveSystem
  have hL : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨-, V, -, hV⟩ := exists_obs_flows T hL
  have h7 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := wavy_vacuum_in_table 0 7 8 h7
  obtain ⟨x, hx⟩ := everySolution_rate T hL obsO V hV (Gowdy.wavyP (-1)) (fun _ => 1 / 4) (Gowdy.wavyL (-1)) 0 7 8 a1 a2 a3 a4 (fun _ _ _ => rfl) a5 a6 (by norm_num) a7
  exact ⟨T, V, x, hV, onlySolutions_rate T hL V hV, a7, hx, a8 7 ⟨le_rfl, by norm_num⟩⟩

/-- **Every solution of the two field equations is followed**, with nothing asked of `λ`: every periodic pair `(P, P')` of class `C³` that solves them after `T0`, on an interval of times in which its points stay in one copy of the table. -/
theorem field_followed {κ : Type} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {P P' : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ} (hP : ∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 3 P r) (hP' : ∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 3 P' r)
    (pP : ∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) (hF : Gowdy.FieldEquations P P' (Gowdy.late T0))
    (h0 : T0 < τ₀) (hle : τ₀ ≤ τ₁) (hin : InTable P P' τ₀ τ₁) : ∃ x, Follows T L f V ptsN x P P' τ₀ τ₁ := by
  obtain ⟨g, hg⟩ := hin
  have hW := isWave_smul g (isWave_of_field hP hP' pP pP' hF)
  obtain ⟨E, hE⟩ := ptsN_choice_energy.{0} hL hW h0 hle fun t ht θ => coe_mem_tileC.2 (hg t ht θ)
  obtain ⟨x, h1, h2, h3⟩ := states_of_metric hL tendsto_ptsN T f V hV hW h0 (fun ħ x => ∀ τ ∈ Icc τ₀ τ₁, EnergyLe T L ħ (ptsN ħ) τ E (V ħ (ptsN ħ) τ 0 x)) fun η hη => by
    filter_upwards [self_mem_nhdsWithin, hE η hη] with ħ hħ hF
    exact hF T (V ħ (ptsN ħ)) (hV ħ hħ (ptsN ħ))
  exact ⟨x, fun ħ _ => h1 ħ, ⟨E, h2⟩, h3⟩

/-- **Both directions for one pair.** `(P, P')` periodic, of class `C³` after `T0`, its points in one open copy of the table during `[τ₀, τ₁]`. If it solves the two field equations after `T0`, unit states of bounded energy of the lattices on `⌈ħ^(−1/49)⌉ + 1` points follow it. If
unit states of bounded energy follow it, it solves the two field equations during `(τ₀, τ₁)`. -/
theorem follow_field {κ : Type} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {P P' : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ} (hP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (hP' : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r)
    (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) (h0 : T0 < τ₀) (hle : τ₀ ≤ τ₁) (hin : InTable P P' τ₀ τ₁) :
    (Gowdy.FieldEquations P P' (late T0) → ∃ x, Follows T L obsO V ptsN x P P' τ₀ τ₁) ∧ ((∃ x, Follows T L obsO V ptsN x P P' τ₀ τ₁) → Gowdy.FieldEquations P P' {r | r 0 ∈ Ioo τ₀ τ₁}) := by
  have hl : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → r ∈ late T0 := fun r hr => h0.trans hr.1
  exact ⟨fun hF => field_followed T hL obsO V hV hP hP' (fun t x _ => pP t x) (fun t x _ => pP' t x) hF h0 hle hin, fun ⟨x, hx⟩ =>
    onlySolutions_rate T hL V hV P P' τ₀ τ₁ x (fun r hr => (hP r (hl r hr)).of_le (by norm_num)) (fun r hr => (hP' r (hl r hr)).of_le (by norm_num)) pP pP' hin hx⟩

/-- **A metric that is followed need not be a vacuum metric**: the whole of `Follows`, on the data of `rootIIJoint`, for a metric that no periodic `λ` makes a vacuum metric. The lattice does not know the momentum constraint. -/
theorem followed_not_vacuum {κ : Type} (T : WaveSystem κ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) :
    ∃ (P : Coord 2 → ℝ) (x : ∀ ħ, HN (ptsN ħ + 1)), Follows T (2 * Real.pi) obsO V ptsN x P (fun _ => 1 / 4) 1 2 ∧ InTable P (fun _ => 1 / 4) 1 2 ∧
      ∀ lam : Coord 2 → ℝ, (∀ r ∈ late 0, ContDiffAt ℝ 2 lam r) → (∀ t x, 0 < t → lam (Gowdy.pt t (x + 2 * Real.pi)) = lam (Gowdy.pt t x)) →
        ¬ IsVacuum (gowdy P (fun _ => 1 / 4) lam) (base ⁻¹' late 0) := by
  obtain ⟨P, hW, hn, ht, -⟩ := follows_nonzero_flux
  have hL : (0 : ℝ) < 2 * Real.pi := by positivity
  have hW' : IsWave (2 * Real.pi) 0 fun r => (((1 : W) • gowdyPt P (fun _ => 1 / 4) (Gowdy.pt r.1 r.2) : ℍ) : ℂ) := by simpa only [one_smul] using hW
  obtain ⟨E, hE⟩ := ptsN_choice_energy.{0} hL hW' one_pos (by norm_num : (1 : ℝ) ≤ 2) fun t h θ => by
    simp only [one_smul]; exact coe_mem_tileC.2 (ht t h θ)
  obtain ⟨x, h1, h2, h3⟩ := states_of_metric hL tendsto_ptsN T obsO V hV hW' one_pos (τ₁ := 2) (fun ħ x => ∀ τ ∈ Icc (1 : ℝ) 2, EnergyLe T (2 * Real.pi) ħ (ptsN ħ) τ E (V ħ (ptsN ħ) τ 0 x)) fun η hη => by
    filter_upwards [self_mem_nhdsWithin, hE η hη] with ħ hħ hF
    exact hF T (V ħ (ptsN ħ)) (hV ħ hħ (ptsN ħ))
  exact ⟨P, x, ⟨fun ħ _ => h1 ħ, ⟨E, h2⟩, h3⟩, ⟨1, fun τ hτ θ => by rw [one_smul]; exact ht τ hτ θ⟩, hn⟩

/-- The energy at the coupling of a later time is at most that at an earlier one, for the same state. -/
theorem energyLe_static {κ : Type*} (T : WaveSystem κ) {L ħ σ t E : ℝ} (hL : 0 < L) (hħ : 0 < ħ) (hσ : σ ≤ t) {n : ℕ} {q : QN (n + 1)}
    (h : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n σ * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n σ) q ≤ E) : EnergyLe T L ħ n t E (embN (n + 1) q) := by
  refine ⟨q, rfl, le_trans ?_ h⟩
  have hr : ∀ s, rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s = ħ * (((n : ℝ) + 1) / (2 * L)) := fun s => by rw [gRen_rate n (by simpa using hħ) hL]; ring
  have hε : ∀ s, eps (gRen (fun _ _ => 1) ħ) n s = Real.exp (-2 * s) / ħ ^ 2 := fun s => by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  rw [hr, hr, hε, hε]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 := mul_nonneg (lamN_nonneg T n (show 0 ≤ Real.exp (-2 * t) / ħ ^ 2 by positivity)) (sq_nonneg ‖embN (n + 1) q‖)
  have h3 : 0 ≤ ∫ z, coupling z * ‖embN (n + 1) q z‖ ^ 2 ∂muN (n + 1) := integral_nonneg fun z => mul_nonneg (ManyPoints.coupling_nonneg _ z) (by positivity)
  have h4 : Real.exp (-2 * t) / ħ ^ 2 ≤ Real.exp (-2 * σ) / ħ ^ 2 := by
    have := Real.exp_le_exp.2 (show -2 * t ≤ -2 * σ by linarith)
    gcongr
  have h5 := mul_le_mul_of_nonneg_right h4 h3
  rw [enN, energyN, energyN]
  rw [energyN] at *
  linarith

/-- The static loop. -/
def stat (C a b : ℝ) (r : Coord 2) : ℝ := -C + a * Real.cos (r 1) + b * Real.sin (r 1)

theorem sm_stat (C a b : ℝ) (r : Coord 2) : ContDiffAt ℝ 3 (stat C a b) r :=
  ((contDiffAt_const.add (contDiffAt_const.mul Gowdy.contDiff_cos_theta.contDiffAt)).add (contDiffAt_const.mul Gowdy.contDiff_sin_theta.contDiffAt))

theorem lines_stat (C a b : ℝ) (r : Coord 2) : coordPartial 0 (stat C a b) r = 0 ∧ coordPartial 1 (stat C a b) r = -(a * Real.sin (r 1)) + b * Real.cos (r 1) := by
  have hd : DifferentiableAt ℝ (stat C a b) r := (sm_stat C a b r).differentiableAt (by norm_num)
  refine coordPartial_of_lines hd ?_ ?_
  · show HasDerivAt (fun _ : ℝ => -C + a * Real.cos (r 1) + b * Real.sin (r 1)) 0 (r 0)
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun y : ℝ => -C + a * Real.cos y + b * Real.sin y) (-(a * Real.sin (r 1)) + b * Real.cos (r 1)) (r 1)
    exact ((((Real.hasDerivAt_cos (r 1)).const_mul a).const_add (-C)).fun_add ((Real.hasDerivAt_sin (r 1)).const_mul b)).congr_deriv (by ring)

theorem d_stat (C a b : ℝ) : coordPartial 0 (stat C a b) = (fun _ => 0) ∧ coordPartial 1 (stat C a b) = fun r : Coord 2 => -(a * Real.sin (r 1)) + b * Real.cos (r 1) :=
  ⟨funext fun r => (lines_stat C a b r).1, funext fun r => (lines_stat C a b r).2⟩

theorem dd_stat (C a b : ℝ) (r : Coord 2) : coordPartial 1 (coordPartial 1 (stat C a b)) r = -(a * Real.cos (r 1)) - b * Real.sin (r 1) := by
  have hc : ContDiffAt ℝ 2 (stat C a b) r := (sm_stat C a b r).of_le (by norm_num)
  have h : DifferentiableAt ℝ (coordPartial 1 (stat C a b)) r := differentiableAt_coordPartial hc 1
  rw [(d_stat C a b).2] at h ⊢
  refine (coordPartial_of_lines h (a := 0) ?_ ?_).2
  · show HasDerivAt (fun _ : ℝ => -(a * Real.sin (r 1)) + b * Real.cos (r 1)) 0 (r 0)
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun y : ℝ => -(a * Real.sin y) + b * Real.cos y) (-(a * Real.cos (r 1)) - b * Real.sin (r 1)) (r 1)
    exact (((Real.hasDerivAt_sin (r 1)).const_mul a).fun_neg.fun_add ((Real.hasDerivAt_cos (r 1)).const_mul b)).congr_deriv (by ring)

/-- **With the evolution frozen the third demand fails**, for every wave system and all observables, on the same number of points. -/
theorem frozen_onlySolutions_fails {κ : Type} (T : WaveSystem κ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : ¬ OnlySolutions T (2 * Real.pi) f (fun _ _ _ _ => 1) ptsN := by
  intro H
  have hL : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = |mode 1| + |bb 1| + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Coord 2 → ℝ, S = stat C (mode 1) (bb 1) := ⟨_, rfl⟩
  have hSp : ∀ t θ, S (Gowdy.pt t θ) = pp C (Gowdy.pt 1 θ) := fun t θ => by
    rw [hS]; show -C + mode 1 * Real.cos θ + bb 1 * Real.sin θ = -C * 1 + mode 1 * Real.cos θ + bb 1 * Real.sin θ; ring
  have hin : ∀ θ, gowdyPt (pp C) (fun _ => 1 / 4) (Gowdy.pt 1 θ) ∈ tile := fun θ => by
    have h2 : mode 1 * Real.cos θ ≤ |mode 1| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ))
    have h3 : bb 1 * Real.sin θ ≤ |bb 1| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ))
    have hP : pp C (Gowdy.pt 1 θ) < 0 := by
      show -C * 1 + mode 1 * Real.cos θ + bb 1 * Real.sin θ < 0
      linarith
    have hy : 1 < Real.exp (-pp C (Gowdy.pt 1 θ)) := Real.one_lt_exp_iff.2 (neg_pos.2 hP)
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) < 1 / 4; norm_num
    · show (1 / 4 : ℝ) < 1 / 2; norm_num
    · show 1 < Complex.normSq ⟨1 / 4, Real.exp (-pp C (Gowdy.pt 1 θ))⟩
      rw [Complex.normSq_mk]; nlinarith
  have hW : IsWave (2 * Real.pi) 0 fun r => (((1 : W) • gowdyPt (pp C) (fun _ => 1 / 4) (Gowdy.pt r.1 r.2) : ℍ) : ℂ) := by
    simp only [one_smul]
    exact isWave_of_field (P := pp C) (P' := fun _ => 1 / 4) (T0 := 0) (L := 2 * Real.pi) (fun r hr => smpp _ hr) (fun _ _ => contDiffAt_const) (fun t x _ => perpp _ t x) (fun _ _ _ => rfl) (fieldpp _)
  obtain ⟨E, hE⟩ := ptsN_choice_energy.{0} hL hW one_pos (le_refl (1 : ℝ)) fun t h θ => by
    obtain rfl : t = 1 := le_antisymm h.2 h.1
    simp only [one_smul]; exact coe_mem_tileC.2 (hin θ)
  obtain ⟨x, h1, h2, h3⟩ := states_of_metric hL tendsto_ptsN T f V hV hW one_pos (τ₁ := 1) (fun ħ x => ∀ τ ∈ Icc (1 : ℝ) 1, EnergyLe T (2 * Real.pi) ħ (ptsN ħ) τ E (V ħ (ptsN ħ) τ 0 x)) fun η hη => by
    filter_upwards [self_mem_nhdsWithin, hE η hη] with ħ hħ hF
    exact hF T (V ħ (ptsN ħ)) (hV ħ hħ (ptsN ħ))
  obtain ⟨C₀, c₀, -, hc₀, hfloor⟩ := lowest_le (L := 2 * Real.pi) (σ := 1) hL
  have hm : (1 : ℝ) ∈ Icc (1 : ℝ) 1 := ⟨le_rfl, le_rfl⟩
  have key : Follows T (2 * Real.pi) f (fun _ _ _ _ => 1) ptsN (fun ħ => V ħ (ptsN ħ) 1 0 (x ħ)) S (fun _ => 1 / 4) 1 2 := by
    refine ⟨fun ħ _ => by rw [LinearIsometryEquiv.norm_map, h1], ⟨E + C₀, ?_⟩, fun τ _ v h => ?_⟩
    · filter_upwards [self_mem_nhdsWithin, h2, tendsto_ptsN_small.eventually (gt_mem_nhds hc₀)] with ħ hħ a b τ hτ
      have hħ : 0 < ħ := hħ
      obtain ⟨q, e, e'⟩ := energy_total T (by rw [LinearIsometryEquiv.norm_map, h1]) (a 1 hm) (hfloor T (ptsN ħ) ħ 1 hħ (le_of_lt b) le_rfl)
      have := energyLe_static T hL hħ hτ.1 e'
      rw [e] at this
      exact this
    · have hi : (∫ θ in (0 : ℝ)..(2 * Real.pi), h.1 θ * (f v).1 (gowdyPt S (fun _ => 1 / 4) (Gowdy.pt τ θ))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), h.1 θ * (f v).1 (gowdyPt (pp C) (fun _ => 1 / 4) (Gowdy.pt 1 θ)) :=
        intervalIntegral.integral_congr fun θ _ => by simp only [gowdyPt, hSp]
      rw [hi]
      refine (h3 1 hm v h).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ħ hħ
      have hflow := hV ħ hħ (ptsN ħ)
      have e2 : V ħ (ptsN ħ) 0 1 (V ħ (ptsN ħ) 1 0 (x ħ)) = x ħ := by
        have := congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) (hflow.comp 0 1 0)
        rw [hflow.refl] at this
        exact this
      have e3 := (V ħ (ptsN ħ) 0 1).inner_map_map (V ħ (ptsN ħ) 1 0 (x ħ)) (phaseOp (smear (2 * Real.pi) (fun _ => f) (ptsN ħ) v h) (V ħ (ptsN ħ) 1 0 (x ħ)))
      rw [e2] at e3
      exact e3
  have hF := H S (fun _ => 1 / 4) 1 2 _ (fun r _ => hS ▸ (sm_stat _ _ _ r).of_le (by norm_num)) (fun _ _ => contDiffAt_const) (fun t x => by rw [hSp, hSp, perpp]) (fun _ _ => rfl)
    ⟨1, fun τ _ θ => by rw [one_smul, show gowdyPt S (fun _ => 1 / 4) (Gowdy.pt τ θ) = gowdyPt (pp C) (fun _ => 1 / 4) (Gowdy.pt 1 θ) by simp only [gowdyPt, hSp]]; exact hin θ⟩ key
  have h4 := (hF (Gowdy.pt (3 / 2) 0) (show (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 by norm_num)).1
  have p1 : Gowdy.pt (3 / 2) 0 1 = 0 := rfl
  rw [Gowdy.waveP, hS, (d_stat _ _ _).1, dd_stat, dconst, dconst, dconst, p1] at h4
  simp only [Real.cos_zero, Real.sin_zero] at h4
  have h5 := mode_pos (zero_le_one' ℝ)
  have h6 := mul_pos (Real.exp_pos (-2 * Gowdy.pt (3 / 2) 0 0)) h5
  nlinarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.follow_field
#print axioms RH.GravityLaw.EinsteinLimit.followed_not_vacuum
#print axioms RH.GravityLaw.EinsteinLimit.frozen_onlySolutions_fails
#print axioms RH.GravityLaw.EinsteinLimit.onlySolutions_met
#print axioms RH.GravityLaw.EinsteinLimit.field_followed
#print axioms RH.GravityLaw.EinsteinLimit.lam_indep
