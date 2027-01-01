import Vendor.Whole.Jan01.UnfoldedMomentum.Momentum
import Vendor.Whole.Dec31.UnfoldedOnly.Joint
import Vendor.Whole.Dec30.EinsteinLimit.Vacuum

/-!
# What is followed without ripples and with momentum zero is a vacuum metric, across walls

Ninth file.

* `ThinWalls`: the universe meets the walls in a null set of space and time. `ThinWalls.off`: then no open piece of it lies on the walls.
* **`FollowsVacuumU`**: unit states of bounded energy follow the metric, at every time their energy tends to that of the metric's two waves, and their momentum, over every stretch of time, tends to zero.
* `fl_of_follows`: such states as vectors of the form domain that solve the equation.
* **`onlyVacuumU`**: then some periodic `λ` makes the metric a solution of all of Einstein's vacuum equations. It may cross any walls.

The momentum is asked for over stretches of time, which is less than at every time: the energy bounds it (`abs_mom_le`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow
open RH.GravityLaw.UnfoldedLimit (FollowsU)
open RH.GravityLaw.EinsteinLimit (dens₀ obsO ptsN pair dt dθ waveE VacuumPair vacuumPair_of_flux contDiffAt_gowdyPt io io_eq pair_metric tendsto_ptsN)

open scoped Topology InnerProductSpace ComplexConjugate ContDiff

/-- The universe of a metric. -/
abbrev uni (P P' : Coord 2 → ℝ) : ℝ × ℝ → ℍ := fun r => gowdyPt P P' (Gowdy.pt r.1 r.2)

/-- **The universe meets the walls in a null set of space and time.** -/
def ThinWalls (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop := ∀ᵐ r : ℝ × ℝ, r.1 ∈ Ioo τ₀ τ₁ → ∃ g : W, g • uni P P' r ∈ tile

theorem ThinWalls.off {P P' : Coord 2 → ℝ} {τ₀ τ₁ : ℝ} (h : ThinWalls P P' τ₀ τ₁) : OffWalls P P' τ₀ τ₁ := fun r hr => by
  have hd : Dense {r : ℝ × ℝ | r.1 ∈ Ioo τ₀ τ₁ → ∃ g : W, g • uni P P' r ∈ tile} := Measure.dense_of_ae h
  have ho : {s : ℝ × ℝ | s.1 ∈ Ioo τ₀ τ₁} ∈ 𝓝 r := (isOpen_Ioo.preimage continuous_fst).mem_nhds hr
  refine mem_closure_iff_nhds.2 fun t ht => ?_
  obtain ⟨s, hs, hs'⟩ := mem_closure_iff_nhds.1 (hd r) _ (inter_mem ht ho)
  exact ⟨s, hs.1, hs' hs.2⟩

/-- A metric in one copy of the table meets no wall. -/
theorem thinWalls_of_inTable {P P' : Coord 2 → ℝ} {τ₀ τ₁ : ℝ} (h : EinsteinLimit.InTable P P' τ₀ τ₁) : ThinWalls P P' τ₀ τ₁ := by
  obtain ⟨g, hg⟩ := h
  exact ae_of_all _ fun r hr => ⟨g, hg r.1 (Ioo_subset_Icc_self hr) r.2⟩

/-- **States follow a metric without ripples and with momentum zero**, on the lattice relabelled together. In the units of the classical lattice the energy is `kap · en`, the momentum `ħ (n + 1)/L · momU`. -/
structure FollowsVacuumU (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) (x : ∀ ħ, HU (N ħ)) (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop where
  follows : FollowsU L f V N x P P' τ₀ τ₁
  shape : ∃ q : ∀ ħ, ℝ → QU (N ħ) 1, (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc τ₀ τ₁, embU (N ħ) 1 (q ħ t) = V ħ (N ħ) t 0 (x ħ)) ∧
    (∀ t ∈ Icc τ₀ τ₁, Tendsto (fun ħ => kap L ħ (N ħ) * en (epl ħ t) (q ħ t)) (𝓝[>] 0) (𝓝 (Gowdy.energy P P' L t))) ∧
      ∀ s t, τ₀ < s → s ≤ t → t < τ₁ → Tendsto (fun ħ => ∫ r in s..t, ħ * (((N ħ : ℝ) + 1) / L) * momU (q ħ r)) (𝓝[>] 0) (𝓝 0)

theorem en_phase {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1) (ε : ℝ) (v : QU n 1) : en ε (c • v) = en ε v := by simp only [en, map_smul, norm_smul, hc, one_mul]

theorem uni_smooth {P P' : Coord 2 → ℝ} {τ₀ τ₁ : ℝ} (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) {r : ℝ × ℝ} (hr : r.1 ∈ Ioo τ₀ τ₁) : ContDiffAt ℝ 2 (fun r => (uni P P' r : ℂ)) r := by
  have hm : io r 0 ∈ Ioo τ₀ τ₁ := by rw [io_eq]; exact hr
  exact contDiffAt_gowdyPt (hP _ hm) (hP' _ hm)

/-- **States that follow a metric, as solutions in the form domain**: up to a phase they are the given vectors. -/
theorem fl_of_follows {L : ℝ} (hL : 0 < L) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {x : ∀ ħ, HU (ptsN ħ)} {P P' : Coord 2 → ℝ} {τ₀ τ₁ : ℝ}
    (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x))
    (hF : FollowsU L obsO V ptsN x P P' τ₀ τ₁) : ∃ (q : ∀ ħ, ℝ → QU (ptsN ħ) 1) (c : ℝ → ℝ → ℂ) (E : ℝ), (∀ ħ t, ‖c ħ t‖ = 1) ∧ (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc τ₀ τ₁, embU (ptsN ħ) 1 (q ħ t) = c ħ t • V ħ (ptsN ħ) t 0 (x ħ)) ∧ Fl L τ₀ τ₁ hL (uni P P') ptsN q E := by
  classical
  obtain ⟨E, hE⟩ := hF.energy
  have pick : ∀ ħ, ∃ (q : ℝ → QU (ptsN ħ) 1) (c : ℝ → ℂ), (∀ t, ‖c t‖ = 1) ∧ ((0 < ħ ∧ ‖x ħ‖ = 1 ∧ ∀ t ∈ Icc τ₀ τ₁, ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ t) q ≤ E) →
      (∃ hħ : 0 < ħ, (sysU hL hħ (ptsN ħ)).SolOn q τ₀ τ₁) ∧ ∀ t ∈ Icc τ₀ τ₁, embU (ptsN ħ) 1 (q t) = c t • V ħ (ptsN ħ) t 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ t) (q t) ≤ E) := fun ħ => by
    by_cases h : 0 < ħ ∧ ‖x ħ‖ = 1 ∧ ∀ t ∈ Icc τ₀ τ₁, ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ t) q ≤ E
    · obtain ⟨q, c, h1, h2, h3⟩ := sol_of_flow hL h.1 (hV ħ h.1 (ptsN ħ)) h.2.1 h.2.2
      exact ⟨q, c, h2, fun _ => ⟨⟨h.1, h1⟩, h3⟩⟩
    · exact ⟨fun _ => 0, fun _ => 1, fun _ => norm_one, fun h' => absurd h' h⟩
  choose q c hc hq using pick
  have good : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < ħ ∧ ‖x ħ‖ = 1 ∧ ∀ t ∈ Icc τ₀ τ₁, ∃ q : QU (ptsN ħ) 1, embU (ptsN ħ) 1 q = V ħ (ptsN ħ) t 0 (x ħ) ∧ kap L ħ (ptsN ħ) * en (epl ħ t) q ≤ E := by
    filter_upwards [self_mem_nhdsWithin, hF.unit, hE] with ħ a b d using ⟨a, b, d⟩
  refine ⟨q, c, E, hc, good.mono fun ħ h t ht => ((hq ħ h).2 t ht).1, fun r hr => uni_smooth hP hP' hr, fun t θ => by simp only [uni, gowdyPt, pP, pP'], tendsto_ptsN, good.mono fun ħ h => (hq ħ h).1, good.mono fun ħ h t ht => ?_,
    good.mono fun ħ h t ht => ((hq ħ h).2 t (Ioo_subset_Icc_self ht)).2, fun t ht v k => ?_⟩
  · rw [((hq ħ h).2 t (Ioo_subset_Icc_self ht)).1, norm_smul, hc, one_mul, LinearIsometryEquiv.norm_map, h.2.1]
  · refine (hF.fields t (Ioo_subset_Icc_self ht) v k).congr' ?_
    filter_upwards [good] with ħ h
    rw [latFieldU_expect (hV ħ h.1 _) obsO (x ħ) t v k, ((hq ħ h).2 t (Ioo_subset_Icc_self ht)).1, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hc]
    simp

/-- The energy and the momentum of a metric, in the integrals of its universe. -/
theorem metric_ints {L : ℝ} {P P' : Coord 2 → ℝ} {τ₀ τ₁ : ℝ} (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) {t : ℝ} (ht : t ∈ Ioo τ₀ τ₁) :
    waveE L (fun r => (uni P P' r : ℂ)) t = Gowdy.energy P P' L t ∧ ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt t θ) = 2 * flxI L (uni P P') t := by
  have h1 : ∀ θ, ContDiffAt ℝ 1 P (Gowdy.pt t θ) := fun θ => (hP _ ht).of_le (by norm_num)
  have h2 : ∀ θ, ContDiffAt ℝ 1 P' (Gowdy.pt t θ) := fun θ => (hP' _ ht).of_le (by norm_num)
  have e : (fun r : ℝ × ℝ => (uni P P' r : ℂ)) = EinsteinLimit.cw (EinsteinLimit.mv 1 P P') := by funext r; simp [EinsteinLimit.cw, EinsteinLimit.mv]
  refine ⟨by rw [e]; exact EinsteinLimit.waveE_metric h1 h2 1, ?_⟩
  rw [EinsteinLimit.mom_metric h1 h2 1, flxI, e]
  simp [EinsteinLimit.cw, EinsteinLimit.mv]

/-- **What is followed without ripples, with momentum zero over every stretch of time, is a vacuum metric**, whatever walls it crosses. -/
def OnlyVacuumU (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) : Prop := ∀ (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (x : ∀ ħ, HU (N ħ)),
  (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) →
  (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  ThinWalls P P' τ₀ τ₁ → FollowsVacuumU L f V N x P P' τ₀ τ₁ → VacuumPair L P P' {r | r 0 ∈ Ioo τ₀ τ₁}

/-- The momentum of states without ripples, whatever vectors are taken for them. -/
theorem mom_of_follows {L : ℝ} (hL : 0 < L) {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {x : ∀ ħ, HU (ptsN ħ)} {P P' : Coord 2 → ℝ} {τ₀ τ₁ : ℝ}
    (hP : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x))
    (hW : ThinWalls P P' τ₀ τ₁) (hF : FollowsU L obsO V ptsN x P P' τ₀ τ₁) {q : ∀ ħ, ℝ → QU (ptsN ħ) 1} (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc τ₀ τ₁, embU (ptsN ħ) 1 (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ))
    (hE : ∀ t ∈ Ioo τ₀ τ₁, Tendsto (fun ħ => kap L ħ (ptsN ħ) * en (epl ħ t) (q ħ t)) (𝓝[>] 0) (𝓝 (Gowdy.energy P P' L t))) {s t : ℝ} (hs : τ₀ < s) (hst : s ≤ t) (ht : t < τ₁) :
    Tendsto (fun ħ => ∫ r in s..t, ħ * (((ptsN ħ : ℝ) + 1) / L) * momU (q ħ r)) (𝓝[>] 0) (𝓝 (∫ r in s..t, flxI L (uni P P') r)) := by
  obtain ⟨q', c, E, hc, hq', H⟩ := fl_of_follows hL hV hP hP' pP pP' hF
  have same : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc τ₀ τ₁, q' ħ t = c ħ t • q ħ t := by
    filter_upwards [hq, hq'] with ħ a b t ht
    exact UnfoldedLattice.embU_injective _ 1 (by rw [b t ht, map_smul, a t ht])
  have key := mom_limit H hW (fun t ht => by
    rw [(metric_ints hP hP' ht).1]
    refine (hE t ht).congr' (same.mono fun ħ h => ?_)
    show _ = kap L ħ (ptsN ħ) * en (epl ħ t) (q' ħ t)
    rw [h t (Ioo_subset_Icc_self ht), en_phase _ (hc ħ t)]) hs hst ht
  refine key.congr' (same.mono fun ħ h => intervalIntegral.integral_congr fun r hr => ?_)
  rw [uIcc_of_le hst] at hr
  rw [momL, h r ⟨hs.le.trans hr.1, hr.2.trans ht.le⟩, momU_smul _ (hc ħ r)]

/-- **The momentum constraint across the walls.** No hypothesis but the smoothness, the period and thin walls. -/
theorem onlyVacuumU {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : OnlyVacuumU L obsO V ptsN := by
  intro P P' τ₀ τ₁ x hP hP' pP pP' hW hF
  have field := onlySolutionsU hL V hV P P' τ₀ τ₁ x hP hP' pP pP' hW.off hF.follows
  rcases le_or_gt τ₁ τ₀ with h01 | h01
  · refine ⟨fun _ => 0, fun _ _ => contDiffAt_const, fun _ _ _ => rfl, ?_⟩
    have : {r : Coord 2 | r 0 ∈ Ioo τ₀ τ₁} = ∅ := by rw [Ioo_eq_empty (not_lt.2 h01)]; rfl
    rw [this, preimage_empty]; intro p hp; exact hp.elim
  obtain ⟨q, hq, hE, hM⟩ := hF.shape
  obtain ⟨t₁, h1, h2⟩ := exists_between h01
  have zero : ∀ t ∈ Ioo t₁ τ₁, ∫ r in t₁..t, flxI L (uni P P') r = 0 := fun t ht =>
    tendsto_nhds_unique (mom_of_follows hL hV hP hP' pP pP' hW hF.follows hq (fun t ht => hE t (Ioo_subset_Icc_self ht)) h1 ht.1.le ht.2) (hM t₁ t h1 ht.1.le ht.2)
  obtain ⟨t₂, h3, h4⟩ := exists_between h2
  have cf := cont_flxI (L := L) (u := uni P P') (τ₀ := τ₀) (τ₁ := τ₁) fun r hr => uni_smooth hP hP' hr
  have ht₂ : t₂ ∈ Ioo τ₀ τ₁ := ⟨h1.trans h3, h4⟩
  have hd : HasDerivAt (fun t => ∫ r in t₁..t, flxI L (uni P P') r) (flxI L (uni P P') t₂) t₂ :=
    intervalIntegral.integral_hasDerivAt_right (cf.mono fun r hr => by rw [uIcc_of_le h3.le] at hr; exact ⟨h1.trans_le hr.1, hr.2.trans_lt h4⟩).intervalIntegrable
      (cf.stronglyMeasurableAtFilter isOpen_Ioo _ ht₂) (cf.continuousAt (isOpen_Ioo.mem_nhds ht₂))
  have h0 : flxI L (uni P P') t₂ = 0 := by
    have hz : (fun t => ∫ r in t₁..t, flxI L (uni P P') r) =ᶠ[𝓝 t₂] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds h3 h4] with t ht using zero t ht
    exact hd.unique ((hasDerivAt_const t₂ (0 : ℝ)).congr_of_eventuallyEq hz)
  exact vacuumPair_of_flux hL hP hP' pP pP' field ht₂ (by rw [(metric_ints hP hP' ht₂).2, h0, mul_zero])

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.onlyVacuumU
