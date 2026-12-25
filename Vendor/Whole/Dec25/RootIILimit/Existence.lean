import Vendor.Whole.Dec25.RootIILimit.LimitClauses
import Vendor.Whole.Dec25.RootIILimit.Decouple

/-!
# The quantised Gowdy metric, from named properties of the lattices

* **`exists_isLimit`** (the next step that `notes/Root.md` names): for couplings with `eps` of class `C¹`, bounded insertions and `UniformTimes`, along every sequence
  of lattices a subsequence of all the correlations converges to those of a `GowdyField` with `LimitClauses`: dense states, the composition law, strong
  continuity in the time and in the test function, and a strongly continuous group of **all** rotations of the circle. `exists_isLimit_gowdy`: for the
  couplings of the Gowdy metric. The one hypothesis is `UniformTimes`.
* `GowdyCore Ren T`: observables, a renormalisation and evolutions of the lattices, with the properties `CoreInputs`; every family of limits has the classical limit.
  **`gowdyExistence_of_core`**: it gives `Root.GowdyExistence T`.
* `GowdyCore' Ren T`: the same with the properties `CoreInputs'` (the reference states of all times, and the uniform decoupling). **`gowdyExistenceWith_of_core`**: it
  gives the repaired statement `GowdyExistenceWith Ren T`. `rootII'_of_core`: with `CircleExistence` it gives `RootII'`, so `RootII`; `rootIIRen_of_core`.

Used by name: `flow_translation`, `gRen_data` (`FlowUnique.lean`), `exists_limitSpace`, `LimitSpace.clauses`, `decouples_of_uniform`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. The limit from one reference state -/

/-- The state of lowest energy at the time `0`, for every number of points. -/
def vac0 (g : ℕ → ℝ → ℝ) (n : ℕ) (_ : Unit) : HN (n + 1) := vac T (n + 1) (eps_nonneg g n 0)

section one

variable {T} {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-- A limit with the operators that act on it, from the state of lowest energy at the time `0`. -/
theorem exists_field_one (hL : 0 < L) (hV : Laws V)
    (ht : ∀ n τ σ x, V n τ σ (RN (finRotate (n + 1)) x) = RN (finRotate (n + 1)) (V n τ σ x))
    (HT : UniformTimes L A V (vac0 T g)) (HF : UniformTests L A V (vac0 T g)) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T g A V (p ∘ q) ∧ LimitClauses Q ∧
      (LatticeSlice L A V (fun n => vac0 T g n ()) → LatticeCausal L A V (fun n => vac0 T g n ()) → LatticeSignal L A V (fun n => vac0 T g n ()) →
        LatticeLocal L A V (fun n => vac0 T g n ()) → Q.Clauses) := by
  have hω : ∀ n i, ‖vac0 T g n i‖ ≤ 1 := fun n i => (norm_vac _ _ _).le
  obtain ⟨q, hq, ⟨M⟩⟩ := exists_limitSpace hL hV hω HT HF (seedsDense_of_countable _) hp
  have hr : Tendsto (p ∘ q) atTop atTop := (hp.comp hq).tendsto_atTop
  obtain ⟨W, hW⟩ := M.exists_W hV
  obtain ⟨R, h1, h2, h3, h4⟩ := LimitSpace.exists_R hW hL hV hω HF hr ht fun n i => RN_vac_eq T (n + 1) _
  have hc : Dense (Submodule.span ℂ (range fun w => M.s ((), w)) : Set M.H) :=
    M.dense.mono (Submodule.span_mono (by rintro _ ⟨⟨_, w⟩, rfl⟩; exact ⟨w, rfl⟩))
  have hcl := LimitSpace.limitClauses (i₀ := ()) hW hr HT HF hc h1 h2 h3 h4
  exact ⟨q, hq, M.field () W R, LimitSpace.field_isLimit hW fun n => rfl, hcl, fun a b c d =>
    LimitSpace.clauses hW (fun n => vac0 T g n ()) (fun n => rfl) hr hV hcl a b c d⟩

end one

/-- **Compactness for time-dependent couplings, with the field of the limit.** -/
theorem exists_isLimit {g c : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hL : 0 < L)
    {ε' : ℕ → ℝ → ℝ} (hd : ∀ n τ, HasDerivAt (eps g n) (ε' n τ) τ) (hc : ∀ n, Continuous (ε' n)) (hr : ∀ n, Continuous (rate L g c n))
    (hV : ∀ n, IsLatticeFlow T L g c n (V n)) (hA : ∀ τ v, ∃ C, ∀ n, ‖(A τ n v).1‖ ≤ C) (HT : UniformTimes L A V (vac0 T g)) {p : ℕ → ℕ}
    (hp : StrictMono p) : ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T g A V (p ∘ q) ∧ LimitClauses Q := by
  obtain ⟨q, hq, Q, h1, h2, -⟩ := exists_field_one hL (laws_of_flow hV) (fun n => flow_translation T (hd n) (hc n) (hr n) (hV n)) HT
    (uniformTests_of_bounded (laws_of_flow hV) hL (fun n i => (norm_vac _ _ _).le) hA) hp
  exact ⟨q, hq, Q, h1, h2⟩

/-- **The next step named in `notes/Root.md`**: for the couplings of the quantised Gowdy wave map, with any renormalisation `Z > 0` of the coupling and insertions
that do not grow with the number of points, `UniformTimes` gives the limit field. -/
theorem exists_isLimit_gowdy {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
    (hA : ∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) (HT : UniformTimes L (fun _ => A) V (vac0 T (gRen Z ħ))) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T (gRen Z ħ) (fun _ => A) V (p ∘ q) ∧ LimitClauses Q :=
  exists_isLimit T hL (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).1) (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).2.1)
    (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).2.2) hV (fun _ => hA) HT hp

/-! ## 2. The statement of the tree -/

section core

variable (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))

variable (L) in
/-- The properties of the lattices that give `Clauses`: two uniform bounds, and one property for each clause that they do not give. -/
structure CoreInputs : Prop where
  times : UniformTimes L A V (vac0 T g)
  tests : UniformTests L A V (vac0 T g)
  slice : LatticeSlice L A V fun n => vac0 T g n ()
  causal : LatticeCausal L A V fun n => vac0 T g n ()
  signal : LatticeSignal L A V fun n => vac0 T g n ()
  arcs : LatticeLocal L A V fun n => vac0 T g n ()

/-- The classical limit, asked of every family of limits of the lattices with the clauses. -/
def ClassicalOfLimits (L : ℝ) (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : Prop :=
  ∀ Q : ℝ → GowdyField L, (∀ ħ, 0 < ħ → ∃ r : ℕ → ℕ, StrictMono r ∧ (Q ħ).IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) r ∧ (Q ħ).Clauses) →
    ClassicalLimit L f Q

/-- **What is left of `GowdyExistence`**: observables, a renormalisation and lattice evolutions with `CoreInputs` and the classical limit. -/
def GowdyCore (Ren : (ℝ → ℕ → ℝ) → (ℝ → ℕ → ℕ → Obs) → (ℕ → Obs) → Prop) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), Separating f ∧ Ren Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) ∧
      (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
      (∀ ħ, 0 < ħ → CoreInputs T L (gRen Z ħ) (fun _ => A ħ) (V ħ)) ∧ ClassicalOfLimits T L f Z A V

/-- **`GowdyExistence` from the core.** -/
theorem gowdyExistence_of_core (H : GowdyCore T Renormalised) : GowdyExistence T := fun L hL => by
  obtain ⟨f, Z, A, V, h1, h2, hZ, h3, h4, h5⟩ := H L hL
  refine ⟨f, Z, A, V, h1, h2, h3, fun p hp => ?_⟩
  have key : ∀ ħ, ∃ Q : GowdyField L, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ Q.IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ Q.Clauses := fun ħ => by
    by_cases hħ : 0 < ħ
    · have I := h4 ħ hħ
      obtain ⟨q, hq, Q, a, -, b⟩ := exists_field_one hL (laws_of_flow (h3 ħ hħ)) (fun n => by
        have d := gRen_data n (mul_pos hħ (hZ ħ hħ n)) hL
        exact flow_translation T d.1 d.2.1 d.2.2 (h3 ħ hħ n)) I.times I.tests hp
      exact ⟨Q, fun _ => ⟨q, hq, a, b I.slice I.causal I.signal I.arcs⟩⟩
    · obtain ⟨q, hq, Q, -⟩ := exists_field_one (T := T) (g := gRen Z 1) (A := fun _ => A 1) (V := V 1) hL (laws_of_flow (h3 1 one_pos)) (fun n => by
        have d := gRen_data n (mul_pos one_pos (hZ 1 one_pos n)) hL
        exact flow_translation T d.1 d.2.1 d.2.2 (h3 1 one_pos n)) (h4 1 one_pos).times (h4 1 one_pos).tests hp
      exact ⟨Q, fun h => absurd h hħ⟩
  choose Q hQ using key
  refine ⟨Q, hQ, h5 Q fun ħ hħ => ?_⟩
  obtain ⟨q, hq, a, b⟩ := hQ ħ hħ
  exact ⟨p ∘ q, hp.comp hq, a, b⟩

/-! ## 3. The repaired statement -/

/-- The state of lowest energy of the time `σ`, with its phase, carried to the time `0`. -/
def seed (θ : ℕ → ℝ → ℝ) (n : ℕ) (σ : ℝ) : HN (n + 1) := V n 0 σ (latRef T g θ n σ)

/-- The reference states are continuous in the time, uniformly in the number of points. -/
def UniformSeeds (ω : ∀ n, ℝ → HN (n + 1)) : Prop := ∀ (σ η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
  ∀ᶠ n in atTop, ∀ σ', |σ' - σ| < δ → ‖ω n σ - ω n σ'‖ ≤ η

theorem UniformSeeds.dense {ω : ∀ n, ℝ → HN (n + 1)} (H : UniformSeeds ω) : SeedsDense ω := by
  refine ⟨range ((↑) : ℚ → ℝ), countable_range _, fun σ η hη => ?_⟩
  obtain ⟨δ, h1, h2⟩ := H σ η hη
  obtain ⟨σ', hσ, hR⟩ := Metric.dense_iff.1 (Rat.denseRange_cast (𝕜 := ℝ)) σ δ h1
  rw [Metric.mem_ball, Real.dist_eq] at hσ
  exact ⟨σ', hR, by filter_upwards [h2] with n hn using hn σ' hσ⟩

variable (L) in
/-- The properties of the lattices that give the repaired clauses. -/
structure CoreInputs' (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) : Prop where
  phase_zero : ∀ n, θ n 0 = 0
  times : UniformTimes L A V (seed T g V θ)
  tests : UniformTests L A V (seed T g V θ)
  seeds : UniformSeeds (seed T g V θ)
  folium : OneFolium L A V (seed T g V θ)
  equalTime : EqualTimeCyclic L A V (seed T g V θ)
  slice : LatticeSlice L A V fun n => vac0 T g n ()
  causal : LatticeCausal L A V fun n => vac0 T g n ()
  signal : LatticeSignal L A V fun n => vac0 T g n ()
  arcs : LatticeLocal L A V fun n => vac0 T g n ()
  billiards : UniformDecoupling T L g A V ρ

variable {T g A V}

theorem seed_zero (hV : Laws V) {θ : ℕ → ℝ → ℝ} (h0 : ∀ n, θ n 0 = 0) (n : ℕ) : seed T g V θ n 0 = vac T (n + 1) (eps_nonneg g n 0) := by
  rw [seed, hV.1, latRef_zero T g θ h0]; rfl

/-- **The limit with the reference states of all times.** -/
theorem exists_field_all (hL : 0 < L) (hV : Laws V)
    (ht : ∀ n τ σ x, V n τ σ (RN (finRotate (n + 1)) x) = RN (finRotate (n + 1)) (V n τ σ x)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    (I : CoreInputs' T L g A V ρ θ) {p : ℕ → ℕ} (hp : StrictMono p) : ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L,
      Q.IsLimit T g A V (p ∘ q) ∧ Q.Clauses ∧ (∃ Ω : ∀ τ, Q.H τ, EvolutionClause T g A V (p ∘ q) θ Q Ω) ∧ Decouples T g A V (p ∘ q) ρ Q := by
  have n1 : ∀ n σ, ‖seed T g V θ n σ‖ ≤ 1 := fun n σ => by rw [seed, LinearIsometryEquiv.norm_map, norm_latRef]
  have s0 := seed_zero (T := T) (g := g) hV I.phase_zero
  obtain ⟨q, hq, ⟨M⟩⟩ := exists_limitSpace hL hV n1 I.times I.tests I.seeds.dense hp
  have hr : Tendsto (p ∘ q) atTop atTop := (hp.comp hq).tendsto_atTop
  obtain ⟨W, hW⟩ := M.exists_W hV
  obtain ⟨R, h1, h2, h3, h4⟩ := LimitSpace.exists_R hW hL hV n1 I.tests hr ht fun n σ => by
    rw [seed, ← ht, latRef, map_smul, RN_vac_eq]
  -- the states made from the reference state of the time `0` are dense
  have hc : Dense (Submodule.span ℂ (range fun w => M.s (0, w)) : Set M.H) := by
    refine dense_of_approx M.dense fun i η hη => ?_
    obtain ⟨P, hP⟩ := I.folium i.1 η hη
    have k1 := M.norm_sum_le P (fun m => ((0 : ℝ), m)) (i.1, []) (η := η) (by filter_upwards [hr.eventually hP] with n hn using hn)
    refine ⟨LimitSpace.Wl W i.2 (P.sum fun m c => c • M.s (0, m)), ?_, ?_⟩
    · rw [Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ fun m _ => by
        rw [map_smul, LimitSpace.Wl_s hW]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · have : M.s i = LimitSpace.Wl W i.2 (M.s (i.1, [])) := by rw [LimitSpace.Wl_s hW, List.append_nil]
      rw [this, ← map_sub, LinearIsometryEquiv.norm_map]
      exact k1
  have hcl := LimitSpace.limitClauses (i₀ := (0 : ℝ)) hW hr I.times I.tests hc h1 h2 h3 h4
  have hlim : (M.field 0 W R).IsLimit T g A V (p ∘ q) := LimitSpace.field_isLimit hW s0
  have hm : ∀ τ u, made (M.field 0 W R) (fun τ => M.s (τ, [])) τ u = M.s (τ, atTime τ u) := fun τ u => by
    induction u with
    | nil => rfl
    | cons a u ih =>
      show W τ a.1 a.2 (made (M.field 0 W R) (fun τ => M.s (τ, [])) τ u) = _
      rw [ih, hW]
      rfl
  refine ⟨q, hq, M.field 0 W R, hlim, LimitSpace.clauses hW (fun n => vac0 T g n ()) s0 hr hV hcl I.slice I.causal I.signal I.arcs,
    ⟨fun τ => M.s (τ, []), I.phase_zero, rfl, fun τ => ?_, fun τ σ u u' => ?_, fun τ u w => ?_⟩, decouples_of_uniform I.billiards hr hlim⟩
  · rw [show made (M.field 0 W R) (fun τ => M.s (τ, [])) τ = fun u => M.s (τ, atTime τ u) from funext (hm τ)]
    refine dense_of_approx hc fun w η hη => ?_
    obtain ⟨P, hP⟩ := I.equalTime τ w η hη
    refine ⟨P.sum fun u c => c • M.s (τ, atTime τ u), Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩), ?_⟩
    exact M.norm_sum_le P (fun u => (τ, atTime τ u)) (0, w) (by filter_upwards [hr.eventually hP] with n hn using hn)
  · rw [hm, hm]
    refine (M.lim (τ, atTime τ u) (σ, atTime σ u')).congr fun n => ?_
    rw [latMade_eq T hV, latMade_eq T hV]
    have := congrArg (fun S : HN ((p ∘ q) n + 1) ≃ₗᵢ[ℂ] HN ((p ∘ q) n + 1) => S (act ((p ∘ q) n) A (V ((p ∘ q) n)) (V ((p ∘ q) n) 0 σ
      (latRef T g θ ((p ∘ q) n) σ)) (atTime σ u'))) (hV.2 ((p ∘ q) n) 0 σ τ)
    have this : V ((p ∘ q) n) τ σ (V ((p ∘ q) n) σ 0 (act ((p ∘ q) n) A (V ((p ∘ q) n)) (V ((p ∘ q) n) 0 σ (latRef T g θ ((p ∘ q) n) σ)) (atTime σ u'))) =
      V ((p ∘ q) n) τ 0 (act ((p ∘ q) n) A (V ((p ∘ q) n)) (V ((p ∘ q) n) 0 σ (latRef T g θ ((p ∘ q) n) σ)) (atTime σ u')) := this
    rw [this, LinearIsometryEquiv.inner_map_map]
    rfl
  · rw [hm]
    have e : (M.field 0 W R).U τ 0 ((M.field 0 W R).state w) = M.s (0, w) := LimitSpace.field_state hW w
    rw [e]
    refine (M.lim (τ, atTime τ u) (0, w)).congr fun n => ?_
    rw [latMade_eq T hV, LinearIsometryEquiv.inner_map_map, latState_eq_act]
    show ⟪act _ A _ (seed T g V θ ((p ∘ q) n) τ) _, act _ A _ (seed T g V θ ((p ∘ q) n) 0) w⟫_ℂ = _
    rw [s0]
    rfl

end core

/-- **What is left of the repaired statement.** -/
def GowdyCore' (Ren : (ℝ → ℕ → ℝ) → (ℝ → ℕ → ℕ → Obs) → (ℕ → Obs) → Prop) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), Separating f ∧ Ren Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) ∧
      (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
      (∀ ħ, 0 < ħ → ∃ θ, CoreInputs' T L (gRen Z ħ) (fun _ => A ħ) (V ħ) (freeRate L Z ħ) θ) ∧ ClassicalOfLimits T L f Z A V

/-- **The repaired statement from its core.** -/
theorem gowdyExistenceWith_of_core {Ren : (ℝ → ℕ → ℝ) → (ℝ → ℕ → ℕ → Obs) → (ℕ → Obs) → Prop} (H : GowdyCore' T Ren) : GowdyExistenceWith Ren T :=
  fun L hL => by
    obtain ⟨f, Z, A, V, h1, h2, hZ, h3, h4, h5⟩ := H L hL
    refine ⟨f, Z, A, V, h1, h2, h3, fun p hp => ?_⟩
    have get : ∀ ħ, 0 < ħ → ∃ Q : GowdyField L, ∃ q : ℕ → ℕ, StrictMono q ∧ Q.IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ Q.Clauses ∧
        (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, Q.H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ Q Ω) ∧
        Decouples T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) Q := fun ħ hħ => by
      obtain ⟨θ, I⟩ := h4 ħ hħ
      obtain ⟨q, hq, Q, a, b, ⟨Ω, c⟩, d⟩ := exists_field_all hL (laws_of_flow (h3 ħ hħ)) (fun n => by
        have d := gRen_data n (mul_pos hħ (hZ ħ hħ n)) hL
        exact flow_translation T d.1 d.2.1 d.2.2 (h3 ħ hħ n)) I hp
      exact ⟨Q, q, hq, a, b, ⟨θ, Ω, c⟩, d⟩
    have key : ∀ ħ, ∃ Q : GowdyField L, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ Q.IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ Q.Clauses ∧
        (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, Q.H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ Q Ω) ∧
        Decouples T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) Q := fun ħ => by
      by_cases hħ : 0 < ħ
      · obtain ⟨Q, hQ⟩ := get ħ hħ
        exact ⟨Q, fun _ => hQ⟩
      · obtain ⟨Q, -⟩ := get 1 one_pos
        exact ⟨Q, fun h => absurd h hħ⟩
    choose Q hQ using key
    refine ⟨Q, hQ, h5 Q fun ħ hħ => ?_⟩
    obtain ⟨q, hq, a, b, -⟩ := hQ ħ hħ
    exact ⟨p ∘ q, hp.comp hq, a, b⟩

theorem rootII'_of_core (H1 : ∀ T : WaveSystem ℕ, CircleExistence T) (H2 : ∀ T : WaveSystem ℕ, GowdyCore' T Renormalised) : RootII' :=
  fun T => ⟨H1 T, gowdyExistenceWith_of_core T (H2 T)⟩

theorem rootIIRen_of_core (H1 : ∀ T : WaveSystem ℕ, CircleExistence T) (H2 : ∀ T : WaveSystem ℕ, GowdyCore' T Renormalised') : RootIIRen :=
  fun T => ⟨H1 T, gowdyExistenceWith_of_core T (H2 T)⟩

theorem rootII_of_core (H1 : ∀ T : WaveSystem ℕ, CircleExistence T) (H2 : ∀ T : WaveSystem ℕ, GowdyCore T Renormalised) : RootII :=
  fun T => ⟨H1 T, gowdyExistence_of_core T (H2 T)⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.exists_isLimit
#print axioms RH.GravityLaw.RootIILimit.exists_isLimit_gowdy
#print axioms RH.GravityLaw.RootIILimit.gowdyExistence_of_core
#print axioms RH.GravityLaw.RootIILimit.exists_field_all
#print axioms RH.GravityLaw.RootIILimit.gowdyExistenceWith_of_core
#print axioms RH.GravityLaw.RootIILimit.rootII'_of_core
#print axioms RH.GravityLaw.RootIILimit.rootIIRen_of_core
#print axioms RH.GravityLaw.RootIILimit.rootII_of_core
