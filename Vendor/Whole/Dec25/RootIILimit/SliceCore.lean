import Vendor.Whole.Dec25.RootIILimit.SliceSharp
import Vendor.Whole.Dec25.RootIILimit.SliceTests

/-!
# What is left of the two statements, without `tests`, and with the four properties along subsequences only

* `CoreAlong`, `CoreAlong'`: `CoreInputs` and `CoreInputs'` (`Existence.lean`) with two changes. The field `tests` is gone: in its place stands that the insertions of each field are bounded
  uniformly in the number of points, a condition on the choice of `A`, not on the dynamics (`SliceTests.not_uniformTests_unbounded`: it cannot be left out). And the four properties `slice`, `causal`,
  `signal`, `arcs` are asked, along every sequence of lattices, only for some further subsequence.
  `coreAlong_of_inputs`, `coreAlong'_of_inputs`: with bounded insertions the new properties are no stronger than the old ones.
* `GowdyCoreAlong`, `GowdyCoreAlong'`: what is left. **`gowdyExistence_of_coreAlong`**: the first gives `GowdyExistence T`. **`gowdyExistenceWith_of_coreAlong`**: the second gives the
  repaired statement; `rootII'_of_coreAlong`, `rootII_of_coreAlong`, `rootIIRen_of_coreAlong`.
* **`fourAlong_of_gowdyExistence`**: and the four properties along subsequences are **necessary**: whatever choice of `f, Z, A, V` proves `GowdyExistence T` has them, for every `ħ > 0`. So this part of
  the reduction loses nothing.

All of these are **conditional**: `GowdyCoreAlong` and `GowdyCoreAlong'` are propositions, not theorems. `bounded` costs something: with `Renormalised'`, whose purpose is an insertion factor that
may grow with the number of points, it asks that the insertions stay bounded all the same, so `rootIIRen_of_coreAlong` does not serve the growing case; there `rootIIRen_of_core`, with `tests`, does.

Used by name: `exists_field_one`, `seed`, `ClassicalOfLimits`, `flow_translation`, `gRen_data`, `exists_limitSpace`, `decouples_of_uniform`, `clauses_along`, `fourAlong_of_clauses`
(`SliceSharp.lean`). `exists_field_all_along` repeats the proof of `exists_field_all` along the subsequence. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

section core

variable (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))

variable (L) in
/-- Along every sequence of lattices some further subsequence has the four properties. -/
def FourSubseq : Prop := ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ FourAlong L A V (fun n => vac0 T g n ()) (p ∘ q)

variable (L) in
/-- `CoreInputs` without `tests`, for bounded insertions, with the four properties along subsequences. -/
structure CoreAlong : Prop where
  bounded : ∀ τ v, ∃ C, ∀ n, ‖(A τ n v).1‖ ≤ C
  times : UniformTimes L A V (vac0 T g)
  four : FourSubseq T L g A V

variable (L) in
/-- `CoreInputs'` without `tests`, for bounded insertions, with the four properties along subsequences. -/
structure CoreAlong' (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) : Prop where
  bounded : ∀ τ v, ∃ C, ∀ n, ‖(A τ n v).1‖ ≤ C
  phase_zero : ∀ n, θ n 0 = 0
  times : UniformTimes L A V (seed T g V θ)
  seeds : UniformSeeds (seed T g V θ)
  folium : OneFolium L A V (seed T g V θ)
  equalTime : EqualTimeCyclic L A V (seed T g V θ)
  four : FourSubseq T L g A V
  billiards : UniformDecoupling T L g A V ρ

variable {T g A V}

theorem coreAlong_of_inputs (hA : ∀ τ v, ∃ C, ∀ n, ‖(A τ n v).1‖ ≤ C) (I : CoreInputs T L g A V) : CoreAlong T L g A V :=
  ⟨hA, I.times, fun _ hp => ⟨id, strictMono_id, fourAlong_of_lattice hp.tendsto_atTop I.slice I.causal I.signal I.arcs⟩⟩

theorem coreAlong'_of_inputs (hA : ∀ τ v, ∃ C, ∀ n, ‖(A τ n v).1‖ ≤ C) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L g A V ρ θ) : CoreAlong' T L g A V ρ θ :=
  ⟨hA, I.phase_zero, I.times, I.seeds, I.folium, I.equalTime,
    fun _ hp => ⟨id, strictMono_id, fourAlong_of_lattice hp.tendsto_atTop I.slice I.causal I.signal I.arcs⟩, I.billiards⟩

/-- **The limit field with all the clauses, from `CoreAlong`.** -/
theorem exists_field_one_along (hL : 0 < L) (hV : Laws V)
    (ht : ∀ n τ σ x, V n τ σ (RN (finRotate (n + 1)) x) = RN (finRotate (n + 1)) (V n τ σ x)) (I : CoreAlong T L g A V) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T g A V (p ∘ q) ∧ Q.Clauses := by
  have hω : ∀ n i, ‖vac0 T g n i‖ ≤ 1 := fun n i => (norm_vac _ _ _).le
  have HF := uniformTests_of_bounded hV hL hω I.bounded
  obtain ⟨p₁, hp₁, F⟩ := I.four p hp
  obtain ⟨q, hq, ⟨M⟩⟩ := exists_limitSpace hL hV hω I.times HF (seedsDense_of_countable _) (hp.comp hp₁)
  have hr : Tendsto ((p ∘ p₁) ∘ q) atTop atTop := ((hp.comp hp₁).comp hq).tendsto_atTop
  obtain ⟨W, hW⟩ := M.exists_W hV
  obtain ⟨R, h1, h2, h3, h4⟩ := LimitSpace.exists_R hW hL hV hω HF hr ht fun n i => RN_vac_eq T (n + 1) _
  have hc : Dense (Submodule.span ℂ (range fun w => M.s ((), w)) : Set M.H) :=
    M.dense.mono (Submodule.span_mono (by rintro _ ⟨⟨_, w⟩, rfl⟩; exact ⟨w, rfl⟩))
  have hcl := LimitSpace.limitClauses (i₀ := ()) hW hr I.times HF hc h1 h2 h3 h4
  exact ⟨p₁ ∘ q, hp₁.comp hq, M.field () W R, LimitSpace.field_isLimit hW fun n => rfl,
    LimitSpace.clauses_along hW (fun n => vac0 T g n ()) (fun n => rfl) hV hcl (F.comp hq.tendsto_atTop)⟩

/-- **The limit with the reference states of all times**: `exists_field_all` (`Existence.lean`), its proof with the four properties along a subsequence. -/
theorem exists_field_all_along (hL : 0 < L) (hV : Laws V)
    (ht : ∀ n τ σ x, V n τ σ (RN (finRotate (n + 1)) x) = RN (finRotate (n + 1)) (V n τ σ x)) {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    (I : CoreAlong' T L g A V ρ θ) {p : ℕ → ℕ} (hp : StrictMono p) : ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L,
      Q.IsLimit T g A V (p ∘ q) ∧ Q.Clauses ∧ (∃ Ω : ∀ τ, Q.H τ, EvolutionClause T g A V (p ∘ q) θ Q Ω) ∧ Decouples T g A V (p ∘ q) ρ Q := by
  have n1 : ∀ n σ, ‖seed T g V θ n σ‖ ≤ 1 := fun n σ => by rw [seed, LinearIsometryEquiv.norm_map, norm_latRef]
  have s0 := seed_zero (T := T) (g := g) hV I.phase_zero
  have tests : UniformTests L A V (seed T g V θ) := uniformTests_of_bounded hV hL n1 I.bounded
  obtain ⟨p₁, hp₁, F⟩ := I.four p hp
  obtain ⟨q₁, hq₁, ⟨M⟩⟩ := exists_limitSpace hL hV n1 I.times tests I.seeds.dense (hp.comp hp₁)
  obtain ⟨q, hqd⟩ : ∃ q, q = p₁ ∘ q₁ := ⟨_, rfl⟩
  have hq : StrictMono q := hqd ▸ hp₁.comp hq₁
  have F : FourAlong L A V (fun n => vac0 T g n ()) (p ∘ q) := hqd ▸ F.comp hq₁.tendsto_atTop
  have M : LimitSpace A V (seed T g V θ) (p ∘ q) L := hqd ▸ M
  have hr : Tendsto (p ∘ q) atTop atTop := (hp.comp hq).tendsto_atTop
  obtain ⟨W, hW⟩ := M.exists_W hV
  obtain ⟨R, h1, h2, h3, h4⟩ := LimitSpace.exists_R hW hL hV n1 tests hr ht fun n σ => by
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
  have hcl := LimitSpace.limitClauses (i₀ := (0 : ℝ)) hW hr I.times tests hc h1 h2 h3 h4
  have hlim : (M.field 0 W R).IsLimit T g A V (p ∘ q) := LimitSpace.field_isLimit hW s0
  have hm : ∀ τ u, made (M.field 0 W R) (fun τ => M.s (τ, [])) τ u = M.s (τ, atTime τ u) := fun τ u => by
    induction u with
    | nil => rfl
    | cons a u ih =>
      show W τ a.1 a.2 (made (M.field 0 W R) (fun τ => M.s (τ, [])) τ u) = _
      rw [ih, hW]
      rfl
  refine ⟨q, hq, M.field 0 W R, hlim, LimitSpace.clauses_along hW (fun n => vac0 T g n ()) s0 hV hcl F,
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

/-- **What is left of `GowdyExistence`.** -/
def GowdyCoreAlong (Ren : (ℝ → ℕ → ℝ) → (ℝ → ℕ → ℕ → Obs) → (ℕ → Obs) → Prop) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), Separating f ∧ Ren Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) ∧
      (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
      (∀ ħ, 0 < ħ → CoreAlong T L (gRen Z ħ) (fun _ => A ħ) (V ħ)) ∧ ClassicalOfLimits T L f Z A V

/-- **What is left of the repaired statement.** -/
def GowdyCoreAlong' (Ren : (ℝ → ℕ → ℝ) → (ℝ → ℕ → ℕ → Obs) → (ℕ → Obs) → Prop) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), Separating f ∧ Ren Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) ∧
      (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
      (∀ ħ, 0 < ħ → ∃ θ, CoreAlong' T L (gRen Z ħ) (fun _ => A ħ) (V ħ) (freeRate L Z ħ) θ) ∧ ClassicalOfLimits T L f Z A V

/-- A choice for every `ħ > 0`, filled up. -/
theorem choose_pos {α : Type*} {P : ℝ → α → Prop} (h : ∀ ħ, 0 < ħ → ∃ Q, P ħ Q) : ∃ Q : ℝ → α, ∀ ħ, 0 < ħ → P ħ (Q ħ) := by
  obtain ⟨Q₁, -⟩ := h 1 one_pos
  have : ∀ ħ, ∃ Q, 0 < ħ → P ħ Q := fun ħ => by
    by_cases hħ : 0 < ħ
    · exact (h ħ hħ).imp fun _ k _ => k
    · exact ⟨Q₁, fun k => absurd k hħ⟩
  choose Q hQ using this
  exact ⟨Q, hQ⟩

/-- **`GowdyExistence` from what is left.** -/
theorem gowdyExistence_of_coreAlong (H : GowdyCoreAlong T Renormalised) : GowdyExistence T := fun L hL => by
  obtain ⟨f, Z, A, V, h1, h2, hZ, h3, h4, h5⟩ := H L hL
  refine ⟨f, Z, A, V, h1, h2, h3, fun p hp => ?_⟩
  obtain ⟨Q, hQ⟩ := choose_pos (P := fun ħ (Q : GowdyField L) => ∃ q : ℕ → ℕ, StrictMono q ∧ Q.IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ Q.Clauses)
    fun ħ hħ => by
      obtain ⟨q, hq, Q, a, b⟩ := exists_field_one_along hL (laws_of_flow (h3 ħ hħ)) (fun n => by
        have d := gRen_data n (mul_pos hħ (hZ ħ hħ n)) hL
        exact flow_translation T d.1 d.2.1 d.2.2 (h3 ħ hħ n)) (h4 ħ hħ) hp
      exact ⟨Q, q, hq, a, b⟩
  refine ⟨Q, hQ, h5 Q fun ħ hħ => ?_⟩
  obtain ⟨q, hq, a, b⟩ := hQ ħ hħ
  exact ⟨p ∘ q, hp.comp hq, a, b⟩

/-- **The repaired statement from what is left.** -/
theorem gowdyExistenceWith_of_coreAlong {Ren : (ℝ → ℕ → ℝ) → (ℝ → ℕ → ℕ → Obs) → (ℕ → Obs) → Prop} (H : GowdyCoreAlong' T Ren) : GowdyExistenceWith Ren T :=
  fun L hL => by
    obtain ⟨f, Z, A, V, h1, h2, hZ, h3, h4, h5⟩ := H L hL
    refine ⟨f, Z, A, V, h1, h2, h3, fun p hp => ?_⟩
    obtain ⟨Q, hQ⟩ := choose_pos (P := fun ħ (Q : GowdyField L) => ∃ q : ℕ → ℕ, StrictMono q ∧ Q.IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ Q.Clauses ∧
        (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, Q.H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ Q Ω) ∧
        Decouples T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) Q) fun ħ hħ => by
      obtain ⟨θ, I⟩ := h4 ħ hħ
      obtain ⟨q, hq, Q, a, b, ⟨Ω, c⟩, d⟩ := exists_field_all_along hL (laws_of_flow (h3 ħ hħ)) (fun n => by
        have d := gRen_data n (mul_pos hħ (hZ ħ hħ n)) hL
        exact flow_translation T d.1 d.2.1 d.2.2 (h3 ħ hħ n)) I hp
      exact ⟨Q, q, hq, a, b, ⟨θ, Ω, c⟩, d⟩
    refine ⟨Q, hQ, h5 Q fun ħ hħ => ?_⟩
    obtain ⟨q, hq, a, b, -⟩ := hQ ħ hħ
    exact ⟨p ∘ q, hp.comp hq, a, b⟩

/-- **The four properties along subsequences are necessary**: every choice of `f, Z, A, V` that proves `GowdyExistence T` has them. -/
theorem fourAlong_of_gowdyExistence (H : GowdyExistence T) : ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), Separating f ∧ Renormalised Z A f ∧
      (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧ ∀ ħ, 0 < ħ → FourSubseq T L (gRen Z ħ) (fun _ => A ħ) (V ħ) := fun L hL => by
  obtain ⟨f, Z, A, V, h1, h2, h3, h4⟩ := H L hL
  refine ⟨f, Z, A, V, h1, h2, h3, fun ħ hħ p hp => ?_⟩
  obtain ⟨Q, hQ, -⟩ := h4 p hp
  obtain ⟨q, hq, a, b⟩ := hQ ħ hħ
  exact ⟨q, hq, fourAlong_of_clauses a b.cyclic (laws_of_flow (h3 ħ hħ)) b⟩

theorem rootII_of_coreAlong (H1 : ∀ T : WaveSystem ℕ, CircleExistence T) (H2 : ∀ T : WaveSystem ℕ, GowdyCoreAlong T Renormalised) : RootII :=
  fun T => ⟨H1 T, gowdyExistence_of_coreAlong T (H2 T)⟩

theorem rootII'_of_coreAlong (H1 : ∀ T : WaveSystem ℕ, CircleExistence T) (H2 : ∀ T : WaveSystem ℕ, GowdyCoreAlong' T Renormalised) : RootII' :=
  fun T => ⟨H1 T, gowdyExistenceWith_of_coreAlong T (H2 T)⟩

theorem rootIIRen_of_coreAlong (H1 : ∀ T : WaveSystem ℕ, CircleExistence T) (H2 : ∀ T : WaveSystem ℕ, GowdyCoreAlong' T Renormalised') : RootIIRen :=
  fun T => ⟨H1 T, gowdyExistenceWith_of_coreAlong T (H2 T)⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.gowdyExistence_of_coreAlong
#print axioms RH.GravityLaw.RootIILimit.gowdyExistenceWith_of_coreAlong
#print axioms RH.GravityLaw.RootIILimit.fourAlong_of_gowdyExistence
#print axioms RH.GravityLaw.RootIILimit.rootII_of_coreAlong
#print axioms RH.GravityLaw.RootIILimit.rootII'_of_coreAlong
#print axioms RH.GravityLaw.RootIILimit.rootIIRen_of_coreAlong
