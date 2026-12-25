import Vendor.Whole.Dec25.RootIILimit.Existence

/-!
# The clause of the light cones, for any cone, and its reduction to lattices with a cut coupling

* `LatticeCausalCone L A V Ω C`: `LatticeCausal` with an arbitrary cone `C τ σ` in place of `GowdyField.cone τ σ`; `latticeCausal_iff`: at the cone of the
  Gowdy metric it is `LatticeCausal`, by definition. `LatticeCausalCone.mono`: a lattice with a narrower cone has every wider one.
* `commute_of_latticeCausal`: a field that is a limit of the lattices (`GowdyField.IsLimit`) and whose states are dense has the clause for the same cone. It asks
  nothing about how the limit was made. `causal_iff`: for such a field the clause `causal` of `GowdyField.Clauses` **is** the lattice property along the lattices of
  the limit, so `LatticeCausal` asks for no more than the clause.
* `exists_isLimit_gowdy_causal`: the limit field of `exists_isLimit_gowdy` with the tenth clause, from `LatticeCausal`. The step is also inside
  `LimitSpace.causal` and `gowdyExistence_of_core`, which give it only together with the other three missing clauses.
* `CutRemovable`: a family of lattices `VK` with a cut coupling approximates the lattices `V`, uniformly in the number of points. `latticeCausal_of_cut`: if the cut
  lattices have the light cones for arbitrarily large cuts, then so do the lattices.

Used by name: `LatticeCausal`, `LimitClauses` (`LimitClauses.lean`), `exists_isLimit_gowdy` (`Existence.lean`), `GowdyField.IsLimit`, `latState_eq_act` (`Words.lean`),
`ext_dense`, `eq_of_inner` (`Gram.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ}

/-! ## 1. Any cone -/

section cone

variable (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (Ω : ∀ n, HN (n + 1))

variable (L) in
/-- `LatticeCausal` with the cone `C`. -/
def LatticeCausalCone (C : ℝ → ℝ → ℝ) : Prop := ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (C τ σ) → ∀ w w' : List (Insertion L),
  Tendsto (fun n => ⟪act n A (V n) (Ω n) w, act n A (V n) (Ω n) ((τ, v, h) :: (σ, u, k) :: w') -
    act n A (V n) (Ω n) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ) atTop (𝓝 0)

theorem latticeCausal_iff : LatticeCausal L A V Ω ↔ LatticeCausalCone L A V Ω GowdyField.cone := Iff.rfl

theorem _root_.RH.GravityLaw.ManyPoints.Apart.mono {h k : Test L} {d d' : ℝ} (H : Apart h k d) (hd : d' ≤ d) : Apart h k d' :=
  fun x y h1 h2 => hd.trans_lt (H x y h1 h2)

variable {A V Ω}

theorem LatticeCausalCone.mono {C C' : ℝ → ℝ → ℝ} (H : LatticeCausalCone L A V Ω C) (h : ∀ τ σ, C τ σ ≤ C' τ σ) :
    LatticeCausalCone L A V Ω C' := fun v u f k τ σ hA => H v u f k τ σ (hA.mono (h τ σ))

end cone

/-! ## 2. The clause of the limit -/

section limit

variable {κ : Type*} {T : WaveSystem κ} {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ}
  {Q : GowdyField L}

/-- The matrix elements of a commutator of the limit field are the limits of those of the lattices. -/
theorem tendsto_commutator (hQ : Q.IsLimit T g A V r) (a b : Insertion L) (w w' : List (Insertion L)) :
    Tendsto (fun n => ⟪act (r n) A (V (r n)) (vac0 T g (r n) ()) w, act (r n) A (V (r n)) (vac0 T g (r n) ()) (a :: b :: w') -
      act (r n) A (V (r n)) (vac0 T g (r n) ()) (b :: a :: w')⟫_ℂ) atTop (𝓝 (⟪Q.state w, Q.state (a :: b :: w')⟫_ℂ - ⟪Q.state w, Q.state (b :: a :: w')⟫_ℂ)) :=
  ((hQ w (a :: b :: w')).sub (hQ w (b :: a :: w'))).congr fun n => by
    rw [inner_sub_right]
    simp only [latState_eq_act]
    rfl

/-- **The commutation of two fields of the limit is the vanishing, in the limit, of the matrix elements of the lattice commutator.** -/
theorem commute_iff (hQ : Q.IsLimit T g A V r) (hc : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))) (v u : ℕ) (h k : Test L) (τ σ : ℝ) :
    Commute (Q.W τ v h) (Q.W σ u k) ↔ ∀ w w' : List (Insertion L), Tendsto (fun n => ⟪act (r n) A (V (r n)) (vac0 T g (r n) ()) w,
      act (r n) A (V (r n)) (vac0 T g (r n) ()) ((τ, v, h) :: (σ, u, k) :: w') -
        act (r n) A (V (r n)) (vac0 T g (r n) ()) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ) atTop (𝓝 0) := by
  constructor
  · intro H w w'
    have h1 := tendsto_commutator hQ (τ, v, h) (σ, u, k) w w'
    have h2 : Q.state ((τ, v, h) :: (σ, u, k) :: w') = Q.state ((σ, u, k) :: (τ, v, h) :: w') :=
      congrArg (fun S : Q.H 0 ≃ₗᵢ[ℂ] Q.H 0 => S (Q.state w')) H
    rwa [h2, sub_self] at h1
  · intro H
    refine ext_dense hc fun w' => eq_of_inner hc fun w => ?_
    exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_commutator hQ (τ, v, h) (σ, u, k) w w') (H w w'))

/-- **The light cones of the limit field, for any cone.** -/
theorem commute_of_latticeCausal (hQ : Q.IsLimit T g A V r) (hc : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))) (hr : Tendsto r atTop atTop)
    {C : ℝ → ℝ → ℝ} (H : LatticeCausalCone L A V (fun n => vac0 T g n ()) C) (v u : ℕ) (h k : Test L) (τ σ : ℝ) (hA : Apart h k (C τ σ)) :
    Commute (Q.W τ v h) (Q.W σ u k) :=
  (commute_iff hQ hc v u h k τ σ).2 fun w w' => (H v u h k τ σ hA w w').comp hr

/-- **For a limit field with dense states the clause `causal` is the lattice property along the lattices of the limit.** -/
theorem causal_iff (hQ : Q.IsLimit T g A V r) (hc : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))) :
    (∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (GowdyField.cone τ σ) → Commute (Q.W τ v h) (Q.W σ u k)) ↔
      ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (GowdyField.cone τ σ) → ∀ w w' : List (Insertion L),
        Tendsto (fun n => ⟪act (r n) A (V (r n)) (vac0 T g (r n) ()) w, act (r n) A (V (r n)) (vac0 T g (r n) ()) ((τ, v, h) :: (σ, u, k) :: w') -
          act (r n) A (V (r n)) (vac0 T g (r n) ()) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ) atTop (𝓝 0) :=
  forall_congr' fun v => forall_congr' fun u => forall_congr' fun h => forall_congr' fun k => forall_congr' fun τ => forall_congr' fun σ =>
    imp_congr_right fun _ => commute_iff hQ hc v u h k τ σ

end limit

/-- **The limit field of the Gowdy lattices with ten of the thirteen clauses**: the nine of `LimitClauses` from `UniformTimes`, and `causal` from `LatticeCausal`. -/
theorem exists_isLimit_gowdy_causal {κ : Type*} (T : WaveSystem κ) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
    (hA : ∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) (HT : UniformTimes L (fun _ => A) V (vac0 T (gRen Z ħ)))
    (HC : LatticeCausal L (fun _ => A) V fun n => vac0 T (gRen Z ħ) n ()) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T (gRen Z ħ) (fun _ => A) V (p ∘ q) ∧ LimitClauses Q ∧
      ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (GowdyField.cone τ σ) → Commute (Q.W τ v h) (Q.W σ u k) := by
  obtain ⟨q, hq, Q, h1, h2⟩ := exists_isLimit_gowdy T hħ hZ hL hV hA HT hp
  exact ⟨q, hq, Q, h1, h2, commute_of_latticeCausal h1 h2.cyclic (hp.comp hq).tendsto_atTop HC⟩

/-! ## 3. From lattices with a cut coupling -/

section cut

variable (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (VK : ℝ → ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
  (Ω : ∀ n, HN (n + 1))

variable (L) in
/-- **The cut can be removed uniformly in the number of points**: every correlation of insertions of the lattices `V` is, for every large cut `K` and then for all
large numbers of points, within `η` of that of the lattices `VK K`. -/
def CutRemovable : Prop := ∀ (w w' : List (Insertion L)) (η : ℝ), 0 < η → ∃ K0 : ℝ, ∀ K, K0 ≤ K → ∀ᶠ n in atTop,
  ‖⟪act n A (V n) (Ω n) w, act n A (V n) (Ω n) w'⟫_ℂ - ⟪act n A (VK K n) (Ω n) w, act n A (VK K n) (Ω n) w'⟫_ℂ‖ ≤ η

variable {A V VK Ω}

/-- **The light cones of the lattices from those of the cut lattices**, for any cone that holds for arbitrarily large cuts. -/
theorem latticeCausal_of_cut {C : ℝ → ℝ → ℝ} (H : CutRemovable L A V VK Ω) (HK : ∀ K0 : ℝ, ∃ K, K0 ≤ K ∧ LatticeCausalCone L A (VK K) Ω C) :
    LatticeCausalCone L A V Ω C := fun v u h k τ σ hA w w' => by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K1, h1⟩ := H w ((τ, v, h) :: (σ, u, k) :: w') (ε / 4) (by positivity)
  obtain ⟨K2, h2⟩ := H w ((σ, u, k) :: (τ, v, h) :: w') (ε / 4) (by positivity)
  obtain ⟨K, hK, h3⟩ := HK (max K1 K2)
  have h4 := Metric.tendsto_nhds.1 (h3 v u h k τ σ hA w w') (ε / 4) (by positivity)
  filter_upwards [h1 K ((le_max_left _ _).trans hK), h2 K ((le_max_right _ _).trans hK), h4] with n a b c
  rw [dist_zero_right, inner_sub_right] at c ⊢
  set x := ⟪act n A (V n) (Ω n) w, act n A (V n) (Ω n) ((τ, v, h) :: (σ, u, k) :: w')⟫_ℂ
  set y := ⟪act n A (V n) (Ω n) w, act n A (V n) (Ω n) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ
  set x' := ⟪act n A (VK K n) (Ω n) w, act n A (VK K n) (Ω n) ((τ, v, h) :: (σ, u, k) :: w')⟫_ℂ
  set y' := ⟪act n A (VK K n) (Ω n) w, act n A (VK K n) (Ω n) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ
  have e : x - y = (x - x') - (y - y') + (x' - y') := by ring
  rw [e]
  have := norm_add_le (x - x' - (y - y')) (x' - y')
  have := norm_sub_le (x - x') (y - y')
  linarith

end cut

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.commute_of_latticeCausal
#print axioms RH.GravityLaw.RootIILimit.causal_iff
#print axioms RH.GravityLaw.RootIILimit.exists_isLimit_gowdy_causal
#print axioms RH.GravityLaw.RootIILimit.latticeCausal_of_cut
