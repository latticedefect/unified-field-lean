import Vendor.Whole.Dec25.RootIILimit.LimitField

/-!
# The clauses of the limit, each from one property of the lattices

`LimitSpace.field`: the limit of `LimitField.lean` as a `GowdyField`. In it every `H τ` is the one Hilbert space of the limit and `U = 1`: by
`Statement.frozen_moved` this is a choice of coordinates, the content being in the reference states `s (τ, [])`.

`LimitClauses`: the clauses of `GowdyField.Clauses` that hold in every limit under the uniform bounds alone (`limitClauses`). The other four, and density,
each follow from a named property of the lattice theories, stated for all large numbers of points:

| property of the lattices | clause of the limit |
|---|---|
| `LatticeSlice` | `time_slice` |
| `LatticeCausal` | `causal` |
| `LatticeSignal` | `signal` |
| `LatticeLocal` | `decoupling` |
| `OneFolium` | `cyclic`, when the space is made from the reference states of all times |
| `EqualTimeCyclic` | `EvolutionClause.cyclic` |

Used by name: `LimitSpace` (`LimitField.lean`), `GowdyField.Clauses` (`Root/Wave.lean`). New: the properties and the derivations.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ}

/-! ## 1. The properties of the lattices -/

section properties

variable (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (Ω : ∀ n, HN (n + 1))

variable (L) in
/-- **Time slice on the lattices**: every product of insertions on the reference state is, for large `n`, within `η` of one finite combination of products of
insertions at times within `δ` of `σ`. What would prove it: the Heisenberg equation of the fields, solved from the data near `σ`, uniformly in `n`. -/
def LatticeSlice : Prop := ∀ (σ δ : ℝ), 0 < δ → ∀ (w : List (Insertion L)) (η : ℝ), 0 < η → ∃ P : List (Insertion L) →₀ ℂ,
  (∀ m ∈ P.support, ∀ a ∈ m, |a.1 - σ| < δ) ∧
    ∀ᶠ n in atTop, ‖(P.sum fun m c => c • act n A (V n) (Ω n) m) - act n A (V n) (Ω n) w‖ ≤ η

variable (L) in
/-- **The light cones on the lattices, in the limit `n → ∞`**: the matrix elements of the commutator of two insertions whose supports are farther apart than
the light cone tend to `0`. What would prove it: a bound of Lieb–Robinson type for `ham` with the speed of the wave map, uniform in `n`. -/
def LatticeCausal : Prop := ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (GowdyField.cone τ σ) → ∀ w w' : List (Insertion L),
  Tendsto (fun n => ⟪act n A (V n) (Ω n) w, act n A (V n) (Ω n) ((τ, v, h) :: (σ, u, k) :: w') -
    act n A (V n) (Ω n) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ) atTop (𝓝 0)

variable (L) in
/-- **No smaller cone on the lattices**: for every `q < 1` some commutator of insertions with supports farther apart than `q` times the cone has a matrix
element that stays away from `0`. What would prove it: one two-point function near the light cone, bounded below uniformly in `n`. -/
def LatticeSignal : Prop := ∀ q : ℝ, 0 < q → q < 1 → ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (q * GowdyField.cone τ σ) ∧
  ∃ (w w' : List (Insertion L)) (γ : ℝ), 0 < γ ∧ ∀ᶠ n in atTop, γ ≤ ‖⟪act n A (V n) (Ω n) w,
    act n A (V n) (Ω n) ((τ, v, h) :: (σ, u, k) :: w') - act n A (V n) (Ω n) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ‖

/-- The adjoint of a product of insertions: the insertions in the other order, with the opposite test functions. -/
def dag (m : List (Insertion L)) : List (Insertion L) := (m.map fun a => (a.1, a.2.1, -a.2.2)).reverse

variable (L) in
/-- **Each arc by itself, on the lattices**: at late times an insertion and its adjoint are, on any two given states and for large `n`, within `η` of
one finite combination of products of insertions at times within `δ` of `σ` whose supports are within `d` of its own, and of the adjoint combination.
What would prove it: the time slice property with the light cone, for the arc of the support. -/
def LatticeLocal : Prop := ∀ d : ℝ, 0 < d → ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → ∀ (v : ℕ) (h : Test L) (δ : ℝ), 0 < δ →
  ∀ (w w' : List (Insertion L)) (η : ℝ), 0 < η → ∃ P : List (Insertion L) →₀ ℂ,
    (∀ m ∈ P.support, ∀ a ∈ m, |a.1 - σ| < δ ∧ Within h a.2.2 d) ∧
    (∀ᶠ n in atTop, ‖(P.sum fun m c => c • act n A (V n) (Ω n) (m ++ w)) - act n A (V n) (Ω n) ((τ, v, h) :: w)‖ ≤ η) ∧
    ∀ᶠ n in atTop, ‖(P.sum fun m c => starRingEnd ℂ c • act n A (V n) (Ω n) (dag m ++ w')) - act n A (V n) (Ω n) ((τ, v, -h) :: w')‖ ≤ η

variable (L) in
/-- **The reference states of all times are states of one theory**: that of the time `σ`, carried to the time `0`, is for large `n` within `η` of one
finite combination of products of insertions on that of the time `0`. In the free analogue its content is that the creation of quanta between two times has a finite
total; there the quanta are counted from the state of lowest energy of each time. -/
def OneFolium (ω : ∀ n, ℝ → HN (n + 1)) : Prop := ∀ (σ η : ℝ), 0 < η → ∃ P : List (Insertion L) →₀ ℂ,
  ∀ᶠ n in atTop, ‖(P.sum fun m c => c • act n A (V n) (ω n 0) m) - ω n σ‖ ≤ η

variable (L) in
/-- **The fields of one time make all the states from the reference state of that time**, uniformly for large `n`. At a fixed `n` this is the density of the functions of the
points times the state of lowest energy, which has no zeros. -/
def EqualTimeCyclic (ω : ∀ n, ℝ → HN (n + 1)) : Prop := ∀ (τ : ℝ) (w : List (Insertion L)) (η : ℝ), 0 < η → ∃ P : List (ℕ × Test L) →₀ ℂ,
  ∀ᶠ n in atTop, ‖(P.sum fun u c => c • act n A (V n) (ω n τ) (atTime τ u)) - act n A (V n) (ω n 0) w‖ ≤ η

end properties

/-! ## 2. The field -/

/-- Density from approximation. -/
theorem dense_of_approx {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {s : ι → E} (hs : Dense (Submodule.span ℂ (range s) : Set E))
    {t : Set E} (h : ∀ i (η : ℝ), 0 < η → ∃ y ∈ Submodule.span ℂ t, ‖y - s i‖ ≤ η) : Dense (Submodule.span ℂ t : Set E) := by
  have h1 : Submodule.span ℂ (range s) ≤ (Submodule.span ℂ t).topologicalClosure := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Metric.mem_closure_iff.2 fun η hη => ?_
    obtain ⟨y, hy, h2⟩ := h i (η / 2) (half_pos hη)
    exact ⟨y, hy, by rw [dist_comm, dist_eq_norm]; exact h2.trans_lt (half_lt_self hη)⟩
  have h2 : Dense ((Submodule.span ℂ t).topologicalClosure : Set E) := hs.mono h1
  rw [Submodule.topologicalClosure_coe] at h2
  exact dense_closure.1 h2

namespace LimitSpace

variable {ι : Type} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {ω : ∀ n, ι → HN (n + 1)} {r : ℕ → ℕ}
  (M : LimitSpace A V ω r L)

/-- A bound on a finite combination, for all large numbers of points, holds in the limit. -/
theorem norm_sum_le {J : Type} (P : J →₀ ℂ) (e : J → ι × List (Insertion L)) (i : ι × List (Insertion L)) {η : ℝ}
    (h : ∀ᶠ n in atTop, ‖(P.sum fun m c => c • M.x n (e m)) - M.x n i‖ ≤ η) : ‖(P.sum fun m c => c • M.s (e m)) - M.s i‖ ≤ η := by
  have key : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (y : ι × List (Insertion L) → E),
      Finsupp.linearCombination ℂ y (P.mapDomain e - Finsupp.single i 1) = (P.sum fun m c => c • y (e m)) - y i := fun {E} _ _ y => by
    rw [map_sub, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply]
    rfl
  rw [← key]
  exact M.norm_comb_le (by filter_upwards [h] with n hn; rw [key]; exact hn)

/-- The limit as a `GowdyField`, with the starting vector number `i₀` as its reference state. -/
def field (i₀ : ι) (W : ℝ → ℕ → Test L → M.H ≃ₗᵢ[ℂ] M.H) (R : ℝ → M.H ≃ₗᵢ[ℂ] M.H) : GowdyField L where
  H _ := M.H
  vacuum := M.s (i₀, [])
  φ := W
  U _ _ := LinearIsometryEquiv.refl ℂ M.H
  R := R

variable {M} {i₀ : ι} {W : ℝ → ℕ → Test L → M.H ≃ₗᵢ[ℂ] M.H} {R : ℝ → M.H ≃ₗᵢ[ℂ] M.H}

theorem field_W (τ : ℝ) (v : ℕ) (h : Test L) : (M.field i₀ W R).W τ v h = W τ v h := rfl

variable (hW : ∀ τ v h i w, W τ v h (M.s (i, w)) = M.s (i, (τ, v, h) :: w))
include hW

theorem field_state (w : List (Insertion L)) : (M.field i₀ W R).state w = M.s (i₀, w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show W a.1 a.2.1 a.2.2 ((M.field i₀ W R).state w) = _
    rw [ih, hW]

theorem field_isLimit {κ : Type*} {T : WaveSystem κ} {g : ℕ → ℝ → ℝ} (h0 : ∀ n, ω n i₀ = vac T (n + 1) (eps_nonneg g n 0)) :
    (M.field i₀ W R).IsLimit T g A V r := fun w w' => by
  rw [field_state hW, field_state hW]
  refine (M.lim (i₀, w) (i₀, w')).congr fun n => ?_
  rw [latState_eq_act, latState_eq_act, h0]

/-! ## 3. The clauses that need no more than the uniform bounds -/

omit hW in
/-- The clauses of `GowdyField.Clauses` that hold in every limit under the uniform bounds. -/
structure _root_.RH.GravityLaw.RootIILimit.LimitClauses (Q : GowdyField L) : Prop where
  cyclic : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))
  evolution_refl : ∀ τ x, Q.U τ τ x = x
  evolution_comp : ∀ ρ σ τ x, Q.U τ σ (Q.U σ ρ x) = Q.U τ ρ x
  time_continuous : ∀ v h x, Continuous fun τ => Q.W τ v h x
  field_continuous : ∀ (τ : ℝ) (v : ℕ) (x : Q.H 0) (η : ℝ), 0 < η → ∃ (r : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ h : Test L, Test.Small r δ h → ‖Q.W τ v h x - x‖ ≤ η
  rotation_group : ∀ a b, Q.R (a + b) = Q.R a * Q.R b
  rotation_continuous : ∀ x, Continuous fun a => Q.R a x
  rotation_vacuum : ∀ a, Q.R a Q.vacuum = Q.vacuum
  rotation_field : ∀ a τ v h, Q.R a * Q.W τ v h = Q.W τ v (Test.shift a h) * Q.R a

/-- **They hold.** -/
theorem limitClauses (hr : Tendsto r atTop atTop) (HT : UniformTimes L A V ω) (HF : UniformTests L A V ω)
    (hc : Dense (Submodule.span ℂ (range fun w => M.s (i₀, w)) : Set M.H)) (h1 : ∀ a b, R (a + b) = R a * R b)
    (h2 : ∀ x, Continuous fun a => R a x) (h3 : ∀ a i, R a (M.s (i, [])) = M.s (i, []))
    (h4 : ∀ a τ v h, R a * W τ v h = W τ v (Test.shift a h) * R a) : LimitClauses (M.field i₀ W R) where
  cyclic := by rw [show (M.field i₀ W R).state = fun w => M.s (i₀, w) from funext (field_state hW)]; exact hc
  evolution_refl _ _ := rfl
  evolution_comp _ _ _ _ := rfl
  time_continuous v h x := W_continuous hW hr HT v h x
  field_continuous τ v x η hη := W_test hW hr HF τ v x hη
  rotation_group := h1
  rotation_continuous := h2
  rotation_vacuum a := h3 a i₀
  rotation_field := h4

/-! ## 4. The products of insertions as operators -/

omit hW in
/-- A product of insertions as an operator. -/
def Wl (W : ℝ → ℕ → Test L → M.H ≃ₗᵢ[ℂ] M.H) : List (Insertion L) → M.H ≃ₗᵢ[ℂ] M.H
  | [] => LinearIsometryEquiv.refl ℂ M.H
  | a :: m => (Wl W m).trans (W a.1 a.2.1 a.2.2)

theorem Wl_s (m : List (Insertion L)) (i : ι) (w : List (Insertion L)) : Wl W m (M.s (i, w)) = M.s (i, m ++ w) := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    show W a.1 a.2.1 a.2.2 (Wl W m (M.s (i, w))) = _
    rw [ih, hW]
    rfl

omit hW in
theorem Wl_append (m m' : List (Insertion L)) (x : M.H) : Wl W (m ++ m') x = Wl W m (Wl W m' x) := by
  induction m with
  | nil => rfl
  | cons a m ih => exact congrArg (W a.1 a.2.1 a.2.2) ih

/-- The insertion with the opposite test function is the adjoint. -/
theorem W_adj (hV : Laws V) (τ : ℝ) (v : ℕ) (h : Test L) (y z : M.H) : ⟪y, W τ v h z⟫_ℂ = ⟪W τ v (-h) y, z⟫_ℂ := by
  have e : (W τ v (-h)).trans (W τ v h) = LinearIsometryEquiv.refl ℂ M.H := ext_dense M.dense fun i => by
    show W τ v h (W τ v (-h) (M.s (i.1, i.2))) = M.s i
    rw [hW, hW]
    exact M.eq_of_x fun n => latU_neg A (hV.1 _) (hV.2 _) τ v h _
  have e' : W τ v h (W τ v (-h) y) = y := congrArg (fun S : M.H ≃ₗᵢ[ℂ] M.H => S y) e
  rw [← (W τ v h).inner_map_map (W τ v (-h) y) z, e']

theorem Wl_adj (hV : Laws V) (m : List (Insertion L)) (y z : M.H) : ⟪y, Wl W m z⟫_ℂ = ⟪Wl W (dag m) y, z⟫_ℂ := by
  induction m generalizing y with
  | nil => rfl
  | cons a m ih =>
    have e : dag (a :: m) = dag m ++ [(a.1, a.2.1, -a.2.2)] := by simp [dag]
    rw [e, Wl_append]
    show ⟪y, W a.1 a.2.1 a.2.2 (Wl W m z)⟫_ℂ = _
    rw [W_adj hW hV, ih]
    rfl

/-! ## 5. The other clauses, each from its property of the lattices -/

section clauses

variable (Ωn : ∀ n, HN (n + 1)) (h0 : ∀ n, ω n i₀ = Ωn n) (hr : Tendsto r atTop atTop)
  (hc : Dense (Submodule.span ℂ (range fun w => M.s (i₀, w)) : Set M.H))
include h0 hr

/-- **Time slice.** -/
theorem slice_dense (hc : Dense (Submodule.span ℂ (range fun w => M.s (i₀, w)) : Set M.H)) (H : LatticeSlice L A V Ωn) (σ δ : ℝ) (hδ : 0 < δ) :
    Dense (Submodule.span ℂ ((M.field i₀ W R).state '' {w | ∀ a ∈ w, |a.1 - σ| < δ}) : Set ((M.field i₀ W R).H 0)) := by
  rw [show (M.field i₀ W R).state = fun w => M.s (i₀, w) from funext (field_state hW)]
  refine dense_of_approx (E := M.H) (t := (fun w => M.s (i₀, w)) '' {w : List (Insertion L) | ∀ a ∈ w, |a.1 - σ| < δ}) hc fun w η hη => ?_
  obtain ⟨P, h1, h2⟩ := H σ δ hδ w η hη
  refine ⟨P.sum fun m c => c • M.s (i₀, m), Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨m, h1 m hm, rfl⟩), M.norm_sum_le P (fun m => (i₀, m)) (i₀, w) ?_⟩
  filter_upwards [hr.eventually h2] with n hn
  show ‖(P.sum fun m c => c • act (r n) A (V (r n)) (ω (r n) i₀) m) - act (r n) A (V (r n)) (ω (r n) i₀) w‖ ≤ η
  rw [h0]
  exact hn

/-- The matrix element of a commutator is a limit. -/
theorem lim_comm (a b : Insertion L) (w w' : List (Insertion L)) : Tendsto (fun n => ⟪act (r n) A (V (r n)) (Ωn (r n)) w,
    act (r n) A (V (r n)) (Ωn (r n)) (a :: b :: w') - act (r n) A (V (r n)) (Ωn (r n)) (b :: a :: w')⟫_ℂ) atTop
    (𝓝 (⟪M.s (i₀, w), M.s (i₀, a :: b :: w')⟫_ℂ - ⟪M.s (i₀, w), M.s (i₀, b :: a :: w')⟫_ℂ)) :=
  ((M.lim (i₀, w) (i₀, a :: b :: w')).sub (M.lim (i₀, w) (i₀, b :: a :: w'))).congr fun n => by rw [inner_sub_right, h0]

/-- **The light cones.** -/
theorem causal (hc : Dense (Submodule.span ℂ (range fun w => M.s (i₀, w)) : Set M.H)) (H : LatticeCausal L A V Ωn) (v u : ℕ) (h k : Test L)
    (τ σ : ℝ) (hA : Apart h k (GowdyField.cone τ σ)) : Commute (W τ v h) (W σ u k) := by
  refine ext_dense hc fun w' => eq_of_inner hc fun w => ?_
  show ⟪M.s (i₀, w), W τ v h (W σ u k (M.s (i₀, w')))⟫_ℂ = ⟪M.s (i₀, w), W σ u k (W τ v h (M.s (i₀, w')))⟫_ℂ
  rw [hW, hW, hW, hW]
  exact sub_eq_zero.1 (tendsto_nhds_unique (lim_comm hW Ωn h0 hr (τ, v, h) (σ, u, k) w w') ((H v u h k τ σ hA w w').comp hr))

/-- **No smaller cone.** -/
theorem signal (H : LatticeSignal L A V Ωn) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) : ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ),
    Apart h k (q * GowdyField.cone τ σ) ∧ ¬ Commute (W τ v h) (W σ u k) := by
  obtain ⟨v, u, h, k, τ, σ, hA, w, w', γ, hγ, h1⟩ := H q hq hq1
  refine ⟨v, u, h, k, τ, σ, hA, fun hcom => ?_⟩
  have h2 := ge_of_tendsto (lim_comm hW Ωn h0 hr (τ, v, h) (σ, u, k) w w').norm (hr.eventually h1)
  have h3 : W τ v h (W σ u k (M.s (i₀, w'))) = W σ u k (W τ v h (M.s (i₀, w'))) :=
    congrArg (fun S : M.H ≃ₗᵢ[ℂ] M.H => S (M.s (i₀, w'))) hcom
  rw [hW, hW, hW, hW] at h3
  rw [h3, sub_self, norm_zero] at h2
  linarith

/-- **Each arc by itself.** -/
theorem arcs (hV : Laws V) (hc : Dense (Submodule.span ℂ (range fun w => M.s (i₀, w)) : Set M.H)) (H : LatticeLocal L A V Ωn) (d : ℝ) (hd : 0 < d) :
    ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → ∀ (v : ℕ) (h : Test L) (δ : ℝ), 0 < δ → ∀ S : M.H →L[ℂ] M.H,
      (∀ (ρ : ℝ) (u : ℕ) (k : Test L), |ρ - σ| < δ → Within h k d → ∀ x, S (W ρ u k x) = W ρ u k (S x)) →
        ∀ x, S (W τ v h x) = W τ v h (S x) := by
  obtain ⟨T0, hT⟩ := H d hd
  refine ⟨T0, fun τ σ hτ hσ v h δ hδ S hS => ?_⟩
  -- `S` commutes with the products
  have hSm : ∀ m : List (Insertion L), (∀ a ∈ m, |a.1 - σ| < δ ∧ Within h a.2.2 d) → ∀ x, S (Wl W m x) = Wl W m (S x) := fun m => by
    induction m with
    | nil => exact fun _ _ => rfl
    | cons a m ih =>
      intro hm x
      have k1 := hm a List.mem_cons_self
      show S (W a.1 a.2.1 a.2.2 (Wl W m x)) = W a.1 a.2.1 a.2.2 (Wl W m (S x))
      rw [hS _ _ _ k1.1 k1.2, ih fun b hb => hm b (List.mem_cons_of_mem _ hb)]
  have key : ∀ w w', ⟪M.s (i₀, w'), S (W τ v h (M.s (i₀, w)))⟫_ℂ = ⟪M.s (i₀, w'), W τ v h (S (M.s (i₀, w)))⟫_ℂ := fun w w' => by
    set x := M.s (i₀, w) with hx
    set y := M.s (i₀, w') with hy
    refine eq_of_forall_dist_le fun ε hε => ?_
    set η := ε / (‖y‖ * ‖S‖ + ‖S x‖ + 1) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨P, h1, h2, h3⟩ := hT τ σ hτ hσ v h δ hδ w w' η hη0
    -- the combination as an operator
    have b1 : ‖(P.sum fun m c => c • Wl W m x) - W τ v h x‖ ≤ η := by
      have := M.norm_sum_le P (fun m => (i₀, m ++ w)) (i₀, (τ, v, h) :: w) (η := η) (by
        filter_upwards [hr.eventually h2] with n hn
        show ‖(P.sum fun m c => c • act (r n) A (V (r n)) (ω (r n) i₀) (m ++ w)) - act (r n) A (V (r n)) (ω (r n) i₀) ((τ, v, h) :: w)‖ ≤ η
        rw [h0]; exact hn)
      rw [hx, hW]
      simpa only [Wl_s hW] using this
    have hmr : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (u : List (Insertion L) → E), ((P.mapRange (starRingEnd ℂ) (map_zero _)).sum
        fun m c => c • u m) = P.sum fun m c => starRingEnd ℂ c • u m := fun u => Finsupp.sum_mapRange_index fun m => zero_smul ℂ (u m)
    have b2 : ‖(P.sum fun m c => starRingEnd ℂ c • Wl W (dag m) y) - W τ v (-h) y‖ ≤ η := by
      have := M.norm_sum_le (P.mapRange (starRingEnd ℂ) (map_zero _)) (fun m => (i₀, dag m ++ w')) (i₀, (τ, v, -h) :: w') (η := η) (by
        filter_upwards [hr.eventually h3] with n hn
        rw [hmr fun m => M.x n (i₀, dag m ++ w')]
        show ‖(P.sum fun m c => starRingEnd ℂ c • act (r n) A (V (r n)) (ω (r n) i₀) (dag m ++ w')) -
          act (r n) A (V (r n)) (ω (r n) i₀) ((τ, v, -h) :: w')‖ ≤ η
        rw [h0]; exact hn)
      rw [hmr fun m => M.s (i₀, dag m ++ w')] at this
      rw [hy, hW]
      simpa only [Wl_s hW] using this
    have b3 : S (P.sum fun m c => c • Wl W m x) = P.sum fun m c => c • Wl W m (S x) := by
      rw [Finsupp.sum, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun m hm => by rw [map_smul, hSm m (h1 m hm)]
    have b4 : ⟪y, P.sum fun m c => c • Wl W m (S x)⟫_ℂ = ⟪P.sum fun m c => starRingEnd ℂ c • Wl W (dag m) y, S x⟫_ℂ := by
      rw [Finsupp.sum, Finsupp.sum, inner_sum, sum_inner]
      exact Finset.sum_congr rfl fun m _ => by rw [inner_smul_right, inner_smul_left, Complex.conj_conj, Wl_adj hW hV]
    have e : ⟪y, S (W τ v h x)⟫_ℂ - ⟪y, W τ v h (S x)⟫_ℂ = -⟪y, S ((P.sum fun m c => c • Wl W m x) - W τ v h x)⟫_ℂ +
        ⟪(P.sum fun m c => starRingEnd ℂ c • Wl W (dag m) y) - W τ v (-h) y, S x⟫_ℂ := by
      rw [map_sub, b3, inner_sub_right, inner_sub_left, b4, W_adj hW hV]; ring
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    have c1 : ‖⟪y, S ((P.sum fun m c => c • Wl W m x) - W τ v h x)⟫_ℂ‖ ≤ ‖y‖ * (‖S‖ * η) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left b1 (norm_nonneg _))) (norm_nonneg _))
    have c2 : ‖⟪(P.sum fun m c => starRingEnd ℂ c • Wl W (dag m) y) - W τ v (-h) y, S x⟫_ℂ‖ ≤ η * ‖S x‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right b2 (norm_nonneg _))
    have c3 : η * (‖y‖ * ‖S‖ + ‖S x‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have e : S ∘L (W τ v h).toContinuousLinearEquiv.toContinuousLinearMap = (W τ v h).toContinuousLinearEquiv.toContinuousLinearMap ∘L S :=
    ContinuousLinearMap.ext_on hc (by rintro _ ⟨w, rfl⟩; exact eq_of_inner hc fun w' => key w w')
  exact fun x => congrArg (fun F : M.H →L[ℂ] M.H => F x) e

/-- **All the clauses of `GowdyField.Clauses`.** -/
theorem clauses (hV : Laws V) (h : LimitClauses (M.field i₀ W R)) (H1 : LatticeSlice L A V Ωn) (H2 : LatticeCausal L A V Ωn)
    (H3 : LatticeSignal L A V Ωn) (H4 : LatticeLocal L A V Ωn) : (M.field i₀ W R).Clauses := by
  have hc : Dense (Submodule.span ℂ (range fun w => M.s (i₀, w)) : Set M.H) := by
    have := h.cyclic
    rwa [show (M.field i₀ W R).state = fun w => M.s (i₀, w) from funext (field_state hW)] at this
  exact { cyclic := h.cyclic
          evolution_refl := h.evolution_refl
          evolution_comp := h.evolution_comp
          time_continuous := h.time_continuous
          field_continuous := h.field_continuous
          time_slice := fun σ δ hδ => slice_dense hW Ωn h0 hr hc H1 σ δ hδ
          rotation_group := h.rotation_group
          rotation_continuous := h.rotation_continuous
          rotation_vacuum := h.rotation_vacuum
          rotation_field := h.rotation_field
          causal := causal hW Ωn h0 hr hc H2
          signal := signal hW Ωn h0 hr H3
          decoupling := arcs hW Ωn h0 hr hV hc H4 }

end clauses

end LimitSpace

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.LimitSpace.limitClauses
#print axioms RH.GravityLaw.RootIILimit.LimitSpace.clauses
