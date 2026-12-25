import Vendor.Whole.Dec25.RootIILimit.CausalClause
import Vendor.Whole.Dec25.RootIILimit.SliceCommutant

/-!
# Time slice, signal and the arcs: the lattice properties that are **equivalent** to the clauses of the limit

`LatticeSlice`, `LatticeSignal`, `LatticeLocal` (`LimitClauses.lean`) are asked of all large numbers of points at once: for `LatticeSlice` and `LatticeLocal` one combination has to serve
every large `n`. A limit field is made along a subsequence `r`, and for its clauses less is enough: `SliceAlong`, `CausalAlong`, `SignalAlong`, `LocalAlong` are the same properties
along `r`. Here, for every field `Q` that is a limit of the lattices along `r` and has dense states, however it was made:

* **`slice_iff`**: `time_slice ↔ SliceAlong r`; **`signal_iff`**: `signal ↔ SignalAlong r`; **`local_iff`**: `decoupling ↔ LocalAlong r`. With `CausalClause.causal_iff` all the four
  properties are therefore exactly the clauses: nothing weaker about the lattices will do, along that subsequence.
* `LimitSpace.clauses_along`: the four properties along `r` give all the clauses for the field built in `LimitField.lean`.

The direction from the clause to the lattices is easy for `slice` and `signal`; for `decoupling`, which speaks of the operators that commute with the fields of an arc, it is the double
commutant theorem with the adjoint, `approx_with_adjoint` (`SliceCommutant.lean`).

**What this is not**: none of the four properties is proved here for the Gowdy lattices. An equivalence says what has to be proved.

Used by name: `LimitSpace`, `norm_comb` (`LimitField.lean`), `Wl`, `Wl_s`, `Wl_adj`, `W_adj`, `dense_of_approx`, `LimitClauses` (`LimitClauses.lean`), `commute_iff`,
`tendsto_commutator` (`CausalClause.lean`). `LimitSpace.arcs_along` is the proof of `LimitSpace.arcs` with the lattices of the subsequence only. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ}

/-! ## 1. The properties along a subsequence -/

section properties

variable (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (Ω : ∀ n, HN (n + 1)) (r : ℕ → ℕ)

variable (L) in
/-- `LatticeSlice` along `r`. -/
def SliceAlong : Prop := ∀ (σ δ : ℝ), 0 < δ → ∀ (w : List (Insertion L)) (η : ℝ), 0 < η → ∃ P : List (Insertion L) →₀ ℂ,
  (∀ m ∈ P.support, ∀ a ∈ m, |a.1 - σ| < δ) ∧
    ∀ᶠ k in atTop, ‖(P.sum fun m c => c • act (r k) A (V (r k)) (Ω (r k)) m) - act (r k) A (V (r k)) (Ω (r k)) w‖ ≤ η

variable (L) in
/-- `LatticeCausal` along `r`. -/
def CausalAlong : Prop := ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (GowdyField.cone τ σ) → ∀ w w' : List (Insertion L),
  Tendsto (fun n => ⟪act (r n) A (V (r n)) (Ω (r n)) w, act (r n) A (V (r n)) (Ω (r n)) ((τ, v, h) :: (σ, u, k) :: w') -
    act (r n) A (V (r n)) (Ω (r n)) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ) atTop (𝓝 0)

variable (L) in
/-- `LatticeSignal` along `r`. -/
def SignalAlong : Prop := ∀ q : ℝ, 0 < q → q < 1 → ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (q * GowdyField.cone τ σ) ∧
  ∃ (w w' : List (Insertion L)) (γ : ℝ), 0 < γ ∧ ∀ᶠ n in atTop, γ ≤ ‖⟪act (r n) A (V (r n)) (Ω (r n)) w,
    act (r n) A (V (r n)) (Ω (r n)) ((τ, v, h) :: (σ, u, k) :: w') - act (r n) A (V (r n)) (Ω (r n)) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ‖

variable (L) in
/-- `LatticeLocal` along `r`. -/
def LocalAlong : Prop := ∀ d : ℝ, 0 < d → ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → ∀ (v : ℕ) (h : Test L) (δ : ℝ), 0 < δ →
  ∀ (w w' : List (Insertion L)) (η : ℝ), 0 < η → ∃ P : List (Insertion L) →₀ ℂ,
    (∀ m ∈ P.support, ∀ a ∈ m, |a.1 - σ| < δ ∧ Within h a.2.2 d) ∧
    (∀ᶠ k in atTop, ‖(P.sum fun m c => c • act (r k) A (V (r k)) (Ω (r k)) (m ++ w)) - act (r k) A (V (r k)) (Ω (r k)) ((τ, v, h) :: w)‖ ≤ η) ∧
    ∀ᶠ k in atTop, ‖(P.sum fun m c => starRingEnd ℂ c • act (r k) A (V (r k)) (Ω (r k)) (dag m ++ w')) -
      act (r k) A (V (r k)) (Ω (r k)) ((τ, v, -h) :: w')‖ ≤ η

variable (L) in
/-- The four properties along `r`. -/
structure FourAlong : Prop where
  slice : SliceAlong L A V Ω r
  causal : CausalAlong L A V Ω r
  signal : SignalAlong L A V Ω r
  arcs : LocalAlong L A V Ω r

variable {A V Ω r}

/-- The properties of all large numbers of points give those along every subsequence. -/
theorem fourAlong_of_lattice (hr : Tendsto r atTop atTop) (H1 : LatticeSlice L A V Ω) (H2 : LatticeCausal L A V Ω) (H3 : LatticeSignal L A V Ω)
    (H4 : LatticeLocal L A V Ω) : FourAlong L A V Ω r where
  slice σ δ hδ w η hη := by
    obtain ⟨P, a, b⟩ := H1 σ δ hδ w η hη
    exact ⟨P, a, hr.eventually b⟩
  causal v u h k τ σ hA w w' := (H2 v u h k τ σ hA w w').comp hr
  signal q h0 h1 := by
    obtain ⟨v, u, h, k, τ, σ, a, w, w', γ, b, c⟩ := H3 q h0 h1
    exact ⟨v, u, h, k, τ, σ, a, w, w', γ, b, hr.eventually c⟩
  arcs d hd := by
    obtain ⟨T0, h⟩ := H4 d hd
    refine ⟨T0, fun τ σ a b v h' δ hδ w w' η hη => ?_⟩
    obtain ⟨P, c, e, f⟩ := h τ σ a b v h' δ hδ w w' η hη
    exact ⟨P, c, hr.eventually e, hr.eventually f⟩

/-- They pass to a further subsequence. -/
theorem FourAlong.comp (H : FourAlong L A V Ω r) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) : FourAlong L A V Ω (r ∘ q) where
  slice σ δ hδ w η hη := by
    obtain ⟨P, a, b⟩ := H.slice σ δ hδ w η hη
    exact ⟨P, a, hq.eventually b⟩
  causal v u h k τ σ hA w w' := (H.causal v u h k τ σ hA w w').comp hq
  signal q' h0 h1 := by
    obtain ⟨v, u, h, k, τ, σ, a, w, w', γ, b, c⟩ := H.signal q' h0 h1
    exact ⟨v, u, h, k, τ, σ, a, w, w', γ, b, hq.eventually c⟩
  arcs d hd := by
    obtain ⟨T0, h⟩ := H.arcs d hd
    refine ⟨T0, fun τ σ a b v h' δ hδ w w' η hη => ?_⟩
    obtain ⟨P, c, e, f⟩ := h τ σ a b v h' δ hδ w w' η hη
    exact ⟨P, c, hq.eventually e, hq.eventually f⟩

end properties

/-! ## 2. From the lattices to the clauses -/

namespace LimitSpace

variable {ι : Type} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {ω : ∀ n, ι → HN (n + 1)} {r : ℕ → ℕ}
  (M : LimitSpace A V ω r L)

/-- The distance of a finite combination to a state is the limit of the distances on the lattices. -/
theorem tendsto_norm_sum {J : Type} (P : J →₀ ℂ) (e : J → ι × List (Insertion L)) (i : ι × List (Insertion L)) :
    Tendsto (fun n => ‖(P.sum fun m c => c • M.x n (e m)) - M.x n i‖) atTop (𝓝 ‖(P.sum fun m c => c • M.s (e m)) - M.s i‖) := by
  have key : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (y : ι × List (Insertion L) → E),
      Finsupp.linearCombination ℂ y (P.mapDomain e - Finsupp.single i 1) = (P.sum fun m c => c • y (e m)) - y i := fun {E} _ _ y => by
    rw [map_sub, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply]
    rfl
  have h := M.norm_comb (P.mapDomain e - Finsupp.single i 1)
  rw [key] at h
  exact h.congr fun n => by rw [key]

variable {M} {i₀ : ι} {W : ℝ → ℕ → Test L → M.H ≃ₗᵢ[ℂ] M.H} {R : ℝ → M.H ≃ₗᵢ[ℂ] M.H}
  (hW : ∀ τ v h i w, W τ v h (M.s (i, w)) = M.s (i, (τ, v, h) :: w))
  (Ωn : ∀ n, HN (n + 1)) (h0 : ∀ n, ω n i₀ = Ωn n) (hc : Dense (Submodule.span ℂ (range fun w => M.s (i₀, w)) : Set M.H))
include h0 hc

/-- **Time slice, from `SliceAlong`.** -/
theorem slice_along (H : SliceAlong L A V Ωn r) (σ δ : ℝ) (hδ : 0 < δ) :
    Dense (Submodule.span ℂ ((fun w => M.s (i₀, w)) '' {w : List (Insertion L) | ∀ a ∈ w, |a.1 - σ| < δ}) : Set M.H) := by
  refine dense_of_approx hc fun w η hη => ?_
  obtain ⟨P, h1, h2⟩ := H σ δ hδ w η hη
  refine ⟨P.sum fun m c => c • M.s (i₀, m), Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨m, h1 m hm, rfl⟩), M.norm_sum_le P (fun m => (i₀, m)) (i₀, w) ?_⟩
  filter_upwards [h2] with n hn
  show ‖(P.sum fun m c => c • act (r n) A (V (r n)) (ω (r n) i₀) m) - act (r n) A (V (r n)) (ω (r n) i₀) w‖ ≤ η
  rw [h0]
  exact hn

include hW

/-- **Each arc by itself, from `LocalAlong`.** -/
theorem arcs_along (hV : Laws V) (H : LocalAlong L A V Ωn r) (d : ℝ) (hd : 0 < d) :
    ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → ∀ (v : ℕ) (h : Test L) (δ : ℝ), 0 < δ → ∀ S : M.H →L[ℂ] M.H,
      (∀ (ρ : ℝ) (u : ℕ) (k : Test L), |ρ - σ| < δ → Within h k d → ∀ x, S (W ρ u k x) = W ρ u k (S x)) →
        ∀ x, S (W τ v h x) = W τ v h (S x) := by
  obtain ⟨T0, hT⟩ := H d hd
  refine ⟨T0, fun τ σ hτ hσ v h δ hδ S hS => ?_⟩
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
    have b1 : ‖(P.sum fun m c => c • Wl W m x) - W τ v h x‖ ≤ η := by
      have := M.norm_sum_le P (fun m => (i₀, m ++ w)) (i₀, (τ, v, h) :: w) (η := η) (by
        filter_upwards [h2] with n hn
        show ‖(P.sum fun m c => c • act (r n) A (V (r n)) (ω (r n) i₀) (m ++ w)) - act (r n) A (V (r n)) (ω (r n) i₀) ((τ, v, h) :: w)‖ ≤ η
        rw [h0]; exact hn)
      rw [hx, hW]
      simpa only [Wl_s hW] using this
    have hmr : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (u : List (Insertion L) → E), ((P.mapRange (starRingEnd ℂ) (map_zero _)).sum
        fun m c => c • u m) = P.sum fun m c => starRingEnd ℂ c • u m := fun u => Finsupp.sum_mapRange_index fun m => zero_smul ℂ (u m)
    have b2 : ‖(P.sum fun m c => starRingEnd ℂ c • Wl W (dag m) y) - W τ v (-h) y‖ ≤ η := by
      have := M.norm_sum_le (P.mapRange (starRingEnd ℂ) (map_zero _)) (fun m => (i₀, dag m ++ w')) (i₀, (τ, v, -h) :: w') (η := η) (by
        filter_upwards [h3] with n hn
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

omit hc in
/-- The matrix element of a commutator is a limit. -/
theorem lim_comm_along (a b : Insertion L) (w w' : List (Insertion L)) : Tendsto (fun n => ⟪act (r n) A (V (r n)) (Ωn (r n)) w,
    act (r n) A (V (r n)) (Ωn (r n)) (a :: b :: w') - act (r n) A (V (r n)) (Ωn (r n)) (b :: a :: w')⟫_ℂ) atTop
    (𝓝 (⟪M.s (i₀, w), W a.1 a.2.1 a.2.2 (W b.1 b.2.1 b.2.2 (M.s (i₀, w')))⟫_ℂ - ⟪M.s (i₀, w), W b.1 b.2.1 b.2.2 (W a.1 a.2.1 a.2.2 (M.s (i₀, w')))⟫_ℂ)) := by
  rw [hW, hW, hW, hW]
  exact ((M.lim (i₀, w) (i₀, a :: b :: w')).sub (M.lim (i₀, w) (i₀, b :: a :: w'))).congr fun n => by rw [inner_sub_right, h0]

omit hc in
/-- **All the clauses, from the four properties along the subsequence of the limit.** -/
theorem clauses_along (hV : Laws V) (h : LimitClauses (M.field i₀ W R)) (H : FourAlong L A V Ωn r) : (M.field i₀ W R).Clauses := by
  have hc : Dense (Submodule.span ℂ (range fun w => M.s (i₀, w)) : Set M.H) := by
    have := h.cyclic
    rwa [show (M.field i₀ W R).state = fun w => M.s (i₀, w) from funext (field_state hW)] at this
  exact { cyclic := h.cyclic
          evolution_refl := h.evolution_refl
          evolution_comp := h.evolution_comp
          time_continuous := h.time_continuous
          field_continuous := h.field_continuous
          time_slice := fun σ δ hδ => by
            rw [show (M.field i₀ W R).state = fun w => M.s (i₀, w) from funext (field_state hW)]
            exact slice_along Ωn h0 hc H.slice σ δ hδ
          rotation_group := h.rotation_group
          rotation_continuous := h.rotation_continuous
          rotation_vacuum := h.rotation_vacuum
          rotation_field := h.rotation_field
          causal := fun v u h' k τ σ hA => by
            show Commute (W τ v h') (W σ u k)
            refine ext_dense hc fun w' => eq_of_inner hc fun w => ?_
            exact sub_eq_zero.1 (tendsto_nhds_unique (lim_comm_along hW Ωn h0 (τ, v, h') (σ, u, k) w w') (H.causal v u h' k τ σ hA w w'))
          signal := fun q hq hq1 => by
            obtain ⟨v, u, h', k, τ, σ, hA, w, w', γ, hγ, h1⟩ := H.signal q hq hq1
            refine ⟨v, u, h', k, τ, σ, hA, fun hcom => ?_⟩
            have h2 := ge_of_tendsto (lim_comm_along hW Ωn h0 (τ, v, h') (σ, u, k) w w').norm h1
            have h3 : W τ v h' (W σ u k (M.s (i₀, w'))) = W σ u k (W τ v h' (M.s (i₀, w'))) :=
              congrArg (fun S : M.H ≃ₗᵢ[ℂ] M.H => S (M.s (i₀, w'))) hcom
            simp only at h2
            rw [h3, sub_self, norm_zero] at h2
            linarith
          decoupling := arcs_along hW Ωn h0 hc hV H.arcs }

end LimitSpace

/-! ## 3. From the clauses to the lattices -/

section sharp

variable {κ : Type*} {T : WaveSystem κ} {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ}
  {Q : GowdyField L}

/-- Any limit field with dense states, as a `LimitSpace`. -/
@[reducible] def limitOf (hQ : Q.IsLimit T g A V r) (hc : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))) : LimitSpace A V (vac0 T g) r L where
  H := ⟨Q.H 0⟩
  s i := Q.state i.2
  dense := hc.mono (Submodule.span_mono (by rintro _ ⟨w, rfl⟩; exact ⟨((), w), rfl⟩))
  lim i j := (hQ i.2 j.2).congr fun n => by rw [latState_eq_act, latState_eq_act]; rfl

variable (hQ : Q.IsLimit T g A V r) (hc : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0)))
include hQ hc

/-- **The clause `time_slice` is the lattice property along the lattices of the limit.** -/
theorem slice_iff : (∀ (σ δ : ℝ), 0 < δ → Dense (Submodule.span ℂ (Q.state '' {w | ∀ a ∈ w, |a.1 - σ| < δ}) : Set (Q.H 0))) ↔
    SliceAlong L A V (fun n => vac0 T g n ()) r := by
  constructor
  · intro H σ δ hδ w η hη
    obtain ⟨y, hy, h1⟩ := Metric.mem_closure_iff.1 (H σ δ hδ (Q.state w)) η hη
    obtain ⟨P, hP, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hy
    refine ⟨P, fun m hm => (Finsupp.mem_supported ℂ P).1 hP hm, ?_⟩
    have h2 := (limitOf hQ hc).tendsto_norm_sum P (fun m => ((), m)) ((), w)
    rw [dist_comm, dist_eq_norm] at h1
    exact (h2.eventually_lt_const h1).mono fun n hn => hn.le
  · exact fun H σ δ hδ => LimitSpace.slice_along (M := limitOf hQ hc) (i₀ := ()) (fun n => vac0 T g n ()) (fun _ => rfl) hc H σ δ hδ

/-- **The clause `signal` is the lattice property along the lattices of the limit.** -/
theorem signal_iff : (∀ q : ℝ, 0 < q → q < 1 → ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (q * GowdyField.cone τ σ) ∧
    ¬ Commute (Q.W τ v h) (Q.W σ u k)) ↔ SignalAlong L A V (fun n => vac0 T g n ()) r := by
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ => exists_congr fun v => exists_congr fun u => exists_congr fun h =>
    exists_congr fun k => exists_congr fun τ => exists_congr fun σ => and_congr_right fun _ => ?_
  rw [commute_iff hQ hc]
  constructor
  · intro H
    push Not at H
    obtain ⟨w, w', h1⟩ := H
    have h2 := tendsto_commutator hQ (τ, v, h) (σ, u, k) w w'
    set z := ⟪Q.state w, Q.state ((τ, v, h) :: (σ, u, k) :: w')⟫_ℂ - ⟪Q.state w, Q.state ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ with hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun e => h1 (by rw [e] at h2; exact h2)
    exact ⟨w, w', ‖z‖ / 2, half_pos hz0, (h2.norm.eventually_const_lt (half_lt_self hz0)).mono fun n hn => hn.le⟩
  · rintro ⟨w, w', γ, hγ, h1⟩ H
    have h2 := ge_of_tendsto (H w w').norm h1
    rw [norm_zero] at h2
    linarith

/-- **The clause `decoupling` is the lattice property along the lattices of the limit.** -/
theorem local_iff (hV : Laws V) : (∀ d : ℝ, 0 < d → ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → ∀ (v : ℕ) (h : Test L) (δ : ℝ), 0 < δ →
    ∀ S : Q.H 0 →L[ℂ] Q.H 0, (∀ (ρ : ℝ) (u : ℕ) (k : Test L), |ρ - σ| < δ → Within h k d → ∀ x, S (Q.W ρ u k x) = Q.W ρ u k (S x)) →
      ∀ x, S (Q.W τ v h x) = Q.W τ v h (S x)) ↔ LocalAlong L A V (fun n => vac0 T g n ()) r := by
  let M := limitOf hQ hc
  have hW : ∀ τ v h i w, Q.W τ v h (M.s (i, w)) = M.s (i, (τ, v, h) :: w) := fun _ _ _ _ _ => rfl
  constructor
  · intro H d hd
    obtain ⟨T0, hT⟩ := H d hd
    refine ⟨T0, fun τ σ hτ hσ v h δ hδ w w' η hη => ?_⟩
    let J := {m : List (Insertion L) // ∀ a ∈ m, |a.1 - σ| < δ ∧ Within h a.2.2 d}
    let op : List (Insertion L) → Q.H 0 →L[ℂ] Q.H 0 := fun m => (LimitSpace.Wl (M := M) Q.W m).toContinuousLinearEquiv.toContinuousLinearMap
    have hdag : ∀ m : J, ∀ a ∈ dag m.1, |a.1 - σ| < δ ∧ Within h a.2.2 d := fun m a ha => by
      rw [dag, List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      refine ⟨(m.2 b hb).1, fun y hy => (m.2 b hb).2 y fun e => hy ?_⟩
      show -(b.2.2.1 y) = 0
      rw [e, neg_zero]
    obtain ⟨P, h1, h2⟩ := approx_with_adjoint (a := fun m : J => op m.1) (b := fun m : J => op (dag m.1))
      (t := (Q.W τ v h).toContinuousLinearEquiv.toContinuousLinearMap) (t' := (Q.W τ v (-h)).toContinuousLinearEquiv.toContinuousLinearMap)
      ⟨⟨[], by simp⟩, rfl⟩
      (fun m m' => ⟨⟨m.1 ++ m'.1, fun a ha => (List.mem_append.1 ha).elim (m.2 a) (m'.2 a)⟩,
        ContinuousLinearMap.ext fun x => (LimitSpace.Wl_append (M := M) (W := Q.W) m.1 m'.1 x).symm⟩)
      (fun m y z => LimitSpace.Wl_adj (M := M) hW hV m.1 y z) (fun m => ⟨⟨dag m.1, hdag m⟩, rfl⟩)
      (fun y z => LimitSpace.W_adj (M := M) hW hV τ v h y z)
      (fun S hS => hT τ σ hτ hσ v h δ hδ S fun ρ u k a b x => hS ⟨[(ρ, u, k)], by simpa using ⟨a, b⟩⟩ x) (Q.state w) (Q.state w') hη
    have hinj : Function.Injective (Subtype.val : J → List (Insertion L)) := Subtype.val_injective
    refine ⟨P.embDomain ⟨Subtype.val, hinj⟩, fun m hm => ?_, ?_, ?_⟩
    · rw [Finsupp.support_embDomain, Finset.mem_map] at hm
      obtain ⟨m', -, rfl⟩ := hm
      exact m'.2
    · have h3 := M.tendsto_norm_sum P (fun m => ((), m.1 ++ w)) ((), (τ, v, h) :: w)
      have e : ‖(P.sum fun m c => c • M.s ((), m.1 ++ w)) - M.s ((), (τ, v, h) :: w)‖ < η := by
        refine lt_of_eq_of_lt (congrArg norm (congrArg₂ _ (Finsupp.sum_congr fun m _ => congrArg _ ?_) rfl)) h1
        exact (LimitSpace.Wl_s (M := M) hW m.1 () w).symm
      filter_upwards [h3.eventually_lt_const e] with n hn
      rw [Finsupp.sum_embDomain]
      exact hn.le
    · have hmr : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (u : J → E), ((P.mapRange (starRingEnd ℂ) (map_zero _)).sum
          fun m c => c • u m) = P.sum fun m c => starRingEnd ℂ c • u m := fun u => Finsupp.sum_mapRange_index fun m => zero_smul ℂ (u m)
      have h3 := M.tendsto_norm_sum (P.mapRange (starRingEnd ℂ) (map_zero _)) (fun m => ((), dag m.1 ++ w')) ((), (τ, v, -h) :: w')
      have e : ‖((P.mapRange (starRingEnd ℂ) (map_zero _)).sum fun m c => c • M.s ((), dag m.1 ++ w')) - M.s ((), (τ, v, -h) :: w')‖ < η := by
        rw [hmr fun m : J => M.s ((), dag m.1 ++ w')]
        refine lt_of_eq_of_lt (congrArg norm (congrArg₂ _ (Finsupp.sum_congr fun m _ => congrArg _ ?_) rfl)) h2
        exact (LimitSpace.Wl_s (M := M) hW (dag m.1) () w').symm
      filter_upwards [h3.eventually_lt_const e] with n hn
      rw [hmr fun m : J => M.x n ((), dag m.1 ++ w')] at hn
      rw [Finsupp.sum_embDomain]
      exact hn.le
  · exact fun H d hd => LimitSpace.arcs_along (M := M) (i₀ := ()) hW (fun n => vac0 T g n ()) (fun _ => rfl) hc hV H d hd

/-- **A limit field with all the clauses has the four lattice properties along its lattices.** -/
theorem fourAlong_of_clauses (hV : Laws V) (h : Q.Clauses) : FourAlong L A V (fun n => vac0 T g n ()) r where
  slice := (slice_iff hQ hc).1 h.time_slice
  causal := (causal_iff hQ hc).1 h.causal
  signal := (signal_iff hQ hc).1 h.signal
  arcs := (local_iff hQ hc hV).1 h.decoupling

end sharp

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.LimitSpace.clauses_along
#print axioms RH.GravityLaw.RootIILimit.slice_iff
#print axioms RH.GravityLaw.RootIILimit.signal_iff
#print axioms RH.GravityLaw.RootIILimit.local_iff
#print axioms RH.GravityLaw.RootIILimit.fourAlong_of_clauses
