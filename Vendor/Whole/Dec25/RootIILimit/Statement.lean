import Vendor.Whole.Dec25.RootIILimit.Words
import Vendor.Whole.Dec24.GravityLaw.Root.Theory

/-!
# The statement of the quantised Gowdy metric, repaired

`Root.RootII` is left as it is. Its check (`notes/Root.verify.md`) found three defects; here is a statement beside it for each.

**The evolution.** In `Root.GowdyField` the evolution `U τ σ` enters only through `W τ = U 0 τ φ τ U τ 0`, so `U = 1` on one space will do
(`frozen`, the check's example). `frozen` is unitarily equivalent to the field it comes from, so no clause made of inner products excludes it by itself: what
is missing is a state of the time `τ` that is made without the evolution. `EvolutionClause` adds it: a reference state `Ω τ` in every `H τ`, which
stands for the state of lowest energy of the lattice Hamiltonian **of the time `τ`**, such that the fields of the time `τ` make a dense set of
states from it, and such that the matrix elements of `U τ σ` between the states made at `σ` and at `τ` are the limits of those of `V τ σ`.
* `evolution_determined`: the clause determines the spaces, the fields and `U`, up to one unitary operator for each time.
* `frozen_reference_fails`: a field whose evolution and whose reference state both stand still satisfies it only if the overlap of the state of lowest
  energy of the time `τ` with the evolved one of the time `0` tends to modulus one.
* `frozen_moved`: with the reference states carried along, `frozen` satisfies it: `U = 1` is then a choice of coordinates, and the content is
  in the overlaps of the `Ω τ`.

A phase `θ n τ` of the lowest state is allowed: the energy of the lowest state is subtracted in `IsLatticeFlow`, not the rest of the phase that it
collects when the Hamiltonian changes, and that phase may grow with `n`. The fields do not see it. Also the tree's `vac` is a chosen eigenvector, with an
arbitrary phase for each time.

**The renormalisation.** `Renormalised'` lets the insertions have a factor and a constant, and the coupling a factor `Z`, that depend on the
number of points in any way at a fixed `ħ`; they tend to `1`, `0`, `1` as `ħ → 0` at each number of points. The classical limit is then asked only of the
limit fields, by `ClassicalLimit`. `Renormalised.weaken`; `growing_renormalised'`, `growing_not_renormalised`: the factor `(n + 1)^ħ`.

**The decoupling.** `Decouples`: the field of the limit at the time `τ + s` is within `η` of the limits of the lattice fields that evolve from `τ` to
`τ + s` as independent billiards, for all `τ ≥ T0`, `s ≥ 0`.

`GowdyExistenceWith Ren T` is `GowdyExistence T` with the clauses on the evolution and the decoupling added and the condition `Ren` on the renormalisation.
`RootII'` has `Ren = Renormalised`; `RootIIRen` has `Ren = Renormalised'`. `RootII'.rootII : RootII' → RootII` and `RootII'.ren : RootII' → RootIIRen`.
There is no theorem `RootIIRen → RootII`: the second asks more of the insertions than the first.

Used by name: `GowdyField`, `Clauses`, `ClassicalLimit`, `Renormalised` (`Root/Wave.lean`), `freeFlow` (`Root/LatticeFlow.lean`),
`CircleExistence`, `RootII` (`Root/Theory.lean`). `frozen` is the example of `compute/sage/gravity_law/Root/verify/Frozen.lean`. New: the rest.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ}

theorem norm_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) : ‖⟪x, x⟫_ℂ‖ = ‖x‖ * ‖x‖ := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two]

/-! ## 1. States made at one time -/

section made

variable {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs)

/-- The state of lowest energy of the lattice Hamiltonian of the time `τ`, with a phase. -/
def latRef (n : ℕ) (τ : ℝ) : HN (n + 1) := Complex.exp ((θ n τ : ℂ) * Complex.I) • vac T (n + 1) (eps_nonneg g n τ)

theorem norm_latRef (n : ℕ) (τ : ℝ) : ‖latRef T g θ n τ‖ = 1 := by rw [latRef, norm_smul, norm_phase, norm_vac, one_mul]

theorem latRef_zero (h0 : ∀ n, θ n 0 = 0) (n : ℕ) : latRef T g θ n 0 = vac T (n + 1) (eps_nonneg g n 0) := by
  rw [latRef, h0]; simp

/-- **A state made at the time `τ`**: a product of exponentials of the fields, all of the time `τ`, on the state of lowest energy of the time `τ`. No
evolution enters. -/
def latMade (n : ℕ) (τ : ℝ) : List (ℕ × Test L) → HN (n + 1)
  | [] => latRef T g θ n τ
  | a :: u => phaseU (smear L (A τ) n a.1 a.2) (latMade n τ u)

theorem norm_latMade (n : ℕ) (τ : ℝ) (u : List (ℕ × Test L)) : ‖latMade T g θ A n τ u‖ = 1 := by
  induction u with
  | nil => exact norm_latRef T g θ n τ
  | cons a u ih => rw [latMade, LinearIsometryEquiv.norm_map, ih]

/-- The insertions of the time `τ`. -/
def atTime (τ : ℝ) (u : List (ℕ × Test L)) : List (Insertion L) := u.map fun a => (τ, a.1, a.2)

variable {g θ A} in
theorem latMade_eq {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V) (n : ℕ) (τ : ℝ) (u : List (ℕ × Test L)) :
    latMade T g θ A n τ u = V n τ 0 (act n A (V n) (V n 0 τ (latRef T g θ n τ)) (atTime τ u)) := by
  have e : ∀ y, V n τ 0 (V n 0 τ y) = y := fun y => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (hV.2 n τ 0 τ)
    rw [hV.1] at this
    exact this
  induction u with
  | nil => exact (e _).symm
  | cons a u ih =>
    show phaseU (smear L (A τ) n a.1 a.2) (latMade T g θ A n τ u) = V n τ 0 (V n 0 τ (phaseU (smear L (A τ) n a.1 a.2) (V n τ 0 _)))
    rw [e, ih]
    rfl

end made

/-- A state of the field made at the time `τ` from the reference state `Ω τ`. -/
def made (Q : GowdyField L) (Ω : ∀ τ, Q.H τ) (τ : ℝ) : List (ℕ × Test L) → Q.H τ
  | [] => Ω τ
  | a :: u => Q.φ τ a.1 a.2 (made Q Ω τ u)

/-! ## 2. The clause on the evolution -/

section clause

variable {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (r : ℕ → ℕ)

/-- **The evolution of the field is the limit of the lattice evolutions, between states made at each time by themselves.**
* `reference`: at the time `0` the reference state is that of the field;
* `cyclic`: at every time the fields of that time make a dense set of states from the reference state of that time;
* `matrix`: the matrix elements of `U τ σ` between the states made at `σ` and those made at `τ` are the limits of those of `V τ σ`;
* `mixed`: the same between the products of insertions at any times, carried from `0` to `τ`, and the states made at `τ`. -/
structure EvolutionClause (θ : ℕ → ℝ → ℝ) (Q : GowdyField L) (Ω : ∀ τ, Q.H τ) : Prop where
  phase_zero : ∀ n, θ n 0 = 0
  reference : Ω 0 = Q.vacuum
  cyclic : ∀ τ, Dense (Submodule.span ℂ (range (made Q Ω τ)) : Set (Q.H τ))
  matrix : ∀ (τ σ : ℝ) (u u' : List (ℕ × Test L)), Tendsto (fun n => ⟪latMade T g θ A (r n) τ u,
    V (r n) τ σ (latMade T g θ A (r n) σ u')⟫_ℂ) atTop (𝓝 ⟪made Q Ω τ u, Q.U τ σ (made Q Ω σ u')⟫_ℂ)
  mixed : ∀ (τ : ℝ) (u : List (ℕ × Test L)) (w : List (Insertion L)), Tendsto (fun n => ⟪latMade T g θ A (r n) τ u,
    V (r n) τ 0 (latState T L g (r n) A (V (r n)) w)⟫_ℂ) atTop (𝓝 ⟪made Q Ω τ u, Q.U τ 0 (Q.state w)⟫_ℂ)

variable {T g A V r}

/-- **The clause determines the evolution.** Two fields that satisfy it for the same lattices are the same up to one unitary operator `S τ` for each time,
which carries the reference states, the fields and the evolution of the first to those of the second. -/
theorem evolution_determined {θ : ℕ → ℝ → ℝ} {Q Q' : GowdyField L} {Ω : ∀ τ, Q.H τ} {Ω' : ∀ τ, Q'.H τ}
    (hU : ∀ τ x, Q.U τ τ x = x) (hU' : ∀ τ x, Q'.U τ τ x = x) (h : EvolutionClause T g A V r θ Q Ω)
    (h' : EvolutionClause T g A V r θ Q' Ω') : ∃ S : ∀ τ, Q.H τ ≃ₗᵢ[ℂ] Q'.H τ, (∀ τ, S τ (Ω τ) = Ω' τ) ∧
      (∀ τ v k x, S τ (Q.φ τ v k x) = Q'.φ τ v k (S τ x)) ∧ ∀ τ σ x, S τ (Q.U τ σ x) = Q'.U τ σ (S σ x) := by
  have key : ∀ τ, ∃ S : Q.H τ ≃ₗᵢ[ℂ] Q'.H τ, ∀ u, S (made Q Ω τ u) = made Q' Ω' τ u := fun τ =>
    exists_unitary (h.cyclic τ) (h'.cyclic τ) fun u u' => by
      have a := h.matrix τ τ u u'
      have b := h'.matrix τ τ u u'
      rw [hU] at a
      rw [hU'] at b
      exact tendsto_nhds_unique b a
  choose S hS using key
  refine ⟨S, fun τ => hS τ [], fun τ v k x => ?_, fun τ σ x => ?_⟩
  · have e : (Q.φ τ v k).trans (S τ) = (S τ).trans (Q'.φ τ v k) := ext_dense (h.cyclic τ) fun u => by
      show S τ (Q.φ τ v k (made Q Ω τ u)) = Q'.φ τ v k (S τ (made Q Ω τ u))
      rw [hS]
      exact hS τ ((v, k) :: u)
    exact congrArg (fun R : Q.H τ ≃ₗᵢ[ℂ] Q'.H τ => R x) e
  · have e : (Q.U τ σ).trans (S τ) = (S σ).trans (Q'.U τ σ) := ext_dense (h.cyclic σ) fun u => by
      show S τ (Q.U τ σ (made Q Ω σ u)) = Q'.U τ σ (S σ (made Q Ω σ u))
      refine eq_of_inner (h'.cyclic τ) fun u' => ?_
      rw [hS, ← hS τ u', LinearIsometryEquiv.inner_map_map, hS τ u']
      exact tendsto_nhds_unique (h.matrix τ σ u' u) (h'.matrix τ σ u' u)
    exact congrArg (fun R : Q.H σ ≃ₗᵢ[ℂ] Q'.H τ => R x) e

/-! ## 3. The frozen field -/

/-- The field with the same `W`, one space and `U = 1` (the example of the check of `RootII`). -/
def frozen (Q : GowdyField L) : GowdyField L where
  H _ := Q.H 0
  normed _ := Q.normed 0
  inner _ := Q.inner 0
  complete _ := Q.complete 0
  vacuum := Q.vacuum
  φ := Q.W
  U _ _ := LinearIsometryEquiv.refl ℂ (Q.H 0)
  R := Q.R

/-- **A field whose evolution and reference state stand still fails the clause** as soon as, along the lattices, the overlap of the state of lowest energy of
some time `τ` with the evolved one of the time `0` does not tend to modulus one. -/
theorem frozen_reference_fails {θ : ℕ → ℝ → ℝ} {Q : GowdyField L} {τ : ℝ}
    (hne : ¬ Tendsto (fun n => ‖⟪vac T (r n + 1) (eps_nonneg g (r n) τ), V (r n) τ 0 (vac T (r n + 1) (eps_nonneg g (r n) 0))⟫_ℂ‖) atTop (𝓝 1))
    (hV : Laws V) : ¬ EvolutionClause T g A V r θ (frozen Q) fun _ => Q.vacuum := fun h => by
  have h1 : ‖Q.vacuum‖ = 1 := by
    have a := (h.matrix 0 0 [] []).norm
    have b : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖⟪Q.vacuum, Q.vacuum⟫_ℂ‖) := by
      refine a.congr fun n => ?_
      rw [hV.1]
      show ‖⟪latRef T g θ (r n) 0, latRef T g θ (r n) 0⟫_ℂ‖ = 1
      rw [norm_inner_self, norm_latRef, one_mul]
    have c := tendsto_nhds_unique b tendsto_const_nhds
    rw [norm_inner_self] at c
    nlinarith [norm_nonneg Q.vacuum]
  have h2 := (h.matrix τ 0 [] []).norm
  have h3 : ‖⟪made (frozen Q) (fun _ => Q.vacuum) τ [], (frozen Q).U τ 0 (made (frozen Q) (fun _ => Q.vacuum) 0 [])⟫_ℂ‖ = 1 := by
    show ‖⟪Q.vacuum, Q.vacuum⟫_ℂ‖ = 1
    rw [norm_inner_self, h1, one_mul]
  rw [h3] at h2
  refine hne (h2.congr fun n => ?_)
  show ‖⟪latRef T g θ (r n) τ, V (r n) τ 0 (latRef T g θ (r n) 0)⟫_ℂ‖ = _
  rw [latRef, latRef, map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, norm_phase, norm_phase, one_mul, one_mul]

end clause

theorem dense_map {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {s : ι → E} {t : ι → F} (hs : Dense (Submodule.span ℂ (range s) : Set E)) (S : E ≃ₗᵢ[ℂ] F) (h : ∀ i, t i = S (s i)) :
    Dense (Submodule.span ℂ (range t) : Set F) := by
  refine (S.surjective.denseRange.dense_image S.continuous hs).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx : x ∈ Submodule.span ℂ (range s) := hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, h i⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ a b => rw [map_add]; exact Submodule.add_mem _ (a (by assumption)) (b (by assumption))
  | smul c y _ a => rw [map_smul]; exact Submodule.smul_mem _ c (a (by assumption))

theorem frozen_state (Q : GowdyField L) (w : List (Insertion L)) : (frozen Q).state w = Q.state w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (Q.W a.1 a.2.1 a.2.2) ih

/-- **`U = 1` is a choice of coordinates.** With the reference state of every time carried to the time `0`, the frozen field satisfies the clause
whenever the field does. So the content of the clause is not that `U` differs from `1` on some model, but the overlaps of the states made at
different times. -/
theorem frozen_moved {κ : Type*} {T : WaveSystem κ} {g : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} {θ : ℕ → ℝ → ℝ} {Q : GowdyField L} {Ω : ∀ τ, Q.H τ} (hQ : Q.Clauses)
    (h : EvolutionClause T g A V r θ Q Ω) : EvolutionClause T g A V r θ (frozen Q) fun τ => Q.U 0 τ (Ω τ) := by
  have e1 : ∀ τ x, Q.U τ 0 (Q.U 0 τ x) = x := fun τ x => by rw [hQ.evolution_comp, hQ.evolution_refl]
  have e2 : ∀ τ x, Q.U 0 τ (Q.U τ 0 x) = x := fun τ x => by rw [hQ.evolution_comp, hQ.evolution_refl]
  have hm : ∀ τ u, made (frozen Q) (fun τ => Q.U 0 τ (Ω τ)) τ u = Q.U 0 τ (made Q Ω τ u) := fun τ u => by
    induction u with
    | nil => rfl
    | cons a u ih =>
      show Q.W τ a.1 a.2 (made (frozen Q) (fun τ => Q.U 0 τ (Ω τ)) τ u) = Q.U 0 τ (Q.φ τ a.1 a.2 (made Q Ω τ u))
      rw [ih, GowdyField.W_apply, e1]
  refine ⟨h.phase_zero, (hQ.evolution_refl 0 _).trans h.reference, fun τ => dense_map (h.cyclic τ) (Q.U 0 τ) (hm τ),
    fun τ σ u u' => ?_, fun τ u w => ?_⟩
  · have : ⟪made (frozen Q) (fun τ => Q.U 0 τ (Ω τ)) τ u, (frozen Q).U τ σ (made (frozen Q) (fun τ => Q.U 0 τ (Ω τ)) σ u')⟫_ℂ =
        ⟪made Q Ω τ u, Q.U τ σ (made Q Ω σ u')⟫_ℂ := by
      show ⟪made (frozen Q) (fun τ => Q.U 0 τ (Ω τ)) τ u, made (frozen Q) (fun τ => Q.U 0 τ (Ω τ)) σ u'⟫_ℂ = _
      rw [hm, hm, ← hQ.evolution_comp σ τ 0]
      exact (Q.U 0 τ).inner_map_map _ _
    rw [this]
    exact h.matrix τ σ u u'
  · have : ⟪made (frozen Q) (fun τ => Q.U 0 τ (Ω τ)) τ u, (frozen Q).U τ 0 ((frozen Q).state w)⟫_ℂ =
        ⟪made Q Ω τ u, Q.U τ 0 (Q.state w)⟫_ℂ := by
      show ⟪made (frozen Q) (fun τ => Q.U 0 τ (Ω τ)) τ u, (frozen Q).state w⟫_ℂ = _
      rw [hm, frozen_state]
      conv_lhs => rw [← e2 τ (Q.state w)]
      exact (Q.U 0 τ).inner_map_map _ _
    rw [this]
    exact h.mixed τ u w

/-! ## 4. The renormalisation -/

/-- **A renormalisation that may grow with the number of points.** At a fixed `ħ` the coupling factor `Z ħ n`, the factor `ζ ħ n v` and the constant
`c ħ n v` of the insertions depend on `n` without restriction. They tend to `1`, `1`, `0` as `ħ → 0` at each number of points; the observables `B ħ n v`
tend to `f v` uniformly in `n`. -/
structure Renormalised' (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (f : ℕ → Obs) : Prop where
  Z_pos : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n
  Z_classical : ∀ n, Tendsto (fun ħ => Z ħ n) (𝓝[>] 0) (𝓝 1)
  A_classical : ∃ (ζ c : ℝ → ℕ → ℕ → ℝ) (B : ℝ → ℕ → ℕ → Obs), (∀ ħ, 0 < ħ → ∀ n v, 0 < ζ ħ n v) ∧
    (∀ n v, Tendsto (fun ħ => ζ ħ n v) (𝓝[>] 0) (𝓝 1)) ∧ (∀ n v, Tendsto (fun ħ => c ħ n v) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ ħ, 0 < ħ → ∀ n v z, (A ħ n v).1 z = ζ ħ n v * (B ħ n v).1 z + c ħ n v) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ∀ n v (z : ℍ), |(B ħ n v).1 z - (f v).1 z| < ε

/-- The old condition gives the new one, with `ζ = 1`, `c = 0`. -/
theorem _root_.RH.GravityLaw.Root.Renormalised.weaken {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {f : ℕ → Obs} (h : Renormalised Z A f) :
    Renormalised' Z A f where
  Z_pos := h.Z_pos
  Z_classical n := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, h1, h2⟩ := h.Z_classical ε hε
    filter_upwards [Ioo_mem_nhdsGT h1] with ħ hħ
    rw [Real.dist_eq]
    exact h2 ħ hħ.1 hħ.2 n
  A_classical := ⟨fun _ _ _ => 1, fun _ _ _ => 0, A, fun _ _ _ _ => one_pos, fun _ _ => tendsto_const_nhds,
    fun _ _ => tendsto_const_nhds, fun _ _ _ _ _ => by rw [one_mul, add_zero], h.A_classical⟩

/-- An observable times a number. -/
def scaleObs (c : ℝ) (f : Obs) : Obs := ⟨c • f.1, fun g z => by
  show c * f.1 (g • z) = c * f.1 z
  rw [f.2]⟩

theorem scaleObs_apply (c : ℝ) (f : Obs) (z : ℍ) : (scaleObs c f).1 z = c * f.1 z := rfl

/-- **The factor `(n + 1)^{aħ}`, that of the free analogue in the check of `RootII`, is allowed.** -/
theorem growing_renormalised' (a : ℝ) (f : ℕ → Obs) :
    Renormalised' (fun _ _ => 1) (fun ħ n v => scaleObs (((n : ℝ) + 1) ^ (a * ħ)) (f v)) f where
  Z_pos _ _ _ := one_pos
  Z_classical _ := tendsto_const_nhds
  A_classical := by
    refine ⟨fun ħ n _ => ((n : ℝ) + 1) ^ (a * ħ), fun _ _ _ => 0, fun _ _ => f, fun ħ _ n _ => by positivity, fun n _ => ?_,
      fun _ _ => tendsto_const_nhds, fun ħ _ n v z => by rw [scaleObs_apply, add_zero], fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by
        rwa [sub_self, abs_zero]⟩⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : Continuous fun ħ : ℝ => ((n : ℝ) + 1) ^ (a * ħ) :=
      Real.continuous_const_rpow hn.ne' |>.comp (continuous_const.mul continuous_id)
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h2

/-- **It is not allowed by the old condition**, for `a > 0` and an observable that is not zero. -/
theorem growing_not_renormalised {a : ℝ} (ha : 0 < a) {f : ℕ → Obs} {v : ℕ} {z : ℍ} (hz : (f v).1 z ≠ 0) :
    ¬ Renormalised (fun _ _ => 1) (fun ħ n v => scaleObs (((n : ℝ) + 1) ^ (a * ħ)) (f v)) f := fun h => by
  obtain ⟨δ, h1, h2⟩ := h.A_classical 1 one_pos
  have h3 := h2 (δ / 2) (half_pos h1) (half_lt_self h1)
  have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (a * (δ / 2))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hp : 0 < |(f v).1 z| := abs_pos.2 hz
  obtain ⟨n, hn⟩ := (h4.eventually_ge_atTop (1 / |(f v).1 z| + 1)).exists
  have h5 := h3 n v z
  rw [scaleObs_apply, show ((n : ℝ) + 1) ^ (a * (δ / 2)) * (f v).1 z - (f v).1 z = (((n : ℝ) + 1) ^ (a * (δ / 2)) - 1) * (f v).1 z by ring,
    abs_mul] at h5
  have h6 : 1 / |(f v).1 z| ≤ |((n : ℝ) + 1) ^ (a * (δ / 2)) - 1| := le_trans (by linarith) (le_abs_self _)
  have h7 := mul_le_mul_of_nonneg_right h6 hp.le
  rw [one_div, inv_mul_cancel₀ hp.ne'] at h7
  linarith

/-- **The finite theories hold with the new condition**: it still has `Z > 0`, which is all that `exists_gowdyFlow`, `gowdyFlow_unique` and
`flow_decouples` use. -/
theorem Renormalised'.exists_flow {κ : Type*} (T : WaveSystem κ) {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {f : ℕ → Obs} (h : Renormalised' Z A f)
    (hL : 0 < L) : ∃ V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1), ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n) := by
  classical
  have key : ∀ ħ n, ∃ V, 0 < ħ → IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨V, hV⟩ := exists_gowdyFlow T n (mul_pos hħ (h.Z_pos ħ hħ n)) hL
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  exact ⟨V, fun ħ hħ n => hV ħ n hħ⟩

/-! ## 5. The decoupling -/

section decoupling

variable {κ : Type*} (T : WaveSystem κ) (L)

/-- The rate of the free evolution of `n + 1` points, `ħ Z (n + 1)/2L`. -/
def freeRate (Z : ℝ → ℕ → ℝ) (ħ : ℝ) (n : ℕ) : ℝ := ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)

variable {L}

/-- **The insertion at the time `τ + s` when the points are independent billiards from the time `τ` on**: evolve from `0` to `τ`, let `n + 1`
independent billiards run for the time `s`, multiply by `e^{iΦ}`, and back. -/
def latFree (n : ℕ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ρ τ s : ℝ) (v : ℕ) (h : Test L) (x : HN (n + 1)) :
    HN (n + 1) :=
  V 0 τ ((freeFlow T n ρ s).symm (phaseU (smear L (A (τ + s)) n v h) (freeFlow T n ρ s (V τ 0 x))))

/-- **The field of the limit becomes a field of independent billiards at the singularity.** For all states made by insertions, every field and every
`η > 0` there is a time `T0` such that for `τ ≥ T0` and all `s ≥ 0` the matrix element of the field at the time `τ + s` is within `η` of that of the
lattice fields that run from `τ` to `τ + s` with no coupling of the points, for all large numbers of points. -/
def Decouples (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (r : ℕ → ℕ) (ρ : ℕ → ℝ)
    (Q : GowdyField L) : Prop :=
  ∀ (w w' : List (Insertion L)) (v : ℕ) (h : Test L) (η : ℝ), 0 < η → ∃ T0 : ℝ, ∀ τ s : ℝ, T0 ≤ τ → 0 ≤ s → ∀ᶠ n in atTop,
    ‖⟪latState T L g (r n) A (V (r n)) w, latFree T (r n) A (V (r n)) (ρ (r n)) τ s v h (latState T L g (r n) A (V (r n)) w')⟫_ℂ -
      ⟪Q.state w, Q.W (τ + s) v h (Q.state w')⟫_ℂ‖ ≤ η

end decoupling

/-! ## 6. The statements -/

section statements

/-- **The quantised Gowdy wave map exists**, with the clauses of `Root.GowdyExistence`, the clause on the evolution and the decoupling, and the
condition `Ren` on the renormalisation. -/
def GowdyExistenceWith (Ren : (ℝ → ℕ → ℝ) → (ℝ → ℕ → ℕ → Obs) → (ℕ → Obs) → Prop) {κ : Type*} (T : WaveSystem κ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
    Separating f ∧ Ren Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).Clauses ∧
          (∃ (θ : ℕ → ℝ → ℝ) (Ω : ∀ τ, (Q ħ).H τ), EvolutionClause T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) θ (Q ħ) Ω) ∧
          Decouples T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) (freeRate L Z ħ) (Q ħ)) ∧
        ClassicalLimit L f Q

/-- **`RootII` with the evolution tied to the lattices and with the decoupling of the limit.** -/
def RootII' : Prop := ∀ T : WaveSystem ℕ, CircleExistence T ∧ GowdyExistenceWith Renormalised T

/-- **The same with a renormalisation that may grow with the number of points.** -/
def RootIIRen : Prop := ∀ T : WaveSystem ℕ, CircleExistence T ∧ GowdyExistenceWith Renormalised' T

variable {κ : Type*} {T : WaveSystem κ}

theorem GowdyExistenceWith.gowdy (H : GowdyExistenceWith Renormalised T) : GowdyExistence T := fun L hL => by
  obtain ⟨f, Z, A, V, h1, h2, h3, h4⟩ := H L hL
  refine ⟨f, Z, A, V, h1, h2, h3, fun p hp => ?_⟩
  obtain ⟨Q, h5, h6⟩ := h4 p hp
  refine ⟨Q, fun ħ hħ => ?_, h6⟩
  obtain ⟨q, a, b, c, -⟩ := h5 ħ hħ
  exact ⟨q, a, b, c⟩

theorem GowdyExistenceWith.mono {R R' : (ℝ → ℕ → ℝ) → (ℝ → ℕ → ℕ → Obs) → (ℕ → Obs) → Prop} (h : ∀ Z A f, R Z A f → R' Z A f)
    (H : GowdyExistenceWith R T) : GowdyExistenceWith R' T := fun L hL => by
  obtain ⟨f, Z, A, V, h1, h2, h3⟩ := H L hL
  exact ⟨f, Z, A, V, h1, h _ _ _ h2, h3⟩

/-- **The repaired statement gives the old one.** -/
theorem RootII'.rootII (H : RootII') : RootII := fun T => ⟨(H T).1, (H T).2.gowdy⟩

/-- **It gives the statement with the weaker condition on the renormalisation.** -/
theorem RootII'.ren (H : RootII') : RootIIRen := fun T => ⟨(H T).1, (H T).2.mono fun _ _ _ h => h.weaken⟩

end statements

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.evolution_determined
#print axioms RH.GravityLaw.RootIILimit.frozen_reference_fails
#print axioms RH.GravityLaw.RootIILimit.frozen_moved
#print axioms RH.GravityLaw.RootIILimit.growing_renormalised'
#print axioms RH.GravityLaw.RootIILimit.growing_not_renormalised
#print axioms RH.GravityLaw.RootIILimit.Renormalised'.exists_flow
#print axioms RH.GravityLaw.RootIILimit.RootII'.rootII
#print axioms RH.GravityLaw.RootIILimit.RootII'.ren
