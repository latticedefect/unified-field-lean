import Vendor.Whole.Dec24.GravityLaw.Root.Circle
import Vendor.Whole.Dec24.GravityLaw.Root.LatticeFlow
import Vendor.Whole.Dec24.GravityLaw.Gowdy

/-!
# The statement of the quantum theory of the Gowdy metric

`RootII`, in the style of `YangMills.JointExistence` (`Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean`): one choice of couplings and
insertions, and for every sequence of lattices a further subsequence along which all correlations converge to those of one theory
with the listed properties. It has two parts.

* `CircleExistence T`: the circle of tables with a Hamiltonian that does not depend on the time. The limit has the clauses of
  `RH.GravityLaw.ManyPoints.ContinuumExistence` and a Hilbert space with a strongly continuous one-parameter unitary group whose matrix
  elements are the correlations in real time.
* `GowdyExistence T`: the circle of tables with the Hamiltonian of the Gowdy wave map, which depends on the time, with couplings
  `g² = ħ Z e^τ` and insertions `A`, where `Z → 1` and `A → f` as `ħ → 0` uniformly in the number of points. For every `ħ > 0` the
  limit is one field `Q ħ` with a Hilbert space at every time, a unitary evolution between them that is the limit of the lattice
  evolutions, the light cones of the Gowdy metric, and the decoupling of the arcs of the circle at late times; and as `ħ → 0` its
  classical limit is every Gowdy metric that solves Einstein's vacuum equations, `P`, `Q` and `λ` periodic on the circle, during every
  interval of times in which its points stay in one copy of the table.

The metric is `gowdy P Q λ`; the quantum fields are those of `P` and `Q`, and `λ` is fixed by them through the two equations for `λ`,
whose consequence for a periodic `λ` is the momentum constraint `total_flux_zero`.

`RootII` is a proposition, not a theorem. What it asks of the finite theories holds: `exists_gowdyFlow` gives the evolutions `V` for every
renormalisation, and `flow_decouples` says that each of them becomes the evolution of independent billiards at late times. What
follows from it: `CircleExistence.continuum` (`ContinuumExistence`), `RootII.gowdy`: the clauses of each `Q ħ`, and at a fixed time the
exponentials of one field add. `IsLimit.evolution`: the matrix elements of the lattice evolutions between states at two times converge
to those of `U`. `Clauses.commute_late`: by the light cones, fields with supports at a positive distance commute at late times.
`ClassicalLimit.of_fieldEquations`: the classical limits include the solutions of the field equations with a periodic `λ`;
`wavy_vacuum_in_table`: a vacuum metric that depends on `θ` meets all the hypotheses.

On the proof path: it is the target for all the points of the circle at once.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open RH.GravityLaw.Gowdy (IsGowdySolution pt late base gowdy gowdy_isVacuum_iff wavyP mode)

open scoped Topology InnerProductSpace

/-! ## 1. The statement -/

/-- **The quantum theory of the circle of tables, with its Hilbert space and its unitary evolution.** On every circle there are
couplings and insertions such that along every sequence of lattices a further subsequence of the correlations converges to a kernel `K`
with the clauses of `ContinuumExistence`, and there is a Hilbert space with a cyclic vacuum, a Euclidean evolution and a strongly
continuous one-parameter unitary group in real time whose correlations are `K`. -/
def CircleExistence {κ : Type*} (T : WaveSystem κ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (g : ℕ → ℝ) (A : ℕ → ℕ → Obs), (∀ n, 0 < g n) ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ K, Converges L T g A (p ∘ q) K ∧ KernelAxioms L K ∧ RemainingClauses L K ∧
      ∃ M : CircleTheory L, M.Reconstructs K ∧ M.Cyclic

/-- **The quantised Gowdy wave map exists.** On every circle there are observables `f v` that distinguish the points of the table, a
renormalisation `Z` of the coupling and insertions `A` that tend to `1` and to `f` as `ħ → 0` uniformly in the number of points, and
unitary evolutions `V` of the lattice theories that solve the Schrödinger equation of the Hamiltonian of the Gowdy wave map, with the
coupling `g² = ħ Z e^τ` and the lapse `e^(−τ)`, such that along every sequence of lattices, for every `ħ > 0`, a further subsequence of
the correlations of all products of fields at all times, with `V` between them, converges to those of one field `Q ħ` with
`GowdyField.Clauses`: Hilbert spaces, a unitary evolution between them, the light cones of the Gowdy metric and the decoupling of the
arcs of the circle at late times; and the classical limit of the family `Q` is every vacuum Gowdy metric while its points stay in one
copy of the table. -/
def GowdyExistence {κ : Type*} (T : WaveSystem κ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
    Separating f ∧ Renormalised Z A f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimit T (gRen Z ħ) (fun _ => A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).Clauses) ∧
        ClassicalLimit L f Q

/-- **The quantum theory of the Gowdy metric**, for every Hilbert basis of Hecke waves of the table: the circle of tables with a
Hamiltonian that does not depend on the time exists, and the quantised Gowdy wave map exists, with its Hilbert space, its unitary
evolution, its decoupling at the singularity, and as its classical limit the solutions of Einstein's vacuum equations of Gowdy form. -/
def RootII : Prop := ∀ T : WaveSystem ℕ, CircleExistence T ∧ GowdyExistence T

/-! ## 2. What the clauses give -/

/-- The first part contains the continuum theory of `RH.GravityLaw.ManyPoints`. -/
theorem CircleExistence.continuum {κ : Type*} {T : WaveSystem κ} (H : CircleExistence T) : ContinuumExistence T := fun L hL => by
  obtain ⟨g, A, h0, h1⟩ := H L hL
  refine ⟨g, A, h0, fun p hp => ?_⟩
  obtain ⟨q, hq, K, a, b, c, -⟩ := h1 p hp
  exact ⟨q, hq, K, a, b, c⟩

namespace GowdyField

variable {L : ℝ} {Q : GowdyField L}

/-- Two vectors with the same products with all states are equal. -/
theorem Clauses.eq_of_inner (hQ : Q.Clauses) {x y : Q.H 0} (h : ∀ w, ⟪Q.state w, x⟫_ℂ = ⟪Q.state w, y⟫_ℂ) : x = y := by
  have e : innerSL ℂ x = innerSL ℂ y := ContinuousLinearMap.ext_on hQ.cyclic (by
    rintro _ ⟨w, rfl⟩
    rw [innerSL_apply_apply, innerSL_apply_apply, ← inner_conj_symm, h w, inner_conj_symm])
  exact ext_inner_right ℂ fun v => by rw [← innerSL_apply_apply, e, innerSL_apply_apply]

/-- Two unitary operators that agree on all states are equal. -/
theorem Clauses.eq_of_state (hQ : Q.Clauses) {S S' : Q.H 0 ≃ₗᵢ[ℂ] Q.H 0} (h : ∀ w, S (Q.state w) = S' (Q.state w)) : S = S' := by
  have e := ContinuousLinearMap.ext_on (f := S.toContinuousLinearEquiv.toContinuousLinearMap)
    (g := S'.toContinuousLinearEquiv.toContinuousLinearMap) hQ.cyclic (by rintro _ ⟨w, rfl⟩; exact h w)
  exact LinearIsometryEquiv.ext fun x => congrArg (fun R : Q.H 0 →L[ℂ] Q.H 0 => R x) e

/-- **At one time the exponentials of one field add**, `e^{iΦ(h)} e^{iΦ(k)} = e^{iΦ(h + k)}`, because they do at every number of points. -/
theorem weyl_add {κ : Type*} {T : WaveSystem κ} {g c : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} (hV : ∀ n, IsLatticeFlow T L g c n (V n))
    (hlim : Q.IsLimit T g A V r) (hQ : Q.Clauses) (τ : ℝ) (v : ℕ) (h k : Test L) :
    Q.W τ v h * Q.W τ v k = Q.W τ v (h + k) := by
  refine hQ.eq_of_state fun w' => hQ.eq_of_inner fun w => ?_
  refine tendsto_nhds_unique (hlim w ((τ, v, h) :: (τ, v, k) :: w')) ((hlim w ((τ, v, h + k) :: w')).congr fun n => ?_)
  congr 1
  have e : ∀ x, V (r n) τ 0 (V (r n) 0 τ x) = x := fun x => by
    have := congrArg (fun S : HN (r n + 1) ≃ₗᵢ[ℂ] HN (r n + 1) => S x) ((hV (r n)).comp τ 0 τ)
    rw [(hV (r n)).refl] at this
    exact this
  show V (r n) 0 τ (phaseOp (smear L (A τ) (r n) v (h + k)) _) =
    V (r n) 0 τ (phaseOp (smear L (A τ) (r n) v h) (V (r n) τ 0 (V (r n) 0 τ (phaseOp (smear L (A τ) (r n) v k) _))))
  rw [e, phaseOp_add, smear_add]

/-- **The evolution of the limit is the limit of the lattice evolutions**: carry two products of insertions to the times `τ` and `σ`; the
matrix elements of `V τ σ` between them converge to those of `U τ σ`. -/
theorem IsLimit.evolution {κ : Type*} {T : WaveSystem κ} {g c : ℕ → ℝ → ℝ} {A : ℝ → ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {r : ℕ → ℕ} (hV : ∀ n, IsLatticeFlow T L g c n (V n))
    (hlim : Q.IsLimit T g A V r) (hQ : Q.Clauses) (w w' : List (Insertion L)) (τ σ : ℝ) :
    Tendsto (fun n => ⟪V (r n) τ 0 (latState T L g (r n) A (V (r n)) w), V (r n) τ σ (V (r n) σ 0 (latState T L g (r n) A (V (r n)) w'))⟫_ℂ)
      atTop (𝓝 ⟪Q.U τ 0 (Q.state w), Q.U τ σ (Q.U σ 0 (Q.state w'))⟫_ℂ) := by
  rw [hQ.evolution_comp, LinearIsometryEquiv.inner_map_map]
  refine (hlim w w').congr fun n => ?_
  have e : ∀ x, V (r n) τ σ (V (r n) σ 0 x) = V (r n) τ 0 x := fun x =>
    congrArg (fun S : HN (r n + 1) ≃ₗᵢ[ℂ] HN (r n + 1) => S x) ((hV (r n)).comp 0 σ τ)
  rw [e, LinearIsometryEquiv.inner_map_map]

/-- After the time `T0` no light cone reaches farther along the circle than `e^(−T0)`. -/
theorem cone_lt {T0 τ σ : ℝ} (hτ : T0 ≤ τ) (hσ : T0 ≤ σ) : cone τ σ < Real.exp (-T0) := by
  have h1 := Real.exp_pos (-τ)
  have h2 := Real.exp_pos (-σ)
  have h3 : Real.exp (-τ) ≤ Real.exp (-T0) := Real.exp_le_exp.2 (neg_le_neg hτ)
  have h4 : Real.exp (-σ) ≤ Real.exp (-T0) := Real.exp_le_exp.2 (neg_le_neg hσ)
  rw [cone, abs_lt]
  constructor <;> linarith

/-- **Fields apart commute at late times.** Fields whose supports are at least `e^(−T0)` apart commute at all times after `T0`; and
`e^(−T0) → 0` as `T0 → ∞`, so any two fields with supports at a positive distance commute at all late times. -/
theorem Clauses.commute_late (hQ : Q.Clauses) (v u : ℕ) (h k : Test L) :
    (∀ T0 : ℝ, Apart h k (Real.exp (-T0)) → ∀ τ σ, T0 ≤ τ → T0 ≤ σ → Commute (Q.W τ v h) (Q.W σ u k)) ∧
    ∀ d : ℝ, 0 < d → Apart h k d → ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → Commute (Q.W τ v h) (Q.W σ u k) := by
  have key : ∀ T0 : ℝ, Apart h k (Real.exp (-T0)) → ∀ τ σ, T0 ≤ τ → T0 ≤ σ → Commute (Q.W τ v h) (Q.W σ u k) :=
    fun T0 hA τ σ hτ hσ => hQ.causal v u h k τ σ fun x y hx hy => (cone_lt hτ hσ).trans (hA x y hx hy)
  refine ⟨key, fun d hd hA => ⟨-Real.log d, key _ ?_⟩⟩
  rwa [neg_neg, Real.exp_log hd]

end GowdyField

/-- **The field equations with a periodic `λ` are the classical limit.** For `P`, `P'` that solve the Gowdy field equations with period `L`
and a `C²` function `λ`, `L`-periodic in `θ`, that solves the two equations for `λ`, the family `Q` has states that follow the solution
while its points stay in one copy of the table: the metric `gowdy P P' λ` is vacuum (`gowdy_isVacuum_iff`). -/
theorem ClassicalLimit.of_fieldEquations {L : ℝ} {f : ℕ → Obs} {Q : ℝ → GowdyField L} (H : ClassicalLimit L f Q)
    {P P' lam : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ} (hG : IsGowdySolution P P' T0 L) (smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r)
    (perL : ∀ t x, T0 < t → lam (pt t (x + L)) = lam (pt t x)) (hlam : Gowdy.LambdaEquations P P' lam (late T0)) (h0 : T0 < τ₀)
    (hW : ∃ g : W, ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt P P' (pt τ θ) ∈ tile) :
    ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I))) := by
  have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hV := (gowdy_isVacuum_iff (Gowdy.isOpen_late T0) (fun r hr => (hG.smP r hr).of_le l23)
    (fun r hr => (hG.smQ r hr).of_le l23) smL).2 ⟨hG.eqs, hlam⟩
  exact H P P' lam T0 τ₀ τ₁ hG.smP hG.smQ smL hG.perP hG.perQ perL hV h0 hW

/-- **The momentum constraint.** For a vacuum Gowdy metric with `λ` periodic in `θ` the total flux `∮ 2(P_θ P_τ + e^{2P} Q_θ Q_τ) dθ`
vanishes at every time: it is `∮ ∂_θ λ dθ`. So only the solutions of the field equations with zero total flux are the classical limits
that `ClassicalLimit` speaks of. -/
theorem total_flux_zero {P P' lam : Coord 2 → ℝ} {T0 L : ℝ} (smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r)
    (perL : ∀ t x, T0 < t → lam (pt t (x + L)) = lam (pt t x)) (hlam : Gowdy.LambdaEquations P P' lam (late T0)) {τ : ℝ}
    (hτ : T0 < τ) : ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (pt τ θ) = 0 := by
  have mem : ∀ θ, pt τ θ ∈ late T0 := fun θ => hτ
  have hd : ∀ θ, HasDerivAt (fun y => lam (pt τ y)) (coordPartial 1 lam (pt τ θ)) θ := fun θ =>
    Gowdy.hasDerivAt_theta ((smL _ (mem θ)).differentiableAt (by norm_num))
  have hpt : ContDiff ℝ 2 fun y : ℝ => pt τ y := by
    have e : (fun y : ℝ => pt τ y) = fun y => ![τ, y] := rfl
    rw [e]
    exact contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop
  have hg : ContDiff ℝ 2 fun y => lam (pt τ y) :=
    contDiff_iff_contDiffAt.2 fun y => (smL _ (mem y)).comp y hpt.contDiffAt
  have hc : Continuous fun θ => coordPartial 1 lam (pt τ θ) := by
    have e : (fun θ => coordPartial 1 lam (pt τ θ)) = deriv fun y => lam (pt τ y) := funext fun θ => (hd θ).deriv.symm
    rw [e]
    exact hg.continuous_deriv (by norm_num)
  have e1 : ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (pt τ θ) = ∫ θ in (0 : ℝ)..L, coordPartial 1 lam (pt τ θ) :=
    intervalIntegral.integral_congr fun θ _ => ((hlam _ (mem θ)).2).symm
  rw [e1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hc.intervalIntegrable _ _)]
  have := perL τ 0 hτ
  rw [zero_add] at this
  rw [this, sub_self]

/-- **`ClassicalLimit` speaks of metrics that exist**: for constants `a`, `b`, `c` the Gowdy metric `gowdy a b c` solves the vacuum
equations on every `{τ > T0}`, with all the smoothness and periodicity that `ClassicalLimit` asks; its point is `b + e^(−a) i`. -/
theorem const_vacuum (a b c T0 L : ℝ) :
    (∀ r ∈ late T0, ContDiffAt ℝ 3 (fun _ : Coord 2 => a) r) ∧ (∀ r ∈ late T0, ContDiffAt ℝ 2 (fun _ : Coord 2 => c) r) ∧
    (∀ t x, T0 < t → (fun _ : Coord 2 => a) (pt t (x + L)) = (fun _ : Coord 2 => a) (pt t x)) ∧
    IsVacuum (gowdy (fun _ => a) (fun _ => b) (fun _ => c)) (base ⁻¹' late T0) := by
  have e : ∀ (d : ℝ) (i : Fin 2), coordPartial i (fun _ : Coord 2 => d) = fun _ => 0 := fun d i => by
    funext p; simp [coordPartial]
  refine ⟨fun _ _ => contDiffAt_const, fun _ _ => contDiffAt_const, fun _ _ _ => rfl,
    (gowdy_isVacuum_iff (Gowdy.isOpen_late T0) (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
      (fun _ _ => contDiffAt_const)).2 ⟨fun r _ => ?_, fun r _ => ?_⟩⟩
  · simp only [Gowdy.waveP, Gowdy.waveQ, e]
    simp
  · simp only [Gowdy.density, Gowdy.flux, e]
    simp

/-- The mode `f(τ)` is positive for `τ ≥ 0`. -/
theorem mode_pos {τ : ℝ} (hτ : 0 ≤ τ) : 0 < mode τ := by
  refine intervalIntegral.intervalIntegral_pos_of_pos ((by fun_prop : Continuous _).intervalIntegrable _ _) (fun φ => ?_)
    Real.two_pi_pos
  have h1 : |Real.exp (-τ) * Real.sin φ| ≤ 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_one₀ (Real.exp_le_one_iff.2 (neg_nonpos.2 hτ)) (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 := abs_le.1 h1
  have h3 := Real.pi_gt_three
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- **`ClassicalLimit` speaks of solutions that exist and depend on `θ`**: `P = −τ + f(τ) cos θ`, `P' = ¼` is a solution of the Gowdy field
equations with period `2π` whose point is in the table at every time after `2π`, and at each of these times it is not the same at
`θ = 0` and `θ = π`. -/
theorem exists_wavy_in_table : (∀ T0, IsGowdySolution (wavyP (-1)) (fun _ => 1 / 4) T0 (2 * Real.pi)) ∧
    (∀ τ, 2 * Real.pi < τ → ∀ θ, gowdyPt (wavyP (-1)) (fun _ => 1 / 4) (pt τ θ) ∈ tile) ∧
    ∀ τ, 2 * Real.pi < τ → gowdyPt (wavyP (-1)) (fun _ => 1 / 4) (pt τ 0) ≠ gowdyPt (wavyP (-1)) (fun _ => 1 / 4) (pt τ Real.pi) := by
  refine ⟨fun T0 => ?_, fun τ hτ θ => ?_, fun τ hτ he => ?_⟩
  · have h := Gowdy.wavy_isGowdySolution (-1) T0
    refine ⟨h.pos, h.smP, fun _ _ => contDiffAt_const, h.perP, fun _ _ _ => rfl, fun r hr => ?_⟩
    have e : ∀ (a : ℝ) (i : Fin 2), coordPartial i (fun _ : Coord 2 => a) = fun _ => 0 := fun a i => by
      funext p; simp [coordPartial]
    have h1 := h.eqs r hr
    simp only [Gowdy.waveP, Gowdy.waveQ, e] at h1 ⊢
    exact h1
  · have hm : |mode τ| ≤ 2 * Real.pi := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi) (C := 1)
        (f := fun φ => Real.cos (Real.exp (-τ) * Real.sin φ)) fun φ _ => Real.abs_cos_le_one _
      rwa [one_mul, sub_zero, abs_of_pos Real.two_pi_pos] at h
    have hP : wavyP (-1) (pt τ θ) < 0 := by
      have h1 : |mode τ * Real.cos θ| ≤ 2 * Real.pi := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hm
      show -1 * τ + mode τ * Real.cos θ < 0
      linarith [le_abs_self (mode τ * Real.cos θ)]
    have hy : 1 < Real.exp (-wavyP (-1) (pt τ θ)) := Real.one_lt_exp_iff.2 (neg_pos.2 hP)
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) < 1 / 4
      norm_num
    · show (1 / 4 : ℝ) < 1 / 2
      norm_num
    · show 1 < Complex.normSq ⟨1 / 4, Real.exp (-wavyP (-1) (pt τ θ))⟩
      rw [Complex.normSq_mk]
      nlinarith
  · have h1 := mode_pos (Real.two_pi_pos.le.trans hτ.le)
    have h2 : Real.exp (-wavyP (-1) (pt τ 0)) = Real.exp (-wavyP (-1) (pt τ Real.pi)) := congrArg UpperHalfPlane.im he
    have h3 := Real.exp_injective h2
    simp only [wavyP, Gowdy.pt_zero, Gowdy.pt_one, Real.cos_zero, Real.cos_pi] at h3
    linarith

/-- **`ClassicalLimit` speaks of vacuum metrics that depend on `θ`**: `P = −τ + f(τ) cos θ`, `P' = ¼` and `λ = wavyL (−1)` give a metric
that solves Einstein's vacuum equations on `{τ > T0}`, has the smoothness and the period `2π` that `ClassicalLimit` asks, has its
points in the table at all times after `2π`, and is not the same at `θ = 0` and `θ = π`. -/
theorem wavy_vacuum_in_table (T0 τ₀ τ₁ : ℝ) (h0 : 2 * Real.pi < τ₀) :
    (∀ r ∈ late T0, ContDiffAt ℝ 3 (wavyP (-1)) r) ∧ (∀ r ∈ late T0, ContDiffAt ℝ 3 (fun _ : Coord 2 => (1 / 4 : ℝ)) r) ∧
    (∀ r ∈ late T0, ContDiffAt ℝ 2 (Gowdy.wavyL (-1)) r) ∧
    (∀ t x, T0 < t → wavyP (-1) (pt t (x + 2 * Real.pi)) = wavyP (-1) (pt t x)) ∧
    (∀ t x, T0 < t → Gowdy.wavyL (-1) (pt t (x + 2 * Real.pi)) = Gowdy.wavyL (-1) (pt t x)) ∧
    IsVacuum (gowdy (wavyP (-1)) (fun _ => 1 / 4) (Gowdy.wavyL (-1))) (base ⁻¹' late T0) ∧
    (∃ g : W, ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt (wavyP (-1)) (fun _ => 1 / 4) (pt τ θ) ∈ tile) ∧
    ∀ τ ∈ Icc τ₀ τ₁, gowdyPt (wavyP (-1)) (fun _ => 1 / 4) (pt τ 0) ≠ gowdyPt (wavyP (-1)) (fun _ => 1 / 4) (pt τ Real.pi) := by
  obtain ⟨h1, h2, h3⟩ := exists_wavy_in_table
  have cL := Gowdy.contDiff_wavyL (-1)
  have e1 : ∀ (d : ℝ) (i : Fin 2), coordPartial i (fun _ : Coord 2 => d) = fun _ => 0 := fun d i => by
    funext p; simp [coordPartial]
  refine ⟨(h1 T0).smP, (h1 T0).smQ, fun r _ => cL.contDiffAt, (h1 T0).perP, fun t x _ => by simp [Gowdy.wavyL], ?_,
    ⟨1, fun τ hτ θ => by rw [one_smul]; exact h2 τ (h0.trans_le hτ.1) θ⟩, fun τ hτ => h3 τ (h0.trans_le hτ.1)⟩
  refine (gowdy_isVacuum_iff (Gowdy.isOpen_late T0) (fun r hr => ((h1 T0).smP r hr).of_le (by norm_num)) (fun _ _ => contDiffAt_const)
    fun r _ => cL.contDiffAt).2 ⟨(h1 T0).eqs, fun r _ => ?_⟩
  have hs := Real.sin_sq_add_cos_sq (r 1)
  constructor
  · simp only [Gowdy.density, e1, (Gowdy.partial_wavyL (-1) r).1, (Gowdy.partial_wavyP (-1) r).1, (Gowdy.partial_wavyP (-1) r).2]
    linear_combination (-Real.exp (-2 * r 0) * mode (r 0) ^ 2) * hs
  · simp only [Gowdy.flux, e1, (Gowdy.partial_wavyL (-1) r).2, (Gowdy.partial_wavyP (-1) r).1, (Gowdy.partial_wavyP (-1) r).2]; ring

/-- **What `RootII` contains.** On the circle of tables the continuum theory of `RH.GravityLaw.ManyPoints`. For the Gowdy wave map, on every
circle: observables that distinguish the points of the table and fields `Q ħ`, `ħ > 0`, each with `GowdyField.Clauses` (among them a
unitary evolution between the states at any two times, and the decoupling of the arcs of the circle at late times), in which at one
time the exponentials of each field add; and every vacuum Gowdy metric, periodic on the circle, is followed, as `ħ → 0`, by states of
`Q` while its points stay in one copy of the table. -/
theorem RootII.gowdy (H : RootII) (T : WaveSystem ℕ) : ContinuumExistence T ∧ ∀ L : ℝ, 0 < L →
    ∃ (f : ℕ → Obs) (Q : ℝ → GowdyField L), Separating f ∧ ClassicalLimit L f Q ∧ ∀ ħ, 0 < ħ → (Q ħ).Clauses ∧
      ∀ τ v h k, (Q ħ).W τ v h * (Q ħ).W τ v k = (Q ħ).W τ v (h + k) := by
  refine ⟨(H T).1.continuum, fun L hL => ?_⟩
  obtain ⟨f, Z, A, V, hf, -, hV, h1⟩ := (H T).2 L hL
  obtain ⟨Q, h2, h3⟩ := h1 id strictMono_id
  refine ⟨f, Q, hf, h3, fun ħ hħ => ?_⟩
  obtain ⟨q, -, h4, h5⟩ := h2 ħ hħ
  exact ⟨h5, fun τ v h k => GowdyField.weyl_add (hV ħ hħ) h4 h5 τ v h k⟩

end RH.GravityLaw.Root
