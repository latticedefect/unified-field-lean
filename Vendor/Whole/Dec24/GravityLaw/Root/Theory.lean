import Vendor.Whole.Dec24.GravityLaw.Root.Circle
import Vendor.Whole.Dec24.GravityLaw.Root.Lattice
import Vendor.Whole.Dec24.GravityLaw.Gowdy

/-!
# The statement of the quantum theory of the whole metric

`RootII`, in the style of `YangMills.JointExistence` (`Ports/OpenaiYm/OpenaiYm/ChallengeSpec.lean`): one choice of couplings and
insertions, and for every sequence of lattices a further subsequence along which all correlations converge to those of one theory
with the listed properties. It has two parts.

* `CircleExistence T`: the circle of tables with a Hamiltonian that does not depend on the time. The limit has the clauses of
  `RH.GravityLaw.ManyPoints.ContinuumExistence` and a Hilbert space with a strongly continuous one-parameter unitary group whose matrix
  elements are the correlations in real time.
* `GowdyExistence T`: the circle of tables with the Hamiltonian of the Gowdy wave map, which depends on the time. For every Planck constant `ħ > 0` the
  limit is a field in the Heisenberg picture with the light cones of the Gowdy metric, and as `ħ → 0` its classical limit is every
  solution of the Gowdy field equations in the table.

`RootII` is a proposition, not a theorem. What follows from it: `RootII.continuum` (`ContinuumExistence`), `RootII.gowdy`:
at a fixed time the exponentials of one field add, and for every `T0` two fields whose supports are farther apart than `e^(−T0)` commute at all times
after `T0`, which is the decoupling of the points at the singularity `τ → ∞`; and every vacuum Gowdy metric in the table is a classical
limit (`ClassicalLimit.of_vacuum`), one that depends on `θ` among them (`exists_wavy_in_table`).

In the second part no unitary operator on the Hilbert space of the limit is asked to carry the fields at one time to those at another. For the free Gowdy field
none exists: the variances of the modes at the times `0` and `1` have the ratio `e` in the limit of large momentum, so the laws of the
field at the two times are mutually singular (`scratch/Root/squeeze.py`; a computation, not a theorem here). The evolution is unitary
at every number of points (`IsLatticeFlow`), and in the limit each exponential is unitary at every time.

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

/-- **The quantised Gowdy wave map exists.** On every circle there are observables `f v` that distinguish the points of the table, and for
every `ħ > 0` couplings that are those of the Gowdy wave map as `ħ → 0`, insertions, and unitary evolutions of the lattice theories,
such that along every sequence of lattices, for every `ħ > 0`, a further subsequence of the correlations of all products of fields at
all times converges to those of a field `Q ħ` with `GowdyField.Clauses`; and the classical limit of the family `Q` is the
Gowdy field. -/
def GowdyExistence {κ : Type*} (T : WaveSystem κ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (g c : ℝ → ℕ → ℝ → ℝ) (A : ℝ → ℝ → ℕ → ℕ → Obs)
    (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
    Separating f ∧ BareGowdy g c ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (g ħ) (c ħ) n (V ħ n)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ Q : ℝ → GowdyField L,
        (∀ ħ, 0 < ħ → ∃ q : ℕ → ℕ, StrictMono q ∧ (Q ħ).IsLimit T (g ħ) (A ħ) (V ħ) (p ∘ q) ∧ (Q ħ).Clauses) ∧ ClassicalLimit L f Q

/-- **The quantum theory of the whole metric**, for every Hilbert basis of Hecke waves of the table: the circle of tables and the
quantised Gowdy wave map exist. -/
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
theorem Clauses.eq_of_inner (hQ : Q.Clauses) {x y : Q.H} (h : ∀ w, ⟪Q.state w, x⟫_ℂ = ⟪Q.state w, y⟫_ℂ) : x = y := by
  have e : innerSL ℂ x = innerSL ℂ y := ContinuousLinearMap.ext_on hQ.cyclic (by
    rintro _ ⟨w, rfl⟩
    rw [innerSL_apply_apply, innerSL_apply_apply, ← inner_conj_symm, h w, inner_conj_symm])
  exact ext_inner_right ℂ fun v => by rw [← innerSL_apply_apply, e, innerSL_apply_apply]

/-- Two unitary operators that agree on all states are equal. -/
theorem Clauses.eq_of_state (hQ : Q.Clauses) {S S' : Q.H ≃ₗᵢ[ℂ] Q.H} (h : ∀ w, S (Q.state w) = S' (Q.state w)) : S = S' := by
  have e := ContinuousLinearMap.ext_on (f := S.toContinuousLinearEquiv.toContinuousLinearMap)
    (g := S'.toContinuousLinearEquiv.toContinuousLinearMap) hQ.cyclic (by rintro _ ⟨w, rfl⟩; exact h w)
  exact LinearIsometryEquiv.ext fun x => congrArg (fun R : Q.H →L[ℂ] Q.H => R x) e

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

/-- After the time `T0` no light cone reaches farther along the circle than `e^(−T0)`. -/
theorem cone_lt {T0 τ σ : ℝ} (hτ : T0 ≤ τ) (hσ : T0 ≤ σ) : cone τ σ < Real.exp (-T0) := by
  have h1 := Real.exp_pos (-τ)
  have h2 := Real.exp_pos (-σ)
  have h3 : Real.exp (-τ) ≤ Real.exp (-T0) := Real.exp_le_exp.2 (neg_le_neg hτ)
  have h4 : Real.exp (-σ) ≤ Real.exp (-T0) := Real.exp_le_exp.2 (neg_le_neg hσ)
  rw [cone, abs_lt]
  constructor <;> linarith

/-- **The points of the circle decouple at the singularity.** Fields whose supports are at least `e^(−T0)` apart commute at all times
after `T0`; and `e^(−T0) → 0` as `T0 → ∞`, so any two fields with supports at a positive distance commute at all late times. -/
theorem Clauses.decoupling (hQ : Q.Clauses) (v u : ℕ) (h k : Test L) :
    (∀ T0 : ℝ, Apart h k (Real.exp (-T0)) → ∀ τ σ, T0 ≤ τ → T0 ≤ σ → Commute (Q.W τ v h) (Q.W σ u k)) ∧
    ∀ d : ℝ, 0 < d → Apart h k d → ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → Commute (Q.W τ v h) (Q.W σ u k) := by
  have key : ∀ T0 : ℝ, Apart h k (Real.exp (-T0)) → ∀ τ σ, T0 ≤ τ → T0 ≤ σ → Commute (Q.W τ v h) (Q.W σ u k) :=
    fun T0 hA τ σ hτ hσ => hQ.causal v u h k τ σ fun x y hx hy => (cone_lt hτ hσ).trans (hA x y hx hy)
  refine ⟨key, fun d hd hA => ⟨-Real.log d, key _ ?_⟩⟩
  rwa [neg_neg, Real.exp_log hd]

end GowdyField

/-- **Einstein's equations are the classical limit.** For a Gowdy metric that solves the vacuum equations on `{τ > T0}`, with `P`, `P'` of
class `C³` and `L`-periodic in `θ`, whose point stays in the table for `τ₀ ≤ τ ≤ τ₁`, the family `Q` has states that follow it. -/
theorem ClassicalLimit.of_vacuum {L : ℝ} (hL : 0 < L) {f : ℕ → Obs} {Q : ℝ → GowdyField L} (H : ClassicalLimit L f Q)
    {P P' lam : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ} (smP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r) (smQ : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r)
    (smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) (perP : ∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x))
    (perQ : ∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x)) (hvac : IsVacuum (gowdy P P' lam) (base ⁻¹' late T0)) (h0 : T0 < τ₀)
    (hin : ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, gowdyPt P P' (pt τ θ) ∈ tile) :
    ∃ x : ∀ ħ, (Q ħ).H, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I))) := by
  have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hF := ((gowdy_isVacuum_iff (Gowdy.isOpen_late T0) (fun r hr => (smP r hr).of_le l23) (fun r hr => (smQ r hr).of_le l23)
    smL).1 hvac).1
  exact H P P' T0 τ₀ τ₁ ⟨hL, smP, smQ, perP, perQ, hF⟩ h0 hin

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

/-- **What `RootII` contains.** On the circle of tables the continuum theory of `RH.GravityLaw.ManyPoints`. For the Gowdy wave map, on every
circle: observables that distinguish the points of the table and fields `Q ħ`, `ħ > 0`, in which at one time the exponentials of each
field add; fields with supports at a positive distance commute at all late times; and every vacuum Gowdy metric whose point stays in the
table for a time interval is followed, as `ħ → 0`, by states of `Q`. -/
theorem RootII.gowdy (H : RootII) (T : WaveSystem ℕ) : ContinuumExistence T ∧ ∀ L : ℝ, 0 < L →
    ∃ (f : ℕ → Obs) (Q : ℝ → GowdyField L), Separating f ∧ ClassicalLimit L f Q ∧ ∀ ħ, 0 < ħ → (Q ħ).Clauses ∧
      (∀ τ v h k, (Q ħ).W τ v h * (Q ħ).W τ v k = (Q ħ).W τ v (h + k)) ∧
      ∀ (v u : ℕ) (h k : Test L) (d : ℝ), 0 < d → Apart h k d →
        ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → Commute ((Q ħ).W τ v h) ((Q ħ).W σ u k) := by
  refine ⟨(H T).1.continuum, fun L hL => ?_⟩
  obtain ⟨f, g, c, A, V, hf, -, hV, h1⟩ := (H T).2 L hL
  obtain ⟨Q, h2, h3⟩ := h1 id strictMono_id
  refine ⟨f, Q, hf, h3, fun ħ hħ => ?_⟩
  obtain ⟨q, -, h4, h5⟩ := h2 ħ hħ
  exact ⟨h5, fun τ v h k => GowdyField.weyl_add (hV ħ hħ) h4 h5 τ v h k, fun v u h k d hd hA => (h5.decoupling v u h k).2 d hd hA⟩

end RH.GravityLaw.Root
