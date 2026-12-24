import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2

/-!
# Concrete lattice bricks, part 3: the plaquette factor `e^{-β s_p} = 1 + f_p`

TASK-011 Stage 2a (seam `O-IR`) on `StatementsV3.localWilsonDensity` (`Statements.lean:264`) and
`StatementsV3.wilsonAction` (`:270`) at `N = 2`. The Gibbs weight is the integrand
`Real.exp (-wilsonAction N L β U)` of `wilsonPartitionFunction` / `wilsonExpectation`
(`:284`, `:288`); there is no separate Gibbs-weight definition.

* `plaqCost P = 1 - ½ Re tr P ∈ [0, 2]` for `P ∈ SU(2)` (from Stage 1 `abs_re_trace_le_two`);
  the plaquette holonomy is in `SU(2)` by its type (`SUN 2` is a subgroup: closed under products
  and inverses).
* `localWilsonDensity_two`: the official density at `N = 2` is `Σ_{μ<ν} plaqCost (U_{y,μν})`.
* `plaqFluct β P = e^{-β s(P)} - 1`; for `β ≥ 0`: `e^{-2β} - 1 ≤ f ≤ 0` and `|f| ≤ 2β`.
* `exp_neg_wilsonAction_eq_prod`: `e^{-S_W(U)} = ∏_x ∏_μ ∏_{ν>μ} (1 + f_β(U_{x,μν}))`, the exact
  starting point of the strong-coupling (Mayer) expansion on the official measure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMIRBasin.ConcreteLink

open StatementsV3 MeasureTheory YMIRBasin.ConcreteHaar

/-- The plaquette cost `s(P) = 1 - ½ Re tr P`. -/
def plaqCost (P : SUN 2) : ℝ := 1 - (Matrix.trace (P : Matrix (Fin 2) (Fin 2) ℂ)).re / 2

theorem plaqCost_nonneg (P : SUN 2) : 0 ≤ plaqCost P := by
  have := (abs_le.mp (abs_re_trace_le_two P)).2
  unfold plaqCost
  linarith

theorem plaqCost_le_two (P : SUN 2) : plaqCost P ≤ 2 := by
  have := (abs_le.mp (abs_re_trace_le_two P)).1
  unfold plaqCost
  linarith

theorem continuous_plaqCost : Continuous plaqCost :=
  continuous_const.sub
    ((Complex.continuous_re.comp continuous_subtype_val.matrix_trace).div_const 2)

/-- The official `N = 2` density is the sum of the six plaquette costs at `y`. -/
theorem localWilsonDensity_two {L : ℕ} (U : LatticeConfig 2 L) (y : LatticeSite L) :
    localWilsonDensity 2 L U y = ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
      plaqCost (plaquetteHolonomy U y μ ν) := by
  simp [localWilsonDensity, plaqCost]

/-- The fluctuation `f_β(P) = e^{-β s(P)} - 1`. -/
def plaqFluct (β : ℝ) (P : SUN 2) : ℝ := Real.exp (-(β * plaqCost P)) - 1

theorem exp_eq_one_add_plaqFluct (β : ℝ) (P : SUN 2) :
    Real.exp (-(β * plaqCost P)) = 1 + plaqFluct β P := by
  unfold plaqFluct
  ring

theorem mul_plaqCost_le {β : ℝ} (hβ : 0 ≤ β) (P : SUN 2) : β * plaqCost P ≤ 2 * β := by
  have := mul_le_mul_of_nonneg_left (plaqCost_le_two P) hβ
  linarith

theorem plaqFluct_nonpos {β : ℝ} (hβ : 0 ≤ β) (P : SUN 2) : plaqFluct β P ≤ 0 := by
  unfold plaqFluct
  have h := Real.exp_le_exp.mpr
    (show -(β * plaqCost P) ≤ 0 from neg_nonpos.mpr (mul_nonneg hβ (plaqCost_nonneg P)))
  rw [Real.exp_zero] at h
  linarith

theorem exp_neg_two_mul_sub_one_le_plaqFluct {β : ℝ} (hβ : 0 ≤ β) (P : SUN 2) :
    Real.exp (-(2 * β)) - 1 ≤ plaqFluct β P := by
  unfold plaqFluct
  have h := Real.exp_le_exp.mpr
    (show -(2 * β) ≤ -(β * plaqCost P) from neg_le_neg (mul_plaqCost_le hβ P))
  linarith

/-- `|f_β(P)| ≤ 2β` for `β ≥ 0`. -/
theorem abs_plaqFluct_le {β : ℝ} (hβ : 0 ≤ β) (P : SUN 2) : |plaqFluct β P| ≤ 2 * β := by
  rw [abs_of_nonpos (plaqFluct_nonpos hβ P)]
  unfold plaqFluct
  have h1 := Real.add_one_le_exp (-(β * plaqCost P))
  have h2 := mul_plaqCost_le hβ P
  linarith

/-- **Gibbs weight as a product over plaquettes.**
`e^{-S_W(U)} = ∏_x ∏_μ ∏_{ν>μ} (1 + f_β(U_{x,μν}))` on the official `wilsonAction 2 L β`. -/
theorem exp_neg_wilsonAction_eq_prod {L : ℕ} [NeZero L] (β : ℝ) (U : LatticeConfig 2 L) :
    Real.exp (-wilsonAction 2 L β U) = ∏ x : LatticeSite L, ∏ μ : Fin 4,
      ∏ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
        (1 + plaqFluct β (plaquetteHolonomy U x μ ν)) := by
  simp_rw [← exp_eq_one_add_plaqFluct]
  unfold wilsonAction
  simp_rw [localWilsonDensity_two, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]

end YMIRBasin.ConcreteLink
