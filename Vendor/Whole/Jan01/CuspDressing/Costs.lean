import Vendor.Whole.Jan01.CuspDressing.CuspDressing
import Vendor.Whole.Dec26.LightCoupling.OneUnit
import Vendor.Whole.Nov01.E8Theta

/-!
# The two costs, `1/β` and `1/240`, from one rule: one unit shared among the ways

Tom, 2027-01-01: "chase the electron's two costs, 1/β and 1/240".

**One rule.** `RH.OneUnit`: share one unit among the modes as evenly as it will go; a mode that stands still has `1/b`, one that hops with the value `λ` has `1/(b − λ)`, and
`b` is what makes the shares add up to one (`Shares`).

* **`light_cost`**: among `122 + δ` still modes and the 15 waves of the network this is the α equation, so `b = β` and the cost of a step is `α = 1/β`.
* **`e8_cost`**: among the 240 roots of `E₈`, standing still, `b = 240` and the cost is `1/240`.

So each cost is one over the number of ways the unit is shared among, in two places: the modes of light, and the nearest neighbours in `E₈`.

**Which pays which, by numbers outside Lean.** In `δ` there is a hop and there are loops, and there is the sum `Tr[B(β − B)⁻¹]`. Of the eight ways to give them the costs and to allow or forbid
turning back in the sum, one lies between the values of 2018 and 2022: `1/240` for the hop and for the loops, turning back allowed in the sum. So in `δ` the electron has one cost,
and `1/β` belongs to the walks of light. Nothing here says that the electron pays `1/β` when it tunnels.

**Put in, and not derived.** That the 240 stand still: if each root may hop to the 56 at 60° from it, `b = 240.2646` and the α equation gives `137.0359946`, which misses.

**Open, and against the reading.** The operator in `Why.lean` lives on the 24 ways of `D₄`, and the hop here is one of the 240 of `E₈`. With `1/24` for the cost the value is
`137.0712`. Nothing here puts that operator on `E₈`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CuspDressing

open RH.DressedLight RH.GapSurvival

/-- **One unit shared** among `N` modes that stand still and modes that hop with the values `l i`: `b` is the price at which the shares add up to one. -/
def Shares {ι : Type*} [Fintype ι] (N : ℝ) (l : ι → ℝ) (b : ℝ) : Prop := N / b + ∑ i, 1 / (b - l i) = 1

/-- **Light**: the α equation is the sharing among `122 + δ` still modes and the network's 15 waves. -/
theorem light_cost {β : ℝ} (hβ : 3 < β) : Dressed bareRule β ↔ Shares (122 + (deltaRule : ℝ)) spec167 β := by
  rw [RH.OneUnit.one_unit hβ, Shares, show bareRule - 15 = 122 + (deltaRule : ℝ) by unfold bareRule; ring]

/-- **`E₈`**: among its 240 roots, standing still, the price is 240. -/
theorem e8_cost {b : ℝ} (hb : b ≠ 0) :
    Shares (RH.Thesis.PackingE8.e8RootsDbl.card : ℝ) (fun i : Fin 0 => i.elim0) b ↔ b = 240 := by
  rw [Shares, Finset.univ_eq_empty, Finset.sum_empty, add_zero, RH.Thesis.PackingE8.e8RootsDbl_card, div_eq_one_iff_eq hb, eq_comm]
  norm_num

end RH.CuspDressing

end

#print axioms RH.CuspDressing.light_cost
#print axioms RH.CuspDressing.e8_cost
