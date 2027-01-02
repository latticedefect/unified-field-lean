import Vendor.Whole.Jan01.OneLagrangian.Hop
import Vendor.Whole.Jan01.CuspDressing.CuspDressing

/-!
# The strength of light in the action is `1/α = 137.0359991494…`, between the values of 2018 and 2022

Tom, 2027-01-01: "my number is in between", "get it all aligned".

**In plain words.** The equation for `α` is `1/α = 137 + (the steps on the network at 167) + δ`. The 137 are the patterns that light can carry in a cell (`Cell.lean`), the steps are those inside on the network (`Hop.lean`), and `δ` is the hop of `E₈` times one step of matter's filled sea, `δ = z · det'(1 − zB + 2z²)²` at `z = 1/240` (`RH.CuspDressing.deltaRule`, `rule_is_sea`), where `1/240` is the chance of one way among the roots (`RH.CuspDressing.delta_from_roots`). No digit is typed in; the form of the rule was found by a search with the needed size of `δ` known (`CuspDressing.lean`).

* **`light_between`**: there is exactly one strength at which a cell holds one unit with this `δ`. It is `137.0359991494009…`, above CODATA's value of 2018, `137.035999084`, and below that of 2022, `137.035999177`; and with it the action of the ways gives Maxwell's equation with `4πα`.
* **`two_deltas`**: the thesis has `δ` by eight digits solved from its table of corners (`RH.AlphaNetwork.deltaNet`), and that gives `137.035999083999997850…`, on the value of 2018 (`alpha_of_waves`). The equation is the same, and the two values of `1/α` are less than `7 · 10⁻⁸` apart: they part at the third digit of `δ`, `16` in the table and `17` here (`RH.CuspDressing.first_digits`).

**What is for experiment.** That nature's `α` is this number. The measurements of caesium (2018) and rubidium (2020) do not agree with each other, and this value is between them. What the rule for `δ` has put in is listed in `CuspDressing/Sea.lean` and `CuspDressing/Price.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Filter Topology RH.ThesisDirac RH.GravityLaw RH.GravityLaw.Linearised
open RH.CuspDressing (deltaRule cusp_coupling)

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-- **The strength of light in the action, with `δ` from matter's sea**: one strength, `1/α = 137.0359991494009…`, between the values of 2018 and 2022, and with it Maxwell's equation with `4πα`. -/
theorem light_between : ∃ β : ℝ, CellHoldsOne (deltaRule : ℝ) β ∧ (∀ y, CellHoldsOne (deltaRule : ℝ) y → y = β) ∧
    (137035999149400900 / 10 ^ 15 : ℝ) < β ∧ β < 137035999149400901 / 10 ^ 15 ∧ (137.035999084 : ℝ) < β ∧ β < 137.035999177 ∧
    ∀ {A : Coord 4 → Coord 4}, ContDiff ℝ 2 A → ∀ {η χ : Coord 4 → Fin 4 → ℂ} {x : Coord 4}, ContinuousAt η x → ContinuousAt χ x →
      ((∀ v ∈ ways, Tendsto (fun a : ℝ => (((6 * strength β * feel (spaced a) (phase A a) x v : ℝ) : ℂ) + Complex.I * ((a : ℂ) ^ 3 * flow (spaced a) η χ (phase A a) x v)) / (a : ℂ) ^ 3) (𝓝[≠] 0) (𝓝 0)) ↔
        ∀ μ, ((∑ ν, coordPartial ν (field A μ ν) x : ℝ) : ℂ) = -((4 * Real.pi * β⁻¹ : ℝ) : ℂ) * (Complex.I * current η χ x μ)) := by
  obtain ⟨β, ⟨hd, lo, hi⟩, -⟩ := cusp_coupling
  have b := RH.CuspDressing.between hd
  refine ⟨β, cell_is_alpha.2 hd, fun y hy => RH.DressedLight.dressed_unique (cell_is_alpha.1 hy) hd, lo, hi, b.1, b.2, fun hA _ _ _ hη hχ => ?_⟩
  have h3 := hd.1
  rw [maxwell (strength β) hA hη hχ]
  exact gauss_units (by linarith) _ _

/-- **The two forms of `δ` give nearly one strength**: the sea's is the larger, by less than `7 · 10⁻⁸`. -/
theorem two_deltas {β γ : ℝ} (h : CellHoldsOne (deltaRule : ℝ) β) (k : CellHoldsOne RH.AlphaNetwork.deltaNet γ) : 0 < β - γ ∧ β - γ < 7 / 10 ^ 8 := by
  obtain ⟨b, -, hu, lo, hi, -⟩ := light_between
  obtain ⟨c, -, ku, lo', hi', -⟩ := alpha_of_waves
  rw [hu β h, ku γ k]
  constructor <;> norm_num at lo hi lo' hi' ⊢ <;> linarith

end RH.OneLagrangian

#print axioms RH.OneLagrangian.light_between
#print axioms RH.OneLagrangian.two_deltas
