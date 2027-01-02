import Vendor.Whole.Jan02.NightLight.FlipRate
import Vendor.Whole.Jan02.NightMatter.ElectronClock
import Vendor.Whole.Jan02.NightMatter.GoldenFrobenius
import Vendor.Whole.Jan01.NetworkTrees.Trees167

/-!
# The flips a wave misses are the points of its curve, and the network's trees at 167 have the points of the golden surface as a factor

Tom's §5.5.4, energy as the count of flips, with the curves that belong to the waves.

**What the tree had**, used by name. A wave of value `λ` misses `(q + 1) − λ` flips of the network in a unit of time (`RH.NightLight.FlipRate.wave_term`). `(q + 1) − a` is the number of points of a curve with the trace `a`; `Jan01/FrictionJoin` has it as a viscosity. The electron's curve has five points at 2 (`RH.NightMatter.ElectronClock.five_points`).
The golden curve has 4 points over the field of two elements and 10 over that of four, and these go with the step `T₂ = −φ` on the golden plane (`RH.NightMatter.GoldenFrobenius.curve_at_two`, `count_is_norm`). The spanning trees of the network at 167 are 90387 (`RH.NetworkTrees.Level167.all_trees`), which is `(3² + 3 − 1) · 8217`, 8217 from the factor of degree 12 (`RH.Exchange167.cusp_two_eq_orbits`).

Two separate statements.

* **`flips_are_points`**: on a network with `p + 1` ways out of each place, let a wave have the value of the trace of Frobenius of an elliptic curve over the field of `p` elements. Its energy is the number of points of the curve. **`kept`**: so what the wave keeps in the time `t` is `e^{−#E t}`.
  **`electron_misses_five`**: for a wave of value `−2` at 2, five flips in a unit of time, the five points of the electron's curve.
* **`trees_are_points`**: the trees at 167 are `J · 8217`, where `J = det(1 − T)` for the walk `T` on the golden plane that does not turn back, and `2J = N₁² + N₂ − 2 · 2` with the golden curve's numbers of points `N₁`, `N₂` over the fields of 2 and 4 elements. That is the classical formula for the number of points of its Jacobian. So `J` is the 11 in `90387 = 11 · 8217`.

**What it teaches.** The flips a wave misses are not only a rate: where the wave has a curve they are a whole number, its points. And the number of trees, which multiplies the energies of all the waves but light, has for each of them that number as its part.

**What it is not.** It uses the match at 2 only. That a wave of the network has the trace of one curve at every prime, modularity, is not in it, nor that the electron's wave at 197 is this curve's. The Jacobian is not in the tree; the formula for its points is used as it stands.

**Triviality check.** `#E = p + 1 − a` is the definition of the trace. The second statement puts three theorems of the tree together.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.PointsAndTrees

open Matrix RH.NetworkTrees RH.NightLight.FlipRate RH.NightMatter.GoldenFrobenius
open RH.Thesis.Framework.Brandt (B167)
open RH.ThesisCh7.GoldenPID (Zφ)

section Curve

variable {p : ℕ} [hp : Fact p.Prime] (W : WeierstrassCurve (ZMod p))

theorem points_eq : ((W.card : ℕ) : ℂ) = (p : ℂ) + 1 - ((W.traceOfFrobenius : ℤ) : ℂ) := by
  have h : (W.card : ℤ) = p + 1 - W.traceOfFrobenius := by rw [WeierstrassCurve.traceOfFrobenius, Nat.card_zmod]; ring
  exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) h

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {v : n → ℂ}

/-- **The energy of the wave is the number of points of its curve.** -/
theorem flips_are_points (hv : A *ᵥ v = ((W.traceOfFrobenius : ℤ) : ℂ) • v) : (((p : ℂ) + 1) • (1 : Matrix n n ℂ) - A) *ᵥ v = ((W.card : ℕ) : ℂ) • v := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, hv, ← sub_smul, points_eq]

/-- **What the wave keeps**: the term with `m` flips of the network's motion multiplies it by `e^{−#E t}` times the chance of `m` flips at the rate of the trace. -/
theorem kept (hv : A *ᵥ v = ((W.traceOfFrobenius : ℤ) : ℂ) • v) (t : ℂ) (m : ℕ) :
    (weight (((p : ℂ) + 1) * t) m • (((p : ℂ) + 1)⁻¹ • A) ^ m) *ᵥ v = (Complex.exp (-(((W.card : ℕ) : ℂ) * t)) * weight (((W.traceOfFrobenius : ℤ) : ℂ) * t) m) • v := by
  rw [wave_term hv (by exact_mod_cast p.succ_ne_zero) t m, points_eq]

end Curve

/-- **A wave with the electron's value misses five flips in a unit of time**, the points of its curve over the field of two elements. -/
theorem electron_misses_five {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {v : n → ℂ} (hv : A *ᵥ v = (-2 : ℂ) • v) :
    ((3 : ℂ) • (1 : Matrix n n ℂ) - A) *ᵥ v = ((RH.NightMatter.ElectronClock.curve2.card : ℕ) : ℂ) • v ∧ RH.NightMatter.ElectronClock.curve2.card = 5 := by
  have h := flips_are_points RH.NightMatter.ElectronClock.curve2 (A := A) (v := v) (by rw [hv, RH.NightMatter.ElectronClock.trace_two]; push_cast; rfl)
  refine ⟨?_, RH.NightMatter.ElectronClock.five_points⟩
  rw [← h]; norm_num

/-- **The trees of the network at 167 have the golden surface's points as a factor.** -/
theorem trees_are_points :
    let z : Zφ := -QuadraticAlgebra.omega
    let J : ℤ := (1 - RH.OpenEnd.transfer 2 (RH.ThesisCh5.GoldenSurface.goldenRep z)).det
    ∑ j, treeCount B167 j = J * RH.Thesis.RicciBrandt167.Q12Mat (3 : ℤ) ∧
      2 * J = points (id : ZMod 2 → ZMod 2) ^ 2 + points (fun p : ZMod 2 × ZMod 2 => (⟨p.1, p.2⟩ : F4)) - 2 * 2 ∧ J = 11 := by
  obtain ⟨-, h1, h2, h3⟩ := curve_at_two
  refine ⟨?_, ?_, h3⟩
  · rw [h3, RH.NetworkTrees.Level167.all_trees.1, RH.Exchange167.orbitB_value.1]; norm_num
  · have h := count_is_norm h1 h2
    rw [at_one]
    linarith

end RH.NightLight.PointsAndTrees

#print axioms RH.NightLight.PointsAndTrees.flips_are_points
#print axioms RH.NightLight.PointsAndTrees.kept
#print axioms RH.NightLight.PointsAndTrees.electron_misses_five
#print axioms RH.NightLight.PointsAndTrees.trees_are_points
