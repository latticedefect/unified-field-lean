import AlpogeZeros.Statements.ExtendedRiemannHypothesisProvedB
import Vendor.Whole.Dec13.AlpogeStatements.Compare
import Vendor.Whole.Dec14.ERHBridge.ERHBridge
import Vendor.Whole.Dec22.HartnollAdelic.DirichletHecke
import Vendor.Whole.Dec12.OpenaiErh.RootCheck

/-!
# Alpöge's proof of ERH (project-zeros) on the tree's statements

project-zeros proves its `ExtendedRiemannHypothesis.Statement` (`w493061.w765667`, in the port `Ports/AlpogeZeros`): for
every number field `F` an entire `Z` with `Z s = (s − 1) ζ_F(s)` on `Re s > 1` whose every zero with `Re s > 0` has
`Re s = ½`. The tree states the same proposition, word for word, as `Alpoge.ExtendedRiemannHypothesis.Statement`, and its
doors take that as a hypothesis. Here the port's proof is applied to them:

- `statement_eq`: the two statements are one proposition (`rfl`).
- `erh`: `Alpoge.ExtendedRiemannHypothesis.Statement`, by the port's proof.
- `criticalLine`: OpenAI's `CriticalLine`, the statement of their Theorem 1.1 (`criticalLine_of_alpoge`).
- `noZeroRightOfOne`: no entire continuation of `(s − 1) ζ_K` vanishes on `Re s ≥ 1` (`noZeroRightOfOne_of_alpoge`).
- `heckeCriticalStrip`, `artinCriticalStrip`: OpenAI's Corollary 1.2, applied to `criticalLine`.
- `dirichletCriticalLine`: every zero of a Dirichlet `L(χ, s)` in `0 < Re s < 1` on `Re s = ½`, from
  `heckeCriticalStrip` and `RH.BilliardBound.heckeOfDirichlet` (`dirichletCriticalLine_of_heckeCriticalStrip`).
- `generalized_riemann_hypothesis`: the statement of the root `RH.generalized_riemann_hypothesis`, by door (b).
- `riemann_hypothesis`: Mathlib's `RiemannHypothesis`, the statement of the root `RH.riemann_hypothesis`.
- `fc`: Formal Conjectures' ERH for every number field (`fc_of_alpoge`).
-/

set_option autoImplicit false

namespace RH.AlpogePortErh

/-- project-zeros' `ExtendedRiemannHypothesis.Statement` is the tree's `Alpoge.ExtendedRiemannHypothesis.Statement`.
On the proof path: it lets project-zeros' proof stand for the hypothesis that the tree's Alpöge doors take. -/
theorem statement_eq :
    _root_.ExtendedRiemannHypothesis.Statement = Alpoge.ExtendedRiemannHypothesis.Statement :=
  rfl

/-- **Alpöge's ERH.** For every number field `F` there is an entire `Z` with `Z s = (s − 1) ζ_F(s)` on `Re s > 1` whose
every zero with `Re s > 0` has `Re s = ½`, by project-zeros' proof. On the proof path: the input of every door below. -/
theorem erh : Alpoge.ExtendedRiemannHypothesis.Statement :=
  statement_eq ▸ w493061.w765667

/-- OpenAI's `CriticalLine`: for every number field `K` an entire `g` with `g s = (s − 1) ζ_K(s)` on `Re s > 1`,
`g 1 ≠ 0`, and every zero in `0 < Re s < 1` on `Re s = ½`. On the proof path: the statement of OpenAI's Theorem 1.1,
the input of their Corollary 1.2. -/
theorem criticalLine : RH.OpenAIERH.CriticalLine :=
  RH.AlpogeStatements.criticalLine_of_alpoge erh

/-- No entire continuation of `(s − 1) ζ_K` vanishes on `Re s ≥ 1`, for any number field `K`. On the proof path: the
part of Alpöge's statement that OpenAI's `CriticalLine` leaves out (`RH.AlpogeStatements.alpoge_iff`). -/
theorem noZeroRightOfOne : RH.AlpogeStatements.NoZeroRightOfOne :=
  RH.AlpogeStatements.noZeroRightOfOne_of_alpoge erh

/-- OpenAI's `HeckeCriticalStrip`: the strip zeros of every finite-order Hecke `L`-function are on `Re s = ½`. On the
proof path: OpenAI's Corollary 1.2 (Hecke part) on `criticalLine`, the input of the Dirichlet node. -/
theorem heckeCriticalStrip : RH.OpenAIERH.HeckeCriticalStrip :=
  RH.OpenAIERH.heckeCriticalStrip_of_criticalLine criticalLine

/-- OpenAI's `ArtinCriticalStrip`: the strip zeros of every Artin `L`-function are on `Re s = ½`. On the proof path:
OpenAI's Corollary 1.2 (Artin part) on `criticalLine`. -/
theorem artinCriticalStrip : RH.OpenAIERH.ArtinCriticalStrip :=
  RH.OpenAIERH.artinCriticalStrip_of_criticalLine criticalLine

/-- For every modulus `N ≠ 0` and every Dirichlet character `χ` mod `N`, every zero of `L(χ, s)` in `0 < Re s < 1` has
`Re s = ½`. On the proof path: OpenAI's Dirichlet node, from `heckeCriticalStrip` and `heckeOfDirichlet`; door (b) takes
it to the GRH root. -/
theorem dirichletCriticalLine : RH.OpenAIERH.DirichletCriticalLine :=
  RH.OpenAIERH.dirichletCriticalLine_of_heckeCriticalStrip heckeCriticalStrip RH.BilliardBound.heckeOfDirichlet

/-- The statement of `RH.generalized_riemann_hypothesis`: for every modulus `N ≠ 0`, every Dirichlet character `χ`
mod `N` and every `s` with `½ < Re s`, `L(χ, s) ≠ 0`, except the pole of the trivial character at `s = 1`. On the proof
path: the GRH root, by door (b) on `dirichletCriticalLine`. -/
theorem generalized_riemann_hypothesis : type_of% @RH.generalized_riemann_hypothesis :=
  RH.OpenAIERH.generalized_riemann_hypothesis_of_dirichletCriticalLine dirichletCriticalLine

/-- Mathlib's `RiemannHypothesis`. On the proof path: the statement of the root `RH.riemann_hypothesis`, through
OpenAI's `CriticalLine.riemannHypothesis` on `criticalLine`. -/
theorem riemann_hypothesis : RiemannHypothesis :=
  RH.AlpogeStatements.riemannHypothesis_of_alpoge erh

/-- Formal Conjectures' ERH for the number field `K`: every continuation of `ζ_K` holomorphic on `ℂ ∖ {1}` has every
zero `s ≠ 1` with `0 < Re s` on `Re s = ½`. On the proof path: the comparator's ERH, by `fc_of_alpoge`. -/
theorem fc (K : Type) [Field K] [NumberField K] : RH.ERHBridge.FC.ERH.ExtendedRiemannHypothesis K :=
  RH.ERHBridge.ERHBridge.fc_of_alpoge (RH.ERHBridge.statement_iff_port.2 erh) K

end RH.AlpogePortErh
