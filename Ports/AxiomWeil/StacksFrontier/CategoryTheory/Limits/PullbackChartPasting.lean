module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Data.List.TFAE  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Cat  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Category.Preorder  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.Over.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Comma.StructuredArrow.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ConcreteCategory.Bundled  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.BinaryProducts  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.Kernels  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Limits.Shapes.WidePullbacks  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.NatTrans  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Opposites  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Types.Basic  -- PORT: 16edf57 reducibility

/-!
# A chart of a fibre product, from a chart of one of its factors

If `W` is the fibre product of `k ≫ t` and `s`, and `H` is the fibre product of `t` and `s`, then
`W` is the fibre product of `k` and the first projection of `H`. This is the pasting law for
pullback squares read right to left: the outer square and the right-hand square are cartesian,
hence so is the left-hand one.

## Main results

* `CategoryTheory.Limits.isPullback_chart_into_pullback`: the left-hand square is cartesian.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

/-- A chart of a fibre product, from a chart of one of its factors.

If `W` is the fibre product of `k ≫ t` and `s`, and `H` is the fibre product of `t` and `s`,
then `W` is the fibre product of `k` and the first projection of `H`. This is the pasting law
read right to left. -/
theorem isPullback_chart_into_pullback {C : Type*} [Category* C]
    {W X T U F H : C} {pX : W ⟶ X} {pU : W ⟶ U} {k : X ⟶ T} {t : T ⟶ F} {s : U ⟶ F}
    {qT : H ⟶ T} {qU : H ⟶ U} (hW : IsPullback pX pU (k ≫ t) s) (hH : IsPullback qT qU t s) :
    IsPullback pX
      (hH.flip.lift pU (pX ≫ k) (by simpa only [Category.assoc] using hW.w.symm)) k qT :=
  (IsPullback.of_right' hW.flip hH.flip).flip

end CategoryTheory.Limits
