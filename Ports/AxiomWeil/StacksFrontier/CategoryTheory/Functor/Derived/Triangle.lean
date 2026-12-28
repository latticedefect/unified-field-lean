module

public import StacksFrontier.CategoryTheory.Functor.Derived.Triangle.Values
public import StacksFrontier.CategoryTheory.Functor.Derived.Triangle.EssentiallyConstant
public import StacksFrontier.CategoryTheory.Functor.Derived.Triangle.RightDerived
public import StacksFrontier.CategoryTheory.Functor.Derived.Triangle.LeftDerived
public import WeilPortMathlib.Reducible.Algebra.Homology.ShortComplex.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.ComposableArrows.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.CategoryTheory.Triangulated.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Reducible.SetTheory.Ordinal.Basic  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Logic.Equiv.Sigma  -- PORT: visible at 16edf57

/-!
# Derived functors and distinguished triangles

This file collects the formalizations of [Stacks, Tag 05SC], [Stacks, Tag 05SZ].

The formalizations are split into the parts
`StacksFrontier.CategoryTheory.Functor.Derived.Triangle.Values`,
`StacksFrontier.CategoryTheory.Functor.Derived.Triangle.EssentiallyConstant`,
`StacksFrontier.CategoryTheory.Functor.Derived.Triangle.RightDerived` and
`StacksFrontier.CategoryTheory.Functor.Derived.Triangle.LeftDerived`.

## References

* [Stacks, Tag 05SC](https://stacks.math.columbia.edu/tag/05SC)
* [Stacks, Tag 05SZ](https://stacks.math.columbia.edu/tag/05SZ)
-/
