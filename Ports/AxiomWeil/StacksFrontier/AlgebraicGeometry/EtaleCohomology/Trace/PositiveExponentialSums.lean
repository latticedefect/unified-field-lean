module
-- PORT: the body of this file (AxiomMath/Stacks @ 012108f) is, line for line, the tree's
-- `Vendor/Whole/Nov07/AxiommathStacks/PositiveExponentialSums.lean` (moved there 2026-11-07, b7e95cc6c). Both cannot
-- be imported together (the same declarations twice), and the tree's consumers of `WeilConjecturesStatement` import
-- the tree's copy, so this file re-exports it instead of declaring the names again (the removed body checked equal to
-- the tree's by `diff`, 2026-12-28). The imports are this file's own, kept for the files above it.

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Multiset.Fintype
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule  -- PORT: visible at 16edf57
public import Mathlib.Combinatorics.Enumerative.Stirling  -- PORT: visible at 16edf57
public import WeilPortMathlib.Reducible.Data.Finset.Preimage  -- PORT: 16edf57 reducibility
public import WeilPortMathlib.Logic.Equiv.Sigma  -- PORT: visible at 16edf57
public import Vendor.Whole.Nov07.AxiommathStacks.PositiveExponentialSums  -- PORT: the tree's copy of this file
