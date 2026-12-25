-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/SeriesSplit.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/- Series head/tail decomposition lemmas. -/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.QSeries  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.QSeries`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.PsiRSeriesSetup.Defs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.PsiRSeriesSetup.Defs`
import Mathlib.Topology.Algebra.InfiniteSum.NatInt  -- PORT: was `public import Mathlib.Topology.Algebra.InfiniteSum.NatInt`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
### Series head/tail decomposition lemmas

These are small, reusable bookkeeping lemmas:
they rewrite `qseries`/`rseries` as a finite head (`Finset.range N`) plus an infinite tail.
-/


open scoped BigOperators
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

namespace SpherePacking.Dim24.AppendixA

private lemma tsum_nat_add_eq_tsum_add_nat {α : Type} [TopologicalSpace α] [AddCommMonoid α]
    [T0Space α] (f : ℕ → α) (N : ℕ) :
    (∑' m : ℕ, f (m + N)) = ∑' m : ℕ, f (N + m) := by
  refine tsum_congr (fun m => by simp [Nat.add_comm])

/-- Finite head of a `qseries`: sum of the first `N` terms. -/
def qhead (a : ℕ → ℂ) (z : ℍ) (N : ℕ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∑ n ∈ Finset.range N, a n * qterm z n

/-- Infinite tail of a `qseries`: sum of the terms starting at index `N`. -/
def qtail (a : ℕ → ℂ) (z : ℍ) (N : ℕ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∑' m : ℕ, a (N + m) * qterm z (N + m)

/-- Finite head of an `rseries`: sum of the first `N` terms. -/
def rhead (a : ℕ → ℤ) (t : ℝ) (N : ℕ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∑ n ∈ Finset.range N, (a n : ℂ) * (rC t) ^ n

/-- Infinite tail of an `rseries`: sum of the terms starting at index `N`. -/
def rtail (a : ℕ → ℤ) (t : ℝ) (N : ℕ) : ℂ :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∑' m : ℕ, (a (N + m) : ℂ) * (rC t) ^ (N + m)

/-- Decompose `qseries` into a finite head plus an infinite tail, using `qhead` and `qtail`. -/
lemma qseries_eq_qhead_add_qtail (a : ℕ → ℂ) (z : ℍ) (N : ℕ)  -- PORT: dropped `public`
    (ha : Summable (fun n : ℕ => a n * qterm z n)) :
    qseries a z = qhead a z N + qtail a z N := by
  simpa [qseries, qhead, qtail, tsum_nat_add_eq_tsum_add_nat, add_comm, add_left_comm, add_assoc]
    using (ha.sum_add_tsum_nat_add N).symm

/-- Decompose `rseries` into a finite head plus an infinite tail, using `rhead` and `rtail`. -/
lemma rseries_eq_rhead_add_rtail (a : ℕ → ℤ) (t : ℝ) (N : ℕ)  -- PORT: dropped `public`
    (ha : Summable (fun n : ℕ => (a n : ℂ) * (rC t) ^ n)) :
    rseries a t = rhead a t N + rtail a t N := by
  simpa [rseries, rhead, rtail, tsum_nat_add_eq_tsum_add_nat, add_comm, add_left_comm, add_assoc]
    using (ha.sum_add_tsum_nat_add N).symm

end SpherePacking.Dim24.AppendixA
end  -- PORT: closes a section left open at the end of the source file, before `end SPPort`

end SPPort  -- PORT: see the namespace line
