module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M70436.lean`, readable `P/Framework/SubmoduleSystems/CAT0Geometry/RadialMetricAction.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M08252  -- PORT: their `P.M08252`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

class w903466 (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  w889043 : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  w373261 : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace w903466
variable {X : Type*} [MetricSpace X] [w903466 X]
def w225675 (x : X) : ℝ := dist x 0
def w530770 (x y : X) : ℝ := (w225675 x ^ 2 + w225675 y ^ 2 - dist x y ^ 2) / 2
variable [v767560 X]
def box (x y : X) : X := (2 : ℝ≥0) • v767560.mid x y
scoped infixl:65 " ⊞₂ " => box
structure w062227 (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, w530770 z (x ⊞₂ y) = w530770 z x + w530770 z y
def w478944 (n n' z : X) : Prop := w530770 z n + w530770 z n' = 0
def w502595 (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => w502595 x n ⊞₂ x n
end w903466

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
