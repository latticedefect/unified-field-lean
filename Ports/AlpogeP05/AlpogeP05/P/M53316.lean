module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M53316.lean`, readable `P/Framework/SubmoduleSystems/CAT0Geometry/DistProj.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M03765  -- PORT: their `P.M03765`
import AlpogeP05.P.M17783  -- PORT: their `P.M17783`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace v767560
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w615601 (K : Set X) (x : X) : ∃ p : X, w248633 K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := w449347.w615601 K x
def proj (K : Set X) (x : X) : X := (w615601 K x).choose
theorem w347074 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := w449347.w347074 s w x
def w831868 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (w347074 s w x).choose
structure w063982 {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, w248633 (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  w441289 : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end v767560

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
