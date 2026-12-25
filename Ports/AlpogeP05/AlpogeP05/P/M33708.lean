module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M33708.lean`, readable `P/Framework/GaussianModelRealization/PlanarTensorFamilies/ResidualByPow.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M09523  -- PORT: their `P.M09523`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Finset
noncomputable section
namespace w357961.v174784.w647763
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

def w128327 {I : Type} [DecidableEq I] (T : (V → X) → ℚ) (u : V) (c : X → I) (z : Option V → X × I) : ℚ :=
  if c (z (some u)).1 = (z none).2 then T fun v => (z (some v)).1 else 0

variable {I J P : Type} [DecidableEq I] [DecidableEq J]

def w492574 (G : Type) [SMul G I] (T : (V → X) → ℚ) (u : V) (c : X → I) : Prop :=
  ∀ g : G, ∃ r : V → X → X, (∀ x : V → X, T (fun v => r v (x v)) = T x) ∧ ∀ a, c (r u a) = g • c a

def v959090 (A : Finset I) (T : (V → X) → ℚ) (u : V) (c : X → I) (x : V → X) : ℚ := if c (x u) ∈ A then T x else 0

abbrev w935739 (p : P) (y : V → P) : Option V → P := fun o => o.elim p y

abbrev w166104 (q p : P) (y : V → P) : Option (Option V) → P := w935739 q (w935739 p y)

def v224196 (T : (V → X) → ℚ) (u : V) (c : X → I) (z : Option (Option V) → X × I) : ℚ :=
  if c (z (some (some u))).1 = (z (some none)).2 ∧ c (z (some (some u))).1 = (z none).2
    then T fun v => (z (some (some v))).1 else 0

def v224228 {G : Type} [SMul G I] (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I)
    (z : Option (Option V) → (X × I) × J) : ℚ :=
  if (∀ v, (z (some (some v))).2 = (z (some (some u))).2) ∧ c (z (some (some u))).1.1 = (z (some none)).1.2 ∧
      w (z (some (some u))).2 • c (z (some (some u))).1.1 = (z none).1.2
    then T fun v => (z (some (some v))).1.1 else 0

end w357961.v174784.w647763

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
