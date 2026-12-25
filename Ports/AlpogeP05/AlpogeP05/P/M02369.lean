module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M02369.lean`, readable `P/Framework/FlatPrimeFunctionals/ConvexHullPerimeters/Range.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M82827  -- PORT: their `P.M82827`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961.v174784
variable {V : Type} [Fintype V]

def w295566 (θ : ℝ) (p : v297605) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def v928440 (K : Set v297605) (θ : ℝ) : ℝ := sSup (w295566 θ '' K)

def w772680 (K : Set v297605) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, v928440 K θ) / 2

def w528716 (y : V → v297605) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, v928440 (Set.range y) θ) / 2

def w292643 (y : V → v297605) : ℝ := (∫ θ in Real.pi..2 * Real.pi, v928440 (Set.range y) θ) / 2

end w357961.v174784

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
