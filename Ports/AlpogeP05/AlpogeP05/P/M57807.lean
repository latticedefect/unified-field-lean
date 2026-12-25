module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M57807.lean`, readable `P/Framework/PointHyperplaneModels/SL2Representations/OnePointIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M64412  -- PORT: their `P.M64412`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Polynomial
noncomputable section
namespace w357961.w080701.w598954

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem w489955 (f g : k[X]) : w555703 (f.map φ) (g.map φ) = w555703 f g := by
  simp [w555703]

theorem w165818 (l : OnePoint k) (f g : k[X]) : w465446 (l.map φ) (f.map φ) (g.map φ) = (w465446 l f g).map φ := by
  cases l <;> simp [w465446]

theorem w165177 (b : OnePoint k) (D : ℕ) (q : k[X]) : w698702 (b.map φ) D (q.map φ) = w698702 b D q := by
  cases b
  · simp [w698702]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem w275140 (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    w161648 a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = w161648 a b l f g := by
  by_cases h₀ : w465446 l f g = 0 <;> simp [w161648, w489955, w165818, w165177, h₀]

theorem w850233 (x y : k) : v455516 (φ x) (φ y) = (v455516 x y).map φ := by
  by_cases hx : x = 0 <;> simp [v455516, hx]

theorem w564068 (f g : k[X]) (s : OnePoint k) :
    w689577 (f.map φ) (g.map φ) (s.map φ) = (w689577 f g s).map φ := by
  cases s <;> simp [w689577, w489955, w850233]

end w357961.w080701.w598954

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
