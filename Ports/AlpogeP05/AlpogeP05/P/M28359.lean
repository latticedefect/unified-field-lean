module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M28359.lean`, readable `P/GaloisGaussianGeometry/MassAdditivity/EEqMass.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M32461  -- PORT: their `P.M32461`
public import AlpogeP05.P.M98024  -- PORT: their `P.M98024`
import AlpogeP05.P.M35400  -- PORT: their `P.M35400`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem v746865.w379865 (A : v746865) {k} (E E' E'' : w904492.v999155 A.M k) (I I' : Finset v642603) (hI : Disjoint I I')
    (h : ∀ v a, v747052.v968609 (w127576 w142571.v818032 A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, v747052.v968609 (w127576 w142571.v818032 A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).v892529 p = (E.h A.mass).v892529 p ⊞₂ (E'.h A.mass).v892529 p :=
  w904492.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
