module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M11313.lean`, readable `P/Framework/SubmoduleSystems/FiniteMassSystems/IdealInclusionIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M64110  -- PORT: their `P.M64110`
public import AlpogeP05.P.M24813  -- PORT: their `P.M24813`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology
noncomputable section
namespace w357961.w708050
universe u
open w322504
variable {R : Type} [CommRing R] {I : Type} {𝒰 : Ultrafilter I} {M M' : I → w322504.{u} R} {N N' : w322504.{u} R}
  (U : v821677 𝒰 M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w269415 (U' : v821677 𝒰 M' N') {φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) {S T : ∀ i, (M i).Sub ι} (l : U.v500975 S ≤ U.v500975 T) :
    U'.v500975 (fun i => (φ i).app ι (S i)) ≤ U'.v500975 fun i => (φ i).app ι (T i) :=
  (U'.w521594 ι).w595163.2 <| ((U.w521594 ι).w595163.1 l).congr' <|
    h.mono fun i hi => (hi.w622102 (S i) (T i)).symm

theorem w715616 (U' : v821677 𝒰 M' N') {φ : ∀ i, (M i).tov747052.Hom (M' i).tov747052}
    (h : ∀ᶠ i in (𝒰 : Filter I), w289513 (φ i)) {S T : ∀ i, (M i).Sub ι} (e : U.v500975 S = U.v500975 T) :
    U'.v500975 (fun i => (φ i).app ι (S i)) = U'.v500975 fun i => (φ i).app ι (T i) :=
  le_antisymm (w269415 U U' h e.le) (w269415 U U' h e.ge)

end w357961.w708050

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
