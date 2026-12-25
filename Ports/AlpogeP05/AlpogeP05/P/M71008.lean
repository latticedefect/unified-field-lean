module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M71008.lean`, readable `P/AbcPolynomialMethod/VanishingRuleSystems/PrimeSubmodule.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M57832  -- PORT: their `P.M57832`
public import AlpogeP05.P.M36453  -- PORT: their `P.M36453`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961.w560388

def w128737 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : w300491 (ZMod (p ^ n))) : w846893.w300491 p (Fin 7) K :=
  w846893.w664217 p K fun l => ((z l).val : ℤ)

def w124998 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    w667447 (w300491 (ZMod (p ^ n))) → Submodule K (w846893.w461399 p (w846893.w949607 n) K N)
  | .t z T θ => w846893.w181772 p (w846893.w949607 n) K N (w846893.w084218 (w846893.w949607 n) K (w128737 p K z) (w846893.w502878 T) (θ * N))
  | .c ω γ => w846893.w181772 p (w846893.w949607 n) K N (w846893.w240864 p (w846893.w949607 n) K (fun l => (ω l : ℝ)) (γ * N))

def w850890 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def w375464 : w453802 := fun p _ n N x y =>
  w850890 (x.eval (w124998 p (w080701.w702044 p) n N)) (y.eval (w124998 p (w080701.w702044 p) n N)) /
    Module.finrank (w080701.w702044 p) (w846893.w461399 p (w846893.w949607 n) (w080701.w702044 p) N)

end w357961.w560388

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
