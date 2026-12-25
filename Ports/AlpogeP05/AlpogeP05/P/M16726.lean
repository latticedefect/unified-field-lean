-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M16726.lean`, readable `P/AbcPolynomialMethod/NullSpaceVanishing/PrimeDepCondition2.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
import AlpogeP05.P.M35199  -- PORT: their `P.M35199`

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def w518481 (x x' : w689164 (w667447 ι V)) : ℝ :=
  ((Module.finrank (w080701.w702044 p) (w465421 p dep N y x') : ℝ) -
    Module.finrank (w080701.w702044 p) (w465421 p dep N y x ⊓ w465421 p dep N y x' : Submodule _ _)) /
    Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N)
end

def v739701 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : w689164 (w667447 ι V)),
  x.eval (w124998 p dep N y) = (w465421 p dep N y x).dualAnnihilator ∧
  w726233 p dep N y x x' = w518481 p dep N y x x' ∧
  0 ≤ w726233 p dep N y x x' ∧ w726233 p dep N y x x' ≤ 1 ∧
  (w465421 p dep N y x' ≤ w465421 p dep N y x → w726233 p dep N y x x' = 0) ∧
  w726233 p dep N y x x'' ≤ w726233 p dep N y x x' + w726233 p dep N y x' x'' ∧
  w726233 p dep N y x (x' ⊓ x'') ≤ w726233 p dep N y x x' + w726233 p dep N y x x'' ∧
  w726233 p dep N y (x ⊔ x') x'' ≤ w726233 p dep N y x x'' + w726233 p dep N y x' x''

def w713533 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : w689164 (w667447 ι V)) (F : v129527 (w080701.w702044 p) dep),
  ev (w080701.w702044 p) dep (w664217 p (w080701.w702044 p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ w240864 p dep (w080701.w702044 p) 1 (θ * N), ∃ h : F * G ∈ w722469 p dep (w080701.w702044 p) N,
      (⟨F * G, h⟩ : w722469 p dep (w080701.w702044 p) N) ∈ w465421 p dep N y x') →
  (Module.finrank (w080701.w702044 p) (w240864 p dep (w080701.w702044 p) 1 (θ * N)) : ℝ) /
      Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N) ≤
    w726233 p dep N y (.atom (.t v Finset.univ θ)) x'

end w439130.w949381

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
