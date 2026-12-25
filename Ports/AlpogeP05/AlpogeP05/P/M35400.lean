module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M35400.lean`, readable `P/Framework/BinaryFormFiltrations/LocalConditionsAtPoints/Indep.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M26028  -- PORT: their `P.M26028`
public import AlpogeP05.P.M17294  -- PORT: their `P.M17294`
import AlpogeP05.P.M54693  -- PORT: their `P.M54693`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), v747052.v968609 𝒰 ι S → v747052.v968609 𝒰' κ T →
    w322504.w553964 (M := M) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : v999155 M k)
    (hE : ∀ v a, v747052.v968609 𝒰 Unit ((E.z v).step a)) (w745764 : ∀ v a, v747052.v968609 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.v565840.v892529 p = E.v565840.v892529 p ⊞₂ E'.v565840.v892529 p := by
  let D : v999155 M k :=
    { E'' with R := fun v => E.R v + E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges : E''.v565840.v892529 p = D.v565840.v892529 p := by
    simpa [w560912.w352774] using w519466 D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, w560912.w352774]) (by simp) p 1 one_ne_zero
  exact ranges.trans (w689281.w192698.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, w745764, hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end w904492
end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
