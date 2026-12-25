module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M55308.lean`, readable `P/Framework/GaussianModelRealization/TaggedFunctionalRealization/SubmoduleSystemSub.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M69624  -- PORT: their `P.M69624`
import AlpogeP05.P.M09162  -- PORT: their `P.M09162`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace w791443
variable {T : Type} [Preorder T] (τ : w791443 T)

theorem w166518.w186651 {τ : w791443 T} (R : τ.w166518) : Nonempty τ.w161366 := by
  have hO : ∀ φ, R.v027228.w333826.w206993 φ Unit = R.v129527 φ := fun φ => (R.w543586 φ Unit).trans (v747052.Sub.w972527 _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.v027228.w333826.w206993 p.2 Unit) = R.v027228.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.v027228.w333826, R.w050328, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.v027228.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.v027228.w604986 ϑ (l, φ) _
  · rw [R.w543586]
    exact R.w778348 φ v l
theorem w186651 : Nonempty τ.w161366 := τ.w958036.elim w166518.w186651
end w791443

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
