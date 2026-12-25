module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M04108.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/CardIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M69452  -- PORT: their `P.M69452`
public import AlpogeP05.P.M09732  -- PORT: their `P.M09732`
import AlpogeP05.P.M67106  -- PORT: their `P.M67106`
import AlpogeP05.P.M77897  -- PORT: their `P.M77897`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal
noncomputable section
namespace w357961.w792033
open w903466 w081155
universe u

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 w611393 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem w600179 (hm : M.v296260 = 1) (w573381 : w803745 v) (h : M.Indep 𝒲 w611393) (c : v747052.v556251 𝒲)
    (c' : v747052.v556251 w611393) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ w611393 Unit)
    (β : κ → ℝ) : w083718 v (fun i => y i ⊞₂ z) β = w083718 v y β + Fintype.card ρ * z.v463997 := by
  refine le_antisymm (by simpa only [w661912 z] using w237225 hm w573381 z y β) ?_
  rw [w076941 hm w573381, w076941 hm w573381, ← w331419.w476205, ← w560912.w115079]
  refine w560912.w661957 (w560912.w139756 fun a b => ?_)
  rw [w051043, w051043, w322504.w518136, w828466, ← h.w723771 c c' _ (fun i => hy i _) (hz b),
    ← w828466]
  refine w646740 v fun i => ?_
  rw [add_sub_right_comm]
  exact w560912.w570824 _ _ _ _

end w357961.w792033

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
