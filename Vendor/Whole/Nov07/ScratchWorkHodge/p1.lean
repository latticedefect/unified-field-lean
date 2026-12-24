-- MOVED from intake/raw/scratch_2026-11-07/work_hodge/p1.lean: the three lemmas of that older draft that the later file,
-- Vendor/Nov07/NaturalHodgeWiring.lean, does not have. Of the lemmas they cite, two carry `_vendored` there.
import Vendor.Nov07.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

open RH.BrandtTower Matrix

variable {p : ℕ} (B : BrandtTower p)

/-- A real multiple of the photon, as a complex vector, is the multiple. -/
lemma unitPhoton_eq (c : ℝ) : (c • photon B.H : Fin B.H → ℂ) = c • photon B.H := rfl

/-- The photon coefficient of a real multiple of the photon. -/
lemma pc_smul_photon (r : ℝ) : pc B (r • photon B.H) = r * B.mass := by
  rw [pc_smul, pc_photon_vendored]

/-- The photon projection keeps the photon coefficient. -/
lemma pc_photonProj (hH : 0 < B.H) (u : Fin B.H → ℂ) : pc B (photonProj B u) = pc B u := by
  have hm := B.mass_pos hH
  rw [photonProj_apply_vendored, pc_smul, pc_photon_vendored]; field_simp

end RH.NaturalHodgeWiring
