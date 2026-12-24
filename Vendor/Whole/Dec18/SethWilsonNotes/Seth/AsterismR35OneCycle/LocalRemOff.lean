import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.FaceRemOff
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.LocalFace

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Face

/-- Integrability of the actual mixed numerator for any nonnegative exponent. -/
theorem wilson_mixed_integrable {L : ℕ} [NeZero L] {p : ℝ} {μ ν : Fin 4}
    (hL : 2 ≤ L) (β : ℝ) (hp : 0 ≤ p) (x : LatticeSite L) (hμν : μ ≠ ν) :
    Integrable (fun U => |mixed x μ ν (density β x μ ν) U| ^ p *
      Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) := by
  simp only [mixed_density hL β x hμν]
  exact wilson_face_integrable β hp x μ ν

/-- A volume-independent bound under the full Wilson law for this one mixed face. -/
theorem wilson_local_remOff {L : ℕ} [NeZero L] {β p : ℝ} {μ ν : Fin 4}
    (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) :
    wilsonExpectation 2 L β (fun U => |mixed x μ ν (density β x μ ν) U| ^ p) ≤
      Real.exp (6 * β) / Zβ (6 * β) * (readings β x μ ν p).remOff p ^ p := by
  simp only [mixed_density hL β x hμν, remOff_eq hL hβ x hμν]
  exact wilson_face_local_moment hL hβ hp x hμν

end R35.Face
