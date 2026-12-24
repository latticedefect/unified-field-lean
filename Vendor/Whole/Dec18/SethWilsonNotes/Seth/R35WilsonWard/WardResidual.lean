import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonWard.WardGram
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterPair

set_option autoImplicit false
set_option maxHeartbeats 220000

open StatementsV3 R35.Spokes

namespace R35.Ward

variable {L n : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

/-- The signed gain measures the before-and-after difference in the
actual Wilson second moments, with all signed Gram entries included. -/
theorem gain_residual (g : Fin n → Ω) (u : Fin n → C(Ω, ℝ)) {F : Ω → ℝ}
    (hf : Continuous F) :
    gain β g u F = E β (fun U => F U ^ 2) -
      E β (fun U => (F U - current β g u U) ^ 2) := by
  let Z := current β g u
  have hz : Continuous Z := current_cont β g u
  have hx : Continuous (fun U => F U * Z U) := hf.mul hz
  have hc : Continuous (fun U => F U * Z U + F U * Z U) := hx.add hx
  have hq : Continuous (fun U => Z U * Z U) := hz.mul hz
  have he (U : Ω) : (F U - Z U) ^ 2 =
      F U ^ 2 - ((F U * Z U + F U * Z U) - Z U * Z U) := by ring
  have hs : Continuous (fun U => F U ^ 2) := hf.pow 2
  have hd : Continuous (fun U => (F U * Z U + F U * Z U) - Z U * Z U) := hc.sub hq
  change gain β g u F = _ - E β (fun U => (F U - Z U) ^ 2)
  rw [funext he, expect_sub β hs hd, expect_sub β hc hq, expect_add β hx hx]
  unfold Z gain
  rw [current_entry β g u hf, current_square]
  ring

end R35.Ward
