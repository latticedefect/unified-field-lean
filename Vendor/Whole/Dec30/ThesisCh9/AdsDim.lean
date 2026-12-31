import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke

/-!
# The boundary dimension of a Hecke rung: `d = 2q/(q − 1)`

The AdS–Schwarzschild horizon equation in boundary dimension `d` is `(d − 2)` times the Hecke factor `1 − λρ + qρ²` exactly when
`q = d/(d − 2)` (`RH.HorizonHecke.degree`). This file holds the inverse, `adsDim q = 2q/(q − 1)`, with `degree (adsDim q) = q`.

It was in `ThesisCh9/GapFloor.lean` (join 474) and moved here on 2026-12-30 (Tom: "see what we need and see how it builds in the
tree more elegantly"). It needs only `RH.HorizonHecke`, about 0.6 GB of compiled modules. GapFloor's imports, the Serre chain,
are about 10 GB, and everything that used `adsDim` had to load them. GapFloor imports this file, so its users see the same names.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh9

/-- The boundary dimension whose AdS–Schwarzschild horizon equation has Hecke degree `q`: `d = 2q/(q − 1)`. -/
def adsDim (q : ℝ) : ℝ := 2 * q / (q - 1)

theorem two_lt_adsDim {q : ℝ} (hq : 1 < q) : 2 < adsDim q := by
  unfold adsDim
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem degree_adsDim {q : ℝ} (hq : 1 < q) : RH.HorizonHecke.degree (adsDim q) = q := by
  unfold RH.HorizonHecke.degree adsDim
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : 2 * q / (q - 1) - 2 = 2 / (q - 1) := by field_simp; ring
  rw [h2]
  field_simp

theorem adsDim_two : adsDim 2 = 4 := by norm_num [adsDim]

theorem adsDim_three : adsDim 3 = 3 := by norm_num [adsDim]

end RH.ThesisCh9
