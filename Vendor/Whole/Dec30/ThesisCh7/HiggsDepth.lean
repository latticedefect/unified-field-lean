import Vendor.Whole.Dec25.VortexJoins.FrobeniusMass
import Vendor.Whole.Dec30.ThesisCh7.PairInterference

/-!
# The Higgs mass of a Frobenius turn is four times the pair's depth

Tom, 2026-12-30: "see if you can use the e8 and connection to geometry I thought there was something sneaky about one of the
quarks I found out once that is something else really", "base-12 digit table don't be so quick to dismiss", then "Lean and page".

The tree has two readings of one Frobenius pair `(a, q)` with `a² ≤ 4q`.
* `RH.VortexJoins.higgsMass_turnOf` (`Dec25/VortexJoins/FrobeniusMass.lean`) puts the pair on the `SU(2)` torus as the turn
  `turnOf a q = cartan (arccos (a / 2√q))`. Its Higgs mass (`RH.HiggsTorus.higgsMass`, the squared mass of the `W` round that
  Higgs value, `4 sin²` of the angle, `RH.HiggsTorus.massSq_eq`) is `4 − a²/q`.
* `RH.ThesisCh7.pair_min_at` (`PairInterference.lean`) gives the lowest value of the pair factor `1 − at + qt²` as `1 − a²/4q`,
  which is the depth `sin²θ` (`depth_eq_sin_sq`).

**Here.**
* **`higgs_four_depth`**: the Higgs mass of the turn is four times the pair's lowest value.
* **`share_eq_one_sub_mass`**: so the share `a²/4q` is `1 − m²/4`, where `m²` is the Higgs mass of the turn. The golden down-type
  shares of `GoldenAngles.lean` are these shares.
* **`golden_turn_masses`**: the golden turns at `3, 5, 7` have Higgs masses `(10 + φ)/3`, `19/5` and `(23 − 5φ)/7`. These use
  join 569's values `a₃ = φ − 1`, `a₅ = −1`, `a₇ = −2 − φ`.
* **`photon_mass_negative`**: the photon pair `a = q + 1` lies outside the turn's range, since `(q + 1)² > 4q` for `q ≠ 1`. There
  the same expression `4 − a²/q` equals `−4 tan² w_q` (`photon_overshoot`). Read as a squared mass it is negative, a condensate.
  This is a statement about the expression only, not about `turnOf`, whose hypothesis fails there.
* `charm_turn_mass`: at `q = 49` that expression is `−4 (24/7)²` (`wick_at_49`).

**What is a reading and not proved here.** These readings are tested with numbers on the quarks page (`dag/viewer/quarks.html`),
not stated in Lean:
* that the top quark is the Higgs condensate seen through the time cone. Both chapter-7 editions give `m_t = m_H φ^{2/3}`; with
  PDG 2024 the exponent is `0.6668 ± 0.0039`;
* that this `2/3` is the time share of 108 of `E₈`'s roots under the triality projection (`RH.DimensionVelocity.triality_counts`)
  and `log φ` is that projection's typical rapidity (`RH.DimensionVelocity.e8_half`);
* that the base-12 Higgs table counts the 12 roots that triality fixes;
* that the quark steps are these shares and overshoots.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh7

open Real
open scoped goldenRatio

/-- **The Higgs mass of a Frobenius turn is four times the pair's lowest value**: `higgsMass (turnOf a q) = 4 (1 − a²/4q)`,
`RH.VortexJoins.higgsMass_turnOf` with `pair_min_at`. -/
theorem higgs_four_depth {a q : ℝ} (hq : 0 < q) (h : a ^ 2 ≤ 4 * q) :
    RH.HiggsTorus.higgsMass (RH.VortexJoins.turnOf a q) = 4 * (1 - a * (a / (2 * q)) + q * (a / (2 * q)) ^ 2) := by
  rw [RH.VortexJoins.higgsMass_turnOf hq h, pair_min_at a q hq]
  field_simp

/-- **The share is one minus a quarter of the Higgs mass**: `a²/4q = 1 − higgsMass (turnOf a q)/4`. -/
theorem share_eq_one_sub_mass {a q : ℝ} (hq : 0 < q) (h : a ^ 2 ≤ 4 * q) :
    a ^ 2 / (4 * q) = 1 - RH.HiggsTorus.higgsMass (RH.VortexJoins.turnOf a q) / 4 := by
  rw [RH.VortexJoins.higgsMass_turnOf hq h]
  field_simp
  ring

/-- **The golden turns' Higgs masses**: `(10 + φ)/3` at 3, `19/5` at 5, `(23 − 5φ)/7` at 7 (join 569's golden values). -/
theorem golden_turn_masses :
    RH.HiggsTorus.higgsMass (RH.VortexJoins.turnOf (φ - 1) 3) = (10 + φ) / 3 ∧
    RH.HiggsTorus.higgsMass (RH.VortexJoins.turnOf (-1) 5) = 19 / 5 ∧
    RH.HiggsTorus.higgsMass (RH.VortexJoins.turnOf (-2 - φ) 7) = (23 - 5 * φ) / 7 := by
  have hφ := goldenRatio_sq
  have e1 : (φ - 1) ^ 2 = 2 - φ := by linear_combination hφ
  have e3 : (-2 - φ) ^ 2 = 5 + 5 * φ := by linear_combination hφ
  have h1 : (φ - 1) ^ 2 ≤ 4 * 3 := by rw [e1]; linarith [goldenRatio_pos]
  have h2 : (-1 : ℝ) ^ 2 ≤ 4 * 5 := by norm_num
  have h3 : (-2 - φ) ^ 2 ≤ 4 * 7 := by rw [e3]; linarith [goldenRatio_lt_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [RH.VortexJoins.higgsMass_turnOf (by norm_num) h1, e1]; ring
  · rw [RH.VortexJoins.higgsMass_turnOf (by norm_num) h2]; norm_num
  · rw [RH.VortexJoins.higgsMass_turnOf (by norm_num) h3, e3]; ring

/-- **The photon's mass expression is negative**: for `a = q + 1` the expression `4 − a²/q` is `−4 tan² w_q`, and the photon lies
outside the turn's range, `(q + 1)² > 4q`, whenever `q ≠ 1`. -/
theorem photon_mass_negative (q : ℝ) (hq : 0 < q) :
    4 - (q + 1) ^ 2 / q = -4 * tan (WickAngle.wickAngle q) ^ 2 ∧ (q ≠ 1 → 4 * q < (q + 1) ^ 2) := by
  refine ⟨?_, fun h1 => ?_⟩
  · have e : 4 - (q + 1) ^ 2 / q = 4 * (1 - (q + 1) ^ 2 / (4 * q)) := by field_simp
    rw [e, photon_overshoot q hq]
    ring
  · have hne : q - 1 ≠ 0 := sub_ne_zero.2 h1
    have hp : 0 < (q - 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    nlinarith

/-- At `q = 49` the photon's mass expression is `−4 (24/7)²` (`wick_at_49`). -/
theorem charm_turn_mass : (4 : ℝ) - (49 + 1) ^ 2 / 49 = -4 * (24 / 7) ^ 2 := by norm_num

end RH.ThesisCh7
