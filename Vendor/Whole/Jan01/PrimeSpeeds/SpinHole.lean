import Vendor.Whole.Jan01.PrimeSpeeds.SpinCrystal
import Vendor.Whole.Jan01.PrimeSpeeds.Speeds
import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic

/-!
# A spinning hole has a hand and no up or down: its spin does not make the diode

`SpinCrystal.lean`: a spin does not tell ahead from behind on the crystal; a push does. Here is the same for the chain's spinning node itself, the Kerr hole (`RH.GravityLaw.Horizon.kerrBL`).

* **`kerr_up_down`**: the Kerr metric is unchanged by `θ ↦ π − θ`: the spinning hole is the same above and below its equator, the two ends of its axis alike. (The same for the tree's Kerr fields: `RH.GravityLaw.KerrWhole`, `θ ↦ π − θ` alone leaves them unchanged.)
* **`kerr_hand`**: turning the spin round, `a ↦ −a`, changes the sign of the component that mixes time with the angle round the axis and leaves the diagonal of the metric unchanged: the spin is a hand, a sense of turning.
* **`push_is_boost`**: the push of six to one is the boost with the Doppler factor six: `(A − B)/(A + B) = spd 6 = tanh(½ log 6)`, `4β = log 6`.

**What it teaches.** "The gravitomagnetic dipole creates this asymmetry" (§9.1.4) does not hold: the gravitomagnetic field of a spinning hole is the same at both poles. The hand it gives is the one `RH.MassRule.TurnHand` found (`every_turn`, `mass_is_rate`): a rotation of the colours about the time axis. The up and down of time needs a push along the axis, a thing of another kind.

**Triviality check.** `kerr_up_down` is `sin(π − θ) = sin θ`, `cos²(π − θ) = cos²θ`; `kerr_hand` reads off the components.

**What it is not.** A derivation of the push. What it removes is the spin as its source.
-/

set_option autoImplicit false

namespace RH.PrimeSpeeds.Diode

open Real RH.GravityLaw.Horizon

/-- **The Kerr metric is the same above and below its equator**: `θ ↦ π − θ` leaves every component unchanged. -/
theorem kerr_up_down (M a : ℝ) (p q : RH.GravityLaw.Coord 4) (h1 : q 1 = p 1) (h2 : q 2 = π - p 2) : kerrBL M a q = kerrBL M a p := by
  simp only [kerrBL, Sig, h1, h2, sin_pi_sub, cos_pi_sub, neg_sq]

/-- **Its spin is a hand**: turning the spin round, `a ↦ −a`, turns round the component that mixes time and the angle round the axis, and leaves the diagonal unchanged. -/
theorem kerr_hand (M a : ℝ) (p : RH.GravityLaw.Coord 4) :
    (kerrBL M (-a) p 0 3 = -kerrBL M a p 0 3 ∧ kerrBL M (-a) p 3 0 = -kerrBL M a p 3 0) ∧ ∀ i : Fin 4, kerrBL M (-a) p i i = kerrBL M a p i i := by
  refine ⟨⟨by simp [kerrBL, Sig]; ring, by simp [kerrBL, Sig]; ring⟩, fun i => ?_⟩
  fin_cases i <;> simp [kerrBL, Sig, Del]

/-- **The push of six to one is a boost with the Doppler factor six**: with `e^{4β} = 6`, ahead less behind over ahead and behind is the speed of `6`, `tanh(½ log 6)`. -/
theorem push_is_boost {β : ℝ} (h : Real.exp (4 * β) = 6) :
    (let A := ∑ s ∈ Thermo47.cuboct.filter (fun s => 0 < dot s (1, 1, 1)), Real.exp (β * dot s (1, 1, 1))
     let B := ∑ s ∈ Thermo47.cuboct.filter (fun s => dot s (1, 1, 1) < 0), Real.exp (β * dot s (1, 1, 1))
     (A - B) / (A + B)) = spd (6 : ℝ) ∧ spd (6 : ℝ) = Real.tanh (RH.BoostRotation.rapidity 6) ∧ 4 * β = Real.log 6 := by
  refine ⟨?_, spd_eq_tanh (by norm_num), by rw [← h, Real.log_exp]⟩
  rw [(six_one_push β).2 h]; norm_num [spd]

end RH.PrimeSpeeds.Diode
