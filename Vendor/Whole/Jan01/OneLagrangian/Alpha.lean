import Vendor.Whole.Jan01.OneLagrangian.Waves
import Vendor.Whole.Jan01.OneLagrangian.Charge
import Vendor.Whole.Dec26.LightCoupling.TwelveRound
import Vendor.Whole.Dec31.AlphaNetwork.FromNetwork
import Vendor.Whole.Dec24.GravityLaw.Linearised.Newton

/-!
# `α` in the Lagrangian: what each standing wave of light holds, and the strength of the force between two charges

Tom, 2027-01-01: "so the maxwell lorenzt and then connect to alpha wave mechanism please".

**In plain words.** The action on the 24 ways has one number put in, the cost `κ` of light's angles. Tom's wave mechanism has one number come out, `α`: a cell is a cavity, its light is a set of standing waves, the walls pin seven of the 144, and `α` is what one open wave holds of the one unit that they share (`RH.OneUnit`, `RH.TwelveRound`, `RH.DrumWalls`). Here the two numbers are one.

* **The cost is `1/α`.** With `κ = β/96π` Maxwell's equation is the one of the books, `∂_ν F_μν = −4πα i j_μ` with `α = 1/β` (**`gauss_units`**). Two charges push each other with `α q q'/r²` (**`coulomb`**, from `lorentz`), and the flux out of a charge is `4πα q` (`atRest_flux`).
* **Every standing wave costs `1/α`.** Measure what a wave has in it without the strength, as `1/16π` of its field squared. Then each standing wave of light, whatever its length, costs `β` times what it has in it (**`wave_costs`**). So a wave with its two quarters (`two_quarters`) holds `1/β = α` on the mean (**`holds_eq`**). This is the share of `RH.OneUnit`, and it is light's.
* **The force is in the waves.** What two currents cost together beyond each alone is `α` times a sum over the standing waves that both touch (**`force_is_waves`**, from `Waves.lean`).
* **The cell.** Its twelve contacts are the twelve ways of space in the action (`contacts_are_ways`). Light in at one and out at another gives 144 patterns, less the seven standing waves that the walls pin: 137 (`open_137`). If the open waves hold one unit together, fifteen of them going from place to place by the network at 167, then `β` obeys the equation for `α` (**`cell_is_alpha`**), and it is the network's number (**`alpha_of_waves`**).

**What it teaches.** Why a share of the unit is the strength of the charge. Both are the cost of light turned over: a stiff light answers a charge little, and holds little. So "a wave holds `α`" and "two charges push with `α`" are one statement about `κ`.

**What is put in.** That the open waves of a cell hold one unit together (`Unit.lean`: because no light is lost); that the network at 167 is there, with fifteen values (`Hop.lean`: it is inside the cell, and not fifteen of the ways, as it is said here), and `δ`. That the 137 have to do with this light is proved in `Cell.lean`: they are the patterns that it can carry, and the seven left out are dark to it, which are not the seven that the walls pin (`RH.DrumWalls.standing_blocked`). So the chain is whole from the cost to the force and from the cell to the number, and the cell is the reading that joins them. Not here either: that the sum over the waves of a large lattice is `1/r²`; `coulomb` takes the field of a charge at rest as it is in the continuum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Matrix Filter Topology RH.ThesisDirac RH.GravityLaw RH.GravityLaw.Linearised MeasureTheory
open RH.ThesisCh12.Maxwell (e)
open RH.GapSurvival (spec167)
open RH.DressedLight (Dressed steps)
open RH.TwelveRound (contacts ring48)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The cost of light is `1/α` -/

/-- **The cost of the angles for the strength `1/α = β`**: one over `96π` of it. -/
def strength (β : ℝ) : ℝ := β / (96 * Real.pi)

theorem strength_pos {β : ℝ} (h : 0 < β) : 0 < strength β := div_pos h (by positivity)

/-- **With that cost Maxwell's equation is the one of the books**: `∂_ν F_μν = −4πα · i j_μ`, in Gauss's units. So the `α` of the cost is the fine-structure constant. -/
theorem gauss_units {β : ℝ} (hβ : 0 < β) (D : Fin 4 → ℝ) (j : Fin 4 → ℂ) :
    (∀ μ, ((4 * strength β * D μ : ℝ) : ℂ) = -(Complex.I / 6) * j μ) ↔ ∀ μ, (D μ : ℂ) = -((4 * Real.pi * β⁻¹ : ℝ) : ℂ) * (Complex.I * j μ) := by
  have b : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have p : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine forall_congr' fun μ => ?_
  rw [strength]; push_cast
  constructor
  · intro h
    have h' : (D μ : ℂ) = 24 * Real.pi / β * (4 * (β / (96 * Real.pi)) * D μ) := by field_simp; ring
    rw [h', h]; field_simp; ring
  · intro h
    rw [h]; field_simp; ring

/-! ## 2. Coulomb's law -/

/-- The potential of a charge `q` at rest at the origin: `−qα/r` in the place of time, with the time going the other way in the signs `−, +, +, +`. -/
def atRest (α q : ℝ) (x : Coord 4) : Coord 4 := Pi.single 0 (static (pointMass (q * α)) x)

theorem atRest_zero (α q : ℝ) : (fun z => atRest α q z 0) = static (pointMass (q * α)) := by funext z; simp [atRest]

theorem atRest_succ (α q : ℝ) (i : Fin 3) : (fun z => atRest α q z i.succ) = fun _ => 0 := by funext z; simp [atRest]

theorem pointMass_diff (M : ℝ) {x : Coord 4} (hx : space x ≠ 0) : DifferentiableAt ℝ (pointMass M) (space x) := (contDiffAt_pointMass hx M).differentiableAt (by norm_num)

theorem atRest_diff (α q : ℝ) {x : Coord 4} (hx : space x ≠ 0) : DifferentiableAt ℝ (atRest α q) x := by
  refine differentiableAt_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [atRest_zero]; exact (pointMass_diff _ hx).comp x space.differentiableAt
  · rw [atRest_succ]; exact differentiableAt_const _

/-- **Its field**: `qα x/r³`, and no other part. -/
theorem atRest_field (α q : ℝ) {x : Coord 4} (hx : space x ≠ 0) (i : Fin 3) :
    field (atRest α q) i.succ 0 x = q * α * space x i / radius (space x) ^ 3 ∧ ∀ j : Fin 3, field (atRest α q) i.succ j.succ x = 0 := by
  constructor
  · rw [field, atRest_zero, atRest_succ, coordPartial_static_succ (pointMass_diff _ hx), coordPartial_pointMass hx]
    simp [coordPartial]
  · intro j; rw [field, atRest_succ, atRest_succ]; simp [coordPartial]

/-- **Gauss's law for it**: the field straight out, times the area of the sphere, is `4πα q`: the `4πα` of `gauss_units`. -/
theorem atRest_flux (α q : ℝ) {x : Coord 4} (hx : space x ≠ 0) :
    (∑ i : Fin 3, field (atRest α q) i.succ 0 x * (space x i / radius (space x))) * (4 * Real.pi * radius (space x) ^ 2) = 4 * Real.pi * α * q := by
  have r0 := radius_ne hx
  have s : space x 0 ^ 2 + space x 1 ^ 2 + space x 2 ^ 2 = radius (space x) ^ 2 := (Real.sq_sqrt (radius_sq_pos hx).le).symm
  simp only [(atRest_field α q hx _).1, Fin.sum_univ_three]
  have k : q * α * space x 0 / radius (space x) ^ 3 * (space x 0 / radius (space x)) + q * α * space x 1 / radius (space x) ^ 3 * (space x 1 / radius (space x)) + q * α * space x 2 / radius (space x) ^ 3 * (space x 2 / radius (space x)) =
      q * α * (space x 0 ^ 2 + space x 1 ^ 2 + space x 2 ^ 2) / radius (space x) ^ 4 := by field_simp
  rw [k, s]; field_simp

/-- **Coulomb's law**: a charge `q'` whose path obeys the Euler–Lagrange equations of its Lagrangian in the field of a charge `q` at rest is pushed away from it by `α q q'/r²`, in real time. -/
theorem coulomb (α q : ℝ) {m : ℝ} (hm : m ≠ 0) (q' : ℝ) {x u : ℝ → Coord 4} (h0 : ∀ t, space (x t) ≠ 0) (hx : ∀ t, HasDerivAt x (u t) t)
    (h : ∀ t i, HasDerivAt (fun s => coordPartial i (fun w => lagr e m q' (atRest α q) (x s) w) (u s)) (coordPartial i (fun z => lagr e m q' (atRest α q) z (u t)) (x t)) t) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => m * u s i.succ) (α * (q * q') * space (x t) i / radius (space (x t)) ^ 3 * u t 0) t := by
  have he : ∀ i, e i ≠ 0 := fun i => by fin_cases i <;> simp [e]
  have L := ((lorentz he hm q' (fun t => atRest_diff α q (h0 t)) hx).1 h t i.succ).const_mul m
  refine L.congr_deriv ?_
  have e1 : e i.succ = 1 := by fin_cases i <;> rfl
  rw [Fin.sum_univ_succ, (atRest_field α q (h0 t) i).1, Finset.sum_eq_zero fun j _ => by rw [(atRest_field α q (h0 t) i).2 j, zero_mul], e1]
  field_simp; ring

/-! ## 3. What each standing wave holds -/

/-- **What a standing wave has in it**, with no strength in the measure: its part of `1/(16π)` of the field squared. -/
def content {S : Type*} [AddCommGroup S] [Fintype S] {d : Way →+ S} (W : Standing d) (θ : S → Way → ℝ) (n : Fin W.N) : ℝ := W.μ n / (64 * Real.pi) * pair θ (W.φ n) ^ 2

/-- **Every wave of light costs `1/α` times what it has in it**, whatever its length. -/
theorem wave_costs {S : Type*} [AddCommGroup S] [Fintype S] {d : Way →+ S} (W : Standing d) (β : ℝ) {θ : S → Way → ℝ} (hθ : Back d θ) :
    strength β * lightCost d θ = β * ∑ n, content W θ n := by
  rw [cost_of_waves W hθ, strength, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have := Real.pi_ne_zero
  exact Finset.sum_congr rfl fun n _ => by rw [content]; field_simp; ring

/-- Two waves of one length, a quarter of a wave apart, are one complex number, and what they have in them is its square. -/
theorem two_quarters {S : Type*} [AddCommGroup S] [Fintype S] {d : Way →+ S} (W : Standing d) (θ : S → Way → ℝ) {n m : Fin W.N} (h : W.μ n = W.μ m) :
    content W θ n + content W θ m = ‖(√(W.μ n / (64 * Real.pi)) : ℂ) * (pair θ (W.φ n) + Complex.I * pair θ (W.φ m))‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (W.pos n) (by positivity)), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, content, content, ← h]
  simp; ring

/-- What such a wave holds on the mean, if what it has in it is weighed by `e^{−c · content}`. -/
def holds (c : ℝ) : ℝ := (∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-(c * ‖z‖ ^ 2))) / ∫ z : ℂ, Real.exp (-(c * ‖z‖ ^ 2))

/-- **A wave with the cost `c` holds `1/c`.** So every wave of light holds `α`. -/
theorem holds_eq {c : ℝ} (hc : 0 < c) : holds c = 1 / c := by
  have h1 := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := c) (by norm_num) (by norm_num) hc
  have h0 := Complex.integral_exp_neg_mul_rpow (p := 2) (b := c) (by norm_num) hc
  have e1 : ∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-(c * ‖z‖ ^ 2)) = Real.pi / c ^ 2 := by
    have : ∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-(c * ‖z‖ ^ 2)) = ∫ z : ℂ, ‖z‖ ^ (2 : ℝ) * Real.exp (-c * ‖z‖ ^ (2 : ℝ)) :=
      integral_congr_ae (Eventually.of_forall fun z => by simp only [Real.rpow_two]; ring_nf)
    rw [this, h1, show -((2 : ℝ) + 2) / 2 = -(2 : ℝ) by norm_num, show ((2 : ℝ) + 2) / 2 = 2 by norm_num, Real.Gamma_two, Real.rpow_neg hc.le, Real.rpow_two]; field_simp
  have e0 : ∫ z : ℂ, Real.exp (-(c * ‖z‖ ^ 2)) = Real.pi / c := by
    have : ∫ z : ℂ, Real.exp (-(c * ‖z‖ ^ 2)) = ∫ z : ℂ, Real.exp (-c * ‖z‖ ^ (2 : ℝ)) :=
      integral_congr_ae (Eventually.of_forall fun z => by simp only [Real.rpow_two]; ring_nf)
    rw [this, h0, show -(2 : ℝ) / 2 = -(1 : ℝ) by norm_num, show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, Real.rpow_neg hc.le, Real.rpow_one]; field_simp
  have := Real.pi_pos
  rw [holds, e1, e0]; field_simp

/-- **The force between two currents is `α` times a sum over the standing waves of light that both touch.** -/
theorem force_is_waves {S : Type*} [AddCommGroup S] [Fintype S] {d : Way →+ S} (W : Standing d) {β : ℝ} (hβ : 0 < β) (J J' : S → Way → ℝ) :
    -∑ n, pair J (W.φ n) * pair J' (W.φ n) / (3 * strength β * W.μ n) = -(32 * Real.pi * β⁻¹) * ∑ n, pair J (W.φ n) * pair J' (W.φ n) / W.μ n := by
  have p := Real.pi_ne_zero
  rw [neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [strength]
  rcases eq_or_ne (W.μ n) 0 with h | h
  · rw [h]; simp
  · field_simp; ring

/-! ## 4. The cell -/

/-- **The twelve contacts of a cell are the twelve ways of space**: the ways of the action with no step in time. -/
theorem contacts_are_ways : ways.filter (fun v => v 0 = 0) = (contacts 2).image fun c => ![0, c 0, c 1, c 2] := by decide +kernel

/-- **How many waves a cell has open**: light comes in by one contact and goes out by another, `12 × 12` patterns, less the seven standing waves that the walls pin. -/
def openWaves : ℤ := ((contacts 2).card : ℤ) ^ 2 - (ring48 2 0 1 + ring48 2 1 0 + ring48 2 1 1) / 48

theorem open_137 : openWaves = 137 := RH.TwelveRound.ringing_137

/-- **The open waves of a cell hold one unit**: fifteen of them go over from place to place by the network at 167, which takes `λ` off their cost, the others stand still, and `δ` is what the network's digits add. -/
def CellHoldsOne (δ β : ℝ) : Prop := 3 < β ∧ ((openWaves : ℝ) - 15 + δ) * holds β + ∑ i, holds (β - spec167 i) = 1

/-- **That is the equation for `α`.** -/
theorem cell_is_alpha {δ β : ℝ} : CellHoldsOne δ β ↔ Dressed (137 + δ) β := by
  have E : ∀ _ : 3 < β, ((openWaves : ℝ) - 15 + δ) * holds β + ∑ i, holds (β - spec167 i) = (137 + δ - 15) / β + ∑ i, 1 / (β - spec167 i) := fun h3 => by
    rw [open_137, holds_eq (by linarith), Finset.sum_congr rfl fun i _ => holds_eq (RH.OneUnit.hop_pos h3 i)]; push_cast; ring
  constructor
  · rintro ⟨h3, h⟩; exact (RH.OneUnit.one_unit h3).2 ((E h3).symm.trans h)
  · intro h; exact ⟨h.1, (E h.1).trans ((RH.OneUnit.one_unit h.1).1 h)⟩

/-- **`α` from the waves of a cell, in the Lagrangian.** There is exactly one strength at which the open waves of a cell hold one unit; it is the network's number, `1/α = 137.035999083999997850019…`; and with it the action of the ways gives Maxwell's equation with `4πα`. -/
theorem alpha_of_waves : ∃ β : ℝ, CellHoldsOne RH.AlphaNetwork.deltaNet β ∧ (∀ y, CellHoldsOne RH.AlphaNetwork.deltaNet y → y = β) ∧
    (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 ∧
    ∀ {A : Coord 4 → Coord 4}, ContDiff ℝ 2 A → ∀ {η χ : Coord 4 → Fin 4 → ℂ} {x : Coord 4}, ContinuousAt η x → ContinuousAt χ x →
      ((∀ v ∈ ways, Tendsto (fun a : ℝ => (((6 * strength β * feel (spaced a) (phase A a) x v : ℝ) : ℂ) + Complex.I * ((a : ℂ) ^ 3 * flow (spaced a) η χ (phase A a) x v)) / (a : ℂ) ^ 3) (𝓝[≠] 0) (𝓝 0)) ↔
        ∀ μ, ((∑ ν, coordPartial ν (field A μ ν) x : ℝ) : ℂ) = -((4 * Real.pi * β⁻¹ : ℝ) : ℂ) * (Complex.I * current η χ x μ)) := by
  obtain ⟨β, h3, hβ, hu, lo, hi, -⟩ := RH.AlphaNetwork.alpha_from_network
  have c : ((RH.AlphaDigits.NB6 - RH.AlphaDigits.bFrust : ℤ) : ℝ) = 137 := by rw [RH.AlphaDigits.NB6_eq, RH.AlphaDigits.bFrust_eq]; norm_num
  refine ⟨β, cell_is_alpha.2 ⟨h3, ?_⟩, fun y hy => ?_, lo, hi, fun hA _ _ _ hη hχ => ?_⟩
  · rw [RH.DressedLight.steps_eq_trace h3]; rw [c] at hβ; linarith
  · obtain ⟨y3, hy⟩ := cell_is_alpha.1 hy
    refine hu y y3 ?_
    rw [RH.DressedLight.steps_eq_trace y3] at hy; rw [c]; linarith
  · rw [maxwell (strength β) hA hη hχ]
    exact gauss_units (by linarith) _ _

end RH.OneLagrangian

#print axioms RH.OneLagrangian.gauss_units
#print axioms RH.OneLagrangian.coulomb
#print axioms RH.OneLagrangian.atRest_flux
#print axioms RH.OneLagrangian.wave_costs
#print axioms RH.OneLagrangian.two_quarters
#print axioms RH.OneLagrangian.holds_eq
#print axioms RH.OneLagrangian.force_is_waves
#print axioms RH.OneLagrangian.contacts_are_ways
#print axioms RH.OneLagrangian.cell_is_alpha
#print axioms RH.OneLagrangian.alpha_of_waves
