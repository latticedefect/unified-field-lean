import Vendor.Whole.Jan01.OneLagrangian.Cell
import Vendor.Whole.Jan01.OneLagrangian.Room
import Vendor.Whole.Dec31.ThesisCh10.Action

/-!
# The one unit: what goes into a cell comes out, and `α` is the chance of one way out

Tom, 2027-01-01: "Go after it", of the unit that the open waves of a cell hold together. His derivation chain (§6.1.2) has `α` as the chance, for each bounce, that light leaves by one of the 137 open ways.

**In plain words.** `Alpha.lean` and `Cell.lean` put two things in: that what light can carry in a cell adds up to one, and that the patterns share it alike. Neither has to be put in.

* **The one is that no light is lost.** Let a cell pass light on so that as much goes out over its twelve contacts as comes in (`Keeps`). Then of what comes in at any one contact the parts that go out add up to one (`out_is_one`), and so does the whole pass (**`pass_is_one`**). A pass is a ratio, what goes out to what comes in, so no strength is in it.
* **137 chances.** The patterns of light, those at right angles to all that is dark, have 137 dimensions (`lit_137`). For every pass that loses nothing and has nothing dark in it the chances of the 137 add up to one (**`chances_add_to_one`**), and there are such passes (`such_passes`).
* **The sharing is the state with the most room.** Among all states of one photon over the 137 patterns take the one with the most room, `log det`, the entropy of a wave, together with what it gains by the hop of the network at 167. There is one, no other is as good, and each pattern that stands still holds `1/β` of the photon, where `β` is the equation for `α` (**`alpha_most_room`**). So nothing is shared alike by order: it comes out so, and `1/β` comes out as the price of the one photon.
* **`δ`.** With `δ` in the equation the state at that price has the total `1 − δ/β` (**`alpha_is_one_photon`**): `δα`, three parts in a hundred thousand, of the photon is not in the 137.

**What it teaches.** `α` is a chance: of one photon that passes a cell, the part that goes by one given way. It is small because the ways are many.

**The fifteen places that hop.** Here they are counted among the 137, as the equation has them. They cannot be ways of the cell (`RH.OneLagrangian.not_among_the_ways`): the network is inside. In `Hop.lean` the equation has all 137 ways whole, and the sharing among them is that of the most room with no hop (`ways_share`).

**What is still put in.** That light in a cell is in the state with the most room, and that room is a wave's: with the entropy of particles, `−tr ρ log ρ`, and the same hop a pattern would hold `1/189` (computed). That the hop counts with the strength one against the room, and is `B₂(167)` on fifteen of the patterns. That the price of a pattern is the cost of light in the action, which is how the chance becomes the strength of the charge: the action weighs light by `e^{−β · content}`, and a wave so weighed holds `1/β` (`holds_eq`), as here. And `δ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Finset RH.TwelveRound RH.DrumWalls Matrix
open RH.GapSurvival (spec167)
open scoped ComplexOrder

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## 1. What goes in comes out -/

/-- **A pass through a cell that loses no light**: whatever comes in over the twelve contacts, as much goes out over them. `Ψ (c, c')` is what of the light that comes in at `c` goes out at `c'`. -/
def Keeps (Ψ : Ct × Ct → ℂ) : Prop := ∀ θ : Ct → ℂ, ∑ c', ‖∑ c, Ψ (c, c') * θ c‖ ^ 2 = ∑ c, ‖θ c‖ ^ 2

/-- **Of what comes in at one contact the parts that go out add up to one.** -/
theorem out_is_one {Ψ : Ct × Ct → ℂ} (h : Keeps Ψ) (c : Ct) : ∑ c', ‖Ψ (c, c')‖ ^ 2 = 1 := by
  have a := h (Pi.single c 1)
  have b : ∀ c', ∑ k, Ψ (k, c') * (Pi.single c (1 : ℂ) : Ct → ℂ) k = Ψ (c, c') := fun c' => by
    rw [Finset.sum_eq_single c (fun k _ hk => by rw [Pi.single_eq_of_ne hk, mul_zero]) fun n => absurd (Finset.mem_univ _) n, Pi.single_eq_same, mul_one]
  simp only [b] at a
  rw [a, Finset.sum_eq_single c (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) fun n => absurd (Finset.mem_univ _) n, Pi.single_eq_same]; simp

/-- **So the whole pass, for light that comes in over the twelve alike, is one unit.** -/
theorem pass_is_one {Ψ : Ct × Ct → ℂ} (h : Keeps Ψ) : (∑ q, ‖Ψ q‖ ^ 2) / 12 = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun c _ => out_is_one h c, Finset.sum_const, Finset.card_univ, Fintype.card_coe, ringing_seven.1]; norm_num

/-! ## 2. The 137 chances -/

/-- The patterns as vectors with a length. -/
abbrev Pat := EuclideanSpace ℂ (Ct × Ct)

/-- The dark patterns among them. -/
def darkIn : Submodule ℂ Pat := (dark ℂ).map (WithLp.linearEquiv 2 ℂ (Ct × Ct → ℂ)).symm.toLinearMap

theorem darkIn_seven : Module.finrank ℂ darkIn = 7 := by
  rw [darkIn]; exact (LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℂ (Ct × Ct → ℂ)).symm (dark ℂ)).trans (dark_seven ℂ)

/-- **The patterns of light**: those at right angles to all that is dark to it. -/
def litIn : Submodule ℂ Pat := darkInᗮ

theorem lit_137 : Module.finrank ℂ litIn = 137 := by
  have h := Submodule.finrank_add_finrank_orthogonal darkIn
  rw [darkIn_seven, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_coe, ringing_seven.1] at h
  exact Nat.add_left_cancel (h.trans (show 12 * 12 = 7 + 137 by norm_num))

/-- A pass as a vector. -/
def asPat (Ψ : Ct × Ct → ℂ) : Pat := WithLp.toLp 2 Ψ

theorem asPat_norm (Ψ : Ct × Ct → ℂ) : ‖asPat Ψ‖ ^ 2 = ∑ q, ‖Ψ q‖ ^ 2 := EuclideanSpace.norm_sq_eq _

/-- **One photon, 137 ways**: there are 137 patterns of light at right angles to each other such that for every pass that loses nothing and has nothing dark in it the chances of the 137 add up to one. -/
theorem chances_add_to_one : ∃ e : OrthonormalBasis (Fin 137) ℂ litIn, ∀ Ψ : Ct × Ct → ℂ, Keeps Ψ → asPat Ψ ∈ litIn → ∑ i, ‖inner ℂ ((e i : litIn) : Pat) (asPat Ψ)‖ ^ 2 / 12 = 1 := by
  let e := (stdOrthonormalBasis ℂ litIn).reindex (finCongr lit_137)
  refine ⟨e, fun Ψ hk hl => ?_⟩
  have h := e.sum_sq_norm_inner_right ⟨asPat Ψ, hl⟩
  rw [← Finset.sum_div, ← pass_is_one hk, ← asPat_norm]
  congr 1

/-- At the contacts with the sign `+` light comes back as it came, at the others turned over. -/
def sides (c : Ct) : ℤ := if 0 < c.1 0 ∨ (c.1 0 = 0 ∧ 0 < c.1 1) then 1 else -1

theorem sides_even : ∑ c, sides c = 0 := by decide +kernel
theorem sides_sq : ∀ c, sides c * sides c = 1 := by decide +kernel
theorem all_contacts : ∀ c : Ct, ∃ g : Move, chi 2 g = 1 ∧ act g c₀ = c := by decide +kernel

/-- **There are such passes**: light that goes back the way it came, turned over at six of the twelve contacts, loses nothing and has nothing dark in it. -/
theorem such_passes : ∃ Ψ : Ct × Ct → ℂ, Keeps Ψ ∧ asPat Ψ ∈ litIn := by
  let Ψ : Ct × Ct → ℂ := fun q => if q.1 = q.2 then (sides q.1 : ℂ) else 0
  refine ⟨Ψ, fun θ => Finset.sum_congr rfl fun c' _ => ?_, ?_⟩
  · rw [Finset.sum_eq_single c' (fun c _ hc => by show (if c = c' then _ else (0 : ℂ)) * _ = 0; rw [if_neg hc, zero_mul]) fun n => absurd (Finset.mem_univ _) n]
    show ‖(if c' = c' then (sides c' : ℂ) else 0) * θ c'‖ ^ 2 = _
    have s : ‖(sides c' : ℂ)‖ ^ 2 = 1 := by
      have := sides_sq c'
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_intCast]; exact_mod_cast this
    rw [if_pos rfl, norm_mul, mul_pow, s, one_mul]
  · rw [litIn, Submodule.mem_orthogonal]
    rintro _ ⟨F, hF, rfl⟩
    have f := (dark_fixed ℂ).1 hF
    have cst : ∀ c, F (c, c) = F (c₀, c₀) := fun c => by
      obtain ⟨g, hg, rfl⟩ := all_contacts c
      have := congrFun (f g hg) (c₀, c₀)
      rwa [R_apply] at this
    show inner ℂ (WithLp.toLp 2 F : Pat) (asPat Ψ) = 0
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have row : ∀ c, ∑ c', inner ℂ (F (c, c')) (Ψ (c, c')) = (sides c : ℂ) * (starRingEnd ℂ) (F (c₀, c₀)) := fun c => by
      rw [Finset.sum_eq_single c (fun c' _ hc => by show inner ℂ _ (if c = c' then _ else (0 : ℂ)) = 0; rw [if_neg fun k => hc k.symm, inner_zero_right]) fun n => absurd (Finset.mem_univ _) n]
      show inner ℂ (F (c, c)) (if c = c then (sides c : ℂ) else 0) = _
      rw [if_pos rfl, cst c, RCLike.inner_apply]
    refine (Finset.sum_congr rfl fun c _ => row c).trans ?_
    rw [← Finset.sum_mul, ← Int.cast_sum, sides_even]; simp

/-! ## 3. `α` -/

/-- The places of the equation as chapter 10 counts them: 122 stand still, and fifteen go over with the values `λ`. The fifteen are not ways of the cell (`Hop.lean`). -/
abbrev Places := Fin 122 ⊕ Fin 15

/-- What the hop gives at each. -/
def hops : Places → ℝ := Sum.elim (fun _ => 0) spec167

theorem places_137 : (Fintype.card Places : ℤ) = openWaves := by rw [open_137]; rfl

theorem hops_lt {β : ℝ} (h : 3 < β) (i : Places) : hops i < β := by
  rcases i with i | i
  · show (0 : ℝ) < β; linarith
  · have := RH.OneUnit.hop_pos h i; show spec167 i < β; linarith

/-- **The equation for `α` is that light in a cell is one photon**: the state at the price `β` has the total `1 − δ/β`. So without `δ` it is a state of one photon, and `δ` is a part `δα` of it that is not in the 137. -/
theorem alpha_is_one_photon {δ β : ℝ} : CellHoldsOne δ β ↔ 3 < β ∧ (priced hops β).trace.re = 1 - δ / β := by
  rw [CellHoldsOne]
  refine and_congr_right fun h3 => ?_
  have b0 : 0 < β := by linarith
  have e : (priced hops β).trace.re = 122 / β + ∑ i, 1 / (β - spec167 i) := by
    rw [priced_total, Fintype.sum_sum_type]
    congr 1
    show ∑ _i : Fin 122, 1 / (β - 0) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]; push_cast; ring
  rw [e, open_137, holds_eq b0, Finset.sum_congr rfl fun i _ => holds_eq (RH.OneUnit.hop_pos h3 i)]
  have : ((137 : ℤ) : ℝ) - 15 + δ = 122 + δ := by push_cast; ring
  have k : (122 + δ) * (1 / β) = 122 / β + δ / β := by ring
  rw [this, k]
  constructor <;> intro h <;> linarith

/-- **`α` is the chance of one way out, for one photon with the most room.** There is exactly one price at which the state is one photon. It is the equation for `α` without `δ`. The state is the one with the most room and hop among all states of one photon, and no other is; and each pattern that stands still holds `1/β` of it. -/
theorem alpha_most_room : ∃ β : ℝ, CellHoldsOne 0 β ∧ (∀ y, CellHoldsOne 0 y → y = β) ∧ β ∈ Set.Icc (1370315 / 10000 : ℝ) (1370322 / 10000) ∧ (priced hops β).trace.re = 1 ∧
    (∀ ρ : Matrix Places Places ℂ, ρ.PosDef → ρ.trace.re = 1 → room ρ + gain hops ρ ≤ room (priced hops β) + gain hops (priced hops β) ∧
      (room ρ + gain hops ρ = room (priced hops β) + gain hops (priced hops β) ↔ ρ = priced hops β)) ∧
    ∀ i : Fin 122, (priced hops β (Sum.inl i) (Sum.inl i)).re = 1 / β := by
  obtain ⟨β, ⟨h3, hs, hb⟩, -⟩ := RH.ThesisCh10.Action.saddle_exists_unique
  have hD : ∀ y, CellHoldsOne 0 y ↔ 3 < y ∧ RH.ThesisCh10.Action.gammaD y = 0 := fun y => by
    rw [cell_is_alpha, RH.DressedLight.Dressed, add_zero]
    exact and_congr_right fun hy => (RH.ThesisCh10.Action.saddle_iff hy).symm
  have h1 : CellHoldsOne 0 β := (hD β).2 ⟨h3, hs⟩
  have t : (priced hops β).trace.re = 1 := by have := (alpha_is_one_photon.1 h1).2; rwa [zero_div, sub_zero] at this
  refine ⟨β, h1, fun y hy => ?_, hb, t, fun ρ hρ hr => most_room (hops_lt h3) hρ (hr.trans t.symm), fun i => ?_⟩
  · obtain ⟨y3, y0⟩ := (hD y).1 hy
    exact RH.ThesisCh10.Action.saddle_unique y3 h3 y0 hs
  · rw [priced, diagonal_apply_eq, Complex.ofReal_re]
    show 1 / (β - 0) = _
    rw [sub_zero]

end RH.OneLagrangian

#print axioms RH.OneLagrangian.pass_is_one
#print axioms RH.OneLagrangian.lit_137
#print axioms RH.OneLagrangian.chances_add_to_one
#print axioms RH.OneLagrangian.such_passes
#print axioms RH.OneLagrangian.alpha_is_one_photon
#print axioms RH.OneLagrangian.alpha_most_room
