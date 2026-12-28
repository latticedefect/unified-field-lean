import Vendor.Whole.Dec28.CarriedColour.Lattice
import Vendor.Whole.Dec28.CarriedColour.Round
import Vendor.Whole.Dec28.CarriedColour.TwoCycles

/-!
# The price of a twist is the deficit of a relative colour, and light has none

Tom, 2026-12-28: "its a relative color swap on that lattice so it has to"; "its the cycle in 4d we have this"; "colour is perfectly balanced in light"; "the deficit in colour gives curavture and mass". And 2026-10-21 (H14): "Its the photon.. it perfectly colour balanced".

**What was there**, used by name: `RH.AxisField.comm_sq` and `common_axis` (two holonomies with a small commutator nearly share an axis). In the same sense: `RH.SharedLink.slip_commute` (nothing slips where the colours commute), `RH.FreeTurns.free_iff` (one element for a sheet is free
exactly when it is central), ym_gap's `SO3Lift.cube_bianchi` (the six faces of a cube multiply to one). `Lattice.together` is the case of relative colour one.

Two neighbouring links turn by `r` in the frames `W₁`, `W₂`, with `g` the link between them. Their **relative colour** is `rel W₁ g W₂ = W₁⁻¹ g W₂`; the **deficit** of the turn is `deficit h r = h r⁻¹ h⁻¹ r`.

* **`swap_price`**: along the twist the plaquette between them is multiplied by the deficit and by nothing else. **`swap_free_iff`**: that is free, whatever the plaquette carries, exactly when the turn commutes with the relative colour. `light_balanced`: where all colours commute there is no deficit.
* **`swap_energy`**, `swap_energy_pos`: on a plaquette with no flux the deficit is an energy, positive unless the two commute.
* **`rel_round`**: round a closed path the relative colours multiply to the holonomy, for any frames. **`balanced_round`**: frames with no relative colour exist exactly when the holonomy is one. **`free_round_iff`**: a turn can go round free exactly when it commutes with a conjugate of the holonomy.
* `cube_closes`: over the surface of a cube the plaquettes, carried to one corner, multiply to one.
* **`deficit_floor`**: SU(2), two cycles through one point with holonomies `A`, `B`: whatever axis `q` is carried round both, the two deficits add up to at least the commutator of `A` and `B`. **`balanced_pair_iff`**: one axis goes round both free exactly when `A B = B A`. **`cost_floor`**: the same for the energies. `flux_floor`: with one unit of 't Hooft flux through the two cycles the floor is one, whatever their length.

**What it says.** One cycle can always be balanced, by turning about its own axis. Two cycles cannot, unless they commute; in light they always do. **What it is not.** A mass. The floor is for one field, at two holonomies. How it changes with the grid (Tom, the same day: "doesn't the floor change with the grid?"), on paper: along one cycle of `n` links a deficit can be spread until the links pay about `1/n` of it, but over the whole of `(ℤ/n)⁴` a turn spread over `n` steps and a deficit spread over `n` links put a square of size `1/n⁴` on each of `n⁴` plaquettes, so the total does not change with `n`, in four dimensions only. (For a flat twist this is in Lean: `RH.SharedLink.flat_drop_unit_flux`.) What changes with the grid is the coupling in front of it. A mass is that coupling running down to order one, and nothing here says so.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CarriedColour

open StatementsV3 YMIRBasin.ConcreteLink
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ## The trace sees every deficit -/

variable {N L : ℕ} [NeZero N]

theorem trL_conj (g P : SUN N) : trL N ((g * P * g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) = trL N (P : Matrix (Fin N) (Fin N) ℂ) := by
  have ht : Matrix.trace ((g * P * g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) = Matrix.trace (P : Matrix (Fin N) (Fin N) ℂ) := by
    calc _ = Matrix.trace (((g * P : SUN N) : Matrix (Fin N) (Fin N) ℂ) * ((g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)) := rfl
      _ = Matrix.trace (((g⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) * ((g * P : SUN N) : Matrix (Fin N) (Fin N) ℂ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((g⁻¹ * (g * P) : SUN N) : Matrix (Fin N) (Fin N) ℂ) := rfl
      _ = _ := by rw [inv_mul_cancel_left]
  rw [trL_apply, trL_apply, ht]

theorem trL_one : trL N ((1 : SUN N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [trL_apply]; simp [hN]

theorem trL_le_one (X : SUN N) : trL N (X : Matrix (Fin N) (Fin N) ℂ) ≤ 1 := ((abs_le.1 (abs_trL_le _)).2).trans (norm_sun_le X)

/-- **The trace is one only at one.** -/
theorem trL_eq_one {X : SUN N} : trL N (X : Matrix (Fin N) (Fin N) ℂ) = 1 ↔ X = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, trL_one]⟩
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [trL_apply, div_eq_one_iff_eq hN] at h
  have hu : (X : Matrix (Fin N) (Fin N) ℂ).conjTranspose * X = 1 := Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 X.2).1
  have hz : (((X : Matrix (Fin N) (Fin N) ℂ) - 1).conjTranspose * ((X : Matrix (Fin N) (Fin N) ℂ) - 1)).trace = 0 := by
    have e : ((X : Matrix (Fin N) (Fin N) ℂ) - 1).conjTranspose * ((X : Matrix (Fin N) (Fin N) ℂ) - 1) = (1 - (X : Matrix (Fin N) (Fin N) ℂ).conjTranspose) + (1 - (X : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub, hu]; simp; abel
    rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_conjTranspose, Matrix.trace_one, Fintype.card_fin]
    apply Complex.ext <;> simp [h]
  have h0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 hz
  exact Subtype.ext (sub_eq_zero.1 h0)

/-- **The swap is free, whatever the plaquette carries, exactly when the turn commutes with the relative colour.** -/
theorem swap_free_iff (W h r : SUN N) :
    (∀ P : SUN N, trL N ((P * (W * deficit h r * W⁻¹) : SUN N) : Matrix (Fin N) (Fin N) ℂ) = trL N (P : Matrix (Fin N) (Fin N) ℂ)) ↔ h * r = r * h := by
  rw [← deficit_eq_one]
  constructor
  · intro H
    have e := H 1
    rw [one_mul, trL_conj, trL_one] at e
    exact trL_eq_one.1 e
  · intro e P
    rw [e, mul_one, mul_inv_cancel, mul_one]

/-! ## On the lattice -/

variable {ls : List (Link L)} {R : Link L → Turn N} {W : Link L → LatticeConfig N L → SUN N}

/-- The relative colour of the frames of two neighbouring links in the direction `μ`, across the link `(x, ν)`. -/
def relAt (W : Link L → LatticeConfig N L → SUN N) (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) : SUN N :=
  rel (W (x, μ) U) (U x ν) (W (latticeShift x ν, μ) U)

/-- **Along the twist the plaquette between two neighbours is multiplied by the deficit of their relative colour, and by nothing else.** -/
theorem swap_price (hW : Frames ls W) (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) (h1 : (latticeShift x μ, ν) ∉ ls) (h2 : (x, ν) ∉ ls)
    (hR : eff ls R (latticeShift x ν, μ) = eff ls R (x, μ)) (t : ℝ) :
    plaqTr (twist ls R W t U) x μ ν =
      trL N ((plaquetteHolonomy U x μ ν * (W (x, μ) U * deficit (relAt W U x μ ν) ((eff ls R (x, μ)).R t) * (W (x, μ) U)⁻¹) : SUN N) : Matrix (Fin N) (Fin N) ℂ) := by
  have a1 := twist_apply (R := R) hW t U (x, μ)
  have a2 := twist_apply (R := R) hW t U (latticeShift x μ, ν)
  have a3 := twist_apply (R := R) hW t U (latticeShift x ν, μ)
  have a4 := twist_apply (R := R) hW t U (x, ν)
  rw [show eff ls R (latticeShift x μ, ν) = Turn.still from if_neg h1] at a2
  rw [show eff ls R (x, ν) = Turn.still from if_neg h2] at a4
  rw [hR] at a3
  simp only [Turn.still, mul_one, mul_inv_cancel, one_mul] at a1 a2 a3 a4
  set r := (eff ls R (x, μ)).R t
  have hP : plaquetteHolonomy (twist ls R W t U) x μ ν = (W (x, μ) U * r * (W (x, μ) U)⁻¹) *
      (plaquetteHolonomy U x μ ν * (W (x, μ) U * deficit (relAt W U x μ ν) r * (W (x, μ) U)⁻¹)) * (W (x, μ) U * r * (W (x, μ) U)⁻¹)⁻¹ := by
    unfold plaquetteHolonomy relAt rel deficit
    rw [a1, a2, a3, a4]; group
  rw [plaqTr, hP, trL_conj]

/-- **On a plaquette with no flux the deficit is an energy.** -/
theorem swap_energy (hW : Frames ls W) (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) (h1 : (latticeShift x μ, ν) ∉ ls) (h2 : (x, ν) ∉ ls)
    (hR : eff ls R (latticeShift x ν, μ) = eff ls R (x, μ)) (t : ℝ) (hP : plaquetteHolonomy U x μ ν = 1) :
    1 - plaqTr (twist ls R W t U) x μ ν = 1 - trL N ((deficit (relAt W U x μ ν) ((eff ls R (x, μ)).R t) : SUN N) : Matrix (Fin N) (Fin N) ℂ) := by
  rw [swap_price hW U x μ ν h1 h2 hR t, hP, one_mul, trL_conj]

/-- That energy is positive unless the turn commutes with the relative colour. -/
theorem swap_energy_pos {h r : SUN N} : 0 < 1 - trL N ((deficit h r : SUN N) : Matrix (Fin N) (Fin N) ℂ) ↔ ¬h * r = r * h := by
  rw [← deficit_eq_one, ← trL_eq_one (N := N), sub_pos]
  exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne (trL_le_one _) h⟩

/-- **The surface of a cube closes**: its six plaquettes, carried to one corner and oriented outward, multiply to one (the form of ym_gap's `cube_bianchi`). -/
theorem cube_closes (U : LatticeConfig N L) (x : LatticeSite L) (a b c : Fin 4) :
    plaquetteHolonomy U x a b * (U x b * plaquetteHolonomy U (latticeShift x b) a c * (U x b)⁻¹) * plaquetteHolonomy U x b c *
        (U x c * (plaquetteHolonomy U (latticeShift x c) a b)⁻¹ * (U x c)⁻¹) * (plaquetteHolonomy U x a c)⁻¹ *
        (U x a * (plaquetteHolonomy U (latticeShift x a) b c)⁻¹ * (U x a)⁻¹) = 1 := by
  have s : ∀ i j : Fin 4, latticeShift (latticeShift x i) j = latticeShift (latticeShift x j) i := fun i j => add_right_comm _ _ _
  unfold plaquetteHolonomy
  rw [s b a, s c a, s c b]
  group

end RH.CarriedColour

end

#print axioms RH.CarriedColour.swap_price
#print axioms RH.CarriedColour.swap_free_iff
#print axioms RH.CarriedColour.swap_energy
#print axioms RH.CarriedColour.swap_energy_pos
#print axioms RH.CarriedColour.cube_closes
