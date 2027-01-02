import Vendor.Whole.Jan02.ColourPoint.OnePoint
import Vendor.Whole.Dec31.GaugeUniverse.Field

/-!
# The potential is the tree's field strength

`RH.GaugeUniverse.strength` is the `SU(2)` field `F^c_{μν}` of a potential on space-time, the one whose equations on a closed universe are Friedmann's
(`isGaugeUniverse_iff`). For a potential that is the same everywhere (`still x`):

* **`strength_still`**: its field is the commutator `cr` of `Colour.lean`; `strength_time`: it has no electric part.
* **`potential_is_strength`**: the potential of `colour g` is the magnetic energy `(1/4g²) Σ F^c_{ij} F^c_{ij}`.

So `colour_at_one_point` is about the tree's Yang–Mills field, kept the same at every point of space and quantised.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourPoint

open RH.GravityLaw RH.GravityLaw.Calculus RH.GaugeUniverse

/-- The potential that is the same everywhere, with no time component. -/
def still (x : Nine → ℝ) : Triplet := fun c ν _ => Fin.cases 0 (fun j => x (j, c)) ν

theorem strength_eq (x : Nine → ℝ) (c : Fin 3) (μ ν : Fin 4) (p : Coord 4) :
    strength (still x) c μ ν p = GaugeUniverse.cross (fun a => still x a μ p) (fun a => still x a ν p) c := by
  have h : ∀ ν, coordPartial μ (still x c ν) p = 0 := fun ν => coordPartial_const _ _ _
  have k : ∀ μ, coordPartial ν (still x c μ) p = 0 := fun μ => coordPartial_const _ _ _
  rw [strength, h, k, sub_zero, zero_add]

/-- **The field of a potential that is the same everywhere is its commutator.** -/
theorem strength_still (x : Nine → ℝ) (j c : Fin 3) (p : Coord 4) : strength (still x) c (j + 1).succ j.succ p = cr (j, c) x := by
  rw [strength_eq]; rfl

/-- It has no electric part. -/
theorem strength_time (x : Nine → ℝ) (c : Fin 3) (ν : Fin 4) (p : Coord 4) : strength (still x) c 0 ν p = 0 := by
  rw [strength_eq]; simp [GaugeUniverse.cross, still]

/-- **The potential of colour at one point is the magnetic energy of the tree's field.** -/
theorem potential_is_strength (g : ℝ) (x : Nine → ℝ) (p : Coord 4) :
    ∑ q, (colour g).P q x ^ 2 = 1 / (4 * g ^ 2) * ∑ c, ∑ i : Fin 3, ∑ j : Fin 3, strength (still x) c i.succ j.succ p ^ 2 := by
  have h : ∀ q, (colour g).P q x ^ 2 = 1 / (2 * g ^ 2) * cr q x ^ 2 := fun q => by
    show (1 / (√2 * g) * cr q x) ^ 2 = _
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  simp only [h, ← Finset.mul_sum, strength_eq, still, Fin.cases_succ, Fintype.sum_prod_type]
  simp only [GaugeUniverse.cross, cr, Fin.sum_univ_three, Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

end RH.ColourPoint

end

#print axioms RH.ColourPoint.potential_is_strength
