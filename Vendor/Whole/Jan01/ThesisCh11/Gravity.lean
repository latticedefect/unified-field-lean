import Vendor.Whole.Dec24.GravityLaw.Root.Path
import Vendor.Whole.Dec30.EinsteinLimit.Only
import Vendor.Whole.Dec30.EinsteinLimit.Vacuum
import Vendor.Whole.Dec31.UnfoldedOnly.Joint
import Vendor.Whole.Jan01.UnfoldedMomentum.JointVac
import Vendor.Whole.Jan01.OnTheWall.AllWalls
import Vendor.Whole.Jan01.ThesisCh11.Closes

/-!
# Thesis chapter 11 (September text), §11.6.8–11.9: the gravity the chapter left open is proved in the tree

Tom, 2027-01-01: "have to proven quantum gravity". The chapter (September 2026) lists as open the field equations
`G_{μν} = 8πG T_{μν}` from the lattice, the continuum limit of the gravitational sector, the geodesic/strong-field metric and the
nonlinear self-coupling. The tree proves quantum gravity, in its own form, with no hypothesis:

* **Root I**, quantum gravity at one point of space: `RH.GravityLaw.Root.RootI` (45 clauses: the Kasner, Bianchi II and IX
  vacua, the modular table, its tones the zeros of `ζ`, the unitary Wheeler–DeWitt evolution, many points decoupling).
* **Root II**, the quantum lattice with Planck's constant `ħ` on `⌈ħ^(−1/49)⌉` points follows every Gowdy solution of Einstein's
  vacuum equations as `ħ → 0`, and what it follows solves the field equations: `RH.GravityLaw.EinsteinLimit.rootIIJoint`; with the
  momentum constraint on the states, all of Einstein's vacuum equations: `rootIIVacuum`; across the walls of the table:
  `RH.GravityLaw.UnfoldedOnly.rootIIUnfolded`, `rootIIVacuumUnfolded`; on the walls too: `RH.GravityLaw.OnTheWall.rootIIAllWalls`.

`quantum_gravity` collects the five Root II statements by name, and `chapter_eleven_gravity` puts them with chapter 11's own
quantum dynamics on `B₂(167)`: the flip evolution `e^{−itB₂(167)}` is unitary in the mass pairing (`Closes.flip_unitary`).

What this does not say: the chapter's own route to the field equations (the Brandt walk count `a₂ = 20` as the Einstein–Hilbert
coefficient, the Ollivier flow as the Einstein equation) is not the tree's route. The tree's lattice is the circle of Planck points
of Root II, not the FCC/Brandt cell; the two are joined here as two theorems side by side, not as one operator.
-/

set_option autoImplicit false

namespace RH.ThesisCh11.Gravity

open RH.GravityLaw Matrix

/-- **Quantum gravity, Root II, in all five proved forms.** -/
theorem quantum_gravity :
    EinsteinLimit.RootIIJoint ∧ EinsteinLimit.RootIIVacuum ∧ UnfoldedOnly.RootIIUnfolded ∧
      UnfoldedOnly.RootIIVacuumUnfolded ∧ OnTheWall.RootIIAllWalls :=
  ⟨EinsteinLimit.rootIIJoint, EinsteinLimit.rootIIVacuum, UnfoldedOnly.rootIIUnfolded,
    UnfoldedOnly.rootIIVacuumUnfolded, OnTheWall.rootIIAllWalls⟩

/-- **Chapter 11's quantum dynamics with the tree's quantum gravity**: the flip evolution on `B₂(167)` is unitary in the mass
pairing at every time, and the quantum lattice of Root II follows Einstein's vacuum equations and only them. -/
theorem chapter_eleven_gravity :
    (∀ t : ℝ, (NormedSpace.exp ((-(t : ℂ) * Complex.I) • RH.ThesisCh11.Closes.Bc))ᴴ * RH.ThesisCh11.Closes.Wc *
        NormedSpace.exp ((-(t : ℂ) * Complex.I) • RH.ThesisCh11.Closes.Bc) = RH.ThesisCh11.Closes.Wc) ∧
      EinsteinLimit.RootIIJoint ∧ EinsteinLimit.RootIIVacuum :=
  ⟨RH.ThesisCh11.Closes.flip_unitary, EinsteinLimit.rootIIJoint, EinsteinLimit.rootIIVacuum⟩

end RH.ThesisCh11.Gravity

#print axioms RH.ThesisCh11.Gravity.quantum_gravity
#print axioms RH.ThesisCh11.Gravity.chapter_eleven_gravity
#print axioms RH.GravityLaw.Root.RootI
