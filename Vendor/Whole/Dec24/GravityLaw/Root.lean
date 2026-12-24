import Vendor.Whole.Dec24.GravityLaw.Root.Path
import Vendor.Whole.Dec24.GravityLaw.Root.Kerr
import Vendor.Whole.Dec24.GravityLaw.Root.OpenInputs

/-!
# The root of the folder: from Einstein's equations to their quantum theories

* `RootI` (`Root/Path.lean`): a homogeneous vacuum universe near its singularity is the billiard on the record's table, and its
  Wheeler–DeWitt equation, the constraint quantised by the wave operator of the DeWitt metric with the walls as a boundary condition, is a
  unitary quantum theory of the Hecke waves on `Re s = ½`. No open input.
* `KerrPath` (`Root/Kerr.lean`): the rotating hole from the vacuum equations to Hawking's temperature. No open input.
* `Root/Recollapse.lean`: a vacuum Bianchi IX universe cannot expand without end, so every one has the billiard as its limit.
* `rootI_conditional` and `OpenInputs` (`Root/OpenInputs.lean`): what follows from named inputs, and the list of the statements that
  theorems of the folder take as hypotheses for every wave or every theory and that the folder leaves open (`DedekindFactor`, a property of
  one wave, is not among them; see `Root/OpenInputs.lean`).
* `RootII` (`Root/Theory.lean`): the statement of the quantum theory of the Gowdy metric, the quantised Gowdy wave map, with its Hilbert
  spaces, its unitary evolution, its decoupling at the singularity, and every vacuum Gowdy metric, while its points stay in one copy of the
  table, as its classical limit; `RootII.gowdy`:
  what it contains. A proposition, not a theorem.
* `Root/Complete.lean`, `Root/Waves.lean`, `Root/Circle.lean`, `Root/Wave.lean`, `Root/Lattice.lean`,
  `Root/{SkewOde, Galerkin, Propagator, LatticeDomain, LatticeFlow}.lean` (the evolution at a finite number of points with the couplings
  of the Gowdy metric, and its limit, independent billiards): the joins and definitions these rest on.

`root` puts the two unconditional theorems together.

On the proof path: the one file that says what the folder proves and what it leaves open.
-/

set_option autoImplicit false

namespace RH.GravityLaw.Root

/-- **The homogeneous universe and the rotating hole, from Einstein's vacuum equations to their quantum theory**: `RootI` and `KerrPath`. -/
theorem root : type_of% RootI ∧ type_of% KerrPath := ⟨RootI, KerrPath⟩

end RH.GravityLaw.Root
