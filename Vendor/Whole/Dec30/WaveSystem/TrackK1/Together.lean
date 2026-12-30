import Vendor.Whole.Dec30.WaveSystem.TrackJ2.RayModel
import Vendor.Whole.Dec30.WaveSystem.TrackK1.Resonance167

/-!
# Wave system, Track K1, module 0: Serre's ray and the 167 network with a cusp, in one environment

## The instance clash, found

J2 (`TrackJ2/RayModel.lean`) recorded that importing `OpenEnd/Ray.lean` makes `DecidableEq (Fin 15)` resolve to
`Classical.decEq`, so that its statements do not match those of `OpenEnd/At167.lean` and `Resonances167.lean`. The cause is
two global attributes in grh-compact's port,

    Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean:68  attribute [instance low] Classical.propDecidable
    Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean:69  attribute [instance 101] Classical.decEq

(priority `101` is above the default `100` of `instDecidableEqFin`), reached from `Ray.lean` through
`Dec25/HoleComplexTime/HeatAndSpin → TwoHorizons → Dec24/GravityLaw/HoleLattice → Dec22/HartnollAdelic/TouchStrip →
Dec14/ProofStitch/ProofStitch → New.Main` (grh-compact's endgame) `→ … → Lib.General.LinearAlgebra.Base`. `OpenEnd/EveryLevel.lean`
reaches it as well (through `FltInputs`). Checked: under `import OpenEnd.Ray`, `#synth DecidableEq (Fin 15)` returns
`Classical.decEq (Fin 15)`; after erasing both attributes it returns `instDecidableEqFin 15`.

## The fix

The port is not ours, and the attributes are needed there. The smallest local change is to erase them in the file that needs
`Fin 15` decided by `instDecidableEqFin`: `attribute [-instance] Classical.decEq Classical.propDecidable`. The erasure is local to
the file (an `attribute [-instance]` does not travel to importers), so nothing else in the tree changes. Every file that imports
both `Ray` (or `OpenEnd/EveryLevel`) and the 167 network should open with the same line.

## This module

* `decEq_fin15`: in this environment `DecidableEq (Fin 15)` is `instDecidableEqFin 15`.
* **`ray_and_network`**: Serre's ray alone carries no resonance (`TrackJ2.ray_no_eigen`), while the 167 network opened at
  the cell `12` has the vacuum as its only bound state (`only_vacuum_167`), the vacuum is never an eigenvalue
  (`TrackJ2.photon_not_eigen_167`), and its compressed wave operator has a nonzero real eigenvalue (`nonzero_eigen_167`).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.WaveSystem.TrackK1

open Polynomial

theorem decEq_fin15 : (inferInstance : DecidableEq (Fin 15)) = instDecidableEqFin 15 := rfl

/-- **The ray alone has no eigenvalue; the network with the ray attached has exactly the resonances, one bound state, and a
nonzero eigenvalue.** -/
theorem ray_and_network {q : ℝ} (hq : 1 < q) :
    (∀ lam : ℂ, ¬ (TrackJ2.model (C (q : ℂ) - X ^ 2) (1 - C (q : ℂ) * X ^ 2)).IsEigenZ lam) ∧
      (∀ z : ℂ, ‖z‖ < 1 → eval z (TrackJ2.Pz RH.OpenEnd.At167.B 12 ((√2 : ℝ) : ℂ)) = 0 → z = ((√2 : ℝ) : ℂ)⁻¹) ∧
      ¬ (TrackJ2.model167 12).IsEigenZ ((√2 : ℝ) : ℂ)⁻¹ ∧
      ∃ lam : ℂ, lam ≠ 0 ∧ lam.im = 0 ∧ (TrackJ2.model167 12).IsEigenZ lam :=
  ⟨TrackJ2.ray_no_eigen hq, fun _ hz h => only_vacuum_167 12 (Or.inr (Or.inl rfl)) hz h,
    TrackJ2.photon_not_eigen_167, nonzero_eigen_167⟩

end RH.WaveSystem.TrackK1
