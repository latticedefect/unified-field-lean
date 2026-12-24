import Vendor.Whole.Dec24.GravityLaw.Linearised.Variation
import Vendor.Whole.Dec24.GravityLaw.Linearised.Gauge
import Vendor.Whole.Dec24.GravityLaw.Linearised.PlaneWave
import Vendor.Whole.Dec24.GravityLaw.Linearised.Frame
import Vendor.Whole.Dec24.GravityLaw.Linearised.Polarisation
import Vendor.Whole.Dec24.GravityLaw.Linearised.Helicity
import Vendor.Whole.Dec24.GravityLaw.Linearised.Spin
import Vendor.Whole.Dec24.GravityLaw.Linearised.Newton

/-!
# The weak field: spin 2, two polarisations, Newton's law

The Ricci tensor of `η + ε h` to first order in `ε`; its gauge invariance; its plane waves, which are null or pure gauge; the
two polarisations modulo gauge and their helicities `±2`; the Newtonian limit; and the double copy: the helicity `±2`
gravitational polarisations are the squares of the helicity `±1` polarisations of the photon.

On the proof path: this names the quantum the field equations of the folder carry, and fixes their coupling to Newton's law.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Linearised

open scoped BigOperators Matrix
open Calculus

/-- The first-order Ricci tensor on `ℝ⁴`, for a `C³` symmetric field. -/
theorem first_order_ricci {h : MetricField 4} (hs : ∀ q, (h q).IsSymm) (hh : ∀ a b, ContDiff ℝ 3 fun q => h q a b)
    (p : Coord 4) (k j : Fin 4) :
    HasDerivAt (fun ε : ℝ => ricci (fun q => minkowski 4 q + ε • h q) k j p)
      ((1 / 2 : ℝ) *
        (∑ a, coordPartial a (coordPartial k (raised h a j)) p +
          ∑ a, coordPartial a (coordPartial j (raised h a k)) p -
          waveOp (minkowski 4) (fun q => h q k j) p - coordPartial k (coordPartial j (trace h)) p)) 0 :=
  hasDerivAt_ricci_minkowski hs (fun a b => (hh a b).contDiffAt.of_le (by norm_num)) k j

/-- An amplitude lies in `polarisations k` exactly when it is symmetric and the Ricci tensor of `η + ε Re(A e^{i k·x})`
vanishes to first order in `ε` at every point. -/
theorem mem_polarisations_iff_ricci (k : Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ polarisations (toC k) ↔ A.IsSymm ∧ ∀ x l j,
      HasDerivAt (fun ε : ℝ => ricci (fun q => minkowski 4 q + ε • planeWave k A q) l j x) 0 0 := by
  rw [mem_polarisations_iff]
  refine and_congr_right fun hA => forall_congr' fun x => forall_congr' fun l => forall_congr' fun j => ?_
  have hs : ∀ q, (planeWave k A q).IsSymm := fun q => by
    ext a b; simp only [planeWave, Matrix.transpose_apply, Matrix.of_apply, hA.apply a b]
  have h := hasDerivAt_ricci (E := eta 4) (h := planeWave k A) (p := x) eta_det_ne eta_isSymm hs
    (fun a b => (contDiff_wave k (A a b) 2).contDiffAt) l j
  constructor
  · intro h0; rw [h0] at h; exact h
  · exact fun h0 => h.unique h0

/-- **The weak field of the vacuum equations is massless of spin 2.** For every null `k ≠ 0`, the plane-wave solutions modulo
pure gauge have dimension 2, and the rotation by `α` about the direction of propagation acts on them with the eigenvalues
`e^{2iα}` and `e^{−2iα}` and no others. -/
theorem spin_two {k : Fin 4 → ℝ} (hk : IsNull k) :
    Module.finrank ℂ (Graviton (toC k)) = 2 ∧ ∀ (α : ℝ) (μ : ℂ),
      Module.End.HasEigenvalue (gravitonRotation hk α) μ ↔
        μ = Complex.exp (2 * Complex.I * α) ∨ μ = Complex.exp (-(2 * Complex.I * α)) :=
  ⟨finrank_graviton hk, graviton_eigenvalues hk⟩

end RH.GravityLaw.Linearised
