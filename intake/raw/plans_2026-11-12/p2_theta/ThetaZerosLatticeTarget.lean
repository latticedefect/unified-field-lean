import ThetaLeeYang
import Vendor.Whole.Nov12.P2Theta.ThetaZerosLattice

/-! The last step of `ThetaZerosLattice.lean`, kept here when that file moved into the tree
(`Vendor/Whole/Nov12/P2Theta/ThetaZerosLattice.lean`, 2026-12-19): these two theorems are stated on
`RH.Thesis.ThetaLeeYang`, which imports the SpherePacking corpus and is not built in the tree. -/

namespace RH.Thesis.ThetaZerosLattice

open Complex Filter Topology
open scoped Real

noncomputable section

/-! ## Step 6: the target -/

/-- **The triple-product converse.** Every zero of `jacobiTheta₂ (·) τ`, `Im τ > 0`, lies on
`½ + τ/2 + ℤ + ℤτ`. Discharges `RH.Thesis.ThetaLeeYang.ThetaZerosLattice`. -/
theorem thetaZerosLattice_holds : RH.Thesis.ThetaLeeYang.ThetaZerosLattice := by
  intro τ hτ z hz
  obtain ⟨c, hc, hθ⟩ := jacobiTheta₂_eq_const_mul_thetaProd hτ
  have heq : (0 : ℂ) = c * thetaProd τ z := by rw [← hz]; exact hθ z
  have hPz : thetaProd τ z = 0 := (mul_eq_zero.mp heq.symm).resolve_left hc
  exact (thetaProd_zero_iff_lattice hτ z).mp hPz

/-- **The theta chain is Lee–Yang on `Re z = ½ + ℤ`, unconditionally** (S16's
`theta_zeros_re_half` with its hypothesis discharged by `thetaZerosLattice_holds`). -/
theorem theta_zeros_re_half_unconditional {τ : ℂ} (hτ : 0 < τ.im) (hre : τ.re = 0)
    {z : ℂ} (hz : jacobiTheta₂ z τ = 0) : ∃ m : ℤ, z.re = 1 / 2 + m :=
  RH.Thesis.ThetaLeeYang.theta_zeros_re_half thetaZerosLattice_holds hτ hre hz

end

end RH.Thesis.ThetaZerosLattice
