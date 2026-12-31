import Vendor.Whole.Dec12.ScratchPoincareEm.PoincareEMTest
import Vendor.Whole.Nov16.LightCone
import Vendor.Whole.Dec29.TrappedLight.TrappedWave

/-!
# The Poincaré paper's prime factor is the beam's Hecke value, and its zeros are trapped light

`RH.PoincareEM` (Dec12, an island: no other folder used it, and it used none) has the paper's centred prime-power factor
`Φ_{p^A}(z) = Σ_{a ≤ A} p^{(a − A/2) z}` and its zero theorem: every zero lies on `Re z = 0` (`phi_zero_re`).
`RH.LightCone.lam` (Nov16) is the Hecke value of the tree's beam `y^s` at `p`, `p^s + p^{1−s}`; `RH.TrappedLight.Trapped`
(Dec29) is light caught at a prime's ergosphere, which is exactly light on the critical line (`trapped_iff`).

* `lam_eq_phi`: `lam p s = √p · Φ_p(2s − 1)`.
* `trapped_of_lam_eq_zero`: a beam whose Hecke value at a prime vanishes is trapped light, by the paper's zero theorem.
-/

open Complex

namespace RH.TreeStitch.LightJoins

/-- **The beam's Hecke value at `p` is `√p` times the paper's centred factor at `2s − 1`.** -/
theorem lam_eq_phi {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    RH.LightCone.lam (p : ℝ) s = (p : ℂ) ^ (1 / 2 : ℂ) * RH.PoincareEM.phi p 1 (2 * s - 1) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  unfold RH.LightCone.lam RH.PoincareEM.phi
  rw [Complex.ofReal_natCast]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one]
  rw [mul_add, ← cpow_add _ _ hp', ← cpow_add _ _ hp']
  have e1 : (1 / 2 : ℂ) + ((0 : ℂ) - 1 / 2) * (2 * s - 1) = 1 - s := by ring
  have e2 : (1 / 2 : ℂ) + ((1 : ℂ) - 1 / 2) * (2 * s - 1) = s := by ring
  rw [e1, e2, add_comm]

/-- **A beam whose Hecke value at a prime vanishes is trapped light**: by the paper's theorem that `Φ_p` vanishes only on
`Re z = 0`, the beam sits on `Re s = ½`. -/
theorem trapped_of_lam_eq_zero {p : ℕ} (hp : 2 ≤ p) {σ : ℂ} (h : RH.LightCone.lam (p : ℝ) σ = 0) :
    RH.TrappedLight.Trapped σ := by
  have hp0 : p ≠ 0 := by omega
  rw [lam_eq_phi hp0] at h
  have hc : (p : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hp0))
  have h1 := RH.PoincareEM.phi_zero_re p 1 hp _ ((mul_eq_zero.1 h).resolve_left hc)
  rw [RH.TrappedLight.trapped_iff]
  simp at h1
  linarith

end RH.TreeStitch.LightJoins

#print axioms RH.TreeStitch.LightJoins.lam_eq_phi
#print axioms RH.TreeStitch.LightJoins.trapped_of_lam_eq_zero
