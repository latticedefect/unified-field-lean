import Mathlib
import Vendor.Whole.Dec30.HermiteJoin.Throat
import Vendor.Whole.Dec29.ThroatNodes.LatticeThroat24
import Vendor.Whole.Dec29.ThroatNodes.ConwayLeech

/-!
# Leech minimises the twin partition function at every temperature, in its genus

Tom, 2026-12-30: "Both small joins … Leech minimises Ẑ at every temperature in its genus". A gas of points with the
heat-kernel interaction `e^{−πβ r²}` has energy per point `Ẑ_L(β) − 1` on a lattice `L` (`twinZ`). Universal optimality
(Cohn–Kumar–Miller–Radchenko–Viazovska) says Leech minimises it at every `β` among all configurations of density 1 in
`ℝ²⁴`; in the tree it is `RH.EnergyLP` (`Vendor/Whole/Dec30/EnergyLP`), for periodic configurations, from CKMRV's Lemma 6.2 as a named
statement. Here is the part the tree has with no input, at every temperature, among the even unimodular
lattices of `ℝ²⁴` (the genus of Leech). It is the change of variables `β = e^{2a} + e^{2b}` of the throat theorems of
`RH.ThroatNodes` (`lat_minus_leech`, `leech_throat_le`, `lat_throat_eq_leech_iff`, `lat_throat_minimal_iff_leech`, which
hold at every `(a, b)`) into `Ẑ`, through `latThroat_eq_twinZ` (join 430); `RH.ColourStack.latHeat` is the same function
as `twinZ`, and `latHeat_axis` gives the difference as `r_L(1) Δ(iβ)`. Energy is counted over ordered pairs, and `β` is
the inverse temperature of `Ẑ` (the Gaussian's parameter is `πβ` in the energy reading).

* **`twinZ_sub_leech`**: `Ẑ_L(β) − Ẑ_Leech(β) = r_L(1) · Δ-term / K²⁴ ≥ 0` (the term is `Δ(iβ)`);
* **`leech_twinZ_le_genus`**: `Ẑ_Leech(β) ≤ Ẑ_L(β)` for every `β > 0`;
* **`twinZ_eq_leech_iff_rootless`**, **`twinZ_eq_leech_iff_isometric`**: equality at one `β` exactly when `L` has no
  roots, exactly when `L` is isometric to Leech (`RH.ThroatNodes.conway_leech`);
* **`leech_twinZ_lt_genus`**: strictly below every other lattice of the genus, at every temperature.

What it does not say: anything about lattices outside the genus (`leech_coldest_iff` covers every lattice of covolume 1,
but only at large `β`), or about configurations that are not lattices. That is universal optimality: `RH.EnergyLP`
(`twinZ_leech_le`, `twinZ_eq_leech_iff`, `leech_energy_le`) has it from CKMRV's Lemma 6.2, a named statement whose proof
(the Fourier interpolation kernel, the positivity) is not in the tree.

**Used by name.** `RH.ThroatNodes.lat_minus_leech`, `lat_throat_minimal_iff_rootless`, `deltaR_pos`, `latS`, `latK`,
`leechThroat_eq`, `conway_leech`; `RH.HermiteJoin.latThroat_eq_twinZ`, `latK_pow_pos`, `twinZ_eq_of_isometric`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HermiteJoin

open SPPort.SpherePacking.Dim24 (EvenNormSq Unimodular Rootless)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- At `a = b = ½ log(β/2)` the throat's temperature `e^{2a} + e^{2b}` is `β`. -/
theorem latS_half_log {β : ℝ} (hβ : 0 < β) :
    RH.ThroatNodes.latS (Real.log (β / 2) / 2) (Real.log (β / 2) / 2) = β := by
  unfold RH.ThroatNodes.latS
  have h : Real.exp (Real.log (β / 2) / 2) ^ 2 = β / 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (Real.log (β / 2) / 2) = Real.log (β / 2) by ring, Real.exp_log (by positivity)]
  rw [h]
  ring

variable {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L)
include hE hU

/-- **`Ẑ_L(β) − Ẑ_Leech(β)` is `r_L(1)` times a positive number**, for every even unimodular `L` and every `β > 0`. -/
theorem twinZ_sub_leech {β : ℝ} (hβ : 0 < β) :
    twinZ L β - twinZ RH.LeechLattice.Λ β =
      (RH.PlaneJoins.rR L 1 : ℝ) * RH.ThroatNodes.deltaR (Real.log (β / 2) / 2) (Real.log (β / 2) / 2) /
        RH.ThroatNodes.latK (Real.log (β / 2) / 2) (Real.log (β / 2) / 2) ^ 24 := by
  set c := Real.log (β / 2) / 2
  have hK := latK_pow_pos c c
  have h := RH.ThroatNodes.lat_minus_leech hE hU c c
  rw [RH.ThroatNodes.leechThroat_eq, latThroat_eq_twinZ, latThroat_eq_twinZ, latS_half_log hβ, sub_self,
    Real.cosh_zero, inv_one, one_pow, one_mul, ← mul_sub] at h
  rw [eq_div_iff hK.ne', mul_comm, h]

/-- **Leech is below every lattice of its genus, at every temperature.** -/
theorem leech_twinZ_le_genus {β : ℝ} (hβ : 0 < β) : twinZ RH.LeechLattice.Λ β ≤ twinZ L β := by
  have h := twinZ_sub_leech hE hU hβ
  have hK := latK_pow_pos (Real.log (β / 2) / 2) (Real.log (β / 2) / 2)
  have hD := RH.ThroatNodes.deltaR_pos (Real.log (β / 2) / 2) (Real.log (β / 2) / 2)
  have : 0 ≤ twinZ L β - twinZ RH.LeechLattice.Λ β := by rw [h]; positivity
  linarith

/-- **Equality at one temperature exactly when `L` has no roots.** -/
theorem twinZ_eq_leech_iff_rootless {β : ℝ} (hβ : 0 < β) : twinZ L β = twinZ RH.LeechLattice.Λ β ↔ Rootless L := by
  rw [← (RH.ThroatNodes.lat_throat_minimal_iff_rootless hE hU (Real.log (β / 2) / 2) (Real.log (β / 2) / 2)).1,
    RH.ThroatNodes.leechThroat_eq, latThroat_eq_twinZ, latThroat_eq_twinZ, latS_half_log hβ]
  have hK := latK_pow_pos (Real.log (β / 2) / 2) (Real.log (β / 2) / 2)
  constructor
  · intro h; rw [h]
  · intro h; exact mul_left_cancel₀ hK.ne' h

/-- **Equality at one temperature exactly when `L` is Leech**, up to isometry. -/
theorem twinZ_eq_leech_iff_isometric {β : ℝ} (hβ : 0 < β) :
    twinZ L β = twinZ RH.LeechLattice.Λ β ↔ ∃ e : ℝ²⁴ ≃ᵢ ℝ²⁴, e '' (L : Set ℝ²⁴) = (RH.LeechLattice.Λ : Set ℝ²⁴) := by
  rw [twinZ_eq_leech_iff_rootless hE hU hβ]
  constructor
  · exact fun hR => RH.ThroatNodes.conway_leech hE hU hR
  · rintro ⟨e, he⟩
    exact (twinZ_eq_leech_iff_rootless hE hU hβ).1 (twinZ_eq_of_isometric L _ e he β)

/-- **Strictly below every other lattice of the genus, at every temperature.** -/
theorem leech_twinZ_lt_genus (hR : ¬ Rootless L) {β : ℝ} (hβ : 0 < β) :
    twinZ RH.LeechLattice.Λ β < twinZ L β :=
  lt_of_le_of_ne (leech_twinZ_le_genus hE hU hβ) fun h => hR ((twinZ_eq_leech_iff_rootless hE hU hβ).1 h.symm)

end RH.HermiteJoin
