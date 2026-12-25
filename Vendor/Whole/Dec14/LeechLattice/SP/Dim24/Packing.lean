-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Packing.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Defs  -- PORT: was `public import SpherePacking.Dim24.LeechLattice.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Basis  -- PORT: was `import SpherePacking.Dim24.LeechLattice.Basis`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Norm  -- PORT: was `import SpherePacking.Dim24.LeechLattice.Norm`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# The Leech lattice packing

This file defines the Leech lattice packing as a periodic sphere packing in `ℝ²⁴` and computes
its density.

## Main definitions
* `LeechPacking`

## Main statements
* `LeechPacking_density`
* `LeechPacking_density_le_SpherePackingConstant`
-/

namespace SpherePacking.Dim24

noncomputable section

open scoped BigOperators Real
open MeasureTheory Metric

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- The Leech lattice packing as a periodic sphere packing in `ℝ²⁴`. -/
noncomputable def LeechPacking : PeriodicSpherePacking 24 where  -- PORT: dropped `@[expose]`, dropped `public`
  separation := 2
  lattice := LeechLattice
  centers := LeechLattice
  centers_dist := by
    intro x y hxy
    simpa [Subtype.dist_eq, dist_eq_norm] using
      (leech_norm_lower_bound ((x : ℝ²⁴) - (y : ℝ²⁴)) (sub_mem x.property y.property) (by
        intro h
        exact hxy (Subtype.ext <| sub_eq_zero.mp h)))
  lattice_action x y := add_mem

/-- The separation of the Leech packing is `2`. -/
lemma LeechPacking_separation : LeechPacking.separation = 2 := rfl  -- PORT: dropped `public`

/-- The underlying lattice of the Leech packing is `LeechLattice`. -/
lemma LeechPacking_lattice : LeechPacking.lattice = LeechLattice := rfl  -- PORT: dropped `public`

/-- The Leech packing has a single orbit of centers under lattice translations. -/
lemma LeechPacking_numReps : LeechPacking.numReps = 1 :=  -- PORT: dropped `public`
  PeriodicSpherePacking.numReps_eq_one (S := LeechPacking) rfl

/-- Density of the Leech packing: `Vol(B(0,1)) = π^12 / 12!` (since it is unimodular). -/
theorem LeechPacking_density :  -- PORT: dropped `public`
    LeechPacking.density = ENNReal.ofReal π ^ 12 / (Nat.factorial 12) := by
  have hd : (0 : ℕ) < 24 := by omega
  set L : ℝ := ∑ i : Fin 24, ‖(Leech_ℤBasis i : ℝ²⁴)‖
  let bL := Leech_ℤBasis.ofZLatticeBasis ℝ LeechLattice
  have hL : ∀ x ∈ ZSpan.fundamentalDomain bL, ‖x‖ ≤ L := by
    intro x hx
    have hfract : ZSpan.fract bL x = x :=
      (ZSpan.fract_eq_self (b := bL) (x := x)).2 hx
    simpa [L, bL, hfract] using (ZSpan.norm_fract_le (K := ℝ) (b := bL) x)
  rw [PeriodicSpherePacking.density_eq (S := LeechPacking) (b := Leech_ℤBasis) (L := L) hL hd]
  simp only [LeechPacking_numReps, Nat.cast_one, LeechPacking_separation, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, div_self, one_mul, LeechPacking_lattice,
    leech_fundamentalDomain_volume, div_one]
  have hvol :
      volume (ball (0 : ℝ²⁴) (1 : ℝ)) = ENNReal.ofReal (π ^ (12 : ℕ) / (Nat.factorial 12 : ℝ)) := by
    simpa [finrank_euclideanSpace] using
      (InnerProductSpace.volume_ball_of_dim_even (E := ℝ²⁴) (k := 12) (hk := by simp)
        (x := (0 : ℝ²⁴)) (r := (1 : ℝ)))
  rw [hvol]
  have hfac_pos : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by exact_mod_cast Nat.factorial_pos 12
  rw [ENNReal.ofReal_div_of_pos hfac_pos]
  simp [ENNReal.ofReal_pow Real.pi_pos.le, ENNReal.ofReal_natCast]

/-- The Leech packing realizes a lower bound on `SpherePackingConstant 24` by definition. -/
theorem LeechPacking_density_le_SpherePackingConstant :  -- PORT: dropped `public`
    LeechPacking.density ≤ SpherePackingConstant 24 := by
  simpa [SpherePackingConstant] using
    (le_iSup (fun S : SpherePacking 24 => S.density) (LeechPacking.toSpherePacking))

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
