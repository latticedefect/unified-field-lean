-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/BS81ToHarmonic24.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.MeanZeroHarmonics24.Basic  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.MeanZeroHarmonics24.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.AvgLemmas24  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.AvgLemmas24`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.EvalLemmas24  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.EvalLemmas24`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm14.Design.Defs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm14.Design.Defs`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# From the BS81 axiom to harmonic moments

This file proves the reverse direction in the bridge:
`IsBS81SphericalDesign24 t C → IsHarmonicDesign24 t C`.

The proof specializes the BS81 averaging identity to harmonic homogeneous polynomials and uses
that their sphere average is `0` in positive degree.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.Bridge24

noncomputable section

open scoped BigOperators RealInnerProductSpace

open Uniqueness.BS81.LP

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

lemma bs81_unit_norm {t : ℕ} {C : Finset ℝ²⁴} (hD : IsBS81SphericalDesign24 t C) :
    ∀ u ∈ C, ‖u‖ = (1 : ℝ) :=
  hD.1

lemma bs81_avg_eq_sphereAvg
    {t : ℕ} {C : Finset ℝ²⁴} (hD : IsBS81SphericalDesign24 t C)
    (k : ℕ) (p : MvPolynomial (Fin 24) ℝ) (hk : k ≤ t) (hp : p.IsHomogeneous k) :
    finsetAvg C (mvPolyEval24 p) = sphereAvg24 (mvPolyEval24 p) :=
  hD.2 k p hk hp

lemma finsetAvg_evalPk24_eq_sphereAvg24_evalPk24_of_bs81
    (t : ℕ) (C : Finset ℝ²⁴) (hD : IsBS81SphericalDesign24 t C)
    (k : ℕ) (p : Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer.Pk k)
    (hk : k ≤ t) :
    finsetAvg C (fun x : ℝ²⁴ => evalPk24 (k := k) (y := x) p) =
      sphereAvg24 (fun x : ℝ²⁴ => evalPk24 (k := k) (y := x) p) := by
  -- Apply BS81's identity to the underlying `MvPolynomial`.
  simpa [Bridge24.mvPolyEval24_eq_evalPk24_of_memPk (p := p)] using
    bs81_avg_eq_sphereAvg (hD := hD) (k := k) (p := p.1) hk p.2

/-- BS81 equation (14) implies vanishing of all harmonic moments (dimension `24`). -/
theorem isHarmonicDesign24_of_isBS81SphericalDesign24  -- PORT: dropped `public`
    (t : ℕ) (C : Finset ℝ²⁴) (hD : IsBS81SphericalDesign24 t C) :
    IsHarmonicDesign24 t C := by
  intro k hk1 hkt h
  -- First get equality of averages from BS81 applied to the underlying polynomial.
  have havg :
      finsetAvg C
          (fun x : ℝ²⁴ =>
            evalPk24 (k := k) (y := x) (h : Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer.Pk k)) =
        sphereAvg24 (fun x : ℝ²⁴ => evalPk24 (k := k) (y := x)
          (h : Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer.Pk k)) := by
    -- `h : Harm k` coerces to `Pk k`.
    exact finsetAvg_evalPk24_eq_sphereAvg24_evalPk24_of_bs81 t C hD k (↑h) hkt
  -- The sphere average is `0` for `k ≥ 1`.
  have hsph0 :
      sphereAvg24 (fun x : ℝ²⁴ => evalPk24 (k := k) (y := x)
        (h : Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer.Pk k)) = 0 :=
    Bridge24.sphereAvg24_harmonic_degree_pos_eq_zero (k := k) hk1 h
  -- Hence the finite average is `0`, so the finite sum is `0`.
  have havg0 :
      finsetAvg C (fun x : ℝ²⁴ => evalPk24 (k := k) (y := x)
        (h : Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer.Pk k)) = 0 := by
    simpa [hsph0] using havg
  exact sum_eq_zero_of_finsetAvg_eq_zero C (fun u => evalPk24 k u ↑h) havg0

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm14.AdditionTheorem.Bridge24

end SPPort  -- PORT: see the namespace line
