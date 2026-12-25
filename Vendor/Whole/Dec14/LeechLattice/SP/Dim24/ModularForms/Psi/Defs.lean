-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/ModularForms/Psi/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.JacobiTheta  -- PORT: was `public import SpherePacking.ModularForms.JacobiTheta`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# The functions `ψI`, `ψS`, `ψT` for `Γ(2)`

This file defines the functions `ψI`, `ψS`, `ψT` used in the dimension-24 argument.

## References
* `dim_24.tex`, Section 3 (`sec:b`), equations (3.1)-(3.3).
-/


namespace SpherePacking.Dim24

noncomputable section

open scoped Real ModularForm _root_.ModularForm  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open UpperHalfPlane Complex ModularGroup MatrixGroups _root_.UpperHalfPlane _root_.Complex _root_.ModularGroup  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

/-- The point `it ∈ ℍ` on the positive imaginary axis. -/
  -- PORT: dropped `@[expose]`
def it (t : ℝ) (ht : 0 < t) : ℍ :=  -- PORT: dropped `public`
  ⟨Complex.I * (t : ℂ), by simpa using ht⟩

/-- `ψ_I` from `dim_24.tex` (eq. (3.1)),
expressed using `Θ₂,Θ₃,Θ₄` from `JacobiTheta.lean`. -/
  -- PORT: dropped `@[expose]`
def ψI (z : ℍ) : ℂ :=  -- PORT: dropped `public`
  (7 * (Θ₄ z) ^ 20 * (Θ₂ z) ^ 8
        + 7 * (Θ₄ z) ^ 24 * (Θ₂ z) ^ 4
        + 2 * (Θ₄ z) ^ 28) / (Δ z) ^ 2

/-- `ψ_S := ψ_I |_{-10} S`. -/
  -- PORT: dropped `@[expose]`
def ψS : ℍ → ℂ := ψI ∣[-10] S  -- PORT: dropped `public`

/-- `ψ_T := ψ_I |_{-10} T`. -/
  -- PORT: dropped `@[expose]`
def ψT : ℍ → ℂ := ψI ∣[-10] T  -- PORT: dropped `public`

end

end SpherePacking.Dim24

end SPPort  -- PORT: see the namespace line
