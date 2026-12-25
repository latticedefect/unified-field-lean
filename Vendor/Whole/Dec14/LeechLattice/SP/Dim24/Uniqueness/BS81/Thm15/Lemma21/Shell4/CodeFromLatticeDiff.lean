-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/CodeFromLatticeDiff.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.CodeFromLattice  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.CodeFromLattice`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.Thm15.Lemma21.ScaledCoord  -- PORT: was `import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.ScaledCoord`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Even differences lie in `codeFromLattice`

If `x,y ∈ latticeL C` have integer scaled coordinates `zx, zy`, then the mod-`2` word obtained from
the even coordinate difference `zx - zy` lies in `codeFromLattice`. This is a basic helper used in
the Type III bound in BS81 Lemma 21.

## Main statement
* `Shell4IsometryCodeFromLatticeDiff.halfWord_sub_mem_codeFromLattice`

-/


namespace SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

noncomputable section

open Uniqueness.BS81
open Uniqueness.BS81.Thm15.Lemma21

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

namespace Shell4IsometryCodeFromLatticeDiff

local notation "code" => CodeFromLattice.codeFromLattice

/-- If `zx-zy` is coordinatewise even, then `halfWord (zx-zy)` lies in the extracted code. -/
theorem halfWord_sub_mem_codeFromLattice  -- PORT: dropped `public`
    (C : Set ℝ²⁴)
    (hDn : Uniqueness.BS81.Thm15.Lemma20.ContainsDn C 24)
    {x y : ℝ²⁴}
    (hx : x ∈ (latticeL C : Set ℝ²⁴))
    (hy : y ∈ (latticeL C : Set ℝ²⁴))
    (zx zy : Fin 24 → ℤ)
    (hzx : ∀ i : Fin 24, scaledCoord hDn.e i x = (zx i : ℝ))
    (hzy : ∀ i : Fin 24, scaledCoord hDn.e i y = (zy i : ℝ))
    (hEven : ∀ i : Fin 24, Even (zx i - zy i)) :
    (fun i : Fin 24 => (((zx i - zy i) / 2 : ℤ) : ZMod 2)) ∈ code (C := C) hDn := by
  refine ⟨x - y, (latticeL C).sub_mem hx hy, zx - zy, ?_, hEven, fun _ => rfl⟩
  · intro i
    calc
      scaledCoord hDn.e i (x - y) =
          scaledCoord hDn.e i x - scaledCoord hDn.e i y :=
            scaledCoord_sub (e := hDn.e) i x y
      _ = (zx i : ℝ) - (zy i : ℝ) := by simp [hzx i, hzy i]
      _ = ((zx i - zy i : ℤ) : ℝ) := by norm_cast

end Shell4IsometryCodeFromLatticeDiff

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.IsometrySteps

end SPPort  -- PORT: see the namespace line
