import Vendor.Whole.Dec31.RootTriangle.CyclotomicLattice
import Vendor.Whole.Dec20.LisiTriality.Triality

/-!
# Triality on four hexagonal planes of E₈

Tom, 2026-12-31: "join it to the triality and spectral triple".

The prime `3` at rank 8 (`e8_cyclotomic`: `C¹⁰` has order `3` and fixes no vector) says E₈ is a lattice over `ℤ[ω]`, `ω³ = 1`, of rank `4`. Each copy of
`A₂`, the hexagonal plane with its six roots, is `ℤ[ω]` itself, with `ω` the turn by `120°`. Lisi's triality on E₈ (`RH.LisiTriality.tri`, order `3`,
`tri_tri_tri`) is the same kind of turn on half of the lattice:

* **`four_planes`**: eight roots of E₈ (doubled coordinates, norm `8`) span four orthogonal copies of `A₂`: their Gram matrix is four blocks
  `[[8, −4], [−4, 8]]`.
* **`triality_on_planes`**: triality fixes the first two planes root by root and turns the other two by `ω`: `t(m) = n`, `t(n) = −m − n`.
* **`omega_fixes_nothing`**: on a turned plane nothing but `0` is fixed (`αm + βn ↦ −βm + (α − β)n`).

So triality is `(1, 1, ω, ω)` on an `A₂⁴` of E₈, where `C¹⁰` is a turn of order `3` with no fixed vector, of the kind `(ω, ω, ω, ω)`.

**What it teaches.** The `ℤ[ω]`-structure behind the prime `3` at rank 8 and Lisi's triality are the same turn of the hexagonal plane, on all four
planes for the first and on two for the second. The four planes meet in a glue group of order `9` (discriminant `81 = 9²`, computed): the tetracode.

**Not here.** That `C¹⁰` is `ω` on these same four planes (the two live in different coordinates). The tree's colour `A₂⁴` (`RH.ColourGlue`,
`kissingNumber_eight_eq_colour_states`) is another copy: triality does not keep its charges (computed), so the join to it needs an element of
`W(E₈)` carrying one `A₂⁴` to the other, not built. Connes' spectral triple of the Standard Model is not in the tree; `RH.Horn.SpectralTriple` is the
spectrum of a Laplacian on a compact orbifold.
-/

set_option autoImplicit false

namespace RH.RootTriangle

open RH.LisiTriality RH.GluedGenus

/-- The eight roots: `a₁, b₁, a₂, b₂` fixed by triality, `m₁, n₁, m₂, n₂` turned. -/
def planeRoots : Fin 8 → Fin 8 → ℤ :=
  ![![-2, 0, -2, 0, 0, 0, 0, 0], ![0, 0, 2, -2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -2, 0, 2], ![0, 0, 0, 0, 0, 0, 2, -2],
    ![-1, -1, 1, 1, -1, -1, -1, -1], ![1, -1, -1, -1, -1, 1, 1, 1], ![-1, -1, 1, 1, 1, 1, 1, 1],
    ![1, -1, -1, -1, 1, -1, -1, -1]]

/-- **Four orthogonal hexagonal planes in E₈.** -/
theorem four_planes :
    (∀ k, InE8Dbl (planeRoots k) ∧ ∑ i, planeRoots k i ^ 2 = 8) ∧
      (Matrix.of fun k l => ∑ i, planeRoots k i * planeRoots l i) =
        !![8, -4, 0, 0, 0, 0, 0, 0; -4, 8, 0, 0, 0, 0, 0, 0; 0, 0, 8, -4, 0, 0, 0, 0; 0, 0, -4, 8, 0, 0, 0, 0;
          0, 0, 0, 0, 8, -4, 0, 0; 0, 0, 0, 0, -4, 8, 0, 0; 0, 0, 0, 0, 0, 0, 8, -4; 0, 0, 0, 0, 0, 0, -4, 8] := by
  refine ⟨fun k => ?_, by decide⟩
  unfold InE8Dbl
  revert k
  decide

/-- **Triality fixes two planes and turns two by `ω`.** -/
theorem triality_on_planes :
    tri (planeRoots 0) = planeRoots 0 ∧ tri (planeRoots 1) = planeRoots 1 ∧ tri (planeRoots 2) = planeRoots 2 ∧
      tri (planeRoots 3) = planeRoots 3 ∧
      tri (planeRoots 4) = planeRoots 5 ∧ tri (planeRoots 5) = -planeRoots 4 - planeRoots 5 ∧
      tri (planeRoots 6) = planeRoots 7 ∧ tri (planeRoots 7) = -planeRoots 6 - planeRoots 7 := by
  decide

/-- **`ω` fixes nothing on a turned plane**: `αm + βn ↦ −βm + (α − β)n` is the identity only at `0`. -/
theorem omega_fixes_nothing (α β : ℤ) (h : -β = α ∧ α - β = β) : α = 0 ∧ β = 0 := by omega

end RH.RootTriangle
