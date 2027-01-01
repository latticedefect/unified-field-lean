import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The fifteen maximal orders of `B(167, ∞)` as quaternary lattices, and the weight-4 Brandt traces

Tom, 2027-01-01: "Start it" (the level-`N` theta build, `dag/plans/2027-01-01_level_N_theta_plan.md`, step 6 and the
trace half of step 8), for chapter 8's weight-4 matter bridge.

**The data.** For each of the fifteen ideal classes `I_i` of a maximal order of the quaternion algebra ramified at
`{167, ∞}` (Sage's `BrandtModule(167).right_ideals()`, in the order of the tree's `B₂(167)`), the left order `O_i` as a
lattice: `Gz i`, the Gram matrix of `trd(x ȳ) = 2N(x)` in an LLL-reduced basis (`det = 167²`), and `trv i`, the reduced
traces of that basis. The tree had two of the fifteen (`Nov07/GrossLattice`: `Lam1 41`; `Nov07/MaximalLam0`: `Lam0 55`).

**Checked here, by the kernel, and joined to the tree.**
* `sos`: each norm form is a sum of squares with positive rational weights (an `LDLᵀ` decomposition, proved by `ring`), so
  positive definite; `coord_sq_le`: for a positive semidefinite symmetric `G` and `G y = e_j`, `x_j² ≤ (xᵀGx) y_j`, so
  every vector of norm `≤ 7` lies in an explicit small box (`complete`): the counts below are of all such vectors.
* **`units_eq`**: `#{x ∈ O_i : N(x) = 1} = 2 w_i` with the tree's Eichler weights `RH.Thesis.BrandtData.eichlerWeights`
  (`2` at `j = 1728`, `3` at `j = 0`, `1` else): the unit groups.
* **`brandt_two_diag`**, **`brandt_three_diag`**: `#{x ∈ O_i : N(x) = q} = B_q(167)_{ii} · #{N(x) = 1}` for `q = 2, 3`, with the
  tree's `B₂(167) = RH.Thesis.Framework.Brandt.B167` and `B₃(167) = B3_167`: Eichler's formula for the diagonal of the
  Brandt matrices, on the explicit lattices.
* **`weight_four_traces`** (scaled by 12): `∑_i (1/|O_i^×|) ∑_{x ∈ O_i, N(x) = p} (trd(x)² − p) = −2, −2, 8, −2` at `p = 2, 3, 5, 7`. This is the
  trace of the weight-4 Brandt matrix (the Brandt module with coefficients `Sym²`, the harmonic polynomials of degree 2 on
  the trace-zero part); Sage gives `tr T_p | S₄(Γ₀(167)) = −2, −2, 8, −2` (`dim = 41`), as Eichler's trace formula says they
  must agree. So the weight-4 Hecke traces at level 167, the numbers behind chapter 8's matter bridge, are computed from the
  fifteen lattices alone.

**Not here.** That `O_i` are maximal orders of `B(−1, −167)` (the Gram matrices are checked, the multiplication is not);
Eichler's trace formula itself; the split `41 = 15 + 26` and the traces `11, 34, 83` on the 26-dimensional piece (plan
step 8).
-/

set_option autoImplicit false

namespace RH.LevelTheta

open Matrix Finset

attribute [local instance 10000] Int.instDecidableEq instDecidableEqRat

/-- **The generic coordinate bound**: `x_j² ≤ (xᵀGx)·y_j` when `G` is symmetric positive semidefinite and `Gy = e_j`. -/
theorem coord_sq_le (G : Matrix (Fin 4) (Fin 4) ℚ) (hs : Gᵀ = G) (hpos : ∀ z : Fin 4 → ℚ, 0 ≤ z ⬝ᵥ (G *ᵥ z))
    (y : Fin 4 → ℚ) (j : Fin 4) (hy : G *ᵥ y = fun k => if k = j then 1 else 0) (x : Fin 4 → ℚ) :
    x j ^ 2 ≤ (x ⬝ᵥ (G *ᵥ x)) * y j := by
  have hxy : x ⬝ᵥ (G *ᵥ y) = x j := by rw [hy]; simp [dotProduct]
  have hyy : y ⬝ᵥ (G *ᵥ y) = y j := by rw [hy]; simp [dotProduct]
  have hyx : y ⬝ᵥ (G *ᵥ x) = x j := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm, hxy]
  have key : ∀ t : ℚ, 0 ≤ x ⬝ᵥ (G *ᵥ x) - 2 * t * x j + t ^ 2 * y j := by
    intro t
    have h := hpos (x - t • y)
    have e : (x - t • y) ⬝ᵥ (G *ᵥ (x - t • y)) = x ⬝ᵥ (G *ᵥ x) - 2 * t * x j + t ^ 2 * y j := by
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hxy, hyy, hyx]
      ring
    linarith
  have hg : 0 ≤ y j := by have := hpos y; rwa [hyy] at this
  rcases hg.lt_or_eq with hg | hg
  · have := key (x j / y j)
    have h2 : x ⬝ᵥ (G *ᵥ x) - 2 * (x j / y j) * x j + (x j / y j) ^ 2 * y j = x ⬝ᵥ (G *ᵥ x) - x j ^ 2 / y j := by
      field_simp; ring
    rw [h2] at this
    have : x j ^ 2 / y j ≤ x ⬝ᵥ (G *ᵥ x) := by linarith
    rwa [div_le_iff₀ hg] at this
  · rw [← hg]
    by_cases hxj : x j = 0
    · rw [hxj]; simp
    · have := key ((x ⬝ᵥ (G *ᵥ x) + 1) / (2 * x j))
      rw [← hg] at this
      have h3 : x ⬝ᵥ (G *ᵥ x) - 2 * ((x ⬝ᵥ (G *ᵥ x) + 1) / (2 * x j)) * x j +
          ((x ⬝ᵥ (G *ᵥ x) + 1) / (2 * x j)) ^ 2 * 0 = -1 := by
        field_simp; ring
      linarith

/-- The Gram matrices `trd(x ȳ)` of the fifteen left orders (LLL-reduced bases). -/
def Gz : Fin 15 → Matrix (Fin 4) (Fin 4) ℤ := ![!![2, 0, -1, 0; 0, 2, 0, -1; -1, 0, 84, 0; 0, -1, 0, 84],
    !![2, 0, 0, -1; 0, 8, 3, 0; 0, 3, 22, 0; -1, 0, 0, 84],
    !![2, 0, 0, -1; 0, 6, -1, 0; 0, -1, 28, 0; -1, 0, 0, 84],
    !![2, 1, -1, 1; 1, 6, 2, -1; -1, 2, 32, 14; 1, -1, 14, 92],
    !![2, 0, -1, -1; 0, 22, 4, 5; -1, 4, 24, 9; -1, 5, 9, 32],
    !![2, -1, 0, 0; -1, 10, 2, -1; 0, 2, 18, -9; 0, -1, -9, 88],
    !![2, 0, -1, -1; 0, 22, 4, -5; -1, 4, 24, -8; -1, -5, -8, 32],
    !![2, 1, 1, -1; 1, 16, 6, 2; 1, 6, 24, -5; -1, 2, -5, 44],
    !![2, -1, -1, -1; -1, 16, 6, -2; -1, 6, 24, 5; -1, -2, 5, 44],
    !![2, 0, 0, -1; 0, 12, 1, 0; 0, 1, 14, 0; -1, 0, 0, 84],
    !![2, 0, 0, 1; 0, 12, 5, 0; 0, 5, 16, 0; 1, 0, 0, 84],
    !![2, 1, -1, -1; 1, 2, 0, 0; -1, 0, 112, -55; -1, 0, -55, 112],
    !![2, 1, 0, 1; 1, 4, -1, 1; 0, -1, 48, -24; 1, 1, -24, 96],
    !![2, 1, 1, 1; 1, 14, 7, -3; 1, 7, 16, 5; 1, -3, 5, 88],
    !![2, 0, 0, -1; 0, 4, 1, 0; 0, 1, 42, 0; -1, 0, 0, 84]]
/-- The reduced traces of the basis vectors. -/
def trv : Fin 15 → Fin 4 → ℤ := ![![-2, 0, 1, 0], ![-2, 0, 0, 1], ![-2, 0, 0, 1], ![-2, -1, 1, -1], ![-2, 0, 1, 1], ![-2, 1, 0, 0], ![-2, 0, 1, 1], ![-2, -1, -1, 1], ![-2, 1, 1, 1], ![-2, 0, 0, 1], ![-2, 0, 0, -1], ![-2, -1, 1, 1], ![-2, -1, 0, -1], ![-2, -1, -1, -1], ![-2, 0, 0, 1]]
/-- `LDLᵀ`: the weights and the unit upper triangular factor. -/
def Dq : Fin 15 → Fin 4 → ℚ := ![![(2 : ℚ), (2 : ℚ), (167/2 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (8 : ℚ), (167/8 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (6 : ℚ), (167/6 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (11/2 : ℚ), (334/11 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (22 : ℚ), (501/22 : ℚ), (167/6 : ℚ)],
    ![(2 : ℚ), (19/2 : ℚ), (334/19 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (22 : ℚ), (501/22 : ℚ), (167/6 : ℚ)],
    ![(2 : ℚ), (31/2 : ℚ), (668/31 : ℚ), (167/4 : ℚ)],
    ![(2 : ℚ), (31/2 : ℚ), (668/31 : ℚ), (167/4 : ℚ)],
    ![(2 : ℚ), (12 : ℚ), (167/12 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (12 : ℚ), (167/12 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (3/2 : ℚ), (334/3 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (7/2 : ℚ), (334/7 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (27/2 : ℚ), (334/27 : ℚ), (167/2 : ℚ)],
    ![(2 : ℚ), (4 : ℚ), (167/4 : ℚ), (167/2 : ℚ)]]
def Lq : Fin 15 → Matrix (Fin 4) (Fin 4) ℚ := ![!![(1 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ); (0 : ℚ), (1 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (3/8 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (-1/6 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ); (0 : ℚ), (1 : ℚ), (5/11 : ℚ), (-3/11 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (2/11 : ℚ), (5/22 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/3 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (-1/2 : ℚ), (0 : ℚ), (0 : ℚ); (0 : ℚ), (1 : ℚ), (4/19 : ℚ), (-2/19 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (-1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (2/11 : ℚ), (-5/22 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (-1/3 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (11/31 : ℚ), (5/31 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (-1/4 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (11/31 : ℚ), (-5/31 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/4 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (1/12 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (1/2 : ℚ); (0 : ℚ), (1 : ℚ), (5/12 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (1/3 : ℚ), (1/3 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (-1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (1/2 : ℚ), (0 : ℚ), (1/2 : ℚ); (0 : ℚ), (1 : ℚ), (-2/7 : ℚ), (1/7 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (-1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (1/2 : ℚ), (1/2 : ℚ), (1/2 : ℚ); (0 : ℚ), (1 : ℚ), (13/27 : ℚ), (-7/27 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (1/2 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)],
    !![(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ); (0 : ℚ), (1 : ℚ), (1/4 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ); (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]
/-- The columns of `G⁻¹`. -/
def Yq : Fin 15 → Fin 4 → Fin 4 → ℚ := ![![![(84/167 : ℚ), (0 : ℚ), (1/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (84/167 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (2/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1/167 : ℚ), (0 : ℚ), (2/167 : ℚ)]],
    ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (22/167 : ℚ), (-3/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (-3/167 : ℚ), (8/167 : ℚ), (0 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]],
    ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (28/167 : ℚ), (1/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (1/167 : ℚ), (6/167 : ℚ), (0 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]],
    ![![(96/167 : ℚ), (-18/167 : ℚ), (5/167 : ℚ), (-2/167 : ℚ)], ![(-18/167 : ℚ), (32/167 : ℚ), (-3/167 : ℚ), (1/167 : ℚ)], ![(5/167 : ℚ), (-3/167 : ℚ), (6/167 : ℚ), (-1/167 : ℚ)], ![(-2/167 : ℚ), (1/167 : ℚ), (-1/167 : ℚ), (2/167 : ℚ)]],
    ![![(86/167 : ℚ), (-1/167 : ℚ), (3/167 : ℚ), (2/167 : ℚ)], ![(-1/167 : ℚ), (8/167 : ℚ), (-1/167 : ℚ), (-1/167 : ℚ)], ![(3/167 : ℚ), (-1/167 : ℚ), (8/167 : ℚ), (-2/167 : ℚ)], ![(2/167 : ℚ), (-1/167 : ℚ), (-2/167 : ℚ), (6/167 : ℚ)]],
    ![![(88/167 : ℚ), (9/167 : ℚ), (-1/167 : ℚ), (0 : ℚ)], ![(9/167 : ℚ), (18/167 : ℚ), (-2/167 : ℚ), (0 : ℚ)], ![(-1/167 : ℚ), (-2/167 : ℚ), (10/167 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (0 : ℚ), (1/167 : ℚ), (2/167 : ℚ)]],
    ![![(88/167 : ℚ), (0 : ℚ), (5/167 : ℚ), (4/167 : ℚ)], ![(0 : ℚ), (8/167 : ℚ), (-1/167 : ℚ), (1/167 : ℚ)], ![(5/167 : ℚ), (-1/167 : ℚ), (8/167 : ℚ), (2/167 : ℚ)], ![(4/167 : ℚ), (1/167 : ℚ), (2/167 : ℚ), (6/167 : ℚ)]],
    ![![(88/167 : ℚ), (-5/167 : ℚ), (-2/167 : ℚ), (2/167 : ℚ)], ![(-5/167 : ℚ), (12/167 : ℚ), (-3/167 : ℚ), (-1/167 : ℚ)], ![(-2/167 : ℚ), (-3/167 : ℚ), (8/167 : ℚ), (1/167 : ℚ)], ![(2/167 : ℚ), (-1/167 : ℚ), (1/167 : ℚ), (4/167 : ℚ)]],
    ![![(88/167 : ℚ), (5/167 : ℚ), (2/167 : ℚ), (2/167 : ℚ)], ![(5/167 : ℚ), (12/167 : ℚ), (-3/167 : ℚ), (1/167 : ℚ)], ![(2/167 : ℚ), (-3/167 : ℚ), (8/167 : ℚ), (-1/167 : ℚ)], ![(2/167 : ℚ), (1/167 : ℚ), (-1/167 : ℚ), (4/167 : ℚ)]],
    ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (14/167 : ℚ), (-1/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (-1/167 : ℚ), (12/167 : ℚ), (0 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]],
    ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (-1/167 : ℚ)], ![(0 : ℚ), (16/167 : ℚ), (-5/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (-5/167 : ℚ), (12/167 : ℚ), (0 : ℚ)], ![(-1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]],
    ![![(114/167 : ℚ), (-57/167 : ℚ), (2/167 : ℚ), (2/167 : ℚ)], ![(-57/167 : ℚ), (112/167 : ℚ), (-1/167 : ℚ), (-1/167 : ℚ)], ![(2/167 : ℚ), (-1/167 : ℚ), (2/167 : ℚ), (1/167 : ℚ)], ![(2/167 : ℚ), (-1/167 : ℚ), (1/167 : ℚ), (2/167 : ℚ)]],
    ![![(96/167 : ℚ), (-24/167 : ℚ), (-1/167 : ℚ), (-1/167 : ℚ)], ![(-24/167 : ℚ), (48/167 : ℚ), (1/167 : ℚ), (0 : ℚ)], ![(-1/167 : ℚ), (1/167 : ℚ), (4/167 : ℚ), (1/167 : ℚ)], ![(-1/167 : ℚ), (0 : ℚ), (1/167 : ℚ), (2/167 : ℚ)]],
    ![![(88/167 : ℚ), (-5/167 : ℚ), (-3/167 : ℚ), (-1/167 : ℚ)], ![(-5/167 : ℚ), (16/167 : ℚ), (-7/167 : ℚ), (1/167 : ℚ)], ![(-3/167 : ℚ), (-7/167 : ℚ), (14/167 : ℚ), (-1/167 : ℚ)], ![(-1/167 : ℚ), (1/167 : ℚ), (-1/167 : ℚ), (2/167 : ℚ)]],
    ![![(84/167 : ℚ), (0 : ℚ), (0 : ℚ), (1/167 : ℚ)], ![(0 : ℚ), (42/167 : ℚ), (-1/167 : ℚ), (0 : ℚ)], ![(0 : ℚ), (-1/167 : ℚ), (4/167 : ℚ), (0 : ℚ)], ![(1/167 : ℚ), (0 : ℚ), (0 : ℚ), (2/167 : ℚ)]]]
/-- Box radii for `xᵀGx ≤ 14` (norm `≤ 7`). -/
def rad : Fin 15 → Fin 4 → ℕ := ![![2, 2, 0, 0], ![2, 1, 0, 0], ![2, 1, 0, 0], ![2, 1, 0, 0], ![2, 0, 0, 0], ![2, 1, 0, 0], ![2, 0, 0, 0], ![2, 1, 0, 0], ![2, 1, 0, 0], ![2, 1, 1, 0], ![2, 1, 1, 0], ![3, 3, 0, 0], ![2, 2, 0, 0], ![2, 1, 1, 0], ![2, 1, 0, 0]]

def Gq (i : Fin 15) : Matrix (Fin 4) (Fin 4) ℚ := (Gz i).map (Int.cast : ℤ → ℚ)

theorem sos (i : Fin 15) (z : Fin 4 → ℚ) :
    z ⬝ᵥ (Gq i *ᵥ z) = ∑ k, Dq i k * (∑ l, Lq i k l * z l) ^ 2 := by
  fin_cases i <;>
    simp [Gq, Gz, Dq, Lq, dotProduct, mulVec, Fin.sum_univ_four] <;> ring

theorem Dq_pos : ∀ i k, 0 < Dq i k := by decide +kernel

theorem pos (i : Fin 15) (z : Fin 4 → ℚ) : 0 ≤ z ⬝ᵥ (Gq i *ᵥ z) := by
  rw [sos]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Dq_pos i k).le (sq_nonneg _)

theorem symm_Z : ∀ i, (Gz i)ᵀ = Gz i := by decide +kernel

theorem symm (i : Fin 15) : (Gq i)ᵀ = Gq i := by
  rw [Gq, ← Matrix.transpose_map, symm_Z]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inv_cols : ∀ i j, Gq i *ᵥ Yq i j = fun k => if k = j then 1 else 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem radius_ok : ∀ i j, 14 * Yq i j j < ((rad i j : ℚ) + 1) ^ 2 := by decide +kernel

def qfZ (i : Fin 15) (x : Fin 4 → ℤ) : ℤ := x ⬝ᵥ (Gz i *ᵥ x)

theorem qf_cast (i : Fin 15) (x : Fin 4 → ℤ) :
    ((qfZ i x : ℤ) : ℚ) = (fun k => (x k : ℚ)) ⬝ᵥ (Gq i *ᵥ fun k => (x k : ℚ)) := by
  simp [qfZ, Gq, dotProduct, mulVec, Fin.sum_univ_four]

/-- The box of radii `rad i`. -/
def box (i : Fin 15) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun j => (((List.range (2 * rad i j + 1) : List ℕ)).map fun k : ℕ => (k : ℤ) - (rad i j : ℤ)).toFinset

theorem mem_box {i : Fin 15} {x : Fin 4 → ℤ} (h : ∀ j, |x j| ≤ rad i j) : x ∈ box i := by
  refine Fintype.mem_piFinset.2 fun j => List.mem_toFinset.2 (List.mem_map.2 ⟨(x j + rad i j).toNat, ?_, ?_⟩)
  · have := abs_le.1 (h j)
    rw [List.mem_range]; omega
  · have := abs_le.1 (h j)
    omega

/-- **Every vector of norm `≤ 7` is in the box.** -/
theorem complete (i : Fin 15) (x : Fin 4 → ℤ) (hx : qfZ i x ≤ 14) : x ∈ box i := by
  refine mem_box fun j => ?_
  have h1 := coord_sq_le (Gq i) (symm i) (pos i) (Yq i j) j (inv_cols i j) (fun k => (x k : ℚ))
  have hq : (fun k => (x k : ℚ)) ⬝ᵥ (Gq i *ᵥ fun k => (x k : ℚ)) ≤ 14 := by
    rw [← qf_cast]; exact_mod_cast hx
  have hy : 0 ≤ Yq i j j := by
    have := coord_sq_le (Gq i) (symm i) (pos i) (Yq i j) j (inv_cols i j) (Yq i j)
    nlinarith [pos i (Yq i j), sq_nonneg (Yq i j j)]
  have h2 : ((x j : ℚ)) ^ 2 < ((rad i j : ℚ) + 1) ^ 2 := by
    calc ((x j : ℚ)) ^ 2 ≤ _ := h1
      _ ≤ 14 * Yq i j j := by nlinarith
      _ < _ := radius_ok i j
  have h3 : |(x j : ℚ)| < (rad i j : ℚ) + 1 := by
    have := abs_lt_of_sq_lt_sq' h2 (by positivity)
    exact abs_lt.2 this
  have : |x j| < (rad i j : ℤ) + 1 := by exact_mod_cast h3
  omega

/-- The vectors of `O_i` of norm `m`. -/
def shell (i : Fin 15) (m : ℤ) : Finset (Fin 4 → ℤ) := (box i).filter fun x => qfZ i x = 2 * m

theorem mem_shell_iff (i : Fin 15) (m : ℤ) (hm : m ≤ 7) (x : Fin 4 → ℤ) : x ∈ shell i m ↔ qfZ i x = 2 * m := by
  constructor
  · intro h; exact (Finset.mem_filter.1 h).2
  · intro h; exact Finset.mem_filter.2 ⟨complete i x (by omega), h⟩

set_option maxRecDepth 100000 in
/-- **The unit groups**: `2 w_i` units, the tree's Eichler weights. -/
theorem units_eq : ∀ i, ((shell i 1).card : ℤ) = 2 * RH.Thesis.BrandtData.eichlerWeights i := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The diagonal of `B₂(167)` and `B₃(167)` from the lattices** (Eichler). -/
theorem brandt_two_diag : ∀ i, ((shell i 2).card : ℤ) = RH.Thesis.Framework.Brandt.B167 i i * (shell i 1).card := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem brandt_three_diag : ∀ i, ((shell i 3).card : ℤ) = RH.Thesis.Framework.Brandt.B3_167 i i * (shell i 1).card := by
  decide +kernel

/-- The weight-4 sum `∑_{N(x) = p} (trd(x)² − p)` on `O_i`. -/
def w4 (i : Fin 15) (p : ℤ) : ℤ := ∑ x ∈ shell i p, ((trv i ⬝ᵥ x) ^ 2 - p)

set_option maxRecDepth 100000 in
/-- **The weight-4 Brandt traces at level 167**, scaled by 12 (`|O_i^×| ∈ {2, 4, 6}` divides 12):
`∑_i (12/|O_i^×|) ∑_{N(x)=p} (trd(x)² − p) = 12 · (−2, −2, 8, −2)` at `p = 2, 3, 5, 7`. -/
theorem weight_four_traces :
    ∑ i, w4 i 2 * (12 / ((shell i 1).card : ℤ)) = 12 * (-2) ∧ ∑ i, w4 i 3 * (12 / ((shell i 1).card : ℤ)) = 12 * (-2) ∧
    ∑ i, w4 i 5 * (12 / ((shell i 1).card : ℤ)) = 12 * 8 ∧ ∑ i, w4 i 7 * (12 / ((shell i 1).card : ℤ)) = 12 * (-2) ∧
    ∀ i, ((shell i 1).card : ℤ) ∣ 12 := by
  decide +kernel

end RH.LevelTheta
