import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Vacuum
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Kretschmann

/-!
# The Kretschmann scalar of Kerr

The planes `R_{ij}` of Kerr's Riemann tensor, taken from the metric, have the traces `tr(R_{ij} R_{pq})` below, each a multiple of
`Re (r + i a c)⁶ / Σ⁶`, and their contraction is `48 M² (r⁶ - 15 r⁴a²c² + 15 r²a⁴c⁴ - a⁶c⁶)/Σ⁶` (`kretschmann_kerr`).

On the proof path: it is a curvature invariant of the hole computed from the metric; for `a c = 0` it is `48 M²/r⁶` (`kretschmann_kerr_equator`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

open RH.GravityLaw.Calculus Filter
open scoped Topology Matrix

/-- `Re (r + i a c)⁶ = r⁶ - 15 r⁴a²c² + 15 r²a⁴c⁴ - a⁶c⁶`. -/
def Z6 (a r c : ℝ) : ℝ := r ^ 6 - 15 * r ^ 4 * a ^ 2 * c ^ 2 + 15 * r ^ 2 * a ^ 4 * c ^ 4 - a ^ 6 * c ^ 6

variable {a r c S D v M : ℝ}

/-- `M² Re (r + i a c)⁶ / Σ⁶`. -/
def W (a r c S M : ℝ) : ℝ := M ^ 2 * Z6 a r c / S ^ 6

/-- Evaluates a trace of two planes of the Riemann table. -/
macro "trfin " R:term : tactic => `(tactic| (
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kerr_tab, W, Z6]; entries; kfin $R))

theorem tr_01_01 (R : Rel a r c S D v (2 * M * r)) :
    (R01 a r c S D v (2 * M * r) (2 * M) 0 * R01 a r c S D v (2 * M * r) (2 * M) 0).trace =
      2 * W a r c S M * (a ^ 2 * c ^ 2 + 4 * r ^ 2 + 3 * a ^ 2 - 8 * M * r) / D := by trfin R

theorem tr_01_13 (R : Rel a r c S D v (2 * M * r)) :
    (R01 a r c S D v (2 * M * r) (2 * M) 0 * R13 a r c S D v (2 * M * r) (2 * M) 0).trace =
      2 * a * v * W a r c S M * (3 * r ^ 2 + 3 * a ^ 2 - 8 * M * r) / D := by trfin R

theorem tr_13_13 (R : Rel a r c S D v (2 * M * r)) :
    (R13 a r c S D v (2 * M * r) (2 * M) 0 * R13 a r c S D v (2 * M * r) (2 * M) 0).trace =
      2 * v * W a r c S M * (8 * M * r * a ^ 2 * c ^ 2 + 2 * r ^ 2 * a ^ 2 + 3 * a ^ 4 - 4 * r ^ 2 * a ^ 2 * c ^ 2 - 4 * a ^ 4 * c ^ 2 - r ^ 4 - 8 * M * r * a ^ 2) / D := by trfin R

theorem tr_02_02 (R : Rel a r c S D v (2 * M * r)) :
    (R02 a r c S D v (2 * M * r) (2 * M) 0 * R02 a r c S D v (2 * M * r) (2 * M) 0).trace =
      2 * W a r c S M * (4 * a ^ 2 * c ^ 2 + r ^ 2 - 3 * a ^ 2 - 2 * M * r) / v := by trfin R

theorem tr_02_23 (R : Rel a r c S D v (2 * M * r)) :
    (R02 a r c S D v (2 * M * r) (2 * M) 0 * R23 a r c S D v (2 * M * r) (2 * M) 0).trace =
      -(2 * a * W a r c S M * (3 * r ^ 2 + 3 * a ^ 2 + 2 * M * r)) := by trfin R

theorem tr_23_23 (R : Rel a r c S D v (2 * M * r)) :
    (R23 a r c S D v (2 * M * r) (2 * M) 0 * R23 a r c S D v (2 * M * r) (2 * M) 0).trace =
      2 * W a r c S M * (2 * M * r * a ^ 2 * c ^ 2 - r ^ 2 * a ^ 2 * c ^ 2 - a ^ 4 * c ^ 2 - 4 * r ^ 4 - 7 * r ^ 2 * a ^ 2 - 3 * a ^ 4 - 2 * M * r * a ^ 2) := by trfin R

theorem tr_03_03 (R : Rel a r c S D v (2 * M * r)) :
    (R03 a r c S D v (2 * M * r) (2 * M) 0 * R03 a r c S D v (2 * M * r) (2 * M) 0).trace =
      2 * v * D * W a r c S M := by trfin R

theorem tr_12_12 (R : Rel a r c S D v (2 * M * r)) :
    (R12 a r c S D v (2 * M * r) (2 * M) 0 * R12 a r c S D v (2 * M * r) (2 * M) 0).trace =
      -(2 * W a r c S M * S ^ 2 / (v * D)) := by trfin R

theorem anti_01 (R : Rel a r c S D v (2 * M * r)) :
    (gT a r c S D v (2 * M * r) * R01 a r c S D v (2 * M * r) (2 * M) 0)ᵀ = -(gT a r c S D v (2 * M * r) * R01 a r c S D v (2 * M * r) (2 * M) 0) := by
  ext l k
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  revert l k
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, kerr_tab] <;> entries <;> kfin R

theorem anti_02 (R : Rel a r c S D v (2 * M * r)) :
    (gT a r c S D v (2 * M * r) * R02 a r c S D v (2 * M * r) (2 * M) 0)ᵀ = -(gT a r c S D v (2 * M * r) * R02 a r c S D v (2 * M * r) (2 * M) 0) := by
  ext l k
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  revert l k
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, kerr_tab] <;> entries <;> kfin R

theorem anti_03 (R : Rel a r c S D v (2 * M * r)) :
    (gT a r c S D v (2 * M * r) * R03 a r c S D v (2 * M * r) (2 * M) 0)ᵀ = -(gT a r c S D v (2 * M * r) * R03 a r c S D v (2 * M * r) (2 * M) 0) := by
  ext l k
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  revert l k
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, kerr_tab] <;> entries <;> kfin R

theorem anti_12 (R : Rel a r c S D v (2 * M * r)) :
    (gT a r c S D v (2 * M * r) * R12 a r c S D v (2 * M * r) (2 * M) 0)ᵀ = -(gT a r c S D v (2 * M * r) * R12 a r c S D v (2 * M * r) (2 * M) 0) := by
  ext l k
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  revert l k
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, kerr_tab] <;> entries <;> kfin R

theorem anti_13 (R : Rel a r c S D v (2 * M * r)) :
    (gT a r c S D v (2 * M * r) * R13 a r c S D v (2 * M * r) (2 * M) 0)ᵀ = -(gT a r c S D v (2 * M * r) * R13 a r c S D v (2 * M * r) (2 * M) 0) := by
  ext l k
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  revert l k
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, kerr_tab] <;> entries <;> kfin R

theorem anti_23 (R : Rel a r c S D v (2 * M * r)) :
    (gT a r c S D v (2 * M * r) * R23 a r c S D v (2 * M * r) (2 * M) 0)ᵀ = -(gT a r c S D v (2 * M * r) * R23 a r c S D v (2 * M * r) (2 * M) 0) := by
  ext l k
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  revert l k
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, kerr_tab] <;> entries <;> kfin R

/-- `R_{lkij}` is antisymmetric in `l, k`, on the tables of Kerr. -/
theorem anti_RmT (R : Rel a r c S D v (2 * M * r)) (i j : Fin 4) :
    (gT a r c S D v (2 * M * r) * RmT a r c S D v (2 * M * r) (2 * M) 0 i j)ᵀ = -(gT a r c S D v (2 * M * r) * RmT a r c S D v (2 * M * r) (2 * M) 0 i j) := by
  have ng : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, (gT a r c S D v (2 * M * r) * X)ᵀ = -(gT a r c S D v (2 * M * r) * X) →
      (gT a r c S D v (2 * M * r) * -X)ᵀ = -(gT a r c S D v (2 * M * r) * -X) := fun X hX => by
    rw [Matrix.mul_neg, Matrix.transpose_neg, hX]
  have zr : (gT a r c S D v (2 * M * r) * 0)ᵀ = -(gT a r c S D v (2 * M * r) * 0) := by simp
  revert i j
  exact all4 (all4 zr (anti_01 R) (anti_02 R) (anti_03 R)) (all4 (ng _ (anti_01 R)) zr (anti_12 R) (anti_13 R))
    (all4 (ng _ (anti_02 R)) (ng _ (anti_12 R)) zr (anti_23 R))
    (all4 (ng _ (anti_03 R)) (ng _ (anti_13 R)) (ng _ (anti_23 R)) zr)

/-- The contraction of the traces over the planes. -/
theorem alg_kretschmann (R : Rel a r c S D v (2 * M * r)) :
    -∑ i, ∑ j, ∑ i', ∑ j', giT a r c S D v (2 * M * r) i i' * giT a r c S D v (2 * M * r) j j' *
      (RmT a r c S D v (2 * M * r) (2 * M) 0 i j * RmT a r c S D v (2 * M * r) (2 * M) 0 i' j').trace = 48 * W a r c S M := by
  have c1 := (Matrix.trace_mul_comm (R13 a r c S D v (2 * M * r) (2 * M) 0) (R01 a r c S D v (2 * M * r) (2 * M) 0)).trans (tr_01_13 R)
  have c2 := (Matrix.trace_mul_comm (R23 a r c S D v (2 * M * r) (2 * M) 0) (R02 a r c S D v (2 * M * r) (2 * M) 0)).trans (tr_02_23 R)
  simp only [giT, RmT]
  entries
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, neg_neg, Matrix.trace_zero,
    mul_zero, add_zero, zero_add, c1, c2, tr_01_01 R, tr_01_13 R, tr_13_13 R, tr_02_02 R, tr_02_23 R, tr_23_23 R, tr_03_03 R,
    tr_12_12 R]
  generalize W a r c S M = w
  kfin R

variable {p : Coord 4}

theorem deriv_kerrH (M : ℝ) : deriv (kerrH M) = fun _ => 2 * M := by
  funext s; unfold kerrH; simp

theorem riemPlane_kerr (M a : ℝ) (hp : p ∈ ansatzDomain a (kerrH M)) (i j : Fin 4) : riemPlane (kerrCos M a) p i j =
    RmT a (p 1) (p 2) (Sg a p) (Dl a (kerrH M) p) (vv p) (2 * M * p 1) (2 * M) 0 i j := by
  have hh : ContDiffAt ℝ 2 (kerrH M) (p 1) := contDiffAt_const.mul contDiffAt_id
  ext l k
  refine (riemann_kerrAnsatz hp hh l k i j).trans ?_
  rw [deriv_kerrH, deriv_const]; rfl

/-- `R_{lkij} = -R_{klij}` for Kerr. -/
theorem riemPlane_anti_kerr (M a : ℝ) (hp : p ∈ ansatzDomain a (kerrH M)) (i j : Fin 4) :
    (kerrCos M a p * riemPlane (kerrCos M a) p i j)ᵀ = -(kerrCos M a p * riemPlane (kerrCos M a) p i j) := by
  rw [riemPlane_kerr M a hp]; exact anti_RmT (rel hp) i j

/-- **The Kretschmann scalar of Kerr**, from the full Riemann tensor of the metric:
`48 M² (r⁶ - 15 r⁴a²c² + 15 r²a⁴c⁴ - a⁶c⁶)/(r² + a²c²)⁶`. -/
theorem kretschmann_kerr (M a : ℝ) (hp : p ∈ ansatzDomain a (kerrH M)) :
    kretschmann (kerrCos M a) p = 48 * M ^ 2 *
      (p 1 ^ 6 - 15 * p 1 ^ 4 * a ^ 2 * p 2 ^ 2 + 15 * p 1 ^ 2 * a ^ 4 * p 2 ^ 4 - a ^ 6 * p 2 ^ 6) /
        (p 1 ^ 2 + a ^ 2 * p 2 ^ 2) ^ 6 := by
  have R : Rel a (p 1) (p 2) (Sg a p) (Dl a (kerrH M) p) (vv p) (2 * M * p 1) := rel hp
  have hd : (kerrCos M a p).det ≠ 0 := by
    rw [kerrCos, det_kerrAnsatz hp]; exact neg_ne_zero.2 (pow_ne_zero 2 hp.1)
  have hi : inverseMetric (kerrCos M a) p = giT a (p 1) (p 2) (Sg a p) (Dl a (kerrH M) p) (vv p) (2 * M * p 1) :=
    inverseMetric_kerrAnsatz hp
  have ha : ∀ i j, (kerrCos M a p * riemPlane (kerrCos M a) p i j)ᵀ = -(kerrCos M a p * riemPlane (kerrCos M a) p i j) :=
    riemPlane_anti_kerr M a hp
  rw [kretschmann_eq_trace (show (kerrCos M a p).IsSymm from kerrAnsatz_isSymm _ _ _) hd ha, hi]
  simp only [riemPlane_kerr M a hp]
  rw [alg_kretschmann R]
  simp only [W, Z6, Sg]
  ring

/-- On the equator `c = 0`, and everywhere for `a = 0`, the Kretschmann scalar is `48 M²/r⁶`. -/
theorem kretschmann_kerr_equator (M a : ℝ) (hp : p ∈ ansatzDomain a (kerrH M)) (h0 : a * p 2 = 0) :
    kretschmann (kerrCos M a) p = 48 * M ^ 2 / p 1 ^ 6 := by
  have hr : p 1 ≠ 0 := fun h => hp.1 (by unfold Sg; rw [h, ← mul_pow, h0]; ring)
  have e2 : a ^ 2 * p 2 ^ 2 = 0 := by rw [← mul_pow, h0]; ring
  have e4 : a ^ 4 * p 2 ^ 4 = 0 := by rw [← mul_pow, h0]; ring
  have e6 : a ^ 6 * p 2 ^ 6 = 0 := by rw [← mul_pow, h0]; ring
  rw [kretschmann_kerr M a hp, e2, e6, add_zero,
    show p 1 ^ 6 - 15 * p 1 ^ 4 * a ^ 2 * p 2 ^ 2 + 15 * p 1 ^ 2 * a ^ 4 * p 2 ^ 4 - 0 = p 1 ^ 6 by
      linear_combination (-15) * p 1 ^ 4 * e2 + 15 * p 1 ^ 2 * e4]
  field_simp

end RH.GravityLaw.KerrVacuum
