import Vendor.Whole.Dec24.GravityLaw.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# The Kretschmann scalar of a metric

`kretschmann g p` is the full contraction `R_{lkij} R^{lkij}` of the Riemann tensor with itself, every index moved with the metric.
When `g` is symmetric and nondegenerate at `p` and `R_{lkij}` is antisymmetric in `l, k`, it is
`-∑ g^{ii'} g^{jj'} tr(R_{ij} R_{i'j'})`, with `R_{ij}` the matrix `R^l_{kij}` (`kretschmann_eq_trace`).

On the proof path: the curvature invariant of the holes is computed from their Riemann tensor through this trace form.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

open scoped Matrix BigOperators

variable {n : ℕ}

/-- The Kretschmann scalar `R_{lkij} R^{lkij}`: the first factor has its first index lowered, the second its last three raised. -/
def kretschmann (g : MetricField n) (p : Coord n) : ℝ :=
  ∑ l, ∑ k, ∑ i, ∑ j, (∑ m, g p l m * riemann g m k i j p) *
    (∑ k', ∑ i', ∑ j', inverseMetric g p k k' * inverseMetric g p i i' * inverseMetric g p j j' * riemann g l k' i' j' p)

/-- The Riemann tensor in the plane `(i, j)`, as the matrix `R^l_{kij}`. -/
def riemPlane (g : MetricField n) (p : Coord n) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l k => riemann g l k i j p

theorem swap22 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ l, ∑ k, ∑ i, ∑ j, F l k i j = ∑ i, ∑ j, ∑ l, ∑ k, F l k i j := by
  have := Finset.sum_comm (s := (Finset.univ : Finset (Fin n × Fin n))) (t := (Finset.univ : Finset (Fin n × Fin n)))
    (f := fun x y => F x.1 x.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using this

theorem trace_pair {G H A B : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm) (hH : G * H = 1)
    (hB : (G * B)ᵀ = -(G * B)) : ((G * A)ᵀ * (B * Hᵀ)).trace = -(A * B).trace := by
  have hH' : Hᵀ * G = 1 := by
    have := congrArg Matrix.transpose hH
    rwa [Matrix.transpose_mul, hG.eq, Matrix.transpose_one] at this
  have hHs : Hᵀ = H := by
    calc Hᵀ = Hᵀ * (G * H) := by rw [hH, Matrix.mul_one]
      _ = H := by rw [← Matrix.mul_assoc, hH', Matrix.one_mul]
  have e : (G * A)ᵀ * (B * Hᵀ) = -((B * A)ᵀ) := by
    calc (G * A)ᵀ * (B * Hᵀ) = Aᵀ * (G * B) * H := by
          rw [Matrix.transpose_mul, hG.eq, hHs]; simp only [Matrix.mul_assoc]
      _ = Aᵀ * (-(G * B)ᵀ) * H := by rw [hB, neg_neg]
      _ = -(Aᵀ * Bᵀ * (G * H)) := by
          rw [Matrix.transpose_mul, hG.eq]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((B * A)ᵀ) := by rw [hH, Matrix.mul_one, Matrix.transpose_mul]
  rw [e, Matrix.trace_neg, Matrix.trace_transpose, Matrix.trace_mul_comm]

/-- **The Kretschmann scalar as a trace over the planes.** -/
theorem kretschmann_eq_trace {g : MetricField n} {p : Coord n} (hs : (g p).IsSymm) (hd : (g p).det ≠ 0)
    (ha : ∀ i j, (g p * riemPlane g p i j)ᵀ = -(g p * riemPlane g p i j)) :
    kretschmann g p = -∑ i, ∑ j, ∑ i', ∑ j', inverseMetric g p i i' * inverseMetric g p j j' *
      (riemPlane g p i j * riemPlane g p i' j').trace := by
  have hH : g p * inverseMetric g p = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)
  have e1 : ∀ l k i j, (∑ m, g p l m * riemann g m k i j p) = (g p * riemPlane g p i j) l k := fun l k i j => by
    simp only [Matrix.mul_apply, riemPlane, Matrix.of_apply]
  have e2 : ∀ l k i j, (∑ k', ∑ i', ∑ j', inverseMetric g p k k' * inverseMetric g p i i' * inverseMetric g p j j' *
      riemann g l k' i' j' p) = ∑ i', ∑ j', inverseMetric g p i i' * inverseMetric g p j j' *
        (riemPlane g p i' j' * (inverseMetric g p)ᵀ) l k := fun l k i j => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [Matrix.mul_apply, riemPlane, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k' _ => by ring
  have e3 : ∀ i j i' j', ∑ l, ∑ k, (g p * riemPlane g p i j) l k * (riemPlane g p i' j' * (inverseMetric g p)ᵀ) l k =
      -(riemPlane g p i j * riemPlane g p i' j').trace := fun i j i' j' => by
    rw [← trace_pair hs hH (ha i' j'), Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.diag_apply, Matrix.mul_apply]; rfl
  unfold kretschmann
  simp only [e1, e2]
  rw [swap22, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  rw [swap22, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [← mul_neg, ← e3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end RH.GravityLaw.KerrVacuum
