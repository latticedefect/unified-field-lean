import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.Frame
import Vendor.Whole.Dec24.GravityLaw.Covariance
import Vendor.Whole.Dec23.QueensKerr.MyersPerry

/-!
# The Myers–Perry metric as a metric field

The direction cosines `m i`, `α` of the hole in `2n + 2` dimensions satisfy `∑ m i² + α² = 1`. A `SphereChart` resolves the
constraint: functions `m i`, `α` of `n` coordinates on an open set, on the unit sphere, with injective derivative. In the
coordinates `(t, r, y₁…y_n, φ₁…φ_n)` the metric field `mpMetric μ a c` has the quadratic form `RH.QueensKerr.myersPerry` on
`(dt, dr, dm, dα, dφ)`, where `dm`, `dα` are the derivatives of the chart (`quad_mpMetric`).

On the proof path: this is the object the vacuum equations are stated for.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Matrix
open Matrix RH.QueensKerr

variable {n : ℕ}

/-- A coordinate chart of the unit sphere `∑ m i² + α² = 1` in `ℝ^{n+1}`. -/
structure SphereChart (n : ℕ) where
  W : Set (Coord n)
  m : Fin n → Coord n → ℝ
  α : Coord n → ℝ
  isOpen : IsOpen W
  smooth_m : ∀ i, ∀ y ∈ W, ContDiffAt ℝ 3 (m i) y
  smooth_α : ∀ y ∈ W, ContDiffAt ℝ 3 α y
  unit : ∀ y ∈ W, ∑ i, m i y ^ 2 + α y ^ 2 = 1
  immersive : ∀ y ∈ W, ∀ v : Coord n, (∀ i, fderiv ℝ (m i) y v = 0) → fderiv ℝ α y v = 0 → v = 0

/-- The latitudes among the coordinates `(t, r, y, φ)`. -/
def lat (p : Coord (2 + (n + n))) : Coord n := fun j => p (iY j)

/-- `F = 1 − ∑ a i² m i²/(r² + a i²)`. -/
def mpF (a : Fin n → ℝ) (r : ℝ) (m : Fin n → ℝ) : ℝ := 1 - ∑ i, a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2)

/-- `Π − μ r`, the horizon function. -/
def horizonFn (μ : ℝ) (a : Fin n → ℝ) (r : ℝ) : ℝ := (∏ i, (r ^ 2 + a i ^ 2)) - μ * r

/-- The differential of a function of the latitudes, as a covector. -/
def cY (f : Coord n → ℝ) (y : Coord n) : Coord (2 + (n + n)) := vec 0 0 (fun j => coordPartial j f y) 0

/-- **The Myers–Perry metric field** in `2n + 2` dimensions, mass parameter `μ`, spins `a`, chart `c` of the directions, in the
coordinates `(t, r, y, φ)`. -/
def mpMetric (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) : MetricField (2 + (n + n)) := fun p =>
  (-1 : ℝ) • vecMulVec (vec 1 0 0 0) (vec 1 0 0 0)
  + (μ * p (iR n) / ((∏ i, (p (iR n) ^ 2 + a i ^ 2)) * mpF a (p (iR n)) fun i => c.m i (lat p))) •
      vecMulVec (vec 1 0 0 fun i => a i * c.m i (lat p) ^ 2) (vec 1 0 0 fun i => a i * c.m i (lat p) ^ 2)
  + ((∏ i, (p (iR n) ^ 2 + a i ^ 2)) * (mpF a (p (iR n)) fun i => c.m i (lat p)) / horizonFn μ a (p (iR n))) •
      vecMulVec (vec 0 1 0 0) (vec 0 1 0 0)
  + ∑ i, (p (iR n) ^ 2 + a i ^ 2) • (vecMulVec (cY (c.m i) (lat p)) (cY (c.m i) (lat p))
      + c.m i (lat p) ^ 2 • vecMulVec (vec 0 0 0 (Pi.single i 1)) (vec 0 0 0 (Pi.single i 1)))
  + p (iR n) ^ 2 • vecMulVec (cY c.α (lat p)) (cY c.α (lat p))

theorem quad_vecMulVec {N : ℕ} (x v : Fin N → ℝ) : v ⬝ᵥ (vecMulVec x x *ᵥ v) = (x ⬝ᵥ v) ^ 2 := by
  rw [vecMulVec_mulVec]
  simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem vec_dot (t z : ℝ) (x y : Fin n → ℝ) (v : Coord (2 + (n + n))) :
    vec t z x y ⬝ᵥ v = t * v (iT n) + z * v (iR n) + (∑ j, x j * v (iY j) + ∑ j, y j * v (iF j)) := by
  rw [dotProduct, sumD]; simp

theorem cY_dot (f : Coord n → ℝ) (y : Coord n) (v : Coord (2 + (n + n))) : cY f y ⬝ᵥ v = fderiv ℝ f y (lat v) := by
  rw [cY, vec_dot, RH.GravityLaw.Covariance.fderiv_vec f y (lat v)]
  simp only [lat, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The quadratic form of the metric field is `RH.QueensKerr.myersPerry`**, on the tangent vector of the constraint surface that
the chart assigns to the coordinate vector `v`. -/
theorem quad_mpMetric (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) (p v : Coord (2 + (n + n))) :
    quad (mpMetric μ a c) p v = myersPerry n μ a (p (iR n)) (fun i => c.m i (lat p)) (v (iT n)) (v (iR n))
      (fun i => fderiv ℝ (c.m i) (lat p) (lat v)) (fderiv ℝ c.α (lat p) (lat v)) (fun i => v (iF i)) := by
  have hs : ∀ i, vec 0 0 0 (Pi.single i 1) ⬝ᵥ v = v (iF i) := fun i => by
    rw [vec_dot]; simp [Pi.single_apply]
  unfold quad mpMetric
  simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, quad_vecMulVec, cY_dot, hs,
    smul_eq_mul]
  simp only [vec_dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_mul, myersPerry, mpF, horizonFn]
  ring

/-- The tangent vectors `(dm, dα)` that the chart produces are tangent to the constraint surface. -/
theorem chart_tangent (c : SphereChart n) {y : Coord n} (hy : y ∈ c.W) (v : Coord n) :
    ∑ i, c.m i y * fderiv ℝ (c.m i) y v + c.α y * fderiv ℝ c.α y v = 0 := by
  have dm : ∀ i, HasFDerivAt (c.m i) (fderiv ℝ (c.m i) y) y := fun i =>
    ((c.smooth_m i y hy).differentiableAt (by norm_num)).hasFDerivAt
  have dα : HasFDerivAt c.α (fderiv ℝ c.α y) y := ((c.smooth_α y hy).differentiableAt (by norm_num)).hasFDerivAt
  have h1 := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (dm i).fun_mul (dm i)).fun_add (dα.fun_mul dα)
  have h2 : (fun y => ∑ i, c.m i y * c.m i y + c.α y * c.α y) =ᶠ[nhds y] fun _ => 1 :=
    Filter.eventually_of_mem (c.isOpen.mem_nhds hy) fun q hq => by simpa only [sq] using c.unit q hq
  have h3 := congrArg (fun L => L v) (h1.unique ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq h2))
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    _root_.zero_apply] at h3
  have h4 : (2 : ℝ) * (∑ i, c.m i y * fderiv ℝ (c.m i) y v + c.α y * fderiv ℝ c.α y v) = 0 := by
    rw [← h3, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  linarith

/-- The coordinates where the chart is defined, `r ≠ 0`, `Π ≠ μ r`, and no plane is on its axis. -/
def mpDomain (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) : Set (Coord (2 + (n + n))) :=
  {p | lat p ∈ c.W ∧ p (iR n) ≠ 0 ∧ horizonFn μ a (p (iR n)) ≠ 0 ∧ ∀ i, c.m i (lat p) ≠ 0}

theorem mpF_pos {a : Fin n → ℝ} {r : ℝ} (hr : r ≠ 0) {m : Fin n → ℝ} {α : ℝ} (hu : ∑ i, m i ^ 2 + α ^ 2 = 1) :
    0 < mpF a r m := by
  have hp := fun i => quadPos hr (a i)
  have e : mpF a r m = r ^ 2 * (∑ i, m i ^ 2 / (r ^ 2 + a i ^ 2)) + α ^ 2 := by
    rw [mpF, ← hu, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by have := (hp i).ne'; field_simp; ring
  rw [e]
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ m i ^ 2 / (r ^ 2 + a i ^ 2) := fun i _ => div_nonneg (sq_nonneg _) (hp i).le
  by_cases hα : α = 0
  · have h1 : ∑ i, m i ^ 2 / (r ^ 2 + a i ^ 2) ≠ 0 := by
      intro h
      have h2 : ∑ i, m i ^ 2 = 0 := Finset.sum_eq_zero fun i hi => by
        have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h i hi
        rcases div_eq_zero_iff.1 this with h | h
        · exact h
        · exact absurd h (hp i).ne'
      rw [h2, hα] at hu; norm_num at hu
    have h3 := lt_of_le_of_ne (Finset.sum_nonneg h0) (Ne.symm h1)
    positivity
  · have h3 := Finset.sum_nonneg h0
    positivity

/-- Two symmetric matrices with the same quadratic form are equal. -/
theorem eq_of_quad {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ v : Fin N → ℝ, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v)) : A = B := by
  ext i j
  have e : ∀ C : Matrix (Fin N) (Fin N) ℝ, C.IsSymm → (Pi.single i 1 + Pi.single j 1 : Fin N → ℝ) ⬝ᵥ (C *ᵥ (Pi.single i 1 + Pi.single j 1))
      = C i i + C j j + 2 * C i j := fun C hC => by
    have := hC.apply i j
    simp only [mulVec_add, dotProduct_add, add_dotProduct, mulVec_single_one, single_one_dotProduct, col_apply]
    rw [this]; ring
  have d : ∀ C : Matrix (Fin N) (Fin N) ℝ, ∀ i, (Pi.single i 1 : Fin N → ℝ) ⬝ᵥ (C *ᵥ Pi.single i 1) = C i i := fun C i => by
    simp only [mulVec_single_one, single_one_dotProduct, col_apply]
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 := h (Pi.single i 1)
  have h3 := h (Pi.single j 1)
  rw [e A hA, e B hB] at h1
  rw [d, d] at h2 h3
  linarith

theorem mpMetric_symm (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) (p : Coord (2 + (n + n))) : (mpMetric μ a c p).IsSymm := by
  unfold mpMetric Matrix.IsSymm
  simp only [transpose_add, transpose_smul, transpose_sum, transpose_vecMulVec]

end RH.GravityLaw.MyersPerryVacuum
