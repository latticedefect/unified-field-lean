import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.General
import Vendor.Whole.Dec24.GravityLaw.Identities.Riemann

/-!
# A form that solves the twistor equation gives a constant of the motion, in every metric

Tom, 2026-12-26: "Prove Carter's constant from the twistor with mass on".

For any metric on `ℝⁿ` and any matrix field `T`: `conn` is the connection along a velocity, `covAlong` the covariant derivative of `T` along it, `ParallelAt` says that a vector is carried along a curve.

* **`hasDerivAt_form`**: `eᵀ T e'` changes along a curve only by the covariant derivative of `T`, for vectors carried along it.
* **`size_const`**: if `∇_v T` is zero on `v` along a geodesic with velocity `v`, the size of `T v` in the metric is a constant of the motion.

**Triviality check.** General differential geometry, with content in `size_const`: the inverse metric is differentiated through the equation it solves. New in the tree, and not only for Kerr.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix Filter Topology RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.GravityLaw.Identities

variable {n : ℕ} {g : MetricField n} {T : Coord n → Matrix (Fin n) (Fin n) ℝ} {γ : ℝ → Coord n} {t : ℝ}

/-- The connection along a velocity: `G k j = ∑ Γ^k_{ij} v^i`. -/
def conn (g : MetricField n) (p v : Coord n) : Matrix (Fin n) (Fin n) ℝ := of fun k j => ∑ i, christoffel g k i j p * v i

/-- The derivative of a matrix field along a velocity. -/
def along (T : Coord n → Matrix (Fin n) (Fin n) ℝ) (p v : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  of fun k j => ∑ m, coordPartial m (fun q => T q k j) p * v m

/-- The covariant derivative along a velocity. -/
def covAlong (g : MetricField n) (T : Coord n → Matrix (Fin n) (Fin n) ℝ) (p v : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  of fun k j => ∑ m, covDeriv g T m k j p * v m

theorem covAlong_eq (g : MetricField n) (T : Coord n → Matrix (Fin n) (Fin n) ℝ) (p v : Coord n) :
    covAlong g T p v = along T p v - (conn g p v)ᵀ * T p - T p * conn g p v := by
  ext k j
  simp only [covAlong, along, conn, covDeriv, of_apply, Matrix.sub_apply, Matrix.mul_apply, transpose_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => by ring

/-- The vector `e` is carried along `γ` without turning: its covariant derivative along `γ` is zero at `t`. -/
def ParallelAt (g : MetricField n) (γ e : ℝ → Coord n) (t : ℝ) : Prop :=
  ∀ k, HasDerivAt (fun u => e u k) (-(conn g (γ t) (vel γ t) *ᵥ e t) k) t

/-- The velocity of a geodesic is carried along it. -/
theorem parallel_vel (h : TwiceDiffAt γ t) (hγ : IsGeodesicAt g γ t) : ParallelAt g γ (vel γ) t := fun k => by
  have h1 := (h.2 k).hasDerivAt
  have h2 : deriv (fun u => vel γ u k) t + ∑ i, ∑ j, christoffel g k i j (γ t) * vel γ t i * vel γ t j = 0 := hγ k
  have h3 : (conn g (γ t) (vel γ t) *ᵥ vel γ t) k = ∑ i, ∑ j, christoffel g k i j (γ t) * vel γ t i * vel γ t j := by
    simp only [conn, mulVec, dotProduct, of_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h3]
  rwa [show deriv (fun u => vel γ u k) t = -∑ i, ∑ j, christoffel g k i j (γ t) * vel γ t i * vel γ t j by linear_combination h2] at h1

theorem hasDerivAt_field_along (hT : ∀ i j, DifferentiableAt ℝ (fun q => T q i j) (γ t)) (hγ : ∀ i, DifferentiableAt ℝ (fun u => γ u i) t) (k j : Fin n) :
    HasDerivAt (fun u => T (γ u) k j) (along T (γ t) (vel γ t) k j) t := hasDerivAt_along (hT k j) hγ

/-- **How a form changes on a vector carried along a curve.** -/
theorem hasDerivAt_mulVec (hT : ∀ i j, DifferentiableAt ℝ (fun q => T q i j) (γ t)) (hγ : ∀ i, DifferentiableAt ℝ (fun u => γ u i) t)
    {e : ℝ → Coord n} (he : ParallelAt g γ e t) (k : Fin n) : HasDerivAt (fun u => (T (γ u) *ᵥ e u) k)
      ((covAlong g T (γ t) (vel γ t) *ᵥ e t + (conn g (γ t) (vel γ t))ᵀ *ᵥ (T (γ t) *ᵥ e t)) k) t := by
  have h1 : HasDerivAt (fun u => ∑ j, T (γ u) k j * e u j)
      (∑ j, (along T (γ t) (vel γ t) k j * e t j + T (γ t) k j * -(conn g (γ t) (vel γ t) *ᵥ e t) j)) t :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_field_along hT hγ k j).fun_mul (he j)
  refine h1.congr_deriv ?_
  have h2 : ∑ j, (along T (γ t) (vel γ t) k j * e t j + T (γ t) k j * -(conn g (γ t) (vel γ t) *ᵥ e t) j) =
      (along T (γ t) (vel γ t) *ᵥ e t - T (γ t) *ᵥ (conn g (γ t) (vel γ t) *ᵥ e t)) k := by
    simp only [Pi.sub_apply, mulVec, dotProduct, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h2, covAlong_eq, sub_mulVec, sub_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- On two such vectors only the covariant derivative is left. -/
theorem hasDerivAt_form (hT : ∀ i j, DifferentiableAt ℝ (fun q => T q i j) (γ t)) (hγ : ∀ i, DifferentiableAt ℝ (fun u => γ u i) t)
    {e e' : ℝ → Coord n} (he : ParallelAt g γ e t) (he' : ParallelAt g γ e' t) :
    HasDerivAt (fun u => e u ⬝ᵥ (T (γ u) *ᵥ e' u)) (e t ⬝ᵥ (covAlong g T (γ t) (vel γ t) *ᵥ e' t)) t := by
  have h1 : HasDerivAt (fun u => ∑ k, e u k * (T (γ u) *ᵥ e' u) k) _ t :=
    HasDerivAt.fun_sum fun k _ => (he k).fun_mul (hasDerivAt_mulVec hT hγ he' k)
  refine h1.congr_deriv ?_
  have h2 : ∑ k, (-(conn g (γ t) (vel γ t) *ᵥ e t) k * (T (γ t) *ᵥ e' t) k + e t k *
      (covAlong g T (γ t) (vel γ t) *ᵥ e' t + (conn g (γ t) (vel γ t))ᵀ *ᵥ (T (γ t) *ᵥ e' t)) k) =
      -((conn g (γ t) (vel γ t) *ᵥ e t) ⬝ᵥ (T (γ t) *ᵥ e' t)) + (e t ⬝ᵥ (covAlong g T (γ t) (vel γ t) *ᵥ e' t) +
        e t ⬝ᵥ ((conn g (γ t) (vel γ t))ᵀ *ᵥ (T (γ t) *ᵥ e' t))) := by
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  rw [h2, dotProduct_mulVec (e t) (conn g (γ t) (vel γ t))ᵀ, vecMul_transpose]
  ring

/-! ## The size of a vector on a curve, with the inverse metric -/

/-- Metric compatibility along a velocity. -/
theorem along_metric {p : Coord n} (hg : RegularAt g p) (v : Coord n) : along g p v = (conn g p v)ᵀ * g p + g p * conn g p v := by
  have h1 : ∀ e j, (g p * conn g p v) e j = ∑ m, (1 / 2 : ℝ) * (coordPartial m (fun q => g q j e) p + coordPartial j (fun q => g q m e) p -
      coordPartial e (fun q => g q m j) p) * v m := fun e j => by
    simp only [mul_apply, conn, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← lower_christoffel hg.det, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hs : ∀ m i j, coordPartial m (fun q => g q i j) p = coordPartial m (fun q => g q j i) p := fun m i j => by
    congr 1; funext q; exact (hg.symm q).apply j i
  have h2 : (conn g p v)ᵀ * g p = (g p * conn g p v)ᵀ := by rw [transpose_mul, (hg.symm p).eq]
  ext i j
  rw [Matrix.add_apply, h2, transpose_apply, h1, h1, along, of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hs i m j, hs j m i, hs m j i]
  ring

theorem differentiableAt_det {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, DifferentiableAt ℝ (fun u => A u i j) t) :
    DifferentiableAt ℝ (fun u => (A u).det) t := by
  simp only [det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  exact (DifferentiableAt.fun_finsetProd fun i _ => h _ _).const_smul _

theorem differentiableAt_inv {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, DifferentiableAt ℝ (fun u => A u i j) t) (hd : (A t).det ≠ 0) (i j : Fin n) :
    DifferentiableAt ℝ (fun u => (A u)⁻¹ i j) t := by
  have e : (fun u => (A u)⁻¹ i j) = fun u => ((A u).det)⁻¹ * ((A u).updateRow j (Pi.single i 1)).det := by
    funext u
    rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]
  rw [e]
  refine ((differentiableAt_det h).fun_inv hd).fun_mul (differentiableAt_det fun k l => ?_)
  by_cases hk : k = j
  · subst hk; simp
  · simpa [updateRow_ne hk] using h k l

/-- The size of the vector `T v` in the metric. -/
def size (g : MetricField n) (T : Coord n → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ → Coord n) (t : ℝ) : ℝ :=
  (T (γ t) *ᵥ vel γ t) ⬝ᵥ ((g (γ t))⁻¹ *ᵥ (T (γ t) *ᵥ vel γ t))

/-- **A form whose covariant derivative vanishes on the velocity twice gives a constant of the motion**, for every body. -/
theorem size_const (hg : RegularAt g (γ t)) (hT : ∀ i j, DifferentiableAt ℝ (fun q => T q i j) (γ t)) (h : TwiceDiffAt γ t) (hγ : IsGeodesicAt g γ t)
    (hN : covAlong g T (γ t) (vel γ t) *ᵥ vel γ t = 0) : HasDerivAt (size g T γ) 0 t := by
  set w : ℝ → Coord n := fun u => T (γ u) *ᵥ vel γ u with hw
  set V : ℝ → Coord n := fun u => (g (γ u))⁻¹ *ᵥ w u with hV
  set G := conn g (γ t) (vel γ t) with hG
  have hwd : ∀ k, HasDerivAt (fun u => w u k) ((Gᵀ *ᵥ w t) k) t := fun k => by
    have := hasDerivAt_mulVec hT h.1 (parallel_vel h hγ) k
    rwa [hN, zero_add] at this
  have hgd : ∀ i j, DifferentiableAt ℝ (fun u => g (γ u) i j) t := fun i j => (hasDerivAt_field_along hg.diff h.1 i j).differentiableAt
  have hVd : ∀ k, DifferentiableAt ℝ (fun u => V u k) t := fun k => by
    simp only [hV, mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun j _ => (differentiableAt_inv hgd hg.det k j).fun_mul (hwd j).differentiableAt
  set D : Coord n := fun k => deriv (fun u => V u k) t with hD
  have hgV : ∀ᶠ u in 𝓝 t, g (γ u) *ᵥ V u = w u := by
    filter_upwards [(differentiableAt_det hgd).continuousAt.eventually_ne hg.det] with u hu
    rw [hV]
    simp only [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hu), one_mulVec]
  have h1 : ∀ k, (along g (γ t) (vel γ t) *ᵥ V t + g (γ t) *ᵥ D) k = (Gᵀ *ᵥ w t) k := fun k => by
    have a1 : HasDerivAt (fun u => (g (γ u) *ᵥ V u) k) ((along g (γ t) (vel γ t) *ᵥ V t + g (γ t) *ᵥ D) k) t := by
      have : HasDerivAt (fun u => ∑ j, g (γ u) k j * V u j) (∑ j, (along g (γ t) (vel γ t) k j * V t j + g (γ t) k j * D j)) t :=
        HasDerivAt.fun_sum fun j _ => (hasDerivAt_field_along hg.diff h.1 k j).fun_mul (hVd j).hasDerivAt
      simpa only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib] using this
    exact a1.unique ((hwd k).congr_of_eventuallyEq (hgV.mono fun u hu => congrFun hu k))
  have h1' := funext h1
  have ht : g (γ t) *ᵥ V t = w t := hgV.self_of_nhds
  have h2 : g (γ t) *ᵥ D = -(g (γ t) *ᵥ (G *ᵥ V t)) := by
    rw [along_metric hg, ← hG, add_mulVec, ← mulVec_mulVec, ht, ← mulVec_mulVec, add_assoc] at h1'
    exact eq_neg_of_add_eq_zero_right (add_eq_left.1 h1')
  have h3 : HasDerivAt (fun u => ∑ k, w u k * V u k) (∑ k, ((Gᵀ *ᵥ w t) k * V t k + w t k * D k)) t :=
    HasDerivAt.fun_sum fun k _ => (hwd k).fun_mul (hVd k).hasDerivAt
  refine h3.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  show (Gᵀ *ᵥ w t) ⬝ᵥ V t + w t ⬝ᵥ D = 0
  have h4 : w t ⬝ᵥ D = V t ⬝ᵥ (g (γ t) *ᵥ D) := by
    rw [← ht, dotProduct_mulVec, ← mulVec_transpose, (hg.symm _).eq]
  have h5 : V t ⬝ᵥ (g (γ t) *ᵥ (G *ᵥ V t)) = w t ⬝ᵥ (G *ᵥ V t) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hg.symm _).eq, ht]
  rw [h4, h2, dotProduct_neg, h5, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  ring

end RH.DiracTwistor
