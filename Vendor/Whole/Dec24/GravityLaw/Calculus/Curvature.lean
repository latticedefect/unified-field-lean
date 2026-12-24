import Vendor.Whole.Dec24.GravityLaw.Calculus.Partial

/-!
# Curvature: locality, symmetry, the computing lemma, scaling, inverse metrics, flat metrics

The Christoffel symbols and curvatures at `p` depend on the metric near `p` only; the lower indices of the Christoffel
symbols commute; the Riemann and Ricci tensors follow from any functions that agree with the Christoffel symbols near `p`;
a constant factor leaves the Ricci tensor as it is; a constant metric is flat, Minkowski space among them.

On the proof path: the holes, the Kasner epochs and the billiard are computed through `riemann_of_eventuallyEq` and
`ricci_of_eventuallyEq`, with the inverse metrics given here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Calculus

open scoped BigOperators Topology Matrix
open Filter

variable {n : ℕ}

/-! ## Symmetry -/

/-- For a metric symmetric near `p`, the lower indices of the Christoffel symbols commute at `p`. -/
theorem christoffel_symm {g : MetricField n} {p : Coord n} (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (k i j : Fin n) :
    christoffel g k i j p = christoffel g k j i p := by
  have h : ∀ l, coordPartial l (fun q => g q i j) p = coordPartial l (fun q => g q j i) p := fun l =>
    coordPartial_congr (hg.mono fun q hq => hq.apply j i) l
  simp only [christoffel, h]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-! ## Locality -/

section Locality

variable {g h : MetricField n} {p : Coord n}

theorem christoffel_congr (hgh : g =ᶠ[𝓝 p] h) (k i j : Fin n) :
    christoffel g k i j p = christoffel h k i j p := by
  have hc : ∀ a b l, coordPartial l (fun q => g q a b) p = coordPartial l (fun q => h q a b) p := fun a b l =>
    coordPartial_congr (hgh.mono fun q hq => by simp only [hq]) l
  simp only [christoffel, inverseMetric, hgh.eq_of_nhds, hc]

theorem christoffel_eventuallyEq (hgh : g =ᶠ[𝓝 p] h) (k i j : Fin n) :
    christoffel g k i j =ᶠ[𝓝 p] christoffel h k i j :=
  hgh.eventuallyEq_nhds.mono fun _ hq => christoffel_congr hq k i j

theorem riemann_congr (hgh : g =ᶠ[𝓝 p] h) (l k i j : Fin n) : riemann g l k i j p = riemann h l k i j p := by
  simp only [riemann, christoffel_congr hgh, coordPartial_congr (christoffel_eventuallyEq hgh _ _ _)]

theorem ricci_congr (hgh : g =ᶠ[𝓝 p] h) (k j : Fin n) : ricci g k j p = ricci h k j p := by
  simp only [ricci, riemann_congr hgh]

theorem scalarCurvature_congr (hgh : g =ᶠ[𝓝 p] h) : scalarCurvature g p = scalarCurvature h p := by
  simp only [scalarCurvature, inverseMetric, hgh.eq_of_nhds, ricci_congr hgh]

theorem einsteinTensor_congr (hgh : g =ᶠ[𝓝 p] h) (k j : Fin n) :
    einsteinTensor g k j p = einsteinTensor h k j p := by
  simp only [einsteinTensor, ricci_congr hgh, scalarCurvature_congr hgh, hgh.eq_of_nhds]

/-- Metrics equal on an open set satisfy the vacuum equations there together. -/
theorem isVacuum_congr {U : Set (Coord n)} (hU : IsOpen U) (hgh : ∀ q ∈ U, g q = h q) :
    IsVacuum g U ↔ IsVacuum h U := by
  refine forall₂_congr fun q hq => ?_
  have hq' : g =ᶠ[𝓝 q] h := eventually_of_mem (hU.mem_nhds hq) hgh
  simp only [ricci_congr hq']

end Locality

/-! ## The computing lemma -/

section Computing

variable {g : MetricField n} {G : Fin n → Fin n → Fin n → Coord n → ℝ} {p : Coord n}

/-- If the Christoffel symbols agree near `p` with functions `G`, the Riemann tensor at `p` is its formula in `G`.
No differentiability of `G` is needed. -/
theorem riemann_of_eventuallyEq (hG : ∀ l i j, christoffel g l i j =ᶠ[𝓝 p] G l i j) (l k i j : Fin n) :
    riemann g l k i j p = coordPartial i (G l j k) p - coordPartial j (G l i k) p +
      ∑ m, (G m j k p * G l i m p - G m i k p * G l j m p) := by
  simp only [riemann, coordPartial_congr (hG _ _ _), (hG _ _ _).eq_of_nhds]

/-- If the Christoffel symbols agree near `p` with functions `G`, the Ricci tensor at `p` is its formula in `G`. -/
theorem ricci_of_eventuallyEq (hG : ∀ l i j, christoffel g l i j =ᶠ[𝓝 p] G l i j) (k j : Fin n) :
    ricci g k j p = ∑ l, (coordPartial l (G l j k) p - coordPartial j (G l l k) p +
      ∑ m, (G m j k p * G l l m p - G m l k p * G l j m p)) := by
  simp only [ricci, riemann_of_eventuallyEq hG]

/-- The Riemann tensor from Christoffel symbols known on an open set. -/
theorem riemann_of_isOpen {U : Set (Coord n)} (hU : IsOpen U)
    (hG : ∀ q ∈ U, ∀ l i j, christoffel g l i j q = G l i j q) (hp : p ∈ U) (l k i j : Fin n) :
    riemann g l k i j p = coordPartial i (G l j k) p - coordPartial j (G l i k) p +
      ∑ m, (G m j k p * G l i m p - G m i k p * G l j m p) :=
  riemann_of_eventuallyEq (fun l i j => eventually_of_mem (hU.mem_nhds hp) fun q hq => hG q hq l i j) l k i j

/-- The Ricci tensor from Christoffel symbols known on an open set. -/
theorem ricci_of_isOpen {U : Set (Coord n)} (hU : IsOpen U)
    (hG : ∀ q ∈ U, ∀ l i j, christoffel g l i j q = G l i j q) (hp : p ∈ U) (k j : Fin n) :
    ricci g k j p = ∑ l, (coordPartial l (G l j k) p - coordPartial j (G l l k) p +
      ∑ m, (G m j k p * G l l m p - G m l k p * G l j m p)) :=
  ricci_of_eventuallyEq (fun l i j => eventually_of_mem (hU.mem_nhds hp) fun q hq => hG q hq l i j) k j

end Computing

/-! ## Flat metrics -/

@[simp] theorem christoffel_const (M : Matrix (Fin n) (Fin n) ℝ) (k i j : Fin n) (p : Coord n) :
    christoffel (fun _ => M) k i j p = 0 := by
  simp [christoffel]

/-- A constant metric has vanishing Riemann tensor. -/
theorem riemann_const (M : Matrix (Fin n) (Fin n) ℝ) (l k i j : Fin n) (p : Coord n) :
    riemann (fun _ => M) l k i j p = 0 := by
  rw [riemann_of_eventuallyEq (G := fun _ _ _ _ => 0)
    (fun l i j => Eventually.of_forall fun q => christoffel_const M l i j q)]
  simp

/-- A constant metric solves the vacuum equations everywhere. -/
theorem isVacuum_const (M : Matrix (Fin n) (Fin n) ℝ) : IsVacuum (fun _ => M) Set.univ := by
  intro p _ k j
  simp [ricci, riemann_const]

/-- The Minkowski metric `diag(−1, 1, …, 1)` on `ℝⁿ`, `n ≥ 1`. -/
def minkowski (n : ℕ) [NeZero n] : MetricField n :=
  fun _ => Matrix.diagonal fun i => if i = 0 then (-1 : ℝ) else 1

theorem minkowski_isLorentzianAt (n : ℕ) [NeZero n] (p : Coord n) : IsLorentzianAt (minkowski n) p :=
  ⟨Matrix.isSymm_diagonal _, 1, 0, by simp, by simp [minkowski]⟩

theorem minkowski_riemann (n : ℕ) [NeZero n] (l k i j : Fin n) (p : Coord n) :
    riemann (minkowski n) l k i j p = 0 :=
  riemann_const _ l k i j p

theorem minkowski_isVacuum (n : ℕ) [NeZero n] : IsVacuum (minkowski n) Set.univ :=
  isVacuum_const _

/-! ## Inverse metrics -/

/-- The inverse metric is any right inverse of the matrix of components. -/
theorem inverseMetric_of_mul_eq_one {g : MetricField n} {p : Coord n} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : g p * M = 1) : inverseMetric g p = M :=
  Matrix.inv_eq_right_inv h

/-- The inverse of a diagonal metric with nonzero entries. -/
theorem inverseMetric_diagonal {d : Coord n → Fin n → ℝ} {p : Coord n} (hd : ∀ i, d p i ≠ 0) :
    inverseMetric (fun q => Matrix.diagonal (d q)) p = Matrix.diagonal fun i => (d p i)⁻¹ := by
  apply inverseMetric_of_mul_eq_one
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (hd i)

/-- The components of the inverse of a diagonal metric with nonzero entries. -/
@[simp] theorem inverseMetric_diagonal_apply {d : Coord n → Fin n → ℝ} {p : Coord n} (hd : ∀ i, d p i ≠ 0)
    (i j : Fin n) :
    inverseMetric (fun q => Matrix.diagonal (d q)) p i j = if i = j then (d p i)⁻¹ else 0 := by
  rw [inverseMetric_diagonal hd, Matrix.diagonal_apply]

/-- The metric on `ℝ^{a+b}` with the block `A` on the first `a` coordinates and `B` on the last `b`. -/
def blockMetric {a b : ℕ} (A : Coord (a + b) → Matrix (Fin a) (Fin a) ℝ)
    (B : Coord (a + b) → Matrix (Fin b) (Fin b) ℝ) : MetricField (a + b) :=
  fun p => (Matrix.fromBlocks (A p) 0 0 (B p)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

section Block

variable {a b : ℕ} (A : Coord (a + b) → Matrix (Fin a) (Fin a) ℝ) (B : Coord (a + b) → Matrix (Fin b) (Fin b) ℝ)
  (p : Coord (a + b))

@[simp] theorem blockMetric_castAdd_castAdd (i j : Fin a) :
    blockMetric A B p (Fin.castAdd b i) (Fin.castAdd b j) = A p i j := by simp [blockMetric]

@[simp] theorem blockMetric_natAdd_natAdd (i j : Fin b) :
    blockMetric A B p (Fin.natAdd a i) (Fin.natAdd a j) = B p i j := by simp [blockMetric]

@[simp] theorem blockMetric_castAdd_natAdd (i : Fin a) (j : Fin b) :
    blockMetric A B p (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by simp [blockMetric]

@[simp] theorem blockMetric_natAdd_castAdd (i : Fin b) (j : Fin a) :
    blockMetric A B p (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by simp [blockMetric]

variable {A B p}

/-- The inverse of a block metric with invertible blocks is the block metric of the inverses. -/
theorem inverseMetric_blockMetric (hA : IsUnit (A p).det) (hB : IsUnit (B p).det) :
    inverseMetric (blockMetric A B) p = blockMetric (fun q => (A q)⁻¹) (fun q => (B q)⁻¹) p := by
  apply inverseMetric_of_mul_eq_one
  simp [blockMetric, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hA,
    Matrix.mul_nonsing_inv _ hB]

@[simp] theorem inverseMetric_blockMetric_castAdd_castAdd (hA : IsUnit (A p).det) (hB : IsUnit (B p).det)
    (i j : Fin a) :
    inverseMetric (blockMetric A B) p (Fin.castAdd b i) (Fin.castAdd b j) = (A p)⁻¹ i j := by
  rw [inverseMetric_blockMetric hA hB, blockMetric_castAdd_castAdd]

@[simp] theorem inverseMetric_blockMetric_natAdd_natAdd (hA : IsUnit (A p).det) (hB : IsUnit (B p).det)
    (i j : Fin b) :
    inverseMetric (blockMetric A B) p (Fin.natAdd a i) (Fin.natAdd a j) = (B p)⁻¹ i j := by
  rw [inverseMetric_blockMetric hA hB, blockMetric_natAdd_natAdd]

@[simp] theorem inverseMetric_blockMetric_castAdd_natAdd (hA : IsUnit (A p).det) (hB : IsUnit (B p).det)
    (i : Fin a) (j : Fin b) :
    inverseMetric (blockMetric A B) p (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  rw [inverseMetric_blockMetric hA hB, blockMetric_castAdd_natAdd]

@[simp] theorem inverseMetric_blockMetric_natAdd_castAdd (hA : IsUnit (A p).det) (hB : IsUnit (B p).det)
    (i : Fin b) (j : Fin a) :
    inverseMetric (blockMetric A B) p (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  rw [inverseMetric_blockMetric hA hB, blockMetric_natAdd_castAdd]

end Block

/-- The inverse of a symmetric 2-dimensional metric. -/
theorem inverseMetric_two_by_two {E F G : Coord 2 → ℝ} {p : Coord 2} (h : E p * G p - F p ^ 2 ≠ 0) :
    inverseMetric (fun q => !![E q, F q; F q, G q]) p =
      !![G p / (E p * G p - F p ^ 2), -F p / (E p * G p - F p ^ 2);
        -F p / (E p * G p - F p ^ 2), E p / (E p * G p - F p ^ 2)] := by
  apply inverseMetric_of_mul_eq_one
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The inverse of a 4-dimensional metric whose one off-diagonal entry joins the coordinates `0` and `3`, the shape of
a rotating hole in the order `(t, r, θ, φ)`. -/
theorem inverseMetric_rotating {T X R S Φ : Coord 4 → ℝ} {p : Coord 4} (h : T p * Φ p - X p ^ 2 ≠ 0)
    (hR : R p ≠ 0) (hS : S p ≠ 0) :
    inverseMetric (fun q => !![T q, 0, 0, X q; 0, R q, 0, 0; 0, 0, S q, 0; X q, 0, 0, Φ q]) p =
      !![Φ p / (T p * Φ p - X p ^ 2), 0, 0, -X p / (T p * Φ p - X p ^ 2);
        0, (R p)⁻¹, 0, 0;
        0, 0, (S p)⁻¹, 0;
        -X p / (T p * Φ p - X p ^ 2), 0, 0, T p / (T p * Φ p - X p ^ 2)] := by
  apply inverseMetric_of_mul_eq_one
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, hR, hS] <;> field_simp <;> ring

/-! ## Scaling by a constant -/

section Scaling

variable {c : ℝ}

/-- The inverse of `c g` is `c⁻¹ g⁻¹`, degenerate metrics included. -/
theorem inverseMetric_smul (hc : c ≠ 0) (g : MetricField n) (p : Coord n) :
    inverseMetric (c • g) p = c⁻¹ • inverseMetric g p := by
  simp only [inverseMetric, Pi.smul_apply]
  by_cases h : IsUnit (g p).det
  · exact Matrix.inv_smul' (A := g p) (Units.mk0 c hc) h
  · have h' : ¬ IsUnit (c • g p).det := by
      rw [Matrix.det_smul]
      exact fun hu => h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h', smul_zero]

theorem christoffel_smul (hc : c ≠ 0) (g : MetricField n) (k i j : Fin n) :
    christoffel (c • g) k i j = christoffel g k i j := by
  funext p
  have hd : ∀ a b l, coordPartial l (fun q => (c • g) q a b) p = c * coordPartial l (fun q => g q a b) p :=
    fun a b l => coordPartial_const_mul c (fun q => g q a b) l p
  simp only [christoffel, inverseMetric_smul hc, hd, Matrix.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

theorem riemann_smul (hc : c ≠ 0) (g : MetricField n) (l k i j : Fin n) (p : Coord n) :
    riemann (c • g) l k i j p = riemann g l k i j p := by
  simp only [riemann, christoffel_smul hc]

/-- A constant factor does not change the Ricci tensor. -/
theorem ricci_smul (hc : c ≠ 0) (g : MetricField n) (k j : Fin n) (p : Coord n) :
    ricci (c • g) k j p = ricci g k j p := by
  simp only [ricci, riemann_smul hc]

/-- A constant factor `c` divides the scalar curvature by `c`. -/
theorem scalarCurvature_smul (hc : c ≠ 0) (g : MetricField n) (p : Coord n) :
    scalarCurvature (c • g) p = c⁻¹ * scalarCurvature g p := by
  simp only [scalarCurvature, ricci_smul hc, inverseMetric_smul hc, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]

/-- A constant factor does not change the Einstein tensor. -/
theorem einsteinTensor_smul (hc : c ≠ 0) (g : MetricField n) (k j : Fin n) (p : Coord n) :
    einsteinTensor (c • g) k j p = einsteinTensor g k j p := by
  simp only [einsteinTensor, ricci_smul hc, scalarCurvature_smul hc, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

end Scaling

end RH.GravityLaw.Calculus
