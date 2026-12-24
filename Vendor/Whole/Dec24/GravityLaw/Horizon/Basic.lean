import Vendor.Whole.Dec24.GravityLaw.Defs
import Vendor.Whole.Dec23.QueensKerr.ErgoMetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The Kerr metric as a `MetricField`, its inverse and its Killing fields

`kerrBL M a` is the matrix of the Kerr metric in Boyer–Lindquist coordinates `(t, r, θ, φ) = (p 0, p 1, p 2, p 3)`. Its quadratic
form is `RH.QueensKerr.kerr` (`quad_kerrBL`), and it is the only symmetric metric field with that quadratic form
(`eq_kerrBL_of_quad`). On `kerrDomain` (`r² + a² cos²θ ≠ 0`, `Δ ≠ 0`, `sin θ ≠ 0`) it is nondegenerate with the inverse `kerrInv`
(`inverseMetric_kerrBL`). The fields `α ∂_t + β ∂_φ` are Killing (`isKilling_kerrBL`).

On the proof path: the horizon quantities of the record are derived from this metric field in the other files of this folder.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Horizon

open Real Matrix RH.QueensKerr

/-! ## Partial derivatives along a coordinate line -/

/-- Where `f` is differentiable its coordinate partial is the derivative along the coordinate line. -/
theorem coordPartial_eq_deriv {n : ℕ} {f : Coord n → ℝ} {p : Coord n} (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    coordPartial i f p = deriv (fun s => f (Function.update p i s)) (p i) := by
  have h1 : HasDerivAt (fun s : ℝ => Function.update p i s) (Pi.single i 1) (p i) := hasDerivAt_update p i (p i)
  have h2 : HasFDerivAt f (fderiv ℝ f p) (Function.update p i (p i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (p i) h1).deriv.symm

/-- A function that does not see the `i`-th coordinate has zero partial in it. -/
theorem coordPartial_eq_zero {n : ℕ} {f : Coord n → ℝ} {i : Fin n} (h : ∀ q s, f (Function.update q i s) = f q)
    (p : Coord n) : coordPartial i f p = 0 := by
  by_cases hf : DifferentiableAt ℝ f p
  · rw [coordPartial_eq_deriv hf]; simp [h]
  · simp [coordPartial, fderiv_zero_of_not_differentiableAt hf]

/-- A constant vector field along which the components of the metric are constant is Killing. -/
theorem isKilling_const {n : ℕ} {g : MetricField n} {v : Coord n} (U : Set (Coord n))
    (h : ∀ k, v k ≠ 0 → ∀ i j q s, g (Function.update q k s) i j = g q i j) : IsKilling g (fun _ => v) U := by
  intro p _ i j
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 : ∀ l : Fin n, coordPartial l (fun _ : Coord n => v k) p = 0 := fun l => by simp [coordPartial]
  rw [h0, h0]
  by_cases hk : v k = 0
  · simp [hk]
  · rw [coordPartial_eq_zero (fun q s => h k hk i j q s)]; simp

/-! ## The metric -/

/-- `r² + a² cos² θ`. -/
def Sig (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2

/-- `r² − 2Mr + a²`. -/
def Del (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The Kerr metric of mass `M` and spin `a` in Boyer–Lindquist coordinates `(t, r, θ, φ)`. -/
def kerrBL (M a : ℝ) : MetricField 4 := fun p =>
  !![-(1 - 2 * M * p 1 / Sig a (p 1) (p 2)), 0, 0, -(2 * M * p 1 * a * sin (p 2) ^ 2 / Sig a (p 1) (p 2));
     0, Sig a (p 1) (p 2) / Del M a (p 1), 0, 0;
     0, 0, Sig a (p 1) (p 2), 0;
     -(2 * M * p 1 * a * sin (p 2) ^ 2 / Sig a (p 1) (p 2)), 0, 0,
       sin (p 2) ^ 2 * (p 1 ^ 2 + a ^ 2 + 2 * M * p 1 * a ^ 2 * sin (p 2) ^ 2 / Sig a (p 1) (p 2))]

/-- **The quadratic form of `kerrBL` is the tree's Kerr metric.** -/
theorem quad_kerrBL (M a : ℝ) (p v : Coord 4) :
    quad (kerrBL M a) p v = kerr M a (p 1) (p 2) (v 0) (v 1) (v 2) (v 3) := by
  simp only [quad, kerrBL, kerr, Sig, Del, dotProduct, mulVec, Fin.sum_univ_four, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val, cons_val_fin_one]
  ring

theorem kerrBL_isSymm (M a : ℝ) (p : Coord 4) : (kerrBL M a p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kerrBL]

/-- A symmetric matrix is determined by its quadratic form. -/
theorem eq_of_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v)) : A = B := by
  ext i j
  have e : ∀ C : Matrix (Fin n) (Fin n) ℝ, C.IsSymm →
      (Pi.single i 1 + Pi.single j 1) ⬝ᵥ (C *ᵥ (Pi.single i 1 + Pi.single j 1)) =
        C i i + 2 * C i j + C j j := by
    intro C hC
    have := hC.apply i j
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single, one_mul]
    simp
    linarith
  have d : ∀ (C : Matrix (Fin n) (Fin n) ℝ) (k : Fin n), Pi.single k 1 ⬝ᵥ (C *ᵥ Pi.single k 1) = C k k := by
    intro C k; simp
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 := h (Pi.single i 1)
  have h3 := h (Pi.single j 1)
  rw [e A hA, e B hB] at h1
  rw [d, d] at h2 h3
  linarith

/-- **Any symmetric metric field whose quadratic form is the tree's Kerr metric is `kerrBL`.** -/
theorem eq_kerrBL_of_quad {M a : ℝ} {g : MetricField 4} (hs : ∀ p, (g p).IsSymm)
    (hq : ∀ p v, quad g p v = kerr M a (p 1) (p 2) (v 0) (v 1) (v 2) (v 3)) : g = kerrBL M a := by
  funext p
  exact eq_of_quad (hs p) (kerrBL_isSymm M a p) fun v => (hq p v).trans (quad_kerrBL M a p v).symm

/-- The domain of Boyer–Lindquist coordinates: off the ring, off the two horizons and off the axis. -/
def kerrDomain (M a : ℝ) : Set (Coord 4) := {p | Sig a (p 1) (p 2) ≠ 0 ∧ Del M a (p 1) ≠ 0 ∧ sin (p 2) ≠ 0}

/-- The exterior of the outer horizon, off the axis. -/
def kerrExterior (M a : ℝ) : Set (Coord 4) := {p | RH.KerrComplexTime.rp M a < p 1 ∧ sin (p 2) ≠ 0}

variable {M a : ℝ}

theorem rp_pos' (ha : 0 ≤ a) (h : a < M) : 0 < RH.KerrComplexTime.rp M a := rp_pos (ha.trans_lt h) a

theorem rm_lt_rp (ha : 0 ≤ a) (h : a < M) : RH.KerrComplexTime.rm M a < RH.KerrComplexTime.rp M a := by
  unfold RH.KerrComplexTime.rp RH.KerrComplexTime.rm; linarith [RH.KerrComplexTime.D_pos h ha]

theorem Sig_pos {r : ℝ} (hr : 0 < r) (a θ : ℝ) : 0 < Sig a r θ := by unfold Sig; positivity

theorem Del_eq (ha : 0 ≤ a) (h : a ≤ M) (r : ℝ) :
    Del M a r = (r - RH.KerrComplexTime.rm M a) * (r - RH.KerrComplexTime.rp M a) := RH.KerrComplexTime.delta_eq h ha r

theorem exterior_subset (ha : 0 ≤ a) (h : a < M) : kerrExterior M a ⊆ kerrDomain M a := by
  rintro p ⟨hr, hs⟩
  refine ⟨(Sig_pos ((rp_pos' ha h).trans hr) _ _).ne', ?_, hs⟩
  rw [Del_eq ha h.le]
  have := rm_lt_rp ha h
  exact (mul_pos (by linarith) (by linarith)).ne'

theorem exterior_nonempty (M a : ℝ) : (kerrExterior M a).Nonempty :=
  ⟨![0, RH.KerrComplexTime.rp M a + 1, π / 2, 0], by simp [kerrExterior]⟩

/-- The inverse metric in closed form. -/
def kerrInv (M a : ℝ) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(((p 1 ^ 2 + a ^ 2) ^ 2 - Del M a (p 1) * a ^ 2 * sin (p 2) ^ 2) / (Sig a (p 1) (p 2) * Del M a (p 1))), 0, 0,
       -(2 * M * a * p 1 / (Sig a (p 1) (p 2) * Del M a (p 1)));
     0, Del M a (p 1) / Sig a (p 1) (p 2), 0, 0;
     0, 0, 1 / Sig a (p 1) (p 2), 0;
     -(2 * M * a * p 1 / (Sig a (p 1) (p 2) * Del M a (p 1))), 0, 0,
       (Del M a (p 1) - a ^ 2 * sin (p 2) ^ 2) / (Sig a (p 1) (p 2) * Del M a (p 1) * sin (p 2) ^ 2)]

theorem kerrBL_mul_inv {p : Coord 4} (hp : p ∈ kerrDomain M a) : kerrBL M a p * kerrInv M a p = 1 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hS : a ^ 2 * sin (p 2) ^ 2 = p 1 ^ 2 + a ^ 2 - Sig a (p 1) (p 2) := by
    unfold Sig; linear_combination a ^ 2 * sin_sq_add_cos_sq (p 2)
  have hD : 2 * M * p 1 = p 1 ^ 2 + a ^ 2 - Del M a (p 1) := by unfold Del; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kerrBL, kerrInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    generalize Sig a (p 1) (p 2) = S at * <;> generalize Del M a (p 1) = Δ at * <;>
    generalize sin (p 2) = s at * <;> generalize p 1 = r at *
  · field_simp
    linear_combination ((2 * M * r) * Δ - S * Δ + (2 * M * r) ^ 2) * hS +
      (-((r ^ 2 + a ^ 2) ^ 2 - Δ * (r ^ 2 + a ^ 2 - S)) + (r ^ 2 + a ^ 2 - S) * ((2 * M * r) + (r ^ 2 + a ^ 2 - Δ))) * hD
  · field_simp
    linear_combination (2 * M * r) * a * hS - (2 * M * r) * a * hD
  · field_simp
  · field_simp
  · field_simp
    linear_combination (2 * M * r) * a * s ^ 2 * (-Δ - (2 * M * r)) * hS - (2 * M * r) * a * s ^ 2 * (r ^ 2 + a ^ 2 - S) * hD
  · field_simp
    linear_combination ((2 * M * r) ^ 2 - S * (r ^ 2 + a ^ 2) + (2 * M * r) * Δ - (2 * M * r) * ((a ^ 2 * s ^ 2) + (r ^ 2 + a ^ 2 - S))) * hS +
      ((r ^ 2 + a ^ 2 - S) * ((2 * M * r) + (r ^ 2 + a ^ 2 - Δ)) + (r ^ 2 + a ^ 2 - S) * (Δ - (r ^ 2 + a ^ 2 - S))) * hD

/-- **The inverse metric on the domain.** -/
theorem inverseMetric_kerrBL {p : Coord 4} (hp : p ∈ kerrDomain M a) : inverseMetric (kerrBL M a) p = kerrInv M a p :=
  Matrix.inv_eq_right_inv (kerrBL_mul_inv hp)

/-- The metric is nondegenerate on the domain. -/
theorem det_kerrBL_ne_zero {p : Coord 4} (hp : p ∈ kerrDomain M a) : (kerrBL M a p).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (kerrBL_mul_inv hp)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-! ## The Killing fields -/

/-- The vector `α ∂_t + β ∂_φ`. -/
def tphi (α β : ℝ) : Coord 4 := ![α, 0, 0, β]

/-- **`α ∂_t + β ∂_φ` is a Killing field of Kerr**, on the domain. -/
theorem isKilling_kerrBL (M a α β : ℝ) : IsKilling (kerrBL M a) (fun _ => tphi α β) (kerrDomain M a) := by
  refine isKilling_const _ fun k hk i j q s => ?_
  have h1 : k ≠ 1 := by rintro rfl; simp [tphi] at hk
  have h2 : k ≠ 2 := by rintro rfl; simp [tphi] at hk
  simp only [kerrBL, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]

/-- **`∂_t` is a Killing field.** -/
theorem isKilling_dt (M a : ℝ) : IsKilling (kerrBL M a) (fun _ => Pi.single 0 1) (kerrDomain M a) := by
  have : (Pi.single 0 1 : Coord 4) = tphi 1 0 := by ext i; fin_cases i <;> simp [tphi]
  rw [this]; exact isKilling_kerrBL M a 1 0

/-- **`∂_φ` is a Killing field.** -/
theorem isKilling_dphi (M a : ℝ) : IsKilling (kerrBL M a) (fun _ => Pi.single 3 1) (kerrDomain M a) := by
  have : (Pi.single 3 1 : Coord 4) = tphi 0 1 := by ext i; fin_cases i <;> simp [tphi]
  rw [this]; exact isKilling_kerrBL M a 0 1

end RH.GravityLaw.Horizon
