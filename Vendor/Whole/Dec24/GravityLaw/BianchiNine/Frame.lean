import Vendor.Whole.Dec24.GravityLaw.Calculus

/-!
# Curvature in a moving frame

A metric `g = Eᵀ D E` with a coframe `E` (row `a` is the one-form `σ^a`), an inverse `Ei` of `E`, frame components `D`, and
connection matrices `W c`, `(W c)^a_b` the `a`-component of the derivative of the `b`-th frame vector along the `c`-th.

* `christoffel_unique`: symbols without torsion that keep the metric are the Christoffel symbols.
* `christoffel_frame`: if `dσ^a = ½ C^a_{cd} σ^c ∧ σ^d`, `W` has no torsion and keeps `D`, the Christoffel symbols are
  `Ei (∂_i E + ω_i E)`, `ω_i = ∑ E^c_i W_c`.
* `ricci_frame`: the Ricci tensor is `Eᵀ (frameRicci) E`, with `frameRicci` algebraic in `W`, its derivative and `C`.

On the proof path: with left-invariant forms the frame components depend on time only, so the field equations of a homogeneous
universe are ordinary differential equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology Matrix
open Filter

variable {n : ℕ}

/-! ## 1. Partial derivatives of matrices -/

/-- The entrywise partial derivative of a matrix of functions. -/
def mpartial (i : Fin n) (M : Coord n → Matrix (Fin n) (Fin n) ℝ) (p : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => coordPartial i (fun q => M q a b) p

/-- Entrywise differentiability at `p`. -/
def MDiff (M : Coord n → Matrix (Fin n) (Fin n) ℝ) (p : Coord n) : Prop :=
  ∀ a b, DifferentiableAt ℝ (fun q => M q a b) p

theorem mpartial_apply (i : Fin n) (M : Coord n → Matrix (Fin n) (Fin n) ℝ) (p : Coord n) (a b : Fin n) :
    mpartial i M p a b = coordPartial i (fun q => M q a b) p := rfl

theorem MDiff.mul {M M' : Coord n → Matrix (Fin n) (Fin n) ℝ} {p : Coord n} (h : MDiff M p) (h' : MDiff M' p) :
    MDiff (fun q => M q * M' q) p := fun a b => by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun c _ => (h a c).fun_mul (h' c b)

theorem MDiff.add {M M' : Coord n → Matrix (Fin n) (Fin n) ℝ} {p : Coord n} (h : MDiff M p) (h' : MDiff M' p) :
    MDiff (fun q => M q + M' q) p := fun a b => (h a b).fun_add (h' a b)

theorem MDiff.transpose {M : Coord n → Matrix (Fin n) (Fin n) ℝ} {p : Coord n} (h : MDiff M p) :
    MDiff (fun q => (M q)ᵀ) p := fun a b => h b a

theorem mpartial_mul {M M' : Coord n → Matrix (Fin n) (Fin n) ℝ} {p : Coord n} (h : MDiff M p) (h' : MDiff M' p)
    (i : Fin n) : mpartial i (fun q => M q * M' q) p = mpartial i M p * M' p + M p * mpartial i M' p := by
  ext a b
  simp only [mpartial_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [coordPartial_sum _ fun c _ => (h a c).fun_mul (h' c b), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => coordPartial_mul (h a c) (h' c b) i

theorem mpartial_add {M M' : Coord n → Matrix (Fin n) (Fin n) ℝ} {p : Coord n} (h : MDiff M p) (h' : MDiff M' p)
    (i : Fin n) : mpartial i (fun q => M q + M' q) p = mpartial i M p + mpartial i M' p := by
  ext a b
  exact coordPartial_add (h a b) (h' a b) i

theorem mpartial_transpose (M : Coord n → Matrix (Fin n) (Fin n) ℝ) (p : Coord n) (i : Fin n) :
    mpartial i (fun q => (M q)ᵀ) p = (mpartial i M p)ᵀ := rfl

theorem mpartial_congr {M M' : Coord n → Matrix (Fin n) (Fin n) ℝ} {p : Coord n} (h : M =ᶠ[𝓝 p] M') (i : Fin n) :
    mpartial i M p = mpartial i M' p := by
  ext a b
  exact coordPartial_congr (h.mono fun q hq => by simp only [hq]) i

/-! ## 2. The Christoffel symbols are the ones without torsion that keep the metric -/

/-- **Uniqueness of the Levi-Civita connection**, in coordinates at a point: `T i` is the matrix `T^k_{ij}` in `k, j`. -/
theorem christoffel_unique {g : MetricField n} {p : Coord n} {T : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hdet : IsUnit (g p).det) (hsymm : (g p).IsSymm) (hT : ∀ k i j, T i k j = T j k i)
    (hg : ∀ i, mpartial i g p = (T i)ᵀ * g p + g p * T i) (k i j : Fin n) :
    christoffel g k i j p = T i k j := by
  have key : ∀ l, coordPartial i (fun q => g q j l) p + coordPartial j (fun q => g q i l) p -
      coordPartial l (fun q => g q i j) p = 2 * (g p * T i) l j := by
    intro l
    have h1 := congrFun (congrFun (hg i) j) l
    have h2 := congrFun (congrFun (hg j) i) l
    have h3 := congrFun (congrFun (hg l) i) j
    simp only [mpartial_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] at h1 h2 h3
    rw [h1, h2, h3]
    simp only [Matrix.mul_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hT m j i, hT m l i, hT m l j, hsymm.apply l m]
    rw [hsymm.apply j m]
    ring
  have e : ∀ l, inverseMetric g p k l * (coordPartial i (fun q => g q j l) p + coordPartial j (fun q => g q i l) p -
      coordPartial l (fun q => g q i j) p) = 2 * (inverseMetric g p k l * (g p * T i) l j) := fun l => by
    rw [key l]; ring
  simp only [christoffel, e, ← Finset.mul_sum]
  have e2 : ∑ l, inverseMetric g p k l * (g p * T i) l j = T i k j := by
    rw [← Matrix.mul_apply, ← mul_assoc, inverseMetric, Matrix.nonsing_inv_mul _ hdet, one_mul]
  rw [e2]
  ring

/-! ## 3. The connection of a frame -/

/-- The connection matrix along the `i`-th coordinate: `ω_i = ∑_c E^c_i W_c`. -/
def omega (E : Coord n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → Coord n → Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (p : Coord n) : Matrix (Fin n) (Fin n) ℝ := ∑ c, E p c i • W c p

/-- The coordinate symbols `Γ_i = E⁻¹ (∂_i E + ω_i E)`. -/
def frameGamma (E Ei : Coord n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → Coord n → Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (p : Coord n) : Matrix (Fin n) (Fin n) ℝ := Ei p * (mpartial i E p + omega E W i p * E p)

/-- The frame data at `p`: `E` is invertible, `dσ^a = ½ C^a_{cd} σ^c ∧ σ^d`, `W` is without torsion and keeps `D`. -/
structure IsFrame (E Ei D : Coord n → Matrix (Fin n) (Fin n) ℝ) (W : Fin n → Coord n → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin n → Fin n → Fin n → ℝ) (p : Coord n) : Prop where
  inv : E p * Ei p = 1
  smooth : ∀ a b, ContDiffAt ℝ 2 (fun q => E q a b) p
  smoothInv : MDiff Ei p
  diffD : MDiff D p
  symmD : (D p).IsSymm
  detD : IsUnit (D p).det
  structure_eq : ∀ a i j, mpartial i E p a j - mpartial j E p a i = ∑ c, ∑ d, C a c d * E p c i * E p d j
  torsion : ∀ a c d, C a c d + W c p a d - W d p a c = 0
  keeps : ∀ i, mpartial i D p = (omega E W i p)ᵀ * D p + D p * omega E W i p

section

variable {E Ei D : Coord n → Matrix (Fin n) (Fin n) ℝ} {W : Fin n → Coord n → Matrix (Fin n) (Fin n) ℝ}
  {C : Fin n → Fin n → Fin n → ℝ} {p : Coord n}

theorem IsFrame.mdiff (h : IsFrame E Ei D W C p) : MDiff E p := fun a b =>
  (h.smooth a b).differentiableAt (by norm_num)

theorem mul_frameGamma (h : E p * Ei p = 1) (i : Fin n) :
    E p * frameGamma E Ei W i p = mpartial i E p + omega E W i p * E p := by
  rw [frameGamma, ← mul_assoc, h, one_mul]

theorem omega_mul_apply (i a j : Fin n) :
    (omega E W i p * E p) a j = ∑ c, ∑ d, W c p a d * E p c i * E p d j := by
  simp only [omega, Finset.sum_mul, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem frameGamma_symm (h : IsFrame E Ei D W C p) (k i j : Fin n) :
    frameGamma E Ei W i p k j = frameGamma E Ei W j p k i := by
  have e : ∀ a, (mpartial i E p + omega E W i p * E p) a j = (mpartial j E p + omega E W j p * E p) a i := by
    intro a
    simp only [Matrix.add_apply, omega_mul_apply]
    have h1 := h.structure_eq a i j
    have h2 : ∑ c, ∑ d, W c p a d * E p c j * E p d i = ∑ c, ∑ d, W d p a c * E p d j * E p c i := by
      rw [Finset.sum_comm]
    rw [h2, ← sub_eq_zero]
    have h3 : ∑ c, ∑ d, (C a c d + W c p a d - W d p a c) * (E p c i * E p d j) = 0 := by simp [h.torsion]
    have h4 : ∑ c, ∑ d, (C a c d + W c p a d - W d p a c) * (E p c i * E p d j) =
        ∑ c, ∑ d, C a c d * E p c i * E p d j + ∑ c, ∑ d, W c p a d * E p c i * E p d j -
          ∑ c, ∑ d, W d p a c * E p d j * E p c i := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    linarith
  simp only [frameGamma, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [e a]

/-- **The Christoffel symbols in a frame**: `Γ^k_{ij} = (E⁻¹ (∂_i E + ω_i E))^k_j`. -/
theorem christoffel_frame (h : IsFrame E Ei D W C p) (k i j : Fin n) :
    christoffel (fun q => (E q)ᵀ * D q * E q) k i j p = frameGamma E Ei W i p k j := by
  have hE := h.mdiff
  have hEdet : IsUnit (E p).det := Matrix.isUnit_det_of_right_inverse h.inv
  refine christoffel_unique ?_ ?_ (frameGamma_symm h) (fun i => ?_) k i j
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hEdet.mul h.detD).mul hEdet
  · show ((E p)ᵀ * D p * E p)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h.symmD.eq, mul_assoc]
  · rw [mpartial_mul (hE.transpose.mul h.diffD) hE, mpartial_mul hE.transpose h.diffD, mpartial_transpose, h.keeps i]
    have e := mul_frameGamma (W := W) h.inv i
    have e' : (frameGamma E Ei W i p)ᵀ * (E p)ᵀ = (mpartial i E p)ᵀ + (E p)ᵀ * (omega E W i p)ᵀ := by
      rw [← Matrix.transpose_mul, e, Matrix.transpose_add, Matrix.transpose_mul]
    calc _ = ((mpartial i E p)ᵀ + (E p)ᵀ * (omega E W i p)ᵀ) * D p * E p +
          (E p)ᵀ * D p * (mpartial i E p + omega E W i p * E p) := by noncomm_ring
      _ = _ := by rw [← e, ← e']; noncomm_ring

/-! ## 4. The curvature -/

/-- The curvature `𝓕_{cd}` of the connection in the frame; `W' c d` is the derivative of `W d` along the `c`-th frame
vector. -/
def frameCurv (W : Fin n → Matrix (Fin n) (Fin n) ℝ) (W' : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin n → Fin n → Fin n → ℝ) (c d : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  W' c d - W' d c + ∑ a, C a c d • W a + (W c * W d - W d * W c)

/-- The Ricci tensor in the frame. -/
def frameRicci (W : Fin n → Matrix (Fin n) (Fin n) ℝ) (W' : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (C : Fin n → Fin n → Fin n → ℝ) (b d : Fin n) : ℝ := ∑ a, frameCurv W W' C a d a b

theorem mdiff_omega (hE : MDiff E p) (hW : ∀ c, MDiff (W c) p) (i : Fin n) : MDiff (omega E W i) p := fun a b => by
  simp only [omega, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact DifferentiableAt.fun_sum fun c _ => (hE c i).fun_mul (hW c a b)

theorem mpartial_omega (hE : MDiff E p) (hW : ∀ c, MDiff (W c) p) (i j : Fin n) :
    mpartial i (omega E W j) p = ∑ c, (mpartial i E p c j • W c p + E p c j • mpartial i (W c) p) := by
  ext a b
  simp only [mpartial_apply, omega, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  rw [coordPartial_sum _ fun c _ => (hE c j).fun_mul (hW c a b)]
  exact Finset.sum_congr rfl fun c _ => coordPartial_mul (hE c j) (hW c a b) i

/-- The curvature of `ω` in coordinates is `𝓕` on the coframe. -/
theorem curv_omega (h : IsFrame E Ei D W C p) (hW : ∀ c, MDiff (W c) p) {W' : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hW' : ∀ i d, mpartial i (W d) p = ∑ c, E p c i • W' c d) (i j : Fin n) :
    mpartial i (omega E W j) p - mpartial j (omega E W i) p +
        (omega E W i p * omega E W j p - omega E W j p * omega E W i p) =
      ∑ c, ∑ d, (E p c i * E p d j) • frameCurv (fun c => W c p) W' C c d := by
  rw [mpartial_omega h.mdiff hW, mpartial_omega h.mdiff hW]
  have h1 : ∑ c, (mpartial i E p c j • W c p) - ∑ c, (mpartial j E p c i • W c p) =
      ∑ c, ∑ d, (E p c i * E p d j) • ∑ a, C a c d • W a p := by
    rw [← Finset.sum_sub_distrib]
    simp only [← sub_smul, h.structure_eq, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1; ring
  have h2 : ∑ c, E p c j • mpartial i (W c) p = ∑ c, ∑ d, (E p c i * E p d j) • W' c d := by
    simp only [hW', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    congr 1; ring
  have h3 : ∑ c, E p c i • mpartial j (W c) p = ∑ c, ∑ d, (E p c i * E p d j) • W' d c := by
    simp only [hW', Finset.smul_sum, smul_smul]
  have h4 : omega E W i p * omega E W j p = ∑ c, ∑ d, (E p c i * E p d j) • (W c p * W d p) := by
    simp only [omega, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    congr 1; ring
  have h5 : omega E W j p * omega E W i p = ∑ c, ∑ d, (E p c i * E p d j) • (W d p * W c p) := by
    simp only [omega, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [frameCurv, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2 h3 h4 h5 ⊢
  rw [h2, h3, h4, h5, ← h1]
  abel

theorem mpartial_mpartial (hE : ∀ a b, ContDiffAt ℝ 2 (fun q => E q a b) p) (i j : Fin n) :
    mpartial i (mpartial j E) p = mpartial j (mpartial i E) p := by
  ext a b
  exact coordPartial_comm (hE a b) i j

theorem mdiff_mpartial (hE : ∀ a b, ContDiffAt ℝ 2 (fun q => E q a b) p) (j : Fin n) : MDiff (mpartial j E) p :=
  fun a b => differentiableAt_coordPartial (hE a b) j

/-- **The Ricci tensor in a frame**: `R_{kj} = E^b_k E^d_j (frameRicci)_{bd}`. -/
theorem ricci_frame (h : ∀ᶠ q in 𝓝 p, IsFrame E Ei D W C q) (hW : ∀ c, MDiff (W c) p)
    {W' : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ} (hW' : ∀ i d, mpartial i (W d) p = ∑ c, E p c i • W' c d)
    (k j : Fin n) :
    ricci (fun q => (E q)ᵀ * D q * E q) k j p =
      ∑ b, ∑ d, E p b k * E p d j * frameRicci (fun c => W c p) W' C b d := by
  have h0 := h.self_of_nhds
  have hE := h0.mdiff
  have hdO := mdiff_omega hE hW
  have hdG : ∀ i, MDiff (frameGamma E Ei W i) p := fun i =>
    h0.smoothInv.mul ((mdiff_mpartial h0.smooth i).add ((hdO i).mul hE))
  -- the curvature of `Γ` is the curvature of `ω` in the coordinate basis
  have key : ∀ i j, E p * (mpartial i (frameGamma E Ei W j) p - mpartial j (frameGamma E Ei W i) p +
      (frameGamma E Ei W i p * frameGamma E Ei W j p - frameGamma E Ei W j p * frameGamma E Ei W i p)) =
      (∑ c, ∑ d, (E p c i * E p d j) • frameCurv (fun c => W c p) W' C c d) * E p := by
    intro i j
    have hd : ∀ i j, mpartial i E p * frameGamma E Ei W j p + E p * mpartial i (frameGamma E Ei W j) p =
        mpartial i (mpartial j E) p + (mpartial i (omega E W j) p * E p + omega E W j p * mpartial i E p) := by
      intro i j
      rw [← mpartial_mul hE (hdG j), ← mpartial_mul (hdO j) hE,
        ← mpartial_add (mdiff_mpartial h0.smooth j) ((hdO j).mul hE)]
      exact mpartial_congr (h.mono fun q hq => mul_frameGamma hq.inv j) i
    have e1 := hd i j
    have e2 := hd j i
    rw [mpartial_mpartial h0.smooth j i] at e2
    have g1 := mul_frameGamma (W := W) h0.inv i
    have g2 := mul_frameGamma (W := W) h0.inv j
    rw [← curv_omega h0 hW hW' i j]
    have f1 : E p * mpartial i (frameGamma E Ei W j) p = mpartial i (mpartial j E) p +
        (mpartial i (omega E W j) p * E p + omega E W j p * mpartial i E p) -
          mpartial i E p * frameGamma E Ei W j p := eq_sub_of_add_eq' e1
    have f2 : E p * mpartial j (frameGamma E Ei W i) p = mpartial i (mpartial j E) p +
        (mpartial j (omega E W i) p * E p + omega E W i p * mpartial j E p) -
          mpartial j E p * frameGamma E Ei W i p := eq_sub_of_add_eq' e2
    have f3 : E p * (frameGamma E Ei W i p * frameGamma E Ei W j p) = mpartial i E p * frameGamma E Ei W j p +
        omega E W i p * (mpartial j E p + omega E W j p * E p) := by
      rw [← mul_assoc, g1, add_mul, mul_assoc, g2]
    have f4 : E p * (frameGamma E Ei W j p * frameGamma E Ei W i p) = mpartial j E p * frameGamma E Ei W i p +
        omega E W j p * (mpartial i E p + omega E W i p * E p) := by
      rw [← mul_assoc, g2, add_mul, mul_assoc, g1]
    rw [mul_add, mul_sub, mul_sub, f1, f2, f3, f4]
    noncomm_ring
  have hEi : Ei p * E p = 1 := mul_eq_one_comm.1 h0.inv
  have key' : ∀ i j, mpartial i (frameGamma E Ei W j) p - mpartial j (frameGamma E Ei W i) p +
      (frameGamma E Ei W i p * frameGamma E Ei W j p - frameGamma E Ei W j p * frameGamma E Ei W i p) =
      Ei p * ((∑ c, ∑ d, (E p c i * E p d j) • frameCurv (fun c => W c p) W' C c d) * E p) := by
    intro i j
    rw [← key i j, ← mul_assoc, hEi, one_mul]
  have hR : ricci (fun q => (E q)ᵀ * D q * E q) k j p =
      ∑ l, (Ei p * ((∑ c, ∑ d, (E p c l * E p d j) • frameCurv (fun c => W c p) W' C c d) * E p)) l k := by
    rw [ricci_of_eventuallyEq (G := fun l i j q => frameGamma E Ei W i q l j)
      fun l i j => h.mono fun q hq => christoffel_frame hq l i j]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← key' l j]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, mpartial_apply, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hR]
  have hone : ∀ c a, ∑ l, E p c l * Ei p l a = if c = a then 1 else 0 := fun c a => by
    rw [← Matrix.mul_apply, h0.inv, Matrix.one_apply]
  have h1 : ∀ l, (Ei p * ((∑ c, ∑ d, (E p c l * E p d j) • frameCurv (fun c => W c p) W' C c d) * E p)) l k =
      ∑ a, ∑ b, ∑ c, ∑ d, (E p c l * Ei p l a) * (E p d j * frameCurv (fun c => W c p) W' C c d a b * E p b k) := by
    intro l
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : ∀ F : Fin n → Fin n → Fin n → ℝ, ∑ b, ∑ c, ∑ d, F b c d = ∑ c, ∑ d, ∑ b, F b c d := fun F => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    refine Eq.trans ?_ (h _).symm
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a, ∑ l, ∑ b, ∑ c, ∑ d, (E p c l * Ei p l a) *
      (E p d j * frameCurv (fun c => W c p) W' C c d a b * E p b k) =
      ∑ b, ∑ d, E p d j * frameCurv (fun c => W c p) W' C a d a b * E p b k := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    have h3 : ∀ c, ∑ l, ∑ d, (E p c l * Ei p l a) * (E p d j * frameCurv (fun c => W c p) W' C c d a b * E p b k) =
        if c = a then ∑ d, E p d j * frameCurv (fun c => W c p) W' C c d a b * E p b k else 0 := by
      intro c
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hone]
      split_ifs <;> simp
    simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [h2, frameRicci, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
  ring

end

end RH.GravityLaw.BianchiNine
