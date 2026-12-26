import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Frame
import Vendor.Whole.Dec24.GravityLaw.Covariance
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.KretschmannChart

/-!
# The curvature of a metric in any moving frame

The tree's `ricci_frame` (`BianchiNine/Frame.lean`) is for frames whose structure functions are constants, as on a homogeneous universe. Here the frame is any frame: `g = Eᵀ D E`, and `ω i` is the matrix of its connection
along the `i`-th coordinate, without torsion and keeping `D`.

* **`riemM_frame`**: the curvature in the plane `(i, j)` is `E⁻¹ (∂_i ω_j − ∂_j ω_i + [ω_i, ω_j]) E`.
* `ricci_of_frame`, `kretschmann_of_frame`: the Ricci tensor and the invariant `R_{abcd} R^{abcd}` from the curvature in the planes of the frame.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.BianchiNine RH.GravityLaw.Covariance
open scoped BigOperators Topology Matrix
open Filter

variable {n : ℕ}

/-- The data of a frame at a point. -/
structure FrameAt (E Ei D : Coord n → Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → Coord n → Matrix (Fin n) (Fin n) ℝ) (p : Coord n) : Prop where
  inv : E p * Ei p = 1
  smooth : ∀ a b, ContDiffAt ℝ 2 (fun q => E q a b) p
  smoothInv : MDiff Ei p
  diffD : MDiff D p
  diffω : ∀ i, MDiff (ω i) p
  symmD : (D p).IsSymm
  detD : IsUnit (D p).det
  torsion : ∀ a i j, (mpartial i E p + ω i p * E p) a j = (mpartial j E p + ω j p * E p) a i
  keeps : ∀ i, mpartial i D p = (ω i p)ᵀ * D p + D p * ω i p

variable {E Ei D : Coord n → Matrix (Fin n) (Fin n) ℝ} {ω : Fin n → Coord n → Matrix (Fin n) (Fin n) ℝ} {p : Coord n}

/-- The symbols of the frame, `E⁻¹ (∂_i E + ω_i E)`. -/
def frameSym (E Ei : Coord n → Matrix (Fin n) (Fin n) ℝ) (ω : Fin n → Coord n → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (p : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  Ei p * (mpartial i E p + ω i p * E p)

theorem FrameAt.mdiff (h : FrameAt E Ei D ω p) : MDiff E p := fun a b => (h.smooth a b).differentiableAt (by norm_num)

theorem FrameAt.mul_sym (h : FrameAt E Ei D ω p) (i : Fin n) : E p * frameSym E Ei ω i p = mpartial i E p + ω i p * E p := by rw [frameSym, ← mul_assoc, h.inv, one_mul]

theorem FrameAt.christoffel (h : FrameAt E Ei D ω p) (k i j : Fin n) : christoffel (fun q => (E q)ᵀ * D q * E q) k i j p = frameSym E Ei ω i p k j := by
  have hE := h.mdiff
  have hEdet : IsUnit (E p).det := Matrix.isUnit_det_of_right_inverse h.inv
  refine christoffel_unique (T := fun i => frameSym E Ei ω i p) ?_ ?_ (fun k i j => ?_) (fun i => ?_) k i j
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hEdet.mul h.detD).mul hEdet
  · show ((E p)ᵀ * D p * E p)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h.symmD.eq, mul_assoc]
  · rw [frameSym, frameSym, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [h.torsion a i j]
  · rw [mpartial_mul (hE.transpose.mul h.diffD) hE, mpartial_mul hE.transpose h.diffD, mpartial_transpose, h.keeps i]
    have e := h.mul_sym i
    have e' : (frameSym E Ei ω i p)ᵀ * (E p)ᵀ = (mpartial i E p)ᵀ + (E p)ᵀ * (ω i p)ᵀ := by rw [← Matrix.transpose_mul, e, Matrix.transpose_add, Matrix.transpose_mul]
    calc _ = ((mpartial i E p)ᵀ + (E p)ᵀ * (ω i p)ᵀ) * D p * E p + (E p)ᵀ * D p * (mpartial i E p + ω i p * E p) := by noncomm_ring
      _ = _ := by rw [← e, ← e']; noncomm_ring

/-- **The curvature in a moving frame.** -/
theorem riemM_frame (h : ∀ᶠ q in 𝓝 p, FrameAt E Ei D ω q) (i j : Fin n) :
    riemM (fun q => (E q)ᵀ * D q * E q) i j p = Ei p * (mpartial i (ω j) p - mpartial j (ω i) p + (ω i p * ω j p - ω j p * ω i p)) * E p := by
  have h0 := h.self_of_nhds
  have hE := h0.mdiff
  have hdG : ∀ i, MDiff (frameSym E Ei ω i) p := fun i => h0.smoothInv.mul ((mdiff_mpartial h0.smooth i).add ((h0.diffω i).mul hE))
  have hG : ∀ i, gammaM (fun q => (E q)ᵀ * D q * E q) i =ᶠ[𝓝 p] frameSym E Ei ω i := fun i => h.mono fun q hq => by
    ext k j; exact hq.christoffel k i j
  have hdM : ∀ i (F : MetricField n), dM i F p = mpartial i F p := fun _ _ => rfl
  rw [riemM_eq, hdM, hdM, mpartial_congr (hG j), mpartial_congr (hG i), (hG i).self_of_nhds, (hG j).self_of_nhds]
  have hd : ∀ i j, mpartial i E p * frameSym E Ei ω j p + E p * mpartial i (frameSym E Ei ω j) p =
      mpartial i (mpartial j E) p + (mpartial i (ω j) p * E p + ω j p * mpartial i E p) := by
    intro i j
    rw [← mpartial_mul hE (hdG j), ← mpartial_mul (h0.diffω j) hE, ← mpartial_add (mdiff_mpartial h0.smooth j) ((h0.diffω j).mul hE)]
    exact mpartial_congr (h.mono fun q hq => hq.mul_sym j) i
  have e1 := hd i j
  have e2 := hd j i
  rw [mpartial_mpartial h0.smooth j i] at e2
  have g1 := h0.mul_sym i
  have g2 := h0.mul_sym j
  have hEi : Ei p * E p = 1 := mul_eq_one_comm.1 h0.inv
  have key : E p * (mpartial i (frameSym E Ei ω j) p - mpartial j (frameSym E Ei ω i) p + (frameSym E Ei ω i p * frameSym E Ei ω j p - frameSym E Ei ω j p * frameSym E Ei ω i p)) =
      (mpartial i (ω j) p - mpartial j (ω i) p + (ω i p * ω j p - ω j p * ω i p)) * E p := by
    have f1 : E p * mpartial i (frameSym E Ei ω j) p = mpartial i (mpartial j E) p + (mpartial i (ω j) p * E p + ω j p * mpartial i E p) - mpartial i E p * frameSym E Ei ω j p := eq_sub_of_add_eq' e1
    have f2 : E p * mpartial j (frameSym E Ei ω i) p = mpartial i (mpartial j E) p + (mpartial j (ω i) p * E p + ω i p * mpartial j E p) - mpartial j E p * frameSym E Ei ω i p := eq_sub_of_add_eq' e2
    have f3 : E p * (frameSym E Ei ω i p * frameSym E Ei ω j p) = mpartial i E p * frameSym E Ei ω j p + ω i p * (mpartial j E p + ω j p * E p) := by rw [← mul_assoc, g1, add_mul, mul_assoc, g2]
    have f4 : E p * (frameSym E Ei ω j p * frameSym E Ei ω i p) = mpartial j E p * frameSym E Ei ω i p + ω j p * (mpartial i E p + ω i p * E p) := by rw [← mul_assoc, g2, add_mul, mul_assoc, g1]
    rw [mul_add, mul_sub, mul_sub, f1, f2, f3, f4]
    noncomm_ring
  rw [mul_assoc, ← key, ← mul_assoc, hEi, one_mul]

/-! ## Contractions -/

section Contract

variable {g : MetricField n} {e ei d : Matrix (Fin n) (Fin n) ℝ} {Φ : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ}

/-- The Ricci tensor from the curvature in the planes of a frame. -/
theorem ricci_of_frame (he : e * ei = 1) (hR : ∀ i j, riemM g i j p = ei * (∑ c, ∑ d, (e c i * e d j) • Φ c d) * e) (k j : Fin n) :
    ricci g k j p = ∑ b, ∑ d, e b k * e d j * ∑ a, Φ a d a b := by
  have hone : ∀ c a, ∑ l, e c l * ei l a = if c = a then 1 else 0 := fun c a => by rw [← Matrix.mul_apply, he, Matrix.one_apply]
  have h1 : ∀ l, riemann g l k l j p = ∑ a, ∑ b, ∑ c, ∑ d, (e c l * ei l a) * (e d j * Φ c d a b * e b k) := by
    intro l
    have h0 : riemann g l k l j p = riemM g l j p l k := rfl
    rw [h0, hR, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : ∀ F : Fin n → Fin n → Fin n → ℝ, ∑ b, ∑ c, ∑ d, F b c d = ∑ c, ∑ d, ∑ b, F b c d := fun F => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    refine Eq.trans ?_ (h _).symm
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [ricci]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a, ∑ l, ∑ b, ∑ c, ∑ d, (e c l * ei l a) * (e d j * Φ c d a b * e b k) = ∑ b, ∑ d, e d j * Φ a d a b * e b k := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    have h3 : ∀ c, ∑ l, ∑ d, (e c l * ei l a) * (e d j * Φ c d a b * e b k) = if c = a then ∑ d, e d j * Φ c d a b * e b k else 0 := by
      intro c
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hone]
      split_ifs <;> simp
    simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
  ring

open RH.GravityLaw.KerrVacuum in
/-- The invariant `R_{abcd} R^{abcd}` from the curvature in the planes of a frame. -/
theorem kretschmann_of_frame (he : e * ei = 1) (hg : g p = eᵀ * d * e) (hds : d.IsSymm) (hdu : IsUnit d.det)
    (hR : ∀ i j, riemM g i j p = ei * (∑ a, ∑ b, (e a i * e b j) • Φ a b) * e) (ha : ∀ a b, (d * Φ a b)ᵀ = -(d * Φ a b)) :
    kretschmann g p = -∑ a, ∑ b, ∑ c, ∑ f, d⁻¹ a c * d⁻¹ b f * (Φ a b * Φ c f).trace := by
  have hu : IsUnit e.det := Matrix.isUnit_det_of_right_inverse he
  have hei : ei = e⁻¹ := (Matrix.inv_eq_right_inv he).symm
  let X : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ := fun i j => ∑ a, ∑ b, (e a i * e b j) • Φ a b
  have hP : ∀ i j, riemPlane g p i j = e⁻¹ * (X i j * e) := fun i j => by
    rw [← hei, ← Matrix.mul_assoc]; exact hR i j
  have hXa : ∀ i j, (d * X i j)ᵀ = -(d * X i j) := fun i j => by
    simp only [X, Finset.mul_sum, Matrix.mul_smul, Matrix.transpose_sum, Matrix.transpose_smul, ha, smul_neg, Finset.sum_neg_distrib]
  have ha' : ∀ i j, (g p * riemPlane g p i j)ᵀ = -(g p * riemPlane g p i j) := fun i j => by
    have h : g p * riemPlane g p i j = eᵀ * (d * X i j) * e := by
      rw [hg, hP]
      calc eᵀ * d * e * (e⁻¹ * (X i j * e)) = eᵀ * d * (e * e⁻¹) * (X i j * e) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h, Matrix.transpose_mul, Matrix.transpose_mul, hXa, Matrix.transpose_transpose]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hgs : (g p).IsSymm := by
    show (g p)ᵀ = g p
    rw [hg, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hds.eq, Matrix.mul_assoc]
  have hgd : (g p).det ≠ 0 := by
    rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact ((hu.mul hdu).mul hu).ne_zero
  let T : Fin n → Fin n → Fin n → Fin n → ℝ := fun a b c f => (Φ a b * Φ c f).trace
  have tr1 : ∀ i j i' j', (riemPlane g p i j * riemPlane g p i' j').trace = (X i j * X i' j').trace := fun i j i' j' => by
    rw [hP, hP, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have tr2 : ∀ i j i' j', (X i j * X i' j').trace = ∑ b, ∑ f, (e b j * e f j') * ∑ a, ∑ c, (e a i * e c i') * T a b c f := fun i j i' j' => by
    rw [Matrix.trace_mul_comm]
    simp only [X, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [swapPairs]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => by
        change _ = _ * (_ * (Φ a b * Φ c f).trace)
        rw [Matrix.trace_mul_comm (Φ a b)]; ring
  rw [kretschmann_eq_trace hgs hgd ha']
  congr 1
  have C := fun Y : Fin n → Fin n → ℝ => contract_congr (E := ℝ) d hu Y
  simp only [smul_eq_mul] at C
  simp only [tr1, tr2, inverseMetric, hg]
  set H := (eᵀ * d * e)⁻¹
  have s1 : ∀ i, ∑ j, ∑ i', ∑ j', H i i' * H j j' * ∑ b, ∑ f, (e b j * e f j') * ∑ a, ∑ c, (e a i * e c i') * T a b c f =
      ∑ i', ∑ b, ∑ f, d⁻¹ b f * (H i i' * ∑ a, ∑ c, (e a i * e c i') * T a b c f) := fun i => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← C fun b f => H i i' * ∑ a, ∑ c, (e a i * e c i') * T a b c f]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [mul_comm (H i i'), mul_assoc, Finset.mul_sum (a := H i i')]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  simp only [s1]
  rw [swap22]
  have s2 : ∀ b f, ∑ i, ∑ i', d⁻¹ b f * (H i i' * ∑ a, ∑ c, (e a i * e c i') * T a b c f) = ∑ a, ∑ c, d⁻¹ a c * d⁻¹ b f * T a b c f := fun b f => by
    simp only [← Finset.mul_sum]
    rw [C fun a c => T a b c f]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  simp only [s2]
  exact (swapPairs fun a b c f => d⁻¹ a c * d⁻¹ b f * T a b c f).symm

end Contract

end RH.DiracTwistor
