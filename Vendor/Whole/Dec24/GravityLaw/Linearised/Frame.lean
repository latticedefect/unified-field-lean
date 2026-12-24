import Vendor.Whole.Dec24.GravityLaw.Linearised.PlaneWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Reflection

/-!
# Null covectors, rotations about the direction of propagation, and adapted frames

For a real null covector `k ≠ 0` the wave `e^{i k·x}` travels in the direction `n = −(k_1, k_2, k_3)/k_0`, a unit vector.
`rotation n z` is Rodrigues' rotation about `n` by the angle `z`. An adapted frame carries `k` to `(w, 0, 0, −w)` and the
rotation about `n` to the rotation of the first two space axes; the operator `symbol` is covariant under frames.

On the proof path: the polarisations and their helicities are computed in the adapted frame and hold for every null `k`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Linearised

open scoped BigOperators Topology Matrix
open Matrix

/-- The direction of propagation of `e^{i k·x}`: `n = −(k_1, k_2, k_3)/k_0`. -/
def direction (k : Fin 4 → ℝ) : Fin 3 → ℝ := ![-k 1 / k 0, -k 2 / k 0, -k 3 / k 0]

/-- Rodrigues' rotation of the space coordinates about the unit vector `n` by the angle `z`, the time fixed:
`v ↦ cos z v + sin z (n × v) + (1 − cos z)(n·v) n`. -/
def rotation (n : Fin 3 → ℝ) (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
    0, Complex.cos z + (1 - Complex.cos z) * (n 0 * n 0), (1 - Complex.cos z) * (n 0 * n 1) - Complex.sin z * n 2,
      (1 - Complex.cos z) * (n 0 * n 2) + Complex.sin z * n 1;
    0, (1 - Complex.cos z) * (n 1 * n 0) + Complex.sin z * n 2, Complex.cos z + (1 - Complex.cos z) * (n 1 * n 1),
      (1 - Complex.cos z) * (n 1 * n 2) - Complex.sin z * n 0;
    0, (1 - Complex.cos z) * (n 2 * n 0) - Complex.sin z * n 1,
      (1 - Complex.cos z) * (n 2 * n 1) + Complex.sin z * n 0, Complex.cos z + (1 - Complex.cos z) * (n 2 * n 2)]

/-- The rotation of the first two space axes by the angle `z`. -/
def rotZ (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, Complex.cos z, -Complex.sin z, 0; 0, Complex.sin z, Complex.cos z, 0; 0, 0, 0, 1]

/-- About the third axis, Rodrigues' rotation is the rotation of the first two space axes. -/
theorem rotation_axis (z : ℂ) : rotation ![0, 0, 1] z = rotZ z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation, rotZ]

/-- An orthogonal matrix commuting with the Minkowski metric. -/
structure IsFrame (F : Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  left : Fᵀ * F = 1
  right : F * Fᵀ = 1
  comm : F * etaC = etaC * F

theorem etaC_transpose : etaCᵀ = etaC := Matrix.diagonal_transpose _

theorem IsFrame.transpose {F : Matrix (Fin 4) (Fin 4) ℂ} (h : IsFrame F) : IsFrame Fᵀ where
  left := by rw [transpose_transpose]; exact h.right
  right := by rw [transpose_transpose]; exact h.left
  comm := by
    have := congrArg Matrix.transpose h.comm
    rw [transpose_mul, transpose_mul, etaC_transpose] at this
    exact this.symm

theorem IsFrame.mul {F G : Matrix (Fin 4) (Fin 4) ℂ} (hF : IsFrame F) (hG : IsFrame G) : IsFrame (F * G) where
  left := by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ, hF.left, Matrix.one_mul, hG.left]
  right := by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G, hG.right, Matrix.one_mul, hF.right]
  comm := by rw [Matrix.mul_assoc, hG.comm, ← Matrix.mul_assoc, hF.comm, Matrix.mul_assoc]

theorem isFrame_rotZ (z : ℂ) : IsFrame (rotZ z) := by
  have h := Complex.sin_sq_add_cos_sq z
  have e : (rotZ z)ᵀ * rotZ z = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotZ, Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | ring1 | linear_combination h
  refine ⟨e, mul_eq_one_comm.1 e, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ, etaC, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `symbol` is covariant under frames. -/
theorem symbol_conj {F : Matrix (Fin 4) (Fin 4) ℂ} (hF : IsFrame F) (k : Fin 4 → ℂ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    symbol (Fᵀ *ᵥ k) (Fᵀ * A * F) = Fᵀ * symbol k A * F := by
  have hK : vecMulVec (Fᵀ *ᵥ k) (Fᵀ *ᵥ k) = Fᵀ * vecMulVec k k * F := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_transpose]
  have hη : F * etaC * Fᵀ = etaC := by rw [hF.comm, Matrix.mul_assoc, hF.right, Matrix.mul_one]
  have hsq : sq (Fᵀ *ᵥ k) = sq k := by
    rw [sq, Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hη, sq]
  have htr : (etaC * (Fᵀ * A * F)).trace = (etaC * A).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hη]
  have h1 : Fᵀ * vecMulVec k k * F * etaC * (Fᵀ * A * F) = Fᵀ * (vecMulVec k k * etaC * A) * F := by
    calc _ = Fᵀ * vecMulVec k k * (F * etaC * Fᵀ) * A * F := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hη]; simp only [Matrix.mul_assoc]
  have h2 : Fᵀ * A * F * etaC * (Fᵀ * vecMulVec k k * F) = Fᵀ * (A * etaC * vecMulVec k k) * F := by
    calc _ = Fᵀ * A * (F * etaC * Fᵀ) * vecMulVec k k * F := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hη]; simp only [Matrix.mul_assoc]
  simp only [symbol, hK, hsq, htr, h1, h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- A real covector that is null and nonzero. -/
structure IsNull (k : Fin 4 → ℝ) : Prop where
  null : msq k = 0
  ne : k ≠ 0

theorem IsNull.zero_ne {k : Fin 4 → ℝ} (hk : IsNull k) : k 0 ≠ 0 := by
  intro h0
  have h := hk.null
  rw [msq_eq, h0] at h
  apply hk.ne
  have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
  have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
  have h3 : k 3 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
  funext a; fin_cases a <;> simp [h0, h1, h2, h3]

theorem direction_unit {k : Fin 4 → ℝ} (hk : IsNull k) :
    direction k 0 ^ 2 + direction k 1 ^ 2 + direction k 2 ^ 2 = 1 := by
  have h0 := hk.zero_ne
  have h := hk.null
  rw [msq_eq] at h
  simp [direction]
  field_simp
  linarith

/-- A unit vector has a unit vector orthogonal to it. -/
theorem exists_unit_orthogonal (a b c : ℝ) :
    ∃ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧ x * a + y * b + z * c = 0 := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨1, 0, 0, by norm_num, by simp [ha]⟩
  · have hp : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hr : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hp.le
    have hr0 : √(a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    refine ⟨b / √(a ^ 2 + b ^ 2), -a / √(a ^ 2 + b ^ 2), 0, ?_, ?_⟩
    · field_simp; rw [hr]; ring
    · field_simp; ring

/-- **The adapted frame**: `F` carries `(w, 0, 0, −w)` to `k` and the rotation of the first two axes to the rotation about the
direction of propagation. -/
theorem exists_frame {k : Fin 4 → ℝ} (hk : IsNull k) :
    ∃ F, IsFrame F ∧ toC k = F *ᵥ ![(k 0 : ℂ), 0, 0, -(k 0 : ℂ)] ∧
      ∀ z, rotation (direction k) z = F * rotZ z * Fᵀ := by
  have h0 := hk.zero_ne
  obtain ⟨x, y, t, hu, ho⟩ := exists_unit_orthogonal (direction k 0) (direction k 1) (direction k 2)
  have hn := direction_unit hk
  have hk1 : k 1 = -(k 0 * direction k 0) := by simp [direction]; field_simp
  have hk2 : k 2 = -(k 0 * direction k 1) := by simp [direction]; field_simp
  have hk3 : k 3 = -(k 0 * direction k 2) := by simp [direction]; field_simp
  obtain ⟨a, ha⟩ : ∃ a, a = direction k 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = direction k 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = direction k 2 := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hc] at ho hn
  rw [← ha] at hk1
  rw [← hb] at hk2
  rw [← hc] at hk3
  -- the third vector is `n × u`
  obtain ⟨p, hp⟩ : ∃ p, p = b * t - c * y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = c * x - a * t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = a * y - b * x := ⟨_, rfl⟩
  have hvv : p ^ 2 + q ^ 2 + r ^ 2 = 1 := by
    rw [hp, hq, hr]
    linear_combination (x ^ 2 + y ^ 2 + t ^ 2) * hn + hu - (x * a + y * b + t * c) * ho
  have huv : x * p + y * q + t * r = 0 := by rw [hp, hq, hr]; ring
  have hnv : a * p + b * q + c * r = 0 := by rw [hp, hq, hr]; ring
  have ca : a = y * r - t * q := by rw [hq, hr]; linear_combination (-a) * hu + x * ho
  have cb : b = t * p - x * r := by rw [hp, hr]; linear_combination (-b) * hu + y * ho
  have cc : c = x * q - y * p := by rw [hp, hq]; linear_combination (-c) * hu + t * ho
  let F : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, x, p, a; 0, y, q, b; 0, t, r, c]
  have hFF : Fᵀ * F = 1 := by
    have e1 : (x * x + y * y + t * t : ℂ) = 1 := by exact_mod_cast (by linarith : x * x + y * y + t * t = 1)
    have e2 : (p * p + q * q + r * r : ℂ) = 1 := by exact_mod_cast (by linarith : p * p + q * q + r * r = 1)
    have e3 : (a * a + b * b + c * c : ℂ) = 1 := by exact_mod_cast (by linarith : a * a + b * b + c * c = 1)
    have e4 : (x * p + y * q + t * r : ℂ) = 0 := by exact_mod_cast huv
    have e5 : (x * a + y * b + t * c : ℂ) = 0 := by exact_mod_cast ho
    have e6 : (a * p + b * q + c * r : ℂ) = 0 := by exact_mod_cast hnv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | linear_combination e1 | linear_combination e2 | linear_combination e3 | linear_combination e4 |
        linear_combination e5 | linear_combination e6
  have hFr : F * Fᵀ = 1 := mul_eq_one_comm.1 hFF
  refine ⟨F, ⟨hFF, hFr, ?_⟩, ?_, fun z => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F, etaC, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · funext i
    fin_cases i <;> simp [F, toC, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk1, hk2, hk3] <;> ring
  · have g : ∀ i j, (F * Fᵀ) i j = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := fun i j => by rw [hFr]
    have g11 : (x * x + p * p + a * a : ℂ) = 1 := by simpa [F, Matrix.mul_apply, Fin.sum_univ_four] using g 1 1
    have g22 : (y * y + q * q + b * b : ℂ) = 1 := by simpa [F, Matrix.mul_apply, Fin.sum_univ_four] using g 2 2
    have g33 : (t * t + r * r + c * c : ℂ) = 1 := by simpa [F, Matrix.mul_apply, Fin.sum_univ_four] using g 3 3
    have g12 : (x * y + p * q + a * b : ℂ) = 0 := by simpa [F, Matrix.mul_apply, Fin.sum_univ_four] using g 1 2
    have g13 : (x * t + p * r + a * c : ℂ) = 0 := by simpa [F, Matrix.mul_apply, Fin.sum_univ_four] using g 1 3
    have g23 : (y * t + q * r + b * c : ℂ) = 0 := by simpa [F, Matrix.mul_apply, Fin.sum_univ_four] using g 2 3
    have ca' : (a : ℂ) = y * r - t * q := by exact_mod_cast ca
    have cb' : (b : ℂ) = t * p - x * r := by exact_mod_cast cb
    have cc' : (c : ℂ) = x * q - y * p := by exact_mod_cast cc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, rotation, rotZ, Matrix.mul_apply, Fin.sum_univ_four, ← ha, ← hb, ← hc]
    · linear_combination (-Complex.cos z) * g11
    · linear_combination (-Complex.cos z) * g12 - Complex.sin z * cc'
    · linear_combination (-Complex.cos z) * g13 + Complex.sin z * cb'
    · linear_combination (-Complex.cos z) * g12 + Complex.sin z * cc'
    · linear_combination (-Complex.cos z) * g22
    · linear_combination (-Complex.cos z) * g23 - Complex.sin z * ca'
    · linear_combination (-Complex.cos z) * g13 - Complex.sin z * cb'
    · linear_combination (-Complex.cos z) * g23 + Complex.sin z * ca'
    · linear_combination (-Complex.cos z) * g33

end RH.GravityLaw.Linearised
