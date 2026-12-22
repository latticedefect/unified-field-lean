import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceCasimir

/-!
# The quadratic form of the certified minimum

All coefficients of the second-order lower bound for the reference potential at the centre, as rational numbers built from
the paper's fluxes, the centre and the kernel's moments, in the variables `z = (log-lengths X, Y, U, V, F, W, Z; shear)`.

* `quadForm`, `linForm`: the list of products and the list of linear terms.
* `basis`: a change of variables `z = basis · y`, upper triangular. It is data; nothing is assumed about it.
* `form_ge`: in the new variables the quadratic form is at least `(509/1000)|y|²`, by diagonal dominance checked in the
  kernel (`dominant`).
* `linear_le`, `norm_le`: the sizes of the linear part and of each exponent in the new variables.

Why it is here: it is the positivity of all eight coupled directions, the numerical heart of
`RH.ReferenceWell.exists_deSitter_minimum`.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

/-! ## Constants -/

def xq : ℚ := 267756465904 / 10 ^ 6
def yq : ℚ := 1317228441 / 10 ^ 6
def uq : ℚ := 29492518 / 10 ^ 6
def vq : ℚ := 19515171 / 10 ^ 6
def fq : ℚ := 197912862 / 10 ^ 6
def wq : ℚ := 14839138 / 10 ^ 6
def zq : ℚ := 31272683 / 10 ^ 6

/-- Minus the shear `d_w` at the centre. -/
def dq : ℚ := 8960 / 14839138

/-- Curvature scale and flux density at the centre, and their relative mismatch. -/
def aq : ℚ := 4 * fq / (xq * yq)
def lq : ℚ := 8 / (uq * vq * fq * zq)
def Dq : ℚ := lq / aq - 1

/-- The coefficients of the energy at the centre, in units of `10⁻¹⁵`. -/
def K1 : ℚ := 10 ^ 15 * (1 / 4 * aq ^ 2)
def K6 : ℚ := 10 ^ 15 * (1 / 4 * lq ^ 2)
def cW : ℚ := 10 ^ 15 * (2 / zq * (1 / (3 * (xq * uq) ^ 2)))
def c1 : ℚ := 10 ^ 15 * (1 / 4 * (2 / 3 / (xq * vq * wq * zq)) ^ 2)
def c2 : ℚ := 10 ^ 15 * (1 / 4 * (2 / 3 / (yq * uq * wq * zq)) ^ 2)
def c3 : ℚ := 10 ^ 15 * (1 / 4 * (79966 / (xq * yq * fq * zq)) ^ 2)

/-- The energy at the centre with the finite Casimir sum. -/
def E0 : ℚ := K1 * Dq ^ 2 + K6 * dq ^ 2 + cW + c1 + c2 + c3 - total

/-! ## Linear forms -/

/-- The centring form `ℓ`, and `−σ − ℓ` with `σ` the logarithm of the volume. -/
def ellV : Fin 8 → ℚ := ![-1, -1, -367 / 100, -233 / 100, -432 / 100, -167 / 100, -4, 0]
def baseV : Fin 8 → ℚ := ![0, 0, 267 / 100, 133 / 100, 332 / 100, 67 / 100, 3, 0]
/-- The exponents of the wall energy, of the three fluxes, of the curvature square and of the shear square. -/
def gW : Fin 8 → ℚ := ![-2, 0, 67 / 100, 133 / 100, 332 / 100, 67 / 100, 2, 0]
def g1 : Fin 8 → ℚ := ![-2, 0, 267 / 100, -67 / 100, 332 / 100, -133 / 100, 1, 0]
def g2 : Fin 8 → ℚ := ![0, -2, 67 / 100, 133 / 100, 332 / 100, -133 / 100, 1, 0]
def g3 : Fin 8 → ℚ := ![-2, -2, 267 / 100, 133 / 100, 132 / 100, 67 / 100, 1, 0]
def gA : Fin 8 → ℚ := ![0, 0, 67 / 100, -67 / 100, 132 / 100, 67 / 100, 1, 0]
def gS : Fin 8 → ℚ := ![0, 0, 67 / 100, -67 / 100, 332 / 100, -133 / 100, 1, 0]
/-- The logarithm of the ratio of curvature scale to flux density. -/
def sV : Fin 8 → ℚ := ![-1, -1, 1, 1, 2, 0, 1, 0]
def hV : Fin 8 → ℚ := ![0, 0, 0, 0, 0, 0, 0, 1]
/-- The exponents of the winding parts, and `−11` times the shear. -/
def bV : Fin 6 → Fin 8 → ℚ :=
  ![![0, 0, -833 / 100, 133 / 100, 332 / 100, 67 / 100, 3, 0], ![0, 0, 267 / 100, -967 / 100, 332 / 100, 67 / 100, 3, 0],
    ![0, 0, 267 / 100, 133 / 100, -768 / 100, 67 / 100, 3, 0], ![0, 0, 267 / 100, 133 / 100, 332 / 100, -1033 / 100, 3, 0],
    ![0, 0, 267 / 100, 133 / 100, 332 / 100, 67 / 100, -8, 0], ![0, 0, 0, 0, 0, 0, 0, -11]]

/-! ## The form -/

/-- The first moments. -/
def mu (i : Fin 6) : ℚ := ∑ k : Fin 5, mom i k.castSucc

/-- The linear terms. -/
def linForm : List (ℚ × (Fin 8 → ℚ)) :=
  [(-2 * K1 * Dq, sV), (K1 * Dq ^ 2, gA), (-2 * K6 * dq, hV), (K6 * dq ^ 2, gS), (cW, gW), (c1, g1), (c2, g2), (c3, g3),
    (E0, ellV)] ++ List.ofFn fun i : Fin 6 => (-mu i, bV i)

/-- The quadratic terms. -/
def quadForm : List (ℚ × (Fin 8 → ℚ) × (Fin 8 → ℚ)) :=
  [(19 / 20 * K1, sV, sV), (-2 * K1 * Dq, sV, gA), (19 / 20 * K6, hV, hV), (-2 * K6 * dq, hV, gS),
    (49 / 100 * cW, gW, gW), (49 / 100 * c1, g1, g1), (49 / 100 * c2, g2, g2), (49 / 100 * c3, g3, g3),
    (-(13 / 25) * E0, ellV, ellV), (-2 * mu 5, hV, bV 2)] ++
  (List.ofFn fun i : Fin 5 => ((1 / 11 - 1 / 50) * mu i.castSucc, bV i.castSucc, bV i.castSucc)) ++
  (List.ofFn fun i : Fin 6 => List.ofFn fun k : Fin 6 => (-(13 / 22) * mom i k, bV i, bV k)).flatten

/-- The coefficient vector of the linear terms. -/
def linVec (k : Fin 8) : ℚ := (linForm.map fun t => t.1 * t.2 k).sum

/-- The matrix of the quadratic terms. -/
def quadMat (k m : Fin 8) : ℚ := (quadForm.map fun t => t.1 * t.2.1 k * t.2.2 m).sum

/-- The change of variables. -/
def basis : Fin 8 → Fin 8 → ℚ :=
  ![![20624 / 10 ^ 6, -616339 / 10 ^ 6, 280462 / 10 ^ 6, 543119 / 10 ^ 6, 550663 / 10 ^ 6, 1046211 / 10 ^ 6, 2115447 / 10 ^ 6, 104654 / 10 ^ 6],
    ![0, 616684 / 10 ^ 6, 280431 / 10 ^ 6, 543162 / 10 ^ 6, 550644 / 10 ^ 6, -51592 / 10 ^ 6, 700206 / 10 ^ 6, 57315 / 10 ^ 6],
    ![0, 0, 561054 / 10 ^ 6, 150138 / 10 ^ 6, 289970 / 10 ^ 6, 233438 / 10 ^ 6, 759218 / 10 ^ 6, 53791 / 10 ^ 6],
    ![0, 0, 0, 935915 / 10 ^ 6, -51974 / 10 ^ 6, 260623 / 10 ^ 6, 394769 / 10 ^ 6, 3585 / 10 ^ 6],
    ![0, 0, 0, 0, 431944 / 10 ^ 6, 250571 / 10 ^ 6, 416841 / 10 ^ 6, 31712 / 10 ^ 6],
    ![0, 0, 0, 0, 0, 1097865 / 10 ^ 6, 1000592 / 10 ^ 6, 26712 / 10 ^ 6],
    ![0, 0, 0, 0, 0, 0, 829415 / 10 ^ 6, 41255 / 10 ^ 6],
    ![0, 0, 0, 0, 0, 0, 0, 20686 / 10 ^ 6]]

/-- A linear form in the new variables. -/
def pull (g : Fin 8 → ℚ) (i : Fin 8) : ℚ := ∑ k, g k * basis k i

/-- The quadratic form in the new variables. -/
def half (k j : Fin 8) : ℚ := ∑ m, quadMat k m * basis m j
def pulled (i j : Fin 8) : ℚ := ∑ k, basis k i * half k j

/-- The off-diagonal size of a row. -/
def offRow (B : Fin 8 → Fin 8 → ℚ) (i : Fin 8) : ℚ := ∑ j, if j = i then 0 else |(B i j + B j i) / 2|

/-! ## The kernel's checks -/

set_option maxRecDepth 100000 in
/-- **The form is diagonally dominant in the new variables.** -/
theorem dominant : ∀ i, 509 / 1000 ≤ pulled i i - offRow pulled i := by decide +kernel

set_option maxRecDepth 100000 in
theorem linear_small : ∑ i, pull linVec i ^ 2 ≤ (211 / 10 ^ 7) ^ 2 := by decide +kernel

theorem norm_bV : ∀ i : Fin 5, ∑ k, pull (bV i.castSucc) k ^ 2 ≤ (2691 / 250) ^ 2 := by decide +kernel
theorem norm_ell : ∑ k, pull ellV k ^ 2 ≤ (78 / 5) ^ 2 := by decide +kernel
theorem norm_h : ∑ k, pull hV k ^ 2 ≤ (207 / 10000) ^ 2 := by decide +kernel
theorem norm_s : ∑ k, pull sV k ^ 2 ≤ (21 / 1000) ^ 2 := by decide +kernel
theorem norm_gA : ∑ k, pull gA k ^ 2 ≤ 4 ^ 2 := by decide +kernel
theorem norm_gS : ∑ k, pull gS k ^ 2 ≤ 4 ^ 2 := by decide +kernel
theorem norm_gW : ∑ k, pull gW k ^ 2 ≤ 4 ^ 2 := by decide +kernel
theorem norm_g1 : ∑ k, pull g1 k ^ 2 ≤ 4 ^ 2 := by decide +kernel
theorem norm_g2 : ∑ k, pull g2 k ^ 2 ≤ 4 ^ 2 := by decide +kernel
theorem norm_g3 : ∑ k, pull g3 k ^ 2 ≤ 4 ^ 2 := by decide +kernel
theorem norm_unit : ∀ i : Fin 8, ∑ k, pull (fun m => if m = i then 1 else 0) k ^ 2 ≤ (13 / 5) ^ 2 := by decide +kernel

theorem basis_upper : ∀ i j : Fin 8, j < i → basis i j = 0 := by decide +kernel
theorem basis_diag : ∀ i : Fin 8, basis i i ≠ 0 := by decide +kernel

/-- The sizes of the constants. -/
theorem const_bounds : 0 < K1 ∧ 0 < K6 ∧ 0 < cW ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 ≤ Dq ∧ Dq ≤ 1 / 1000 ∧
    1.029 / 1000 < E0 ∧ E0 < 1.0292 / 1000 ∧ total < 1.0191 ∧ 1.019 < total ∧ c1 + c2 < 35 / 100 ∧ 1200 < K6 := by
  decide +kernel

/-! ## The form over the reals -/

/-- The value of a linear form. -/
noncomputable def ev (g : Fin 8 → ℚ) (z : Fin 8 → ℝ) : ℝ := ∑ k, (g k : ℝ) * z k

/-- The old variables from the new. -/
noncomputable def old (y : Fin 8 → ℝ) (k : Fin 8) : ℝ := ∑ i, (basis k i : ℝ) * y i

/-- The squared norm in the new variables. -/
noncomputable def nsq (y : Fin 8 → ℝ) : ℝ := ∑ i, y i ^ 2

theorem nsq_nonneg (y : Fin 8 → ℝ) : 0 ≤ nsq y := Finset.sum_nonneg fun i _ => sq_nonneg _

theorem ev_old (g : Fin 8 → ℚ) (y : Fin 8 → ℝ) : ev g (old y) = ∑ i, (pull g i : ℝ) * y i := by
  simp only [ev, old, pull, Finset.mul_sum]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Cauchy–Schwarz for a linear form.** -/
theorem norm_le {g : Fin 8 → ℚ} {ν : ℚ} (hν : 0 ≤ ν) (h : ∑ k, pull g k ^ 2 ≤ ν ^ 2) (y : Fin 8 → ℝ) :
    |ev g (old y)| ≤ ν * √(nsq y) := by
  rw [ev_old]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (pull g i : ℝ)) y
  have h2 : (∑ i, (pull g i : ℝ) ^ 2) ≤ (ν : ℝ) ^ 2 := by exact_mod_cast h
  have h3 : (0 : ℝ) ≤ ν := by exact_mod_cast hν
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg h3 (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (nsq_nonneg y)]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (nsq_nonneg y))

theorem lin_eq (z : Fin 8 → ℝ) : (linForm.map fun t => (t.1 : ℝ) * ev t.2 z).sum = ev linVec z := by
  unfold linVec
  induction linForm with
  | nil => simp [ev]
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [ev, List.map_cons, List.sum_cons, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

theorem quad_eq (z : Fin 8 → ℝ) : (quadForm.map fun t => (t.1 : ℝ) * (ev t.2.1 z * ev t.2.2 z)).sum =
    ∑ k, ∑ m, (quadMat k m : ℝ) * (z k * z m) := by
  unfold quadMat
  induction quadForm with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons]
    rw [ev, ev, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring

theorem quad_old (y : Fin 8 → ℝ) : ∑ k, ∑ m, (quadMat k m : ℝ) * (old y k * old y m) =
    ∑ i, ∑ j, (pulled i j : ℝ) * (y i * y j) := by
  have h1 : ∀ k, ∑ m, (quadMat k m : ℝ) * (old y k * old y m) = old y k * ∑ j, (half k j : ℝ) * y j := by
    intro k
    have h2 : ∑ m, (quadMat k m : ℝ) * old y m = ∑ j, (half k j : ℝ) * y j := by
      simp only [half, old, Finset.mul_sum]
      push_cast
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have h3 : ∀ i, ∑ j, (pulled i j : ℝ) * (y i * y j) = ∑ k, (basis k i : ℝ) * y i * ∑ j, (half k j : ℝ) * y j := by
    intro i
    simp only [pulled, Finset.mul_sum]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1, h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [old, Finset.sum_mul]

/-- Diagonal dominance bounds a quadratic form from below. -/
theorem dominance (B : Fin 8 → Fin 8 → ℚ) {c : ℚ} (h : ∀ i, c ≤ B i i - offRow B i) (y : Fin 8 → ℝ) :
    (c : ℝ) * nsq y ≤ ∑ i, ∑ j, (B i j : ℝ) * (y i * y j) := by
  set N : Fin 8 → Fin 8 → ℝ := fun i j => if j = i then 0 else |((B i j : ℝ) + B j i) / 2| with hN
  have hNs : ∀ i j, N i j = N j i := by
    intro i j
    simp only [hN]
    by_cases hij : j = i
    · simp [hij]
    · rw [if_neg hij, if_neg (Ne.symm hij), add_comm]
  have hrow : ∀ i, (c : ℝ) ≤ (B i i : ℝ) - ∑ j, N i j := by
    intro i
    have h1 : ((c : ℚ) : ℝ) ≤ ((B i i - offRow B i : ℚ) : ℝ) := by exact_mod_cast h i
    refine h1.trans (le_of_eq ?_)
    simp only [hN, offRow]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have key : ∀ i j, (if j = i then 2 * (B i i : ℝ) * y i ^ 2 else 0) - N i j * (y i ^ 2 + y j ^ 2) ≤
      (B i j : ℝ) * (y i * y j) + (B j i : ℝ) * (y j * y i) := by
    intro i j
    by_cases hij : j = i
    · subst hij
      simp only [hN, if_true]
      nlinarith
    · simp only [hN, if_neg hij]
      have h2 : (B i j : ℝ) * (y i * y j) + (B j i : ℝ) * (y j * y i) = 2 * (((B i j : ℝ) + B j i) / 2) * (y i * y j) := by
        ring
      rw [h2]
      generalize ((B i j : ℝ) + B j i) / 2 = t
      have h3 : |t * (y i * y j)| ≤ |t| * ((y i ^ 2 + y j ^ 2) / 2) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (y i + y j), sq_nonneg (y i - y j)]
      linarith [(abs_le.1 h3).1]
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key i j
  have h5 : ∑ i, ∑ j, ((B i j : ℝ) * (y i * y j) + (B j i : ℝ) * (y j * y i)) =
      2 * ∑ i, ∑ j, (B i j : ℝ) * (y i * y j) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => (B j i : ℝ) * (y j * y i)), two_mul]
  have h6 : ∑ i, ∑ j, ((if j = i then 2 * (B i i : ℝ) * y i ^ 2 else 0) - N i j * (y i ^ 2 + y j ^ 2)) =
      2 * ∑ i, ((B i i : ℝ) - ∑ j, N i j) * y i ^ 2 := by
    have h7 : ∑ i, ∑ j, N i j * y j ^ 2 = ∑ i, ∑ j, N i j * y i ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hNs]
    simp only [Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib, h7, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      sub_mul, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, mul_assoc]
    ring
  rw [h5, h6] at h4
  have h8 : (c : ℝ) * nsq y ≤ ∑ i, ((B i i : ℝ) - ∑ j, N i j) * y i ^ 2 := by
    rw [nsq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  linarith

/-- **All eight directions are positive.** -/
theorem form_ge (y : Fin 8 → ℝ) : 509 / 1000 * nsq y ≤
    (quadForm.map fun t => (t.1 : ℝ) * (ev t.2.1 (old y) * ev t.2.2 (old y))).sum := by
  rw [quad_eq, quad_old]
  have := dominance pulled dominant y
  push_cast at this
  exact this

/-- The linear part is small. -/
theorem linear_le (y : Fin 8 → ℝ) : |(linForm.map fun t => (t.1 : ℝ) * ev t.2 (old y)).sum| ≤ 211 / 10 ^ 7 * √(nsq y) := by
  rw [lin_eq]
  have := norm_le (by norm_num) linear_small y
  push_cast at this
  exact this

end RH.ReferenceWell
