import Vendor.Whole.Dec24.GravityLaw.Calculus.Curvature

/-!
# Diagonal metrics

For `g = diag(e_i exp(2 f_i))` with signs `e_i = ±1`: the Christoffel symbols, every component of the Ricci tensor, and
the case where every `f_i` is a function of the coordinate `x_0`.

On the proof path: the Kasner epochs, the homogeneous models behind the billiard, and every hole written in a diagonal
chart are of this form, so their field equations are read off these formulas.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Calculus

open scoped BigOperators Topology Matrix
open Filter

variable {n : ℕ}

/-- The diagonal metric `diag(e_i exp(2 f_i))`. -/
def diagExp (e : Fin n → ℝ) (f : Fin n → Coord n → ℝ) : MetricField n :=
  fun p => Matrix.diagonal fun i => e i * Real.exp (2 * f i p)

/-- The ratio `g_{ii} g^{kk} = e_k e_i exp(2 f_i − 2 f_k)` of two entries of `diagExp e f`. -/
def ratio (e : Fin n → ℝ) (f : Fin n → Coord n → ℝ) (k i : Fin n) (p : Coord n) : ℝ :=
  e k * e i * Real.exp (2 * f i p - 2 * f k p)

section Basics

variable {e : Fin n → ℝ} {f : Fin n → Coord n → ℝ} {p : Coord n}

theorem sign_mul_self (he : ∀ i, e i = 1 ∨ e i = -1) (i : Fin n) : e i * e i = 1 := by
  rcases he i with h | h <;> simp [h]

theorem sign_ne_zero (he : ∀ i, e i = 1 ∨ e i = -1) (i : Fin n) : e i ≠ 0 := by
  rcases he i with h | h <;> simp [h]

theorem ratio_self (he : ∀ i, e i = 1 ∨ e i = -1) (i : Fin n) : ratio e f i i p = 1 := by
  simp [ratio, sign_mul_self he]

theorem ratio_mul_ratio (he : ∀ i, e i = 1 ∨ e i = -1) (i j : Fin n) : ratio e f i j p * ratio e f j i p = 1 := by
  have h : Real.exp (2 * f j p - 2 * f i p) * Real.exp (2 * f i p - 2 * f j p) = 1 := by
    rw [← Real.exp_add]; simp
  calc ratio e f i j p * ratio e f j i p = (e i * e i) * (e j * e j) *
        (Real.exp (2 * f j p - 2 * f i p) * Real.exp (2 * f i p - 2 * f j p)) := by simp only [ratio]; ring
    _ = 1 := by rw [h, sign_mul_self he, sign_mul_self he]; norm_num

theorem ratio_ne_zero (he : ∀ i, e i = 1 ∨ e i = -1) (i j : Fin n) : ratio e f i j p ≠ 0 :=
  left_ne_zero_of_mul_eq_one (ratio_mul_ratio he i j)

theorem diagExp_apply (i j : Fin n) :
    diagExp e f p i j = if i = j then e i * Real.exp (2 * f i p) else 0 := by
  simp [diagExp, Matrix.diagonal_apply]

/-- The inverse of `diag(e_i exp(2 f_i))` is `diag(e_i exp(−2 f_i))`. -/
theorem inverseMetric_diagExp (he : ∀ i, e i = 1 ∨ e i = -1) (i j : Fin n) :
    inverseMetric (diagExp e f) p i j = if i = j then e i * Real.exp (-(2 * f i p)) else 0 := by
  have hd : ∀ i, e i * Real.exp (2 * f i p) ≠ 0 := fun i => mul_ne_zero (sign_ne_zero he i) (Real.exp_ne_zero _)
  have h := inverseMetric_diagonal_apply (d := fun q i => e i * Real.exp (2 * f i q)) hd i j
  refine h.trans ?_
  split_ifs
  · rw [mul_inv, Real.exp_neg]
    congr 1
    rcases he i with h | h <;> simp [h]
  · rfl

/-- `diag(e_i exp(2 f_i))` with one negative sign is Lorentzian at every point. -/
theorem isLorentzianAt_diagExp (i₀ : Fin n) (he : ∀ i, e i = if i = i₀ then -1 else 1) (p : Coord n) :
    IsLorentzianAt (diagExp e f) p := by
  refine ⟨Matrix.isSymm_diagonal _, Matrix.diagonal fun i => Real.exp (-f i p), i₀, ?_, ?_⟩
  · rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => Real.exp_ne_zero _).isUnit
  · rw [Matrix.diagonal_transpose, diagExp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have h : Real.exp (-f i p) * Real.exp (2 * f i p) * Real.exp (-f i p) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    rw [← he i]
    linear_combination e i * h

end Basics

/-! ## Christoffel symbols -/

/-- The Christoffel symbols of `diagExp e f`:
`Γ^k_{ij} = δ_{jk} ∂_i f_k + δ_{ik} ∂_j f_k − δ_{ij} e_k e_i exp(2 f_i − 2 f_k) ∂_k f_i`. -/
def diagGamma (e : Fin n → ℝ) (f : Fin n → Coord n → ℝ) (k i j : Fin n) (p : Coord n) : ℝ :=
  (if j = k then coordPartial i (f k) p else 0) + (if i = k then coordPartial j (f k) p else 0) -
    (if i = j then ratio e f k i p * coordPartial k (f i) p else 0)

section Formulas

variable {e : Fin n → ℝ} {f : Fin n → Coord n → ℝ} {p : Coord n}

theorem coordPartial_diagExp (hf : ∀ i, DifferentiableAt ℝ (f i) p) (a i j : Fin n) :
    coordPartial a (fun q => diagExp e f q i j) p =
      if i = j then 2 * (e i * Real.exp (2 * f i p)) * coordPartial a (f i) p else 0 := by
  by_cases hij : i = j
  · simp only [diagExp_apply, if_pos hij]
    rw [coordPartial_const_mul, coordPartial_exp ((hf i).const_mul 2), coordPartial_const_mul]
    ring
  · simp [diagExp_apply, hij]

/-- The Christoffel symbols of a diagonal metric, from their definition. -/
theorem christoffel_diagExp (he : ∀ i, e i = 1 ∨ e i = -1) (hf : ∀ i, DifferentiableAt ℝ (f i) p)
    (k i j : Fin n) : christoffel (diagExp e f) k i j p = diagGamma e f k i j p := by
  simp only [christoffel, inverseMetric_diagExp he, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    coordPartial_diagExp hf]
  have hk : e k * Real.exp (-(2 * f k p)) * (e k * Real.exp (2 * f k p)) = 1 := by
    calc _ = (e k * e k) * (Real.exp (-(2 * f k p)) * Real.exp (2 * f k p)) := by ring
      _ = 1 := by rw [sign_mul_self he, ← Real.exp_add]; simp
  have hr : ratio e f k i p = e k * Real.exp (-(2 * f k p)) * (e i * Real.exp (2 * f i p)) := by
    rw [ratio, sub_eq_add_neg, Real.exp_add]; ring
  have h1 : (1 / 2 : ℝ) * (e k * Real.exp (-(2 * f k p)) *
      (if j = k then 2 * (e j * Real.exp (2 * f j p)) * coordPartial i (f j) p else 0)) =
      if j = k then coordPartial i (f k) p else 0 := by
    split_ifs with h
    · subst h; linear_combination coordPartial i (f j) p * hk
    · ring
  have h2 : (1 / 2 : ℝ) * (e k * Real.exp (-(2 * f k p)) *
      (if i = k then 2 * (e i * Real.exp (2 * f i p)) * coordPartial j (f i) p else 0)) =
      if i = k then coordPartial j (f k) p else 0 := by
    split_ifs with h
    · subst h; linear_combination coordPartial j (f i) p * hk
    · ring
  have h3 : (1 / 2 : ℝ) * (e k * Real.exp (-(2 * f k p)) *
      (if i = j then 2 * (e i * Real.exp (2 * f i p)) * coordPartial k (f i) p else 0)) =
      if i = j then ratio e f k i p * coordPartial k (f i) p else 0 := by
    split_ifs with h
    · rw [hr]; ring
    · ring
  rw [diagGamma, ← h1, ← h2, ← h3]
  ring

theorem coordPartial_ratio (hf : ∀ i, DifferentiableAt ℝ (f i) p) (a k i : Fin n) :
    coordPartial a (ratio e f k i) p =
      ratio e f k i p * (2 * (coordPartial a (f i) p - coordPartial a (f k) p)) := by
  have h1 := (hf i).const_mul 2
  have h2 := (hf k).const_mul 2
  change coordPartial a (fun q => e k * e i * Real.exp (2 * f i q - 2 * f k q)) p = _
  rw [coordPartial_const_mul, coordPartial_exp (h1.fun_sub h2), coordPartial_sub h1 h2, coordPartial_const_mul,
    coordPartial_const_mul, ratio]
  ring

theorem differentiableAt_ratio (hf : ∀ i, DifferentiableAt ℝ (f i) p) (k i : Fin n) :
    DifferentiableAt ℝ (ratio e f k i) p :=
  ((((hf i).const_mul 2).fun_sub ((hf k).const_mul 2)).exp).const_mul (e k * e i)

/-- The derivative of the Christoffel symbols of a diagonal metric. -/
theorem coordPartial_diagGamma (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) (a k i j : Fin n) :
    coordPartial a (diagGamma e f k i j) p =
      (if j = k then coordPartial a (coordPartial i (f k)) p else 0) +
      (if i = k then coordPartial a (coordPartial j (f k)) p else 0) -
      (if i = j then ratio e f k i p * (2 * (coordPartial a (f i) p - coordPartial a (f k) p) *
        coordPartial k (f i) p + coordPartial a (coordPartial k (f i)) p) else 0) := by
  have hd : ∀ i, DifferentiableAt ℝ (f i) p := fun i => (hf i).differentiableAt (by norm_num)
  have hdd : ∀ a i, DifferentiableAt ℝ (coordPartial a (f i)) p := fun a i => differentiableAt_coordPartial (hf i) a
  have ht : ∀ (P : Prop) [Decidable P] (u : Coord n → ℝ), DifferentiableAt ℝ u p →
      DifferentiableAt ℝ (fun q => if P then u q else 0) p := by
    intro P _ u hu; by_cases h : P <;> simp [h, hu]
  have hc : ∀ (P : Prop) [Decidable P] (u : Coord n → ℝ),
      coordPartial a (fun q => if P then u q else 0) p = if P then coordPartial a u p else 0 := by
    intro P _ u; by_cases h : P <;> simp [h]
  have hm : DifferentiableAt ℝ (fun q => ratio e f k i q * coordPartial k (f i) q) p :=
    (differentiableAt_ratio hd k i).fun_mul (hdd k i)
  have A := ht (j = k) _ (hdd i k)
  have B := ht (i = k) _ (hdd j k)
  have C := ht (i = j) _ hm
  change coordPartial a (fun q => (if j = k then coordPartial i (f k) q else 0) +
    (if i = k then coordPartial j (f k) q else 0) -
    (if i = j then ratio e f k i q * coordPartial k (f i) q else 0)) p = _
  rw [coordPartial_sub (A.fun_add B) C, coordPartial_add A B, hc, hc, hc,
    coordPartial_mul (differentiableAt_ratio hd k i) (hdd k i), coordPartial_ratio hd]
  congr 2
  ring

end Formulas

/-! ## The contraction -/

section Algebra

variable (D E : Fin n → Fin n → ℝ)

/-- `δ_{jk} D_{ik} + δ_{ik} D_{jk} − δ_{ij} E_{ki} D_{ki}`, the Christoffel symbols with the values as numbers. -/
private def gam (k i j : Fin n) : ℝ :=
  (if j = k then D i k else 0) + (if i = k then D j k else 0) - (if i = j then E k i * D k i else 0)

variable {D E}

private theorem gam_trace (h1 : ∀ i, E i i = 1) (l m : Fin n) : gam D E l l m = D m l := by
  by_cases h : m = l
  · subst h; simp [gam, h1]
  · simp [gam, h, Ne.symm h]

private theorem gam_trace' (h1 : ∀ i, E i i = 1) (l j : Fin n) : gam D E l j l = D j l := by
  by_cases h : j = l
  · subst h; simp [gam, h1]
  · simp [gam, h]

private theorem sum_gam_mul (X : Fin n → ℝ) (j k : Fin n) :
    ∑ m, gam D E m j k * X m =
      D j k * X k + D k j * X j - if j = k then ∑ m, E m j * D m j * X m else 0 := by
  simp only [gam, sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : j = k <;> simp [h]

private theorem sum_gam_gam (h1 : ∀ i, E i i = 1) (h2 : ∀ i j, E i j * E j i = 1) (k j : Fin n) :
    ∑ l, ∑ m, gam D E m l k * gam D E l j m =
      2 * (D j k * D k j) + ∑ l, D k l * D j l - if j = k then 2 * ∑ l, E l j * D l j ^ 2 else 0 := by
  have step : ∀ l, ∑ m, gam D E m l k * gam D E l j m =
      D l k * gam D E l j k + D k l * D j l - if l = k then ∑ m, E m k * D m k * gam D E k j m else 0 := by
    intro l
    rw [sum_gam_mul, gam_trace' h1]
    by_cases h : l = k
    · subst h; simp
    · simp [h]
  have s1 : ∑ l, D l k * gam D E l j k =
      D k k * D j k + D j k * D k j - if j = k then ∑ l, E l j * D l j * D l k else 0 := by
    rw [Finset.sum_congr rfl fun l _ => mul_comm (D l k) (gam D E l j k), sum_gam_mul]
    ring
  have s2 : ∑ m, E m k * D m k * gam D E k j m =
      D k k * D j k + (if j = k then ∑ m, E m k * D m k * D m k else 0) - D j k * D k j := by
    simp only [gam, mul_sub, mul_add, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, h1, one_mul]
    have h3 : E j k * D j k * (E k j * D k j) = D j k * D k j := by
      linear_combination D j k * D k j * h2 j k
    rw [h3]
    by_cases h : j = k <;> simp [h]
  simp only [step, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, s1, s2]
  by_cases h : j = k
  · subst h
    simp only [if_true, pow_two, mul_assoc]
    ring
  · simp only [h, if_false]
    ring

end Algebra

/-! ## The Ricci tensor -/

section Ricci

variable {e : Fin n → ℝ} {f : Fin n → Coord n → ℝ} {p : Coord n}

/-- Every component of the Ricci tensor of `diag(e_i exp(2 f_i))`, with `D_{ai} = ∂_a f_i`, `T_a = ∑_l D_{al}`:
`R_{kj} = ∂_k∂_j f_k + ∂_j∂_k f_j − ∑_l ∂_j∂_k f_l + D_{jk} T_k + D_{kj} T_j − 2 D_{jk} D_{kj} − ∑_l D_{kl} D_{jl}
− δ_{jk} ∑_l e_l e_j exp(2 f_j − 2 f_l) (∂_l² f_j + D_{lj}(T_l − 2 D_{ll}))`. -/
theorem ricci_diagExp (he : ∀ i, e i = 1 ∨ e i = -1) (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) (k j : Fin n) :
    ricci (diagExp e f) k j p =
      coordPartial k (coordPartial j (f k)) p + coordPartial j (coordPartial k (f j)) p -
        ∑ l, coordPartial j (coordPartial k (f l)) p +
      coordPartial j (f k) p * ∑ l, coordPartial k (f l) p + coordPartial k (f j) p * ∑ l, coordPartial j (f l) p -
      2 * (coordPartial j (f k) p * coordPartial k (f j) p) - ∑ l, coordPartial k (f l) p * coordPartial j (f l) p -
      if j = k then ∑ l, ratio e f l j p * (coordPartial l (coordPartial l (f j)) p +
        coordPartial l (f j) p * (∑ m, coordPartial l (f m) p - 2 * coordPartial l (f l) p)) else 0 := by
  have hev : ∀ l i j, christoffel (diagExp e f) l i j =ᶠ[𝓝 p] diagGamma e f l i j := by
    intro l i j
    have h : ∀ᶠ q in 𝓝 p, ∀ i, DifferentiableAt ℝ (f i) q :=
      eventually_all.mpr fun i => eventually_differentiableAt (hf i)
    exact h.mono fun q hq => christoffel_diagExp he hq l i j
  have hE1 : ∀ i, ratio e f i i p = 1 := ratio_self he
  have hE2 : ∀ i j, ratio e f i j p * ratio e f j i p = 1 := ratio_mul_ratio he
  set D : Fin n → Fin n → ℝ := fun a i => coordPartial a (f i) p with hD
  set E : Fin n → Fin n → ℝ := fun a i => ratio e f a i p with hE
  have hDa : ∀ a i, coordPartial a (f i) p = D a i := fun _ _ => rfl
  have hEa : ∀ a i, ratio e f a i p = E a i := fun _ _ => rfl
  have hg : ∀ k i j, diagGamma e f k i j p = gam D E k i j := fun _ _ _ => rfl
  have d1 : ∑ l, coordPartial l (diagGamma e f l j k) p =
      coordPartial k (coordPartial j (f k)) p + coordPartial j (coordPartial k (f j)) p -
        if j = k then ∑ l, E l j * (2 * (D l j - D l l) * D l j + coordPartial l (coordPartial l (f j)) p) else 0 := by
    simp only [coordPartial_diagGamma hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    by_cases h : j = k <;> simp [h, hD, hE]
  have d2 : ∀ l, coordPartial j (diagGamma e f l l k) p = coordPartial j (coordPartial k (f l)) p := by
    intro l
    rw [coordPartial_diagGamma hf]
    by_cases h : k = l
    · subst h; simp [hE1]
    · simp [h, Ne.symm h]
  have d3 : ∑ l, ∑ m, gam D E m j k * gam D E l l m =
      D j k * ∑ l, D k l + D k j * ∑ l, D j l - if j = k then ∑ m, E m j * D m j * ∑ l, D m l else 0 := by
    rw [Finset.sum_comm]
    simp only [gam_trace (D := D) (E := E) hE1, ← Finset.mul_sum]
    exact sum_gam_mul (D := D) (E := E) (fun m => ∑ l, D m l) j k
  rw [ricci_of_eventuallyEq hev]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, d1, d2, hg, d3,
    sum_gam_gam (D := D) (E := E) hE1 hE2, hDa, hEa]
  by_cases h : j = k
  · subst h
    simp only [if_true]
    have key : ∑ l, E l j * (coordPartial l (coordPartial l (f j)) p + D l j * (∑ m, D l m - 2 * D l l)) =
        ∑ l, E l j * (2 * (D l j - D l l) * D l j + coordPartial l (coordPartial l (f j)) p) +
          ∑ m, E m j * D m j * ∑ l, D m l - 2 * ∑ l, E l j * D l j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [key]
    ring
  · simp only [h, if_false]
    ring

/-- The off-diagonal Ricci components of `diag(e_i exp(2 f_i))`: for `k ≠ j`,
`R_{kj} = ∑_{l ≠ k, j} (∂_j f_k ∂_k f_l + ∂_k f_j ∂_j f_l − ∂_k f_l ∂_j f_l − ∂_k∂_j f_l)`. -/
theorem ricci_diagExp_of_ne (he : ∀ i, e i = 1 ∨ e i = -1) (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) {k j : Fin n}
    (hkj : k ≠ j) :
    ricci (diagExp e f) k j p = ∑ l ∈ (Finset.univ.erase k).erase j,
      (coordPartial j (f k) p * coordPartial k (f l) p + coordPartial k (f j) p * coordPartial j (f l) p -
        coordPartial k (f l) p * coordPartial j (f l) p - coordPartial k (coordPartial j (f l)) p) := by
  have hs : ∀ F : Fin n → ℝ, ∑ l, F l = F k + (F j + ∑ l ∈ (Finset.univ.erase k).erase j, F l) := by
    intro F
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rw [ricci_diagExp he hf, if_neg hkj.symm]
  simp only [fun l => coordPartial_comm (hf l) j k]
  rw [hs fun l => coordPartial k (coordPartial j (f l)) p, hs fun l => coordPartial k (f l) p,
    hs fun l => coordPartial j (f l) p, hs fun l => coordPartial k (f l) p * coordPartial j (f l) p]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The diagonal Ricci components of `diag(e_i exp(2 f_i))`:
`R_{jj} = ∑_{l ≠ j} (∂_j f_j ∂_j f_l − (∂_j f_l)² − ∂_j² f_l
− e_l e_j exp(2 f_j − 2 f_l) (∂_l² f_j + ∂_l f_j (∑_m ∂_l f_m − 2 ∂_l f_l)))`. -/
theorem ricci_diagExp_self (he : ∀ i, e i = 1 ∨ e i = -1) (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) (j : Fin n) :
    ricci (diagExp e f) j j p = ∑ l ∈ Finset.univ.erase j,
      (coordPartial j (f j) p * coordPartial j (f l) p - coordPartial j (f l) p ^ 2 -
        coordPartial j (coordPartial j (f l)) p -
        ratio e f l j p * (coordPartial l (coordPartial l (f j)) p +
          coordPartial l (f j) p * (∑ m, coordPartial l (f m) p - 2 * coordPartial l (f l) p))) := by
  have hs : ∀ F : Fin n → ℝ, ∑ l, F l = F j + ∑ l ∈ Finset.univ.erase j, F l := fun F =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  rw [ricci_diagExp he hf, if_pos rfl]
  rw [hs fun l => ratio e f l j p * (coordPartial l (coordPartial l (f j)) p +
      coordPartial l (f j) p * (∑ m, coordPartial l (f m) p - 2 * coordPartial l (f l) p)),
    hs fun l => coordPartial j (coordPartial j (f l)) p, hs fun l => coordPartial j (f l) p,
    hs fun l => coordPartial j (f l) p * coordPartial j (f l) p, ratio_self he]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, pow_two]
  ring

end Ricci

/-! ## Functions of the one coordinate `x_0` -/

section Time

variable [NeZero n]

/-- The diagonal metric `diag(e_i exp(2 φ_i(x_0)))`. -/
def diagTime (e : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) : MetricField n := diagExp e fun i q => φ i (q 0)

variable {e : Fin n → ℝ} {φ : Fin n → ℝ → ℝ} {p : Coord n}

theorem coordPartial_time (u : ℝ → ℝ) (a : Fin n) :
    coordPartial a (fun q : Coord n => u (q 0)) = fun q => if a = 0 then deriv u (q 0) else 0 :=
  funext fun q => coordPartial_coord_fun u a 0 q

theorem coordPartial_coordPartial_time (u : ℝ → ℝ) (a b : Fin n) (p : Coord n) :
    coordPartial a (coordPartial b fun q : Coord n => u (q 0)) p =
      if b = 0 then if a = 0 then deriv (deriv u) (p 0) else 0 else 0 := by
  rw [coordPartial_time]
  by_cases hb : b = 0
  · simp only [hb, if_true]
    exact coordPartial_coord_fun (deriv u) a 0 p
  · simp [hb]

theorem contDiffAt_time {u : ℝ → ℝ} {m : WithTop ℕ∞} (hu : ContDiffAt ℝ m u (p 0)) :
    ContDiffAt ℝ m (fun q : Coord n => u (q 0)) p :=
  ContDiffAt.comp (f := fun q : Coord n => q 0) p hu (contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin n) p)

/-- The Christoffel symbols of `diag(e_i exp(2 φ_i(x_0)))`. -/
theorem christoffel_diagTime (he : ∀ i, e i = 1 ∨ e i = -1) (hφ : ∀ i, DifferentiableAt ℝ (φ i) (p 0))
    (k i j : Fin n) :
    christoffel (diagTime e φ) k i j p =
      (if j = k ∧ i = 0 then deriv (φ k) (p 0) else 0) + (if i = k ∧ j = 0 then deriv (φ k) (p 0) else 0) -
        (if i = j ∧ k = 0 then e 0 * e i * Real.exp (2 * φ i (p 0) - 2 * φ 0 (p 0)) * deriv (φ i) (p 0) else 0) := by
  have hf : ∀ i, DifferentiableAt ℝ (fun q : Coord n => φ i (q 0)) p := fun i =>
    DifferentiableAt.comp (f := fun q : Coord n => q 0) p (hφ i) (differentiableAt_apply 0 p)
  rw [diagTime, christoffel_diagExp he hf, diagGamma]
  simp only [coordPartial_time, ratio, ite_and]
  congr 1
  by_cases h : i = j
  · by_cases hk : k = 0
    · subst hk; simp [h]
    · simp [h, hk]
  · simp [h]

/-- The `00` Ricci component of `diag(e_i exp(2 φ_i(x_0)))`: `∑_{l ≠ 0} (φ₀' φ_l' − φ_l'² − φ_l'')`. -/
theorem ricci_diagTime_zero (he : ∀ i, e i = 1 ∨ e i = -1) (hφ : ∀ i, ContDiffAt ℝ 2 (φ i) (p 0)) :
    ricci (diagTime e φ) 0 0 p = ∑ l ∈ Finset.univ.erase (0 : Fin n),
      (deriv (φ 0) (p 0) * deriv (φ l) (p 0) - deriv (φ l) (p 0) ^ 2 - deriv (deriv (φ l)) (p 0)) := by
  rw [diagTime, ricci_diagExp_self he fun i => contDiffAt_time (hφ i)]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl0 : l ≠ 0 := Finset.ne_of_mem_erase hl
  simp only [coordPartial_coordPartial_time]
  simp only [coordPartial_time, if_neg hl0, if_true]
  ring

/-- The `jj` Ricci component of `diag(e_i exp(2 φ_i(x_0)))` for `j ≠ 0`:
`−e_0 e_j exp(2 φ_j − 2 φ_0) (φ_j'' + φ_j' (∑_m φ_m' − 2 φ_0'))`. -/
theorem ricci_diagTime_self (he : ∀ i, e i = 1 ∨ e i = -1) (hφ : ∀ i, ContDiffAt ℝ 2 (φ i) (p 0)) {j : Fin n}
    (hj : j ≠ 0) :
    ricci (diagTime e φ) j j p = -(e 0 * e j * Real.exp (2 * φ j (p 0) - 2 * φ 0 (p 0)) *
      (deriv (deriv (φ j)) (p 0) +
        deriv (φ j) (p 0) * (∑ m, deriv (φ m) (p 0) - 2 * deriv (φ 0) (p 0)))) := by
  rw [diagTime, ricci_diagExp_self he fun i => contDiffAt_time (hφ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ (0 : Fin n)⟩)]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero ?_)).trans (add_zero _)
  · simp only [coordPartial_coordPartial_time]
    simp only [coordPartial_time, if_neg hj, if_true, ratio]
    ring
  · intro l hl
    have hl0 : l ≠ 0 := Finset.ne_of_mem_erase hl
    simp only [coordPartial_coordPartial_time]
    simp only [coordPartial_time, if_neg hj, if_neg hl0]
    ring

/-- The off-diagonal Ricci components of `diag(e_i exp(2 φ_i(x_0)))` vanish. -/
theorem ricci_diagTime_of_ne (he : ∀ i, e i = 1 ∨ e i = -1) (hφ : ∀ i, ContDiffAt ℝ 2 (φ i) (p 0)) {k j : Fin n}
    (hkj : k ≠ j) : ricci (diagTime e φ) k j p = 0 := by
  rw [diagTime, ricci_diagExp_of_ne he (fun i => contDiffAt_time (hφ i)) hkj]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [coordPartial_coordPartial_time]
  simp only [coordPartial_time]
  by_cases hk : k = 0
  · have hj : j ≠ 0 := fun h => hkj (hk.trans h.symm)
    simp [hj]
  · simp [hk]

/-- The vacuum equations of `diag(e_i exp(2 φ_i(x_0)))` at `p` are ordinary differential equations at `x_0`: the
constraint `∑_{l ≠ 0} (φ₀' φ_l' − φ_l'² − φ_l'') = 0` and `φ_j'' + φ_j' (∑_m φ_m' − 2 φ_0') = 0` for `j ≠ 0`. -/
theorem ricci_diagTime_eq_zero_iff (he : ∀ i, e i = 1 ∨ e i = -1) (hφ : ∀ i, ContDiffAt ℝ 2 (φ i) (p 0)) :
    (∀ k j, ricci (diagTime e φ) k j p = 0) ↔
      ∑ l ∈ Finset.univ.erase (0 : Fin n),
        (deriv (φ 0) (p 0) * deriv (φ l) (p 0) - deriv (φ l) (p 0) ^ 2 - deriv (deriv (φ l)) (p 0)) = 0 ∧
      ∀ j ≠ 0, deriv (deriv (φ j)) (p 0) +
        deriv (φ j) (p 0) * (∑ m, deriv (φ m) (p 0) - 2 * deriv (φ 0) (p 0)) = 0 := by
  constructor
  · refine fun h => ⟨by rw [← ricci_diagTime_zero he hφ]; exact h 0 0, fun j hj => ?_⟩
    have h1 := h j j
    rw [ricci_diagTime_self he hφ hj, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left
      (mul_ne_zero (mul_ne_zero (sign_ne_zero he 0) (sign_ne_zero he j)) (Real.exp_ne_zero _))
  · rintro ⟨h0, h1⟩ k j
    by_cases hkj : k = j
    · subst hkj
      by_cases hk : k = 0
      · subst hk; rw [ricci_diagTime_zero he hφ, h0]
      · rw [ricci_diagTime_self he hφ hk, h1 k hk]; ring
    · exact ricci_diagTime_of_ne he hφ hkj

end Time

end RH.GravityLaw.Calculus
