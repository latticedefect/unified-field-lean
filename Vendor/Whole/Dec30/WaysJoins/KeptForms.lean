import Vendor.Whole.Dec30.WaysJoins.Splitting

/-!
# The forms that Hurwitz's units keep, and what a kept polynomial is on the light cone

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics", "the split is frobius around the circle".

* `IsForm`, `Kept8`: a form in two numbers, kept by `i` and `j`. **`kept_four`**: with `ω` as well there is none of the fourth degree. **`kept_six`**, **`kept_eight`**: one of the sixth, `sixth = a b (a⁴ − b⁴)`, and one of the eighth, `eighth = a⁸ + 14 a⁴b⁴ + b⁸`, each up to a factor. (For the sixth `i` and `j` are enough.)
* `units6`, `Kept`: the maps `K ↦ iK, jK, ωK, Ki, Kj, Kω` of four complex numbers read as a quaternion, and a function that does not change under them. `cone`, `cone_units`: the points of the light cone are products of two spinors, and the units from the left act on the one, from the right on the other.
* **`cone_six`**, **`cone_eight`**: on the cone a kept polynomial of the sixth or the eighth degree is one number times the form in each of the two spinors.
* **`slope_cone`**: if a kept polynomial of the sixth degree is 0 on the cone, so is its first change at every point of the cone, in every direction.

**What it teaches.** The cone splits the four numbers of a wave into two spinors, and the units act on each by itself. So on the cone a kept polynomial is a pair of binary forms that the units keep, and in the low degrees there are few of those: one in the sixth, one in the eighth, none in the fourth. That there is none in the fourth is what holds the first change off the cone at nothing. In higher degrees there are more (at the twelfth `invDim 12 = 2`).

**Triviality check.** The forms are Klein's. The dimensions `0, 1, 1` are `RH.EichlerHurwitz.invDim` at 4, 6, 8; here the forms themselves are found, by hand. `slope_cone` is the one step with work in it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open MvPolynomial Filter Topology
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Forms in two numbers -/

theorem coeffs_zero {N : ℕ} {c : ℕ → ℂ} (h : ∀ t : ℂ, ∑ k ∈ Finset.range N, c k * t ^ k = 0) : ∀ k < N, c k = 0 := by
  have z : (∑ k ∈ Finset.range N, Polynomial.C (c k) * Polynomial.X ^ k : Polynomial ℂ) = 0 := Polynomial.funext fun t => by
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, h t]
  intro k hk
  have := congrArg (fun p => Polynomial.coeff p k) z
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rwa [Finset.sum_ite_eq (Finset.range N) k, if_pos (Finset.mem_range.2 hk)] at this

/-- A form of degree `d` in two numbers, by its coefficients. -/
def IsForm (d : ℕ) (f : ℂ → ℂ → ℂ) : Prop := ∃ c : ℕ → ℂ, ∀ a b, f a b = ∑ k ∈ Finset.range (d + 1), c k * a ^ k * b ^ (d - k)

theorem binary {d : ℕ} {Q : MvPolynomial (Fin 2) ℂ} (hQ : Q.IsHomogeneous d) : IsForm d fun a b => eval ![a, b] Q := by
  refine ⟨fun k => Q.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)), fun a b => ?_⟩
  have deg : ∀ m ∈ Q.support, m 0 + m 1 = d := fun m hm => by
    have := hQ (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
    simpa [Fin.sum_univ_two] using this
  show eval ![a, b] Q = _
  rw [eval_eq', ← Finset.sum_fiberwise_of_maps_to (g := fun m : Fin 2 →₀ ℕ => m 0) (t := Finset.range (d + 1)) (fun m hm => Finset.mem_range.2 (by have := deg m hm; omega))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (d - k) with he
  have e0 : e 0 = k := by simp [he]
  have e1 : e 1 = d - k := by simp [he]
  have only : ∀ m ∈ Q.support.filter (fun m => m 0 = k), m = e := fun m hm => by
    obtain ⟨h, h0⟩ := Finset.mem_filter.1 hm
    have := deg m h
    ext i; fin_cases i
    · simpa [e0] using h0
    · show m 1 = e 1; rw [e1]; omega
  rw [Finset.sum_eq_single e (fun m hm ne => absurd (only m hm) ne) (fun h => ?_)]
  · rw [Fin.prod_univ_two, e0, e1]
    show Q.coeff e * (a ^ k * b ^ (d - k)) = Q.coeff e * a ^ k * b ^ (d - k)
    rw [mul_assoc]
  · have : Q.coeff e = 0 := by
      by_contra ne; exact h (Finset.mem_filter.2 ⟨mem_support_iff.2 ne, e0⟩)
    rw [this, zero_mul]

theorem eval_aeval {n : ℕ} (g : Fin 4 → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (P : MvPolynomial (Fin 4) ℂ) : eval x (aeval g P) = eval (fun i => eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

/-- A homogeneous polynomial on a plane is a form in the two numbers of the plane. -/
theorem plane_form {d : ℕ} {P : MvPolynomial (Fin 4) ℂ} (hP : P.IsHomogeneous d) (X Y : Fin 4 → ℂ) : IsForm d fun a b => eval (fun i => a * X i + b * Y i) P := by
  have h : (aeval (fun i => C (X i) * MvPolynomial.X 0 + C (Y i) * MvPolynomial.X 1 : Fin 4 → MvPolynomial (Fin 2) ℂ) P).IsHomogeneous (1 * d) :=
    hP.aeval _ fun i => ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))
  rw [one_mul] at h
  obtain ⟨c, hc⟩ := binary h
  refine ⟨c, fun a b => (?_ : _ = _).trans (hc a b)⟩
  show eval _ P = eval _ (aeval _ P)
  rw [eval_aeval]; congr 2; funext i; simp [mul_comm]

/-! ## 2. Kept by `i`, `j` and `ω` -/

/-- A form kept by `i` and by `j`. -/
structure Kept8 (f : ℂ → ℂ → ℂ) : Prop where
  hi : ∀ a b, f (Complex.I * a) (-Complex.I * b) = f a b
  hj : ∀ a b, f b (-a) = f a b

/-- **None of the fourth degree.** -/
theorem kept_four {f : ℂ → ℂ → ℂ} (hf : IsForm 4 f) (h : Kept8 f) (e1 : f 1 1 = -4 * f 1 0) (e2 : f 1 Complex.I = -4 * f 1 0) (a b : ℂ) : f a b = 0 := by
  obtain ⟨c, hc⟩ := hf
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi := h.hi; have hj := h.hj
  generalize Complex.I = J at hi I2 e2
  have o := coeffs_zero (N := 5) (c := fun k => c k * ((-1) ^ k - 1)) fun t => by
    have := hi t 1; rw [hc, hc] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this ⊢; norm_num at this ⊢
    linear_combination this - (c 0 - c 1 * t + c 2 * t ^ 2 - c 3 * t ^ 3 + c 4 * t ^ 4) * (J ^ 2 - 1) * I2
  have c1 : c 1 = 0 := by have := o 1 (by norm_num); norm_num at this; exact this
  have c3 : c 3 = 0 := by have := o 3 (by norm_num); norm_num at this; exact this
  have s := coeffs_zero (N := 5) (c := fun k => c (4 - k) - c k) fun t => by
    have := hj t 1; rw [hc, hc] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c1, c3] at this ⊢; norm_num [c1, c3] at this ⊢
    linear_combination this
  have c04 : c 4 = c 0 := by have := s 0 (by norm_num); norm_num at this; linear_combination this
  rw [hc, hc] at e1 e2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c1, c3, c04] at e1 e2; norm_num at e1 e2
  have I4 : J ^ 4 = 1 := by linear_combination (J ^ 2 - 1) * I2
  simp only [I4, I2] at e2
  have c0 : c 0 = 0 := by linear_combination (e1 + e2) / 12
  have c2 : c 2 = 0 := by linear_combination e1 - 6 * c0
  rw [hc]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, c1, c3, c04, c0, c2]; ring

/-- The form of the sixth degree. -/
def sixth (a b : ℂ) : ℂ := a * b * (a ^ 4 - b ^ 4)

/-- **One of the sixth**, up to a factor. -/
theorem kept_six {f : ℂ → ℂ → ℂ} (hf : IsForm 6 f) (h : Kept8 f) (a b : ℂ) : f a b = f 2 1 / 30 * sixth a b := by
  obtain ⟨c, hc⟩ := hf
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi := h.hi; have hj := h.hj
  generalize Complex.I = J at hi I2
  have o := coeffs_zero (N := 7) (c := fun k => c k * (-(-1) ^ k - 1)) fun t => by
    have := hi t 1; rw [hc, hc] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this ⊢; norm_num at this ⊢
    linear_combination this - (c 0 - c 1 * t + c 2 * t ^ 2 - c 3 * t ^ 3 + c 4 * t ^ 4 - c 5 * t ^ 5 + c 6 * t ^ 6) * (J ^ 4 - J ^ 2 + 1) * I2
  have c0 : c 0 = 0 := by have := o 0 (by norm_num); norm_num at this; exact this
  have c2 : c 2 = 0 := by have := o 2 (by norm_num); norm_num at this; exact this
  have c4 : c 4 = 0 := by have := o 4 (by norm_num); norm_num at this; exact this
  have c6 : c 6 = 0 := by have := o 6 (by norm_num); norm_num at this; exact this
  have s := coeffs_zero (N := 7) (c := fun k => -c (6 - k) - c k) fun t => by
    have := hj t 1; rw [hc, hc] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c2, c4, c6] at this ⊢; norm_num [c0, c2, c4, c6] at this ⊢
    linear_combination this
  have c15 : c 1 = -c 5 := by have := s 1 (by norm_num); norm_num at this; linear_combination -this
  have c3 : c 3 = 0 := by have := s 3 (by norm_num); norm_num at this; linear_combination -this / 2
  rw [hc, hc, sixth]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c15, c2, c3, c4, c6]; norm_num; ring

/-- **One of the eighth**, up to a factor: `a⁸ + 14 a⁴b⁴ + b⁸`. -/
theorem kept_eight {f : ℂ → ℂ → ℂ} (hf : IsForm 8 f) (h : Kept8 f) (e1 : f 1 1 = 16 * f 1 0) (e2 : f 1 Complex.I = 16 * f 1 0) (a b : ℂ) : f a b = f 1 0 * eighth a b := by
  obtain ⟨c, hc⟩ := hf
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi := h.hi; have hj := h.hj
  generalize Complex.I = J at hi I2 e2
  have o := coeffs_zero (N := 9) (c := fun k => c k * ((-1) ^ k - 1)) fun t => by
    have := hi t 1; rw [hc, hc] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this ⊢; norm_num at this ⊢
    linear_combination this - (c 0 - c 1 * t + c 2 * t ^ 2 - c 3 * t ^ 3 + c 4 * t ^ 4 - c 5 * t ^ 5 + c 6 * t ^ 6 - c 7 * t ^ 7 + c 8 * t ^ 8) * (J ^ 4 + 1) * (J ^ 2 - 1) * I2
  have c1 : c 1 = 0 := by have := o 1 (by norm_num); norm_num at this; exact this
  have c3 : c 3 = 0 := by have := o 3 (by norm_num); norm_num at this; exact this
  have c5 : c 5 = 0 := by have := o 5 (by norm_num); norm_num at this; exact this
  have c7 : c 7 = 0 := by have := o 7 (by norm_num); norm_num at this; exact this
  have s := coeffs_zero (N := 9) (c := fun k => c (8 - k) - c k) fun t => by
    have := hj t 1; rw [hc, hc] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c1, c3, c5, c7] at this ⊢; norm_num [c1, c3, c5, c7] at this ⊢
    linear_combination this
  have c08 : c 0 = c 8 := by have := s 0 (by norm_num); norm_num at this; linear_combination -this
  have c26 : c 2 = c 6 := by have := s 2 (by norm_num); norm_num at this; linear_combination -this
  rw [hc, hc] at e1 e2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c1, c3, c5, c7, c08, c26] at e1 e2; norm_num at e1 e2
  have I4 : J ^ 4 = 1 := by linear_combination (J ^ 2 - 1) * I2
  have I6 : J ^ 6 = -1 := by linear_combination (J ^ 4 - J ^ 2 + 1) * I2
  have I8 : J ^ 8 = 1 := by linear_combination (J ^ 4 + 1) * I4
  simp only [I4, I6, I8, I2] at e2
  have c6 : c 6 = 0 := by linear_combination (e1 - e2) / 4
  have c4 : c 4 = 14 * c 8 := by linear_combination e1 - 2 * c6
  rw [hc, hc, eighth]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, c08, c1, c26, c3, c4, c5, c6, c7]; norm_num; ring

/-! ## 3. Four numbers, and the units on them from both sides -/

def leftI (K : Fin 4 → ℂ) : Fin 4 → ℂ := ![-K 1, K 0, -K 3, K 2]
def leftJ (K : Fin 4 → ℂ) : Fin 4 → ℂ := ![-K 2, K 3, K 0, -K 1]
def leftW (K : Fin 4 → ℂ) : Fin 4 → ℂ := ![(K 0 - K 1 - K 2 - K 3) / 2, (K 0 + K 1 - K 2 + K 3) / 2, (K 0 + K 1 + K 2 - K 3) / 2, (K 0 - K 1 + K 2 + K 3) / 2]
def rightI (K : Fin 4 → ℂ) : Fin 4 → ℂ := ![-K 1, K 0, K 3, -K 2]
def rightJ (K : Fin 4 → ℂ) : Fin 4 → ℂ := ![-K 2, -K 3, K 0, K 1]
def rightW (K : Fin 4 → ℂ) : Fin 4 → ℂ := ![(K 0 - K 1 - K 2 - K 3) / 2, (K 0 + K 1 + K 2 - K 3) / 2, (K 0 - K 1 + K 2 + K 3) / 2, (K 0 + K 1 - K 2 + K 3) / 2]

/-- The six maps `K ↦ iK, jK, ωK, Ki, Kj, Kω` with `ω = (1 + i + j + k)/2`. They make the 24 units from the left and from the right. -/
def units6 : List ((Fin 4 → ℂ) → Fin 4 → ℂ) := [leftI, leftJ, leftW, rightI, rightJ, rightW]

/-- **Kept by Hurwitz's units from both sides.** -/
def Kept (P : (Fin 4 → ℂ) → ℂ) : Prop := ∀ g ∈ units6, ∀ K, P (g K) = P K

theorem units_line {g : (Fin 4 → ℂ) → Fin 4 → ℂ} (hg : g ∈ units6) (K v : Fin 4 → ℂ) (t : ℂ) : g (K + t • v) = g K + t • g v := by
  simp only [units6, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> funext i <;> fin_cases i <;> simp [leftI, leftJ, leftW, rightI, rightJ, rightW] <;> ring

/-- **The light cone.** The product of two spinors, `(a, b)` and `(c, d)`, is a point with `K₀² + K₁² + K₂² + K₃² = 0` (`cone_null`). That every such point is one is shown for the real directions of light (`light_cone`, `spinor_of`). The units from the left act on `(a, b)`, those from the right on `(c, d)` (`cone_units`). -/
def cone (a b c d : ℂ) : Fin 4 → ℂ := ![(a * c + b * d) / 2, -Complex.I * (a * c - b * d) / 2, (a * d - b * c) / 2, -Complex.I * (a * d + b * c) / 2]

theorem cone_null (a b c d : ℂ) : ∑ i, cone a b c d i ^ 2 = 0 := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [Fin.sum_univ_four]; simp only [cone, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((a * c - b * d) ^ 2 + (a * d + b * c) ^ 2) / 4 * I2

theorem cone_units (a b c d : ℂ) : leftI (cone a b c d) = cone (Complex.I * a) (-Complex.I * b) c d ∧ leftJ (cone a b c d) = cone b (-a) c d ∧ leftW (cone a b c d) = cone ((1 + Complex.I) / 2 * (a + b)) ((1 - Complex.I) / 2 * (b - a)) c d ∧
    rightI (cone a b c d) = cone a b (Complex.I * c) (-Complex.I * d) ∧ rightJ (cone a b c d) = cone a b (-d) c ∧ rightW (cone a b c d) = cone a b ((1 + Complex.I) / 2 * (c + Complex.I * d)) ((1 + Complex.I) / 2 * (c - Complex.I * d)) := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp only [leftI, leftJ, leftW, rightI, rightJ, rightW, cone, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first
      | ring1
      | (ring_nf; simp only [I2, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, I2]; ring1]; ring1)

/-! ## 4. A polynomial that the units keep, on the light cone and beside it -/

theorem poly_line (P : MvPolynomial (Fin 4) ℂ) (K v : Fin 4 → ℂ) : ∃ R : ℂ → ℂ, Continuous R ∧ ∀ e : ℂ, eval (K + e • v) P = eval K P + e * ∑ i, v i * eval K (pderiv i P) + e ^ 2 * R e := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ => 0, continuous_const, fun e => by simp⟩
  | add p q hp hq =>
    obtain ⟨R, cR, hR⟩ := hp; obtain ⟨T, cT, hT⟩ := hq
    refine ⟨fun e => R e + T e, cR.add cT, fun e => ?_⟩
    simp only [map_add, hR, hT, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p j hp =>
    obtain ⟨R, cR, hR⟩ := hp
    refine ⟨fun e => R e * (K j + e * v j) + (∑ i, v i * eval K (pderiv i p)) * v j, by fun_prop, fun e => ?_⟩
    have s : ∑ i, v i * eval K (pderiv i (p * MvPolynomial.X j)) = (∑ i, v i * eval K (pderiv i p)) * K j + eval K p * v j := by
      have : ∀ i, v i * eval K (pderiv i (p * MvPolynomial.X j)) = v i * eval K (pderiv i p) * K j + if j = i then eval K p * v i else 0 := fun i => by
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, eval_X, pderiv_X, Pi.single_apply]
        split_ifs with h
        · simp only [map_one, h]; ring
        · simp only [map_zero]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq Finset.univ j, if_pos (Finset.mem_univ j)]
    simp only [map_mul, eval_X, hR, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The first change of a polynomial at `K` in the direction `v`. -/
def slope (P : MvPolynomial (Fin 4) ℂ) (K v : Fin 4 → ℂ) : ℂ := ∑ i, v i * eval K (pderiv i P)

theorem slope_unique {A B : ℂ} {R T : ℂ → ℂ} (cR : Continuous R) (cT : Continuous T) (h : ∀ e : ℂ, e * A + e ^ 2 * R e = e * B + e ^ 2 * T e) : A = B := by
  have a : Tendsto (fun e : ℂ => A + e * R e) (𝓝[≠] 0) (𝓝 A) := by
    have : Continuous fun e : ℂ => A + e * R e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have b : Tendsto (fun e : ℂ => B + e * T e) (𝓝[≠] 0) (𝓝 B) := by
    have : Continuous fun e : ℂ => B + e * T e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (a.congr' ?_) b
  filter_upwards [self_mem_nhdsWithin] with e he
  have he : e ≠ 0 := he
  have := h e; apply mul_left_cancel₀ he; linear_combination this

theorem slope_kept {P : MvPolynomial (Fin 4) ℂ} (hP : Kept fun K => eval K P) {g : (Fin 4 → ℂ) → Fin 4 → ℂ} (hg : g ∈ units6) (K v : Fin 4 → ℂ) : slope P (g K) (g v) = slope P K v := by
  obtain ⟨R, cR, hR⟩ := poly_line P (g K) (g v)
  obtain ⟨T, cT, hT⟩ := poly_line P K v
  refine slope_unique cR cT fun e => ?_
  have a := hR e; have b := hT e
  have c := hP g hg (K + e • v); have d := hP g hg K
  simp only [units_line hg] at c d
  rw [c, b, d] at a; simp only [slope]; linear_combination -a

theorem slope_zero {P : MvPolynomial (Fin 4) ℂ} {K v : Fin 4 → ℂ} (h : ∀ e : ℂ, eval (K + e • v) P = 0) : slope P K v = 0 := by
  obtain ⟨R, cR, hR⟩ := poly_line P K v
  refine slope_unique cR (T := fun _ => 0) continuous_const fun e => ?_
  have a := hR e; have b := h 0
  rw [zero_smul, add_zero] at b
  rw [h e, b] at a; simp only [slope]; linear_combination -a

theorem slope_add (P : MvPolynomial (Fin 4) ℂ) (K v w : Fin 4 → ℂ) (a b : ℂ) : slope P K (fun i => a * v i + b * w i) = a * slope P K v + b * slope P K w := by
  simp only [slope, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem cone_left (a b c d : ℂ) : cone a b c d = fun i => a * cone 1 0 c d i + b * cone 0 1 c d i := by
  funext i; fin_cases i <;> simp [cone] <;> ring

theorem cone_right (a b c d : ℂ) : cone a b c d = fun i => c * cone a b 1 0 i + d * cone a b 0 1 i := by
  funext i; fin_cases i <;> simp [cone] <;> ring

theorem cone_shift (a b c d c' d' e : ℂ) : cone a b c d + e • cone a b c' d' = cone a b (c + e * c') (d + e * d') := by
  funext i; fin_cases i <;> simp [cone] <;> ring

/-- Every four numbers are the sum of two points of the cone. -/
theorem cone_two (v : Fin 4 → ℂ) : v = fun i => 1 * cone 1 0 (v 0 + v 1 * Complex.I) (v 2 + v 3 * Complex.I) i + 1 * cone 0 1 (-v 2 + v 3 * Complex.I) (v 0 - v 1 * Complex.I) i := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  funext i; fin_cases i <;> simp only [cone, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · ring
  · linear_combination v 1 * I2
  · ring
  · linear_combination v 3 * I2

/-- **Nothing at the first step off the cone.** Let a polynomial of the sixth degree be kept by the units, and be 0 on the light cone. (The proof uses the units from the left only.) Then its first change is 0 as well at every point of the cone, in every direction: it would be made of a form of the fourth degree, and the units keep none. -/
theorem slope_cone {P : MvPolynomial (Fin 4) ℂ} (hd : P.IsHomogeneous 6) (hP : Kept fun K => eval K P) (z : ∀ a b c d, eval (cone a b c d) P = 0) (a b c d : ℂ) (v : Fin 4 → ℂ) : slope P (cone a b c d) v = 0 := by
  -- it is enough to go along points of the cone
  suffices s : ∀ a b u w c' d', slope P (cone a b c d) (cone u w c' d') = 0 by
    rw [cone_two v, slope_add, s, s]; ring
  clear v a b
  intro a b u w c' d'
  have form : ∀ v : Fin 4 → ℂ, IsForm 5 fun a b => slope P (cone a b c d) v := fun v => by
    have h : (∑ i, C (v i) * pderiv i P : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 := IsHomogeneous.sum _ _ _ fun i _ => by
      have := (isHomogeneous_C (Fin 4) (v i)).mul (hd.pderiv (i := i)); simpa using this
    obtain ⟨k, hk⟩ := plane_form h (cone 1 0 c d) (cone 0 1 c d)
    refine ⟨k, fun a b => (?_ : _ = _).trans (hk a b)⟩
    show slope P (cone a b c d) v = eval (fun i => a * cone 1 0 c d i + b * cone 0 1 c d i) (∑ i, C (v i) * pderiv i P)
    rw [← cone_left, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]
  obtain ⟨p, hp⟩ := form (cone 1 0 c' d')
  obtain ⟨q, hq⟩ := form (cone 0 1 c' d')
  have lin : ∀ a b u w, slope P (cone a b c d) (cone u w c' d') = u * slope P (cone a b c d) (cone 1 0 c' d') + w * slope P (cone a b c d) (cone 0 1 c' d') := fun a b u w => by
    rw [cone_left u w, slope_add]
  have along : ∀ a b, a * slope P (cone a b c d) (cone 1 0 c' d') + b * slope P (cone a b c d) (cone 0 1 c' d') = 0 := fun a b => by
    rw [← lin]; exact slope_zero fun e => by rw [cone_shift]; exact z _ _ _ _
  have k := coeffs_zero (N := 7) (c := fun k => (if k = 0 then 0 else p (k - 1)) + if k = 6 then 0 else q k) fun t => by
    have := along t 1; have e1 := hp t 1; have e2 := hq t 1
    simp only at e1 e2
    rw [e1, e2] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this ⊢; norm_num at this ⊢; linear_combination this
  have p5 : p 5 = 0 := by have := k 6 (by norm_num); norm_num at this; exact this
  have q0 : q 0 = 0 := by have := k 0 (by norm_num); norm_num at this; exact this
  have q1 : q 1 = -p 0 := by have := k 1 (by norm_num); norm_num at this; linear_combination this
  have q2 : q 2 = -p 1 := by have := k 2 (by norm_num); norm_num at this; linear_combination this
  have q3 : q 3 = -p 2 := by have := k 3 (by norm_num); norm_num at this; linear_combination this
  have q4 : q 4 = -p 3 := by have := k 4 (by norm_num); norm_num at this; linear_combination this
  have q5 : q 5 = -p 4 := by have := k 5 (by norm_num); norm_num at this; linear_combination this
  -- the form of the fourth degree
  let r : ℂ → ℂ → ℂ := fun a b => ∑ k ∈ Finset.range 5, p k * a ^ k * b ^ (4 - k)
  have key : ∀ a b u w, slope P (cone a b c d) (cone u w c' d') = (u * b - w * a) * r a b := fun a b u w => by
    have e1 := hp a b; have e2 := hq a b
    simp only at e1 e2
    rw [lin, e1, e2]; simp only [r, Finset.sum_range_succ, Finset.sum_range_zero, p5, q0, q1, q2, q3, q4, q5]; norm_num; ring
  have hom : ∀ s a b, r (s * a) (s * b) = s ^ 4 * r a b := fun s a b => by simp only [r, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  have get : ∀ g ∈ units6, ∀ T : ℂ → ℂ → ℂ × ℂ, (∀ a b c d, g (cone a b c d) = cone (T a b).1 (T a b).2 c d) → (∀ a b u w, (T u w).1 * (T a b).2 - (T u w).2 * (T a b).1 = u * b - w * a) → ∀ a b, (a ≠ 0 ∨ b ≠ 0) → r (T a b).1 (T a b).2 = r a b := fun g hg T hT det a b ne => by
    have s := fun u w => slope_kept hP hg (cone a b c d) (cone u w c' d')
    simp only [hT, key, det] at s
    rcases ne with ne | ne
    · have := s 0 1; exact mul_left_cancel₀ ne (by linear_combination -this)
    · have := s 1 0; exact mul_left_cancel₀ ne (by linear_combination this)
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have gi := get leftI (by simp [units6]) (fun a b => (Complex.I * a, -Complex.I * b)) (fun a b c d => (cone_units a b c d).1) (fun a b u w => by linear_combination (w * a - u * b) * I2)
  have gj := get leftJ (by simp [units6]) (fun a b => (b, -a)) (fun a b c d => (cone_units a b c d).2.1) (fun a b u w => by ring)
  have gw := get leftW (by simp [units6]) (fun a b => ((1 + Complex.I) / 2 * (a + b), (1 - Complex.I) / 2 * (b - a))) (fun a b c d => (cone_units a b c d).2.2.1) (fun a b u w => by linear_combination (w * a - u * b) / 2 * I2)
  have r0 : r a b = 0 := by
    refine kept_four ⟨p, fun _ _ => rfl⟩ ⟨fun a b => ?_, fun a b => ?_⟩ ?_ ?_ a b
    · by_cases ne : a ≠ 0 ∨ b ≠ 0
      · exact gi a b ne
      · push Not at ne; rw [ne.1, ne.2]; simp
    · by_cases ne : a ≠ 0 ∨ b ≠ 0
      · exact gj a b ne
      · push Not at ne; rw [ne.1, ne.2]; simp
    · have := gw 1 1 (Or.inl one_ne_zero)
      simp only [r, Finset.sum_range_succ, Finset.sum_range_zero] at this ⊢; norm_num at this ⊢
      have J : (1 + Complex.I) ^ 4 = -4 := by linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) * I2
      linear_combination -this + p 4 * J
    · have := gw 1 0 (Or.inl one_ne_zero)
      simp only at this
      rw [show (1 - Complex.I) / 2 * (0 - 1) = (1 + Complex.I) / 2 * Complex.I by linear_combination (-1 / 2 : ℂ) * I2, show (1 + Complex.I) / 2 * (1 + 0) = (1 + Complex.I) / 2 * 1 by ring, hom,
        show ((1 + Complex.I) / 2) ^ 4 = -1 / 4 by linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) / 16 * I2] at this
      linear_combination -4 * this
  rw [key, r0, mul_zero]

/-! ## 5. On the cone itself -/

/-- What a kept polynomial is on the cone, as a function of the first spinor. -/
theorem kept_left {P : MvPolynomial (Fin 4) ℂ} (hP : Kept fun K => eval K P) (c d : ℂ) : Kept8 fun a b => eval (cone a b c d) P :=
  ⟨fun a b => by show eval _ P = eval _ P; rw [← (cone_units a b c d).1]; exact hP leftI (by simp [units6]) _, fun a b => by show eval _ P = eval _ P; rw [← (cone_units a b c d).2.1]; exact hP leftJ (by simp [units6]) _⟩

theorem kept_right {P : MvPolynomial (Fin 4) ℂ} (hP : Kept fun K => eval K P) (a b : ℂ) : Kept8 fun c d => eval (cone a b c d) P := by
  refine ⟨fun c d => ?_, fun c d => ?_⟩
  · show eval _ P = eval _ P; rw [← (cone_units a b c d).2.2.2.1]; exact hP rightI (by simp [units6]) _
  · show eval (cone a b d (-c)) P = eval (cone a b c d) P
    have := hP rightJ (by simp [units6]) (cone a b d (-c))
    simp only [(cone_units a b d (-c)).2.2.2.2.1, neg_neg] at this; exact this.symm

theorem eval_times {n : ℕ} {P : MvPolynomial (Fin 4) ℂ} (hd : P.IsHomogeneous n) (s : ℂ) (K : Fin 4 → ℂ) : eval (fun i => s * K i) P = s ^ n * eval K P := by
  obtain ⟨c, hc⟩ := plane_form hd K 0
  have h : ∀ a : ℂ, eval (fun i => a * K i) P = c n * a ^ n := fun a => by
    have := hc a 0
    simp only [Pi.zero_apply, mul_zero, add_zero] at this
    rw [this, Finset.sum_eq_single n (fun k hk ne => ?_) (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h)]
    · simp
    · have := Finset.mem_range.1 hk; rw [zero_pow (by omega), mul_zero]
  have o := h 1; simp only [one_mul, one_pow, mul_one] at o
  rw [h, ← o]; ring

theorem cone_scale {n : ℕ} {P : MvPolynomial (Fin 4) ℂ} (hd : P.IsHomogeneous n) (s a b c d : ℂ) : eval (cone (s * a) (s * b) c d) P = s ^ n * eval (cone a b c d) P ∧ eval (cone a b (s * c) (s * d)) P = s ^ n * eval (cone a b c d) P := by
  have h := fun K => eval_times hd s K
  constructor
  · rw [← h]; congr 1; congr 1; funext i; fin_cases i <;> simp [cone] <;> ring
  · rw [← h]; congr 1; congr 1; funext i; fin_cases i <;> simp [cone] <;> ring

/-- **A kept polynomial of the sixth degree on the light cone** is one number times the sixth form in each of the two spinors. -/
theorem cone_six {P : MvPolynomial (Fin 4) ℂ} (hd : P.IsHomogeneous 6) (hP : Kept fun K => eval K P) : ∃ m : ℂ, ∀ a b c d, eval (cone a b c d) P = m * (sixth a b * sixth c d) := by
  refine ⟨eval (cone 2 1 2 1) P / 900, fun a b c d => ?_⟩
  have f1 : ∀ c d, IsForm 6 fun a b => eval (cone a b c d) P := fun c d => by
    obtain ⟨k, hk⟩ := plane_form hd (cone 1 0 c d) (cone 0 1 c d); exact ⟨k, fun a b => by rw [← hk a b]; show eval _ P = eval _ P; rw [cone_left a b]⟩
  have f2 : ∀ a b, IsForm 6 fun c d => eval (cone a b c d) P := fun a b => by
    obtain ⟨k, hk⟩ := plane_form hd (cone a b 1 0) (cone a b 0 1); exact ⟨k, fun c d => by rw [← hk c d]; show eval _ P = eval _ P; rw [cone_right a b c d]⟩
  have a1 := kept_six (f1 c d) (kept_left hP c d) a b
  have a2 := kept_six (f2 2 1) (kept_right hP 2 1) c d
  rw [a1, a2]; ring

/-- **A kept polynomial of the eighth degree on the light cone** is one number times `a⁸ + 14 a⁴b⁴ + b⁸` in each of the two spinors. -/
theorem cone_eight {P : MvPolynomial (Fin 4) ℂ} (hd : P.IsHomogeneous 8) (hP : Kept fun K => eval K P) : ∃ m : ℂ, ∀ a b c d, eval (cone a b c d) P = m * (eighth a b * eighth c d) := by
  refine ⟨eval (cone 1 0 1 0) P, fun a b c d => ?_⟩
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have J : (1 + Complex.I) ^ 8 = 16 := by linear_combination ((1 + Complex.I) ^ 4 - 4) * (Complex.I ^ 2 + 4 * Complex.I + 5) * I2
  have J' : ((1 + Complex.I) / 2) ^ 8 = 1 / 16 := by linear_combination J / 256
  have f1 : ∀ c d, IsForm 8 fun a b => eval (cone a b c d) P := fun c d => by
    obtain ⟨k, hk⟩ := plane_form hd (cone 1 0 c d) (cone 0 1 c d); exact ⟨k, fun a b => by rw [← hk a b]; show eval _ P = eval _ P; rw [cone_left a b]⟩
  have f2 : ∀ a b, IsForm 8 fun c d => eval (cone a b c d) P := fun a b => by
    obtain ⟨k, hk⟩ := plane_form hd (cone a b 1 0) (cone a b 0 1); exact ⟨k, fun c d => by rw [← hk c d]; show eval _ P = eval _ P; rw [cone_right a b c d]⟩
  have L : ∀ a b c d, eval (cone ((1 + Complex.I) / 2 * (a + b)) ((1 - Complex.I) / 2 * (b - a)) c d) P = eval (cone a b c d) P := fun a b c d => by
    rw [← (cone_units a b c d).2.2.1]; exact hP leftW (by simp [units6]) _
  have R : ∀ a b c d, eval (cone a b ((1 + Complex.I) / 2 * (c + Complex.I * d)) ((1 + Complex.I) / 2 * (c - Complex.I * d))) P = eval (cone a b c d) P := fun a b c d => by
    rw [← (cone_units a b c d).2.2.2.2.2]; exact hP rightW (by simp [units6]) _
  have l1 : ∀ c d, eval (cone 1 1 c d) P = 16 * eval (cone 1 0 c d) P := fun c d => by
    rw [← L 1 1 c d, show (1 + Complex.I) / 2 * (1 + 1) = (1 + Complex.I) * 1 by ring, show (1 - Complex.I) / 2 * (1 - 1) = (1 + Complex.I) * 0 by ring, (cone_scale hd _ _ _ _ _).1, J]
  have l2 : ∀ c d, eval (cone 1 Complex.I c d) P = 16 * eval (cone 1 0 c d) P := fun c d => by
    rw [← L 1 0 c d, show (1 + Complex.I) / 2 * (1 + 0) = (1 + Complex.I) / 2 * 1 by ring, show (1 - Complex.I) / 2 * (0 - 1) = (1 + Complex.I) / 2 * Complex.I by linear_combination (-1 / 2 : ℂ) * I2, (cone_scale hd _ _ _ _ _).1, J']; ring
  have r1 : eval (cone 1 0 1 1) P = 16 * eval (cone 1 0 1 0) P := by
    rw [← R 1 0 1 0, show (1 + Complex.I) / 2 * (1 + Complex.I * 0) = (1 + Complex.I) / 2 * 1 by ring, show (1 + Complex.I) / 2 * (1 - Complex.I * 0) = (1 + Complex.I) / 2 * 1 by ring, (cone_scale hd _ _ _ _ _).2, J']; ring
  have r2 : eval (cone 1 0 1 Complex.I) P = 16 * eval (cone 1 0 1 0) P := by
    have h := kept_right hP 1 0
    have a1 := h.hi 1 Complex.I
    have a2 := h.hj Complex.I 1
    rw [← a1, show -Complex.I * Complex.I = 1 by linear_combination -I2, mul_one, ← a2, ← R 1 0 1 (-Complex.I), show (1 + Complex.I) / 2 * (1 + Complex.I * -Complex.I) = (1 + Complex.I) * 1 by linear_combination -(1 + Complex.I) / 2 * I2,
      show (1 + Complex.I) / 2 * (1 - Complex.I * -Complex.I) = (1 + Complex.I) * 0 by linear_combination (1 + Complex.I) / 2 * I2, (cone_scale hd _ _ _ _ _).2, J]
  have a1 := kept_eight (f1 c d) (kept_left hP c d) (l1 c d) (l2 c d) a b
  have a2 := kept_eight (f2 1 0) (kept_right hP 1 0) r1 r2 c d
  rw [a1, a2]; ring

end RH.WaysJoins
