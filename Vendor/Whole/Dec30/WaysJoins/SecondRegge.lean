import Vendor.Whole.Dec30.WaysJoins.SecondOrder

/-!
# Regge's equation to second order

Tom, 2026-12-31: "Prove a long wave loads the lattice by its energy, as light does; position conditions later".

* **`regge_second`**: change the squares of the lengths of the lattice by `t ψ + t² χ`. Regge's equation of the way from `x` to `x + v` is `t (−¼ wayCurv ψ) + t² (−¼ wayCurv χ + reggeTwo ψ ψ) + o(t²)`.
* `reggeTwo`: the second order, in closed form: a sum over the 24 simplices with whole numbers over 36864 (`twoZ`, `term_jet`).
* **`regge_diagonal`**: the equation of a diagonal has no first order. It begins with `reggeTwo`.
* **`second_order_solves`**: the equation of a way holds to second order exactly when `wayCurv ψ = 0` and `wayCurv χ = 4 reggeTwo ψ ψ`. A solution of the first order is the source of the second.

**Where it was.** `Regge.lean` has the first order (`regge_is_wayCurv`).
**What it teaches.** The lattice's field acts on itself, and the source is one quadratic form with whole numbers. The diagonals, which had no part in the first order, get their first condition here: nothing of the second order enters their equation, so it is a condition on the first.
**Triviality check.** Two derivatives in place of one: the inverse of a matrix, a root and an arccosine to second order (`SecondOrder.lean`), and five kinds of triangle and angle.

Second of the seven files of `LongWaveLoad.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix Filter Topology Asymptotics RH.ThesisDirac
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Sums over four vertices -/

/-- A sum over two edges of a simplex. -/
def S4 {R : Type*} [AddCommMonoid R] (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → R) : R := ∑ p, ∑ q, ∑ r, ∑ s, F p q r s

section
variable {R : Type*} [CommRing R]

theorem S4_add (F G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → R) : S4 (fun p q r s => F p q r s + G p q r s) = S4 F + S4 G := by simp only [S4, Finset.sum_add_distrib]

theorem S4_mul (c : R) (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → R) : S4 (fun p q r s => c * F p q r s) = c * S4 F := by simp only [S4, Finset.mul_sum]

theorem S4_prod (f g : Fin 5 → Fin 5 → R) : S4 (fun p q r s => f p q * g r s) = (∑ p, ∑ q, f p q) * ∑ r, ∑ s, g r s := by
  simp only [S4]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
end

/-! ## 2. One term, as whole numbers -/

/-- 32 times the first change of the cosine of an angle. -/
def uZ (m n p q : Fin 5) : ℤ := -4 * (normZ m p * normZ n q) + normZ m n * (normZ m p * normZ m q + normZ n p * normZ n q)

/-- 1024 times the second. -/
def vZ (m n p q r s : Fin 5) : ℤ := -(32 * (normZ m p * normZ q r * normZ s n) - 8 * ((normZ m p * normZ n q) * (normZ m r * normZ m s + normZ n r * normZ n s))
  + normZ m n * (-8 * (normZ m p * normZ q r * normZ s m + normZ n p * normZ q r * normZ s n) - 4 * ((normZ m p * normZ m q) * (normZ n r * normZ n s)) + 3 * ((normZ m p * normZ m q + normZ n p * normZ n q) * (normZ m r * normZ m s + normZ n r * normZ n s))))

/-- The edge from `a` to `b` alone. -/
def oneZ (a b p q : Fin 5) : ℤ := if p = a ∧ q = b then 1 else 0

/-- How the weight of the angle changes with the three sides of the triangle. -/
def sideZ (i j l p q : Fin 5) : ℤ := if flatZ i j = 4 then 72 * (oneZ i l p q + oneZ j l p q - oneZ i j p q) else if flatZ j l = 4 then 72 * (oneZ j l p q - 2 * oneZ i j p q) else if flatZ i l = 4 then 72 * (oneZ i l p q - 2 * oneZ i j p q) else 64 * (oneZ i l p q + oneZ j l p q - 2 * oneZ i j p q)

/-- What two edges of a simplex, from `p` to `q` and from `r` to `s`, give together to one term of Regge's equation, 36864 times. -/
def twoZ (i j l m n p q r s : Fin 5) : ℤ := (if flatZ i j = 4 then 0 else if normZ m n = 0 then 9 else 6) * vZ m n p q r s - 2 * normZ m n * (uZ m n p q * uZ m n r s) + sideZ i j l p q * uZ m n r s

variable {ψ χ : Fin 5 → Fin 5 → ℝ}

theorem sum_rate (ψ : Fin 5 → Fin 5 → ℝ) (m n : Fin 5) : ∑ p, ∑ q, ((normZ m p : ℝ) * normZ n q) * ψ p q = 8 * normRate ψ m n := by
  simp only [normRate, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem sum_pair (ψ : Fin 5 → Fin 5 → ℝ) (m n : Fin 5) : ∑ p, ∑ q, ((normZ m p : ℝ) * normZ m q + normZ n p * normZ n q) * ψ p q = 8 * (normRate ψ m m + normRate ψ n n) := by
  rw [mul_add, ← sum_rate, ← sum_rate, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring

theorem sum_two (ψ : Fin 5 → Fin 5 → ℝ) (m n : Fin 5) : S4 (fun p q r s => ((normZ m p : ℝ) * normZ q r * normZ s n) * (ψ p q * ψ r s)) = 32 * normTwo ψ m n := by
  simp only [S4, normTwo, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

theorem sum_u (ψ : Fin 5 → Fin 5 → ℝ) (m n : Fin 5) : ∑ p, ∑ q, (uZ m n p q : ℝ) * ψ p q = 32 * cosOne ψ m n := by
  have e : ∀ p q, (uZ m n p q : ℝ) * ψ p q = -4 * (((normZ m p : ℝ) * normZ n q) * ψ p q) + normZ m n * (((normZ m p : ℝ) * normZ m q + normZ n p * normZ n q) * ψ p q) := fun p q => by rw [uZ]; push_cast; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rate, sum_pair]; rw [cosOne]; ring

theorem sum_v (ψ : Fin 5 → Fin 5 → ℝ) (m n : Fin 5) : S4 (fun p q r s => (vZ m n p q r s : ℝ) * (ψ p q * ψ r s)) = 1024 * cosTwo ψ m n := by
  have e : (fun p q r s => (vZ m n p q r s : ℝ) * (ψ p q * ψ r s)) = fun p q r s => -32 * (((normZ m p : ℝ) * normZ q r * normZ s n) * (ψ p q * ψ r s))
      + (8 * ((((normZ m p : ℝ) * normZ n q) * ψ p q) * (((normZ m r : ℝ) * normZ m s + normZ n r * normZ n s) * ψ r s))
      + ((8 * normZ m n) * (((normZ m p : ℝ) * normZ q r * normZ s m) * (ψ p q * ψ r s)) + ((8 * normZ m n) * (((normZ n p : ℝ) * normZ q r * normZ s n) * (ψ p q * ψ r s))
      + ((4 * normZ m n) * ((((normZ m p : ℝ) * normZ m q) * ψ p q) * (((normZ n r : ℝ) * normZ n s) * ψ r s))
      + (-3 * normZ m n) * ((((normZ m p : ℝ) * normZ m q + normZ n p * normZ n q) * ψ p q) * (((normZ m r : ℝ) * normZ m s + normZ n r * normZ n s) * ψ r s)))))) := by
    funext p q r s; rw [vZ]; push_cast; ring
  rw [e, S4_add, S4_add, S4_add, S4_add, S4_add, S4_mul, S4_mul, S4_mul, S4_mul, S4_mul, S4_mul, sum_two, sum_two, sum_two, S4_prod, S4_prod, S4_prod, sum_rate, sum_rate, sum_rate, sum_pair, cosTwo]; ring

theorem sum_one (ψ : Fin 5 → Fin 5 → ℝ) (a b : Fin 5) : ∑ p, ∑ q, (oneZ a b p q : ℝ) * ψ p q = ψ a b := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [oneZ]
  · intro q _ h; simp [oneZ, h]
  · simp
  · intro p _ h; exact Finset.sum_eq_zero fun q _ => by simp [oneZ, h]
  · simp

/-- How the weight of the angle changes with the sides, as a number. -/
def side (ψ : Fin 5 → Fin 5 → ℝ) (i j l : Fin 5) : ℝ := if flatZ i j = 4 then 72 * (ψ i l + ψ j l - ψ i j) else if flatZ j l = 4 then 72 * (ψ j l - 2 * ψ i j) else if flatZ i l = 4 then 72 * (ψ i l - 2 * ψ i j) else 64 * (ψ i l + ψ j l - 2 * ψ i j)

theorem sum_side (ψ : Fin 5 → Fin 5 → ℝ) (i j l : Fin 5) : ∑ p, ∑ q, (sideZ i j l p q : ℝ) * ψ p q = side ψ i j l := by
  have three : ∀ x y z w : ℝ, ∑ p, ∑ q, (w * (x * oneZ i l p q + y * oneZ j l p q + z * oneZ i j p q)) * ψ p q = w * (x * ψ i l + y * ψ j l + z * ψ i j) := fun x y z w => by
    rw [← sum_one ψ i l, ← sum_one ψ j l, ← sum_one ψ i j]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [side]
  by_cases a : flatZ i j = 4
  · rw [if_pos a]; have := three 1 1 (-1) 72; rw [show (72 : ℝ) * (1 * ψ i l + 1 * ψ j l + -1 * ψ i j) = 72 * (ψ i l + ψ j l - ψ i j) by ring] at this
    rw [← this]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [sideZ, if_pos a]; push_cast; ring
  · rw [if_neg a]; by_cases b : flatZ j l = 4
    · rw [if_pos b]; have := three 0 1 (-2) 72; rw [show (72 : ℝ) * (0 * ψ i l + 1 * ψ j l + -2 * ψ i j) = 72 * (ψ j l - 2 * ψ i j) by ring] at this
      rw [← this]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [sideZ, if_neg a, if_pos b]; push_cast; ring
    · rw [if_neg b]; by_cases c : flatZ i l = 4
      · rw [if_pos c]; have := three 1 0 (-2) 72; rw [show (72 : ℝ) * (1 * ψ i l + 0 * ψ j l + -2 * ψ i j) = 72 * (ψ i l - 2 * ψ i j) by ring] at this
        rw [← this]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [sideZ, if_neg a, if_neg b, if_pos c]; push_cast; ring
      · rw [if_neg c]; have := three 1 1 (-2) 64; rw [show (64 : ℝ) * (1 * ψ i l + 1 * ψ j l + -2 * ψ i j) = 64 * (ψ i l + ψ j l - 2 * ψ i j) by ring] at this
        rw [← this]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [sideZ, if_neg a, if_neg b, if_neg c]; push_cast; ring

/-- The sum of the whole numbers of one term. -/
theorem sum_twoZ (ψ : Fin 5 → Fin 5 → ℝ) (i j l m n : Fin 5) : S4 (fun p q r s => (twoZ i j l m n p q r s : ℝ) * (ψ p q * ψ r s))
    = (if flatZ i j = 4 then 0 else if normZ m n = 0 then 9 else 6) * (1024 * cosTwo ψ m n) - 2 * normZ m n * (32 * cosOne ψ m n) ^ 2 + side ψ i j l * (32 * cosOne ψ m n) := by
  set w : ℤ := if flatZ i j = 4 then 0 else if normZ m n = 0 then 9 else 6 with hw
  have cw : (if flatZ i j = 4 then 0 else if normZ m n = 0 then 9 else 6 : ℝ) = w := by rw [hw]; push_cast; rfl
  have e : (fun p q r s => (twoZ i j l m n p q r s : ℝ) * (ψ p q * ψ r s)) = fun p q r s => (w : ℝ) * ((vZ m n p q r s : ℝ) * (ψ p q * ψ r s))
      + ((-2 * normZ m n) * (((uZ m n p q : ℝ) * ψ p q) * ((uZ m n r s : ℝ) * ψ r s)) + ((sideZ i j l p q : ℝ) * ψ p q) * ((uZ m n r s : ℝ) * ψ r s)) := by
    funext p q r s; rw [twoZ, ← hw]; push_cast; ring
  rw [e, S4_add, S4_add, S4_mul, S4_mul, sum_v, S4_prod, S4_prod, sum_u, sum_side, cw]; ring

/-! ## 3. The area, and one term to second order -/

/-- How the change of an area with a side changes itself. -/
theorem pull_rate {a b c x y z : ℝ} (h : 0 < 4 * a * b - (a + b - c) ^ 2) {fa fb fc : ℝ → ℝ} (ha : HasDerivAt fa x 0) (hb : HasDerivAt fb y 0) (hc : HasDerivAt fc z 0) (a0 : fa 0 = a) (b0 : fb 0 = b) (c0 : fc 0 = c) :
    HasDerivAt (fun t : ℝ => pull (fa t) (fb t) (fc t)) ((y + z - x) / (4 * √(4 * a * b - (a + b - c) ^ 2)) - (b + c - a) * (2 * x * (b + c - a) + 2 * y * (a + c - b) + 2 * z * (a + b - c)) / (8 * √(4 * a * b - (a + b - c) ^ 2) ^ 3)) 0 := by
  have d : HasDerivAt (fun t : ℝ => 4 * fa t * fb t - (fa t + fb t - fc t) ^ 2) (2 * x * (b + c - a) + 2 * y * (a + c - b) + 2 * z * (a + b - c)) 0 := by
    refine (((ha.const_mul 4).mul hb).fun_sub (((ha.fun_add hb).fun_sub hc).fun_pow 2)).congr_deriv ?_
    rw [a0, b0, c0]; norm_num; ring
  have s := (Real.sqrt_pos.2 h).ne'
  have e0 : 4 * fa 0 * fb 0 - (fa 0 + fb 0 - fc 0) ^ 2 = 4 * a * b - (a + b - c) ^ 2 := by rw [a0, b0, c0]
  have q := (d.sqrt (by rw [e0]; exact h.ne')).const_mul 4
  unfold pull
  refine (((hb.fun_add hc).fun_sub ha).fun_div q (by rw [e0]; positivity)).congr_deriv ?_
  rw [e0, a0, b0, c0]; field_simp; ring

theorem even_term (Z u c d x y z : ℝ) : (2 + 2 - 2) / (4 * √12) * ((c + d) / √(3 / 4) - Z / 2 * u ^ 2 / (2 * √(3 / 4) ^ 3))
    + ((y + z - x) / (4 * √12) - (2 + 2 - 2) * (2 * x * (2 + 2 - 2) + 2 * y * (2 + 2 - 2) + 2 * z * (2 + 2 - 2)) / (8 * √12 ^ 3)) * (u / √(3 / 4))
    = (6 * (1024 * c) - 2 * Z * (32 * u) ^ 2 + 64 * (y + z - 2 * x) * (32 * u)) / 36864 + 2 / 12 * d := by
  have p12 : 0 < √(12 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have p34 : 0 < √(3 / 4 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have r : √(12 : ℝ) * √(3 / 4 : ℝ) = 3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num [show (9 : ℝ) = 3 ^ 2 by norm_num]
  have q : √(12 : ℝ) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have q' : √(3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  generalize √(12 : ℝ) = A at *; generalize √(3 / 4 : ℝ) = B at *
  have e1 : A⁻¹ * B⁻¹ = 1 / 3 := by rw [← mul_inv, r]; norm_num
  have e2 : A⁻¹ ^ 2 = 1 / 12 := by rw [inv_pow, q]; norm_num
  have e3 : B⁻¹ ^ 2 = 4 / 3 := by rw [inv_pow, q']; norm_num
  have e4 : A⁻¹ ^ 3 * B⁻¹ = 1 / 36 := by linear_combination A⁻¹ ^ 2 * e1 + 1 / 3 * e2
  have e5 : A⁻¹ * B⁻¹ ^ 3 = 4 / 9 := by linear_combination B⁻¹ ^ 2 * e1 + 1 / 3 * e3
  linear_combination ((c + d) / 2 + (y + z - x) * u / 4) * e1 - (x + y + z) * u * e4 - Z * u ^ 2 / 8 * e5

/-- One term of Regge's equation: a triangle with the link, and an angle at it. -/
def term (ψ χ : Fin 5 → Fin 5 → ℝ) (i j l m n : Fin 5) (t : ℝ) : ℝ := pull (path ψ χ t i j) (path ψ χ t i l) (path ψ χ t j l) * (dihedral flatS m n - dihedral (path ψ χ t) m n)

/-- **One term of Regge's equation to second order.** -/
theorem term_jet (h0 : ∀ i, ψ i i = 0) (hs : ∀ i j, ψ i j = ψ j i) (k0 : ∀ i, χ i i = 0) (ks : ∀ i j, χ i j = χ j i) {i j l m n : Fin 5} (h : five i j l m n) :
    Jet (term ψ χ i j l m n) 0 ((weightZ i j m n : ℝ) / 12 * cosOne ψ m n) (S4 (fun p q r s => (twoZ i j l m n p q r s : ℝ) * (ψ p q * ψ r s)) / 36864 + (weightZ i j m n : ℝ) / 12 * cosOne χ m n) := by
  obtain ⟨pos, ⟨m2, n2⟩, c1, w⟩ := weight_eq i j l m n h
  have pd : ∀ a b, HasDerivAt (fun t => path ψ χ t a b) (ψ a b) 0 := fun a b => by
    have q : HasDerivAt (fun t : ℝ => ψ a b + t * χ a b) (χ a b) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (χ a b)).const_add (ψ a b)
    exact (((hasDerivAt_id (0 : ℝ)).fun_mul q).const_add (flatS a b)).congr_deriv (by simp)
  have pz : ∀ a b, path ψ χ 0 a b = flatS a b := fun a b => by rw [path_zero]
  have P := pull_rate pos (pd i j) (pd i l) (pd j l) (pz i j) (pz i l) (pz j l)
  have J := Jet.mul_first P (angle_jet h0 hs k0 ks m2 n2 c1)
  have fl : ∀ {a b k}, flatZ a b = k → flatS a b = k := fun {a b k} e => by rw [flatS, e]
  refine J.congr (Eventually.of_forall fun t => rfl) rfl ?_ ?_
  · simp only [pz]; linear_combination cosOne ψ m n * w
  · rw [sum_twoZ]; simp only [pz]
    have r16 : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rcases weight_table i j l m n h with ⟨-, ⟨a, b, c, e | e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩⟩ <;> rw [fl a, fl b, fl c] <;> simp only [weightZ, side, a, b, c, e, pull]
    · have := even_term 1 (cosOne ψ m n) (cosTwo ψ m n) (cosOne χ m n) (ψ i j) (ψ i l) (ψ j l)
      norm_num at this ⊢; linarith
    · have := even_term (-1) (cosOne ψ m n) (cosTwo ψ m n) (cosOne χ m n) (ψ i j) (ψ i l) (ψ j l)
      norm_num at this ⊢; linarith
    · norm_num [r16]; ring
    · norm_num [r16]; ring
    · norm_num [r16]; ring

/-! ## 4. The equation of a link -/

section
variable {R : Type*}

/-- What two edges of a simplex give together to Regge's equation of the edge from `i` to `j`, 36864 times. -/
def simpZ (i j p q r s : Fin 5) : ℤ := ∑ l, ∑ m, ∑ n, if five i j l m n then twoZ i j l m n p q r s else 0

/-- A change of the links, on the edges of a simplex (`pulled`, over any ring). -/
def pulledOn [Zero R] (ψ : V4 → V4 → R) (y : V4) (T : Fin 5 → V4) (i j : Fin 5) : R := if i = j then 0 else ψ (y + T i) (T j - T i)

/-- **The second order of Regge's equation** of the link from `x` to `x + v`: what two changes of the lengths, `ψ` and `χ`, give together. -/
def reggeTwo [Field R] (ψ χ : V4 → V4 → R) (x v : V4) : R := ∑ c, ∑ s₁, ∑ s₂, ∑ s₃, ∑ i, ∑ j, if vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v then
  S4 (fun p q r s => (simpZ i j p q r s : R) * (pulledOn ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃) p q * pulledOn χ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃) r s)) / 36864 else 0
end

/-- The first order, term by term. -/
def reggeOne (ψ : V4 → V4 → ℝ) (x v : V4) : ℝ := ∑ c, ∑ s₁, ∑ s₂, ∑ s₃, ∑ i, ∑ j, if vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v then
  ∑ l, ∑ m, ∑ n, if five i j l m n then (weightZ i j m n : ℝ) / 12 * cosOne (pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃)) m n else 0 else 0

theorem S4_sum {R : Type*} [CommRing R] (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → R) : S4 (fun p q r s => ∑ l, F l p q r s) = ∑ l, S4 (F l) := by
  simp only [Fin.sum_univ_five (M := R) (fun l => F l _ _ _ _), S4_add]; rw [Fin.sum_univ_five]

theorem sum_simpZ (ψ : Fin 5 → Fin 5 → ℝ) (i j : Fin 5) : S4 (fun p q r s => (simpZ i j p q r s : ℝ) * (ψ p q * ψ r s)) / 36864 = ∑ l, ∑ m, ∑ n, if five i j l m n then S4 (fun p q r s => (twoZ i j l m n p q r s : ℝ) * (ψ p q * ψ r s)) / 36864 else 0 := by
  have e : (fun p q r s => (simpZ i j p q r s : ℝ) * (ψ p q * ψ r s)) = fun p q r s => ∑ l, ∑ m, ∑ n, (if five i j l m n then 1 else 0 : ℝ) * ((twoZ i j l m n p q r s : ℝ) * (ψ p q * ψ r s)) := by
    funext p q r s; rw [simpZ]; push_cast; simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [e, S4_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [S4_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => ?_
  rw [S4_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun n _ => ?_
  rw [S4_mul]; split_ifs <;> simp

theorem pulled_zero (ψ : V4 → V4 → ℝ) (y : V4) (T : Fin 5 → V4) (p : Fin 5) : pulled ψ y T p p = 0 := by simp [pulled]

theorem pulled_symm {ψ : V4 → V4 → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (y : V4) (T : Fin 5 → V4) (p q : Fin 5) : pulled ψ y T p q = pulled ψ y T q p := by
  rw [pulled, pulled]; by_cases h : p = q
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), ← hψ (y + T p) (T q - T p)]; congr 1 <;> abel

theorem regge_jet {ψ χ : V4 → V4 → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (hχ : ∀ x v, χ (x + v) (-v) = χ x v) (x v : V4) :
    Jet (fun t => regge (fun y w => ψ y w + t * χ y w) x v t) 0 (reggeOne ψ x v) (reggeTwo ψ ψ x v + reggeOne χ x v) := by
  have J : Jet (fun t : ℝ => ∑ c, ∑ s₁, ∑ s₂, ∑ s₃, ∑ i, ∑ j, if vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v then
      ∑ l, ∑ m, ∑ n, if five i j l m n then term (pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃)) (pulled χ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃)) i j l m n t else 0 else 0)
      (∑ _c : Fin 3, ∑ _s₁ : Fin 2, ∑ _s₂ : Fin 2, ∑ _s₃ : Fin 2, ∑ _i : Fin 5, ∑ _j : Fin 5, 0) (reggeOne ψ x v)
      (∑ c, ∑ s₁, ∑ s₂, ∑ s₃, ∑ i, ∑ j, if vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v then ∑ l, ∑ m, ∑ n, if five i j l m n then
        S4 (fun p q r s => (twoZ i j l m n p q r s : ℝ) * (pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃) p q * pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃) r s)) / 36864
        + (weightZ i j m n : ℝ) / 12 * cosOne (pulled χ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃)) m n else 0 else 0) := by
    rw [reggeOne]
    refine Jet.sum _ fun c _ => Jet.sum _ fun s₁ _ => Jet.sum _ fun s₂ _ => Jet.sum _ fun s₃ _ => Jet.sum _ fun i _ => Jet.sum _ fun j _ => ?_
    split_ifs
    · have := Jet.sum (𝕜 := ℝ) Finset.univ (A := fun _ : Fin 5 => ∑ _m : Fin 5, ∑ _n : Fin 5, (0 : ℝ)) fun l _ => Jet.sum Finset.univ fun m _ => Jet.sum Finset.univ fun n _ => (?_ : Jet (fun t : ℝ => if five i j l m n then term (pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃)) (pulled χ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃)) i j l m n t else 0) 0
        (if five i j l m n then (weightZ i j m n : ℝ) / 12 * cosOne (pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃)) m n else 0)
        (if five i j l m n then S4 (fun p q r s => (twoZ i j l m n p q r s : ℝ) * (pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃) p q * pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃) r s)) / 36864
          + (weightZ i j m n : ℝ) / 12 * cosOne (pulled χ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃)) m n else 0))
      · exact this.congr (Eventually.of_forall fun t => rfl) (by simp) rfl rfl
      · by_cases h : five i j l m n
        · simp only [h, if_true]; exact term_jet (pulled_zero _ _ _) (pulled_symm hψ _ _) (pulled_zero _ _ _) (pulled_symm hχ _ _) h
        · simp only [h, Bool.false_eq_true, if_false]; exact Jet.const 0
    · exact Jet.const 0
  refine J.congr (Eventually.of_forall fun t => ?_) (by simp) rfl ?_
  · simp only [regge]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ y T, (fun p q => flatS p q + t * pulled (fun y w => ψ y w + t * χ y w) y T p q) = path (pulled ψ y T) (pulled χ y T) t := fun y T => by
      funext p q; simp only [path, pulled]; split_ifs <;> simp
    simp only [term, ← e]
  · rw [reggeTwo, reggeOne]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun s₃ _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have := sum_simpZ (pulled ψ (x - vert c s₁ s₂ s₃ i) (vert c s₁ s₂ s₃)) i j
      simp only [pulled, pulledOn] at this ⊢; rw [this]; simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    · simp

/-- The first order is `−¼` of the curvature of the way (`regge_is_wayCurv`). -/
theorem reggeOne_way {ψ : V4 → V4 → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (x : V4) {v : V4} (hv : v ∈ ways) : reggeOne ψ x v = -(1 / 4) * wayCurv ψ x v := by
  have J := (regge_jet hψ (χ := fun _ _ => 0) (fun _ _ => rfl) x v).deriv
  simp only [mul_zero, add_zero] at J
  exact J.unique (regge_is_wayCurv hψ x hv)

/-- **Regge's equation of a way to second order.** Change the squares of the lengths by `t ψ + t² χ`. The equation of the link from `x` to `x + v` is `t (−¼ wayCurv ψ) + t² (−¼ wayCurv χ + reggeTwo ψ ψ) + o(t²)`. -/
theorem regge_second {ψ χ : V4 → V4 → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (hχ : ∀ x v, χ (x + v) (-v) = χ x v) (x : V4) {v : V4} (hv : v ∈ ways) :
    Jet (fun t => regge (fun y w => ψ y w + t * χ y w) x v t) 0 (-(1 / 4) * wayCurv ψ x v) (reggeTwo ψ ψ x v - 1 / 4 * wayCurv χ x v) :=
  (regge_jet hψ hχ x v).congr (Eventually.of_forall fun t => rfl) rfl (reggeOne_way hψ x hv) (by rw [reggeOne_way hχ x hv]; ring)

/-- **The equation of a diagonal has no first order**: it begins with `reggeTwo`. -/
theorem regge_diagonal {ψ χ : V4 → V4 → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (hχ : ∀ x v, χ (x + v) (-v) = χ x v) (x : V4) {v : V4} (hv : ∑ a, v a ^ 2 = 4) :
    Jet (fun t => regge (fun y w => ψ y w + t * χ y w) x v t) 0 0 (reggeTwo ψ ψ x v) := by
  have z : ∀ ξ : V4 → V4 → ℝ, reggeOne ξ x v = 0 := fun ξ => by
    rw [reggeOne]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun s₂ _ => Finset.sum_eq_zero fun s₃ _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · have f := vert_flat c s₁ s₂ s₃ i j
      have : flatZ i j = 4 := by rw [← f, ← hv]; exact Finset.sum_congr rfl fun a _ => by rw [← h]; rfl
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
      simp [weightZ, this]
    · rfl
  exact (regge_jet hψ hχ x v).congr (Eventually.of_forall fun t => rfl) rfl (z ψ) (by rw [z χ, add_zero])

/-- **What a wave does to the lattice.** On the path `t ψ + t² χ` the equation of a link holds to second order exactly when `ψ` solves the first-order equation and the curvature of `χ` is `4 reggeTwo ψ ψ`: the wave is the source of the next order. -/
theorem second_order_solves {ψ χ : V4 → V4 → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (hχ : ∀ x v, χ (x + v) (-v) = χ x v) (x : V4) {v : V4} (hv : v ∈ ways) :
    ((fun t => regge (fun y w => ψ y w + t * χ y w) x v t) =o[𝓝 0] fun t : ℝ => t ^ 2) ↔ wayCurv ψ x v = 0 ∧ wayCurv χ x v = 4 * reggeTwo ψ ψ x v := by
  have J := regge_second hψ hχ x hv
  have k : ((fun t => regge (fun y w => ψ y w + t * χ y w) x v t) =o[𝓝 0] fun t : ℝ => t ^ 2) ↔ Jet (fun t => regge (fun y w => ψ y w + t * χ y w) x v t) 0 0 0 := by simp [Jet]
  rw [k]
  constructor
  · intro Z
    obtain ⟨-, b, c⟩ := J.unique Z
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨b, c⟩
    exact J.congr (Eventually.of_forall fun t => rfl) rfl (by rw [b]; ring) (by rw [c]; ring)

end RH.WaysJoins
