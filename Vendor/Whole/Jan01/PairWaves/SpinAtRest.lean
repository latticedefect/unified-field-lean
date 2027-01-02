import Vendor.Whole.Jan01.PairWaves.SpinKept
import Vendor.Whole.Jan01.PairWaves.BodyAtRest
import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic

/-!
# A body at rest with any mass and any spin, and the spin of Kerr's hole

Tom, 2027-01-02: "Derive the spin".

* `rest_d3`, `rest_sizes`, `rest_third`: the third changes of `1/r`, their sizes, and that its slopes have no source either.
* `drag_ricci`: a drag that stands still, with no source and no outflow, has no Ricci tensor to the first order.
* **`spin_at_rest`**: the flat metric with `2m/r` and the drag of any spin on top is a `SpinningBody`. So the conditions of `SpinKept.lean` can hold.
* **`kerr_spin`**: the spin is that of the tree's Kerr hole. To the first order in `a`, `kerrBL M a` is changed by the field of the spin `M a` about its axis, in every direction at every place.

**What it teaches.** The number that the shell reads is the one in Kerr's metric: `spin_flux` of a slow hole is `16π M a`.

**What it is not.** A body with a spin in the field of others. The hole of Kerr with its whole spin.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus RH.GravityLaw.Horizon
open scoped ContDiff

/-! ## 1. The third changes of `1/r` -/

/-- One on the same direction of space. -/
def del (a b : Fin 4) : ℝ := if a ≠ 0 ∧ b = a then 1 else 0

section rest
variable {q : Coord 4}

theorem rest_d3 (h : far2 atRest q ≠ 0) (c b a : Fin 4) : coordPartial c (coordPartial b (coordPartial a (farK atRest))) q =
    -(15 * farK atRest q ^ 7 * inSpace a q * inSpace b q * inSpace c q) + 3 * farK atRest q ^ 5 * (del a c * inSpace b q + del b c * inSpace a q + del a b * inSpace c q) := by
  have K := (farK_smooth rest_smooth h).differentiableAt (by simp)
  have O : ∀ a, DifferentiableAt ℝ (inSpace a) q := fun a => by unfold inSpace; split_ifs <;> fun_prop
  have k2 := K.fun_mul K
  have k3 := K.fun_mul k2
  have k5 := k3.fun_mul k2
  have ev : coordPartial b (coordPartial a (farK atRest)) =ᶠ[𝓝 q] fun q => 3 * (farK atRest q * (farK atRest q * farK atRest q) * (farK atRest q * farK atRest q) * (inSpace a q * inSpace b q)) - del a b * (farK atRest q * (farK atRest q * farK atRest q)) := by
    filter_upwards [far_open rest_smooth h] with y hy; rw [rest_d2 hy, del]; ring
  rw [Covariance.coordPartial_congr c ev, coordPartial_sub ((k5.fun_mul ((O a).fun_mul (O b))).const_mul 3) (k3.const_mul _), coordPartial_const_mul, coordPartial_const_mul, Covariance.coordPartial_mul c k5 ((O a).fun_mul (O b)), Covariance.coordPartial_mul c k3 k2,
    Covariance.coordPartial_mul c K k2, Covariance.coordPartial_mul c K K, Covariance.coordPartial_mul c (O a) (O b), rest_d1 h, spot_d, spot_d]
  unfold del; ring

theorem del_le (a b : Fin 4) : |del a b| ≤ 1 := by unfold del; split_ifs <;> simp

/-- Their sizes. -/
theorem rest_sizes (h : far2 atRest q ≠ 0) : (∀ a, |coordPartial a (farK atRest) q| ≤ farK atRest q ^ 2) ∧ (∀ b a, |coordPartial b (coordPartial a (farK atRest)) q| ≤ 4 * farK atRest q ^ 3) ∧ ∀ c b a, |coordPartial c (coordPartial b (coordPartial a (farK atRest))) q| ≤ 24 * farK atRest q ^ 4 := by
  have K := (spot_le h 0).1
  have S := fun a => (spot_le h a).2
  have D := del_le
  refine ⟨fun a => ?_, fun b a => ?_, fun c b a => ?_⟩
  · rw [rest_d1 h, show -(farK atRest q ^ 3 * inSpace a q) = -(farK atRest q ^ 2 * (farK atRest q * inSpace a q)) by ring, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < farK atRest q ^ 2)]
    have := mul_le_mul_of_nonneg_left (S a) (by positivity : 0 ≤ farK atRest q ^ 2); linarith
  · have e : coordPartial b (coordPartial a (farK atRest)) q = farK atRest q ^ 3 * (3 * ((farK atRest q * inSpace a q) * (farK atRest q * inSpace b q)) - del a b) := by rw [rest_d2 h, del]; ring
    have w : |3 * ((farK atRest q * inSpace a q) * (farK atRest q * inSpace b q)) - del a b| ≤ 3 * (1 * 1) + 1 := bsub (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact mul_le_mul_of_nonneg_left (bmul (S a) (S b)) (by norm_num)) (D a b)
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < farK atRest q ^ 3)]
    have := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ farK atRest q ^ 3); linarith
  · have e : coordPartial c (coordPartial b (coordPartial a (farK atRest))) q = farK atRest q ^ 4 * (-(15 * ((farK atRest q * inSpace a q) * ((farK atRest q * inSpace b q) * (farK atRest q * inSpace c q)))) +
        3 * (del a c * (farK atRest q * inSpace b q) + del b c * (farK atRest q * inSpace a q) + del a b * (farK atRest q * inSpace c q))) := by rw [rest_d3 h]; ring
    have w1 : |-(15 * ((farK atRest q * inSpace a q) * ((farK atRest q * inSpace b q) * (farK atRest q * inSpace c q))))| ≤ 15 * (1 * (1 * 1)) := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15)]; exact mul_le_mul_of_nonneg_left (bmul (S a) (bmul (S b) (S c))) (by norm_num)
    have w2 : |3 * (del a c * (farK atRest q * inSpace b q) + del b c * (farK atRest q * inSpace a q) + del a b * (farK atRest q * inSpace c q))| ≤ 3 * (1 * 1 + 1 * 1 + 1 * 1) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact mul_le_mul_of_nonneg_left (badd (badd (bmul (D _ _) (S _)) (bmul (D _ _) (S _))) (bmul (D _ _) (S _))) (by norm_num)
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < farK atRest q ^ 4)]
    have := mul_le_mul_of_nonneg_left (badd w1 w2) (by positivity : 0 ≤ farK atRest q ^ 4); linarith

theorem rest_third (h : far2 atRest q ≠ 0) (a : Fin 4) : coordPartial 1 (coordPartial 1 (coordPartial a (farK atRest))) q + coordPartial 2 (coordPartial 2 (coordPartial a (farK atRest))) q + coordPartial 3 (coordPartial 3 (coordPartial a (farK atRest))) q = 0 := by
  have k := K_sq h
  have s : far2 atRest q = q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by simp [far2, off, atRest]
  rw [s] at k
  simp only [rest_d3 h]
  fin_cases a <;> simp [del, inSpace] <;> first | linear_combination (-(15 * farK atRest q ^ 5 * q 1)) * k | linear_combination (-(15 * farK atRest q ^ 5 * q 2)) * k | linear_combination (-(15 * farK atRest q ^ 5 * q 3)) * k
end rest

/-! ## 2. The field of a spin solves the first-order equations -/

/-- **A drag that stands still, has no source and no outflow has no Ricci tensor to the first order**, as algebra in the third changes `T` of `1/r`. -/
theorem drag_ricci (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (s : Coord 3) (s12 : ∀ x y a, T x y a = T y x a) (s23 : ∀ x y a, T x y a = T x a y) (still : ∀ x y, T 0 x y = 0) (lap : ∀ a, T 1 1 a + T 2 2 a + T 3 3 a = 0) {D : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (D0 : ∀ x y, D x y 0 = 0) (D1 : ∀ x y, D x y 1 = 2 * (s 1 * T x y 3 - s 2 * T x y 2)) (D2 : ∀ x y, D x y 2 = 2 * (s 2 * T x y 1 - s 0 * T x y 3)) (D3 : ∀ x y, D x y 3 = 2 * (s 0 * T x y 2 - s 1 * T x y 1))
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hM : ∀ x y a b, M x y a b = if a = 0 then (if b = 0 then 0 else D x y b) else if b = 0 then D x y a else 0) (k j : Fin 4) :
    (1 / 2 : ℝ) * ∑ a, ∑ b, eta 4 a b * (M a k b j + M a j b k - M a b k j - M k j a b) = 0 := by
  have st2 : ∀ x y, T x 0 y = 0 := fun x y => by rw [s12, still]
  have st3 : ∀ x y, T x y 0 = 0 := fun x y => by rw [s23, st2]
  have l1 := lap 1; have l2 := lap 2; have l3 := lap 3
  fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_four, eta, Matrix.diagonal_apply, hM, D0, D1, D2, D3, still, st2, st3] <;>
    simp only [s12 2 1, s12 3 1, s12 3 2, s23 _ 2 1, s23 _ 3 1, s23 _ 3 2] at l1 l2 l3 ⊢ <;>
    first | ring1 | linear_combination (-(2 * s 1)) * l3 + 2 * s 2 * l2 | linear_combination (-(2 * s 2)) * l1 + 2 * s 0 * l3 | linear_combination (-(2 * s 0)) * l2 + 2 * s 1 * l1

/-- The field of a mass at rest. -/
theorem own_rest (m : ℝ) (a b : Fin 4) : ownField m atRest a b = fun q => if a = b then 2 * m * farK atRest q else 0 := by
  have v : ∀ j q, bodyV m atRest j q = 0 := fun j q => by
    have : velV atRest j (q 0) = 0 := by fin_cases j <;> simp [velV, atRest]
    rw [bodyV, this]; ring
  funext q; unfold ownField partA partB; simp only [v, mul_zero, ite_self, add_zero, bodyU]
  split_ifs <;> ring

/-- The drag of a spin that stands still, for all four directions. -/
def dragW (s : Coord 3) : Fin 4 → Coord 4 → ℝ := Fin.cases (fun _ => 0) fun i => whirl s (farK atRest) i

theorem spin_rest (s : Coord 3) (a b : Fin 4) : spinField (fun _ => s) atRest a b = fun q => if a = 0 then (if b = 0 then 0 else dragW s b q) else if b = 0 then dragW s a q else 0 := by
  funext q
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · rw [(spinField_eq _ _ 0 0 q).2.2.2]; simp
  · rw [(spinField_eq _ _ j 0 q).2.1]; simp [dragW]
  · rw [(spinField_eq _ _ i 0 q).1]; simp [dragW]
  · rw [(spinField_eq _ _ i j q).2.2.1]; simp

section rest
variable {q : Coord 4}

theorem dragW_d (s : Coord 3) (h : far2 atRest q ≠ 0) (x : Fin 4) (i : Fin 3) : coordPartial x (dragW s i.succ) q = 2 * (s (i + 1) * coordPartial x (coordPartial (i + 2).succ (farK atRest)) q - s (i + 2) * coordPartial x (coordPartial (i + 1).succ (farK atRest)) q) := by
  have d := fun b => differentiableAt_coordPartial ((farK_smooth rest_smooth h).of_le two_inf) b
  change coordPartial x (fun q => 2 * (s (i + 1) * coordPartial (i + 2).succ (farK atRest) q - s (i + 2) * coordPartial (i + 1).succ (farK atRest) q)) q = _
  rw [coordPartial_const_mul, coordPartial_sub ((d _).const_mul _) ((d _).const_mul _), coordPartial_const_mul, coordPartial_const_mul]

theorem dragW_dd (s : Coord 3) (h : far2 atRest q ≠ 0) (y x : Fin 4) (i : Fin 3) : coordPartial y (coordPartial x (dragW s i.succ)) q =
    2 * (s (i + 1) * coordPartial y (coordPartial x (coordPartial (i + 2).succ (farK atRest))) q - s (i + 2) * coordPartial y (coordPartial x (coordPartial (i + 1).succ (farK atRest))) q) := by
  have K := farK_smooth rest_smooth h
  have d : ∀ b, DifferentiableAt ℝ (coordPartial x (coordPartial b (farK atRest))) q := fun b => (contDiffAt_coordPartial (contDiffAt_coordPartial K (m := ∞) (by simp) b) (m := ∞) (by simp) x).differentiableAt (by simp)
  have ev : coordPartial x (dragW s i.succ) =ᶠ[𝓝 q] fun q => 2 * (s (i + 1) * coordPartial x (coordPartial (i + 2).succ (farK atRest)) q - s (i + 2) * coordPartial x (coordPartial (i + 1).succ (farK atRest)) q) := by
    filter_upwards [far_open rest_smooth h] with p hp using dragW_d s hp x i
  rw [Covariance.coordPartial_congr y ev, coordPartial_const_mul, coordPartial_sub ((d _).const_mul _) ((d _).const_mul _), coordPartial_const_mul, coordPartial_const_mul]

/-- The field of a mass and a spin at rest. -/
def restField (m : ℝ) (s : Coord 3) (a b : Fin 4) (q : Coord 4) : ℝ :=
  (if a = b then 2 * m else 0) * farK atRest q + (if a = 0 then (if b = 0 then 0 else 1) else 0) * dragW s b q + (if a = 0 then 0 else if b = 0 then 1 else 0) * dragW s a q

theorem rest_eq (m : ℝ) (s : Coord 3) (a b : Fin 4) (q : Coord 4) : ownField m atRest a b q + spinField (fun _ => s) atRest a b q = restField m s a b q := by
  rw [own_rest, spin_rest, restField]; split_ifs <;> ring

theorem dragW_smooth (s : Coord 3) (h : far2 atRest q ≠ 0) (a : Fin 4) : ContDiffAt ℝ ∞ (dragW s a) q := by
  have K := farK_smooth rest_smooth h
  have d : ∀ b, ContDiffAt ℝ ∞ (coordPartial b (farK atRest)) q := fun b => contDiffAt_coordPartial K (by simp) b
  refine Fin.cases contDiffAt_const (fun i => ?_) a
  exact contDiffAt_const.mul ((contDiffAt_const.mul (d _)).sub (contDiffAt_const.mul (d _)))

theorem restField_smooth (m : ℝ) (s : Coord 3) (h : far2 atRest q ≠ 0) (a b : Fin 4) : ContDiffAt ℝ ∞ (restField m s a b) q :=
  ((contDiffAt_const.mul (farK_smooth rest_smooth h)).add (contDiffAt_const.mul (dragW_smooth s h b))).add (contDiffAt_const.mul (dragW_smooth s h a))

theorem restField_d (m : ℝ) (s : Coord 3) (h : far2 atRest q ≠ 0) (c a b : Fin 4) : coordPartial c (restField m s a b) q =
    (if a = b then 2 * m else 0) * coordPartial c (farK atRest) q + (if a = 0 then (if b = 0 then 0 else 1) else 0) * coordPartial c (dragW s b) q + (if a = 0 then 0 else if b = 0 then 1 else 0) * coordPartial c (dragW s a) q := by
  have K := (farK_smooth rest_smooth h).differentiableAt (by simp)
  have w := fun a => (dragW_smooth s h a).differentiableAt (by simp)
  unfold restField
  rw [coordPartial_add ((K.const_mul _).fun_add ((w b).const_mul _)) ((w a).const_mul _), coordPartial_add (K.const_mul _) ((w b).const_mul _), coordPartial_const_mul, coordPartial_const_mul, coordPartial_const_mul]

theorem restField_dd (m : ℝ) (s : Coord 3) (h : far2 atRest q ≠ 0) (x c a b : Fin 4) : coordPartial x (coordPartial c (restField m s a b)) q =
    (if a = b then 2 * m else 0) * coordPartial x (coordPartial c (farK atRest)) q + (if a = 0 then (if b = 0 then 0 else 1) else 0) * coordPartial x (coordPartial c (dragW s b)) q + (if a = 0 then 0 else if b = 0 then 1 else 0) * coordPartial x (coordPartial c (dragW s a)) q := by
  have ev := (far_open rest_smooth h).mono fun p hp => restField_d m s hp c a b
  have K := differentiableAt_coordPartial ((farK_smooth rest_smooth h).of_le two_inf) c
  have w := fun a => differentiableAt_coordPartial ((dragW_smooth s h a).of_le two_inf) c
  rw [Covariance.coordPartial_congr x ev, coordPartial_add ((K.const_mul _).fun_add ((w b).const_mul _)) ((w a).const_mul _), coordPartial_add (K.const_mul _) ((w b).const_mul _), coordPartial_const_mul, coordPartial_const_mul, coordPartial_const_mul]

/-- The sum of the first-order equations is linear. -/
theorem sum_split (I D E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hE : ∀ x y a b, E x y a b = I x y a b + D x y a b) (k j : Fin 4) : (1 / 2 : ℝ) * ∑ a, ∑ b, eta 4 a b * (E a k b j + E a j b k - E a b k j - E k j a b) =
    (1 / 2 : ℝ) * ∑ a, ∑ b, eta 4 a b * (I a k b j + I a j b k - I a b k j - I k j a b) + (1 / 2 : ℝ) * ∑ a, ∑ b, eta 4 a b * (D a k b j + D a j b k - D a b k j - D k j a b) := by
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [hE, hE, hE, hE]; ring

/-- It solves the first-order equations. -/
theorem restField_ricci (m : ℝ) (s : Coord 3) (h : far2 atRest q ≠ 0) (k j : Fin 4) : linRicci (eta 4) (fun q => Matrix.of fun a b => restField m s a b q) k j q = 0 := by
  change (1 / 2 : ℝ) * ∑ a, ∑ b, (eta 4)⁻¹ a b * (coordPartial a (coordPartial k (restField m s b j)) q + coordPartial a (coordPartial j (restField m s b k)) q - coordPartial a (coordPartial b (restField m s k j)) q - coordPartial k (coordPartial j (restField m s a b)) q) = 0
  have lap : coordPartial 1 (coordPartial 1 (farK atRest)) q + coordPartial 2 (coordPartial 2 (farK atRest)) q + coordPartial 3 (coordPartial 3 (farK atRest)) q = 0 := (lapl_far rest_smooth h).1
  have sym : ∀ x y, coordPartial x (coordPartial y (farK atRest)) q = coordPartial y (coordPartial x (farK atRest)) q := fun x y => Covariance.coordPartial_comm ((farK_smooth rest_smooth h).of_le two_inf) x y
  have I := iso_ricci (fun x y => coordPartial x (coordPartial y (farK atRest)) q) (2 * m) sym (fun x => by show coordPartial 0 (coordPartial x (farK atRest)) q = 0; rw [rest_d2 h]; by_cases e : x = 0 <;> simp [inSpace, e, eq_comm]) lap k j
  have W2 : ∀ x c, coordPartial x (coordPartial c (dragW s 0)) q = 0 := fun x c => by
    rw [show coordPartial c (dragW s 0) = fun _ => 0 from funext fun q => (coordPartial_const _ _ _ : coordPartial c (fun _ : Coord 4 => (0 : ℝ)) q = 0)]; exact coordPartial_const _ _ _
  have D := drag_ricci (fun x y a => coordPartial x (coordPartial y (coordPartial a (farK atRest))) q) s (fun x y a => Covariance.coordPartial_comm (contDiffAt_coordPartial (farK_smooth rest_smooth h) (m := 2) (by exact le_inf 3) a) x y)
    (fun x y a => Covariance.coordPartial_congr x ((far_open rest_smooth h).mono fun p hp => Covariance.coordPartial_comm ((farK_smooth rest_smooth hp).of_le two_inf) y a))
    (fun x y => by show coordPartial 0 _ q = 0; rw [rest_d3 h]; simp [inSpace, del, eq_comm]) (fun a => rest_third h a) (D := fun x y a => coordPartial x (coordPartial y (dragW s a)) q) W2 (fun x y => dragW_dd s h x y 0) (fun x y => dragW_dd s h x y 1) (fun x y => dragW_dd s h x y 2)
    (M := fun x y a b => if a = 0 then (if b = 0 then 0 else coordPartial x (coordPartial y (dragW s b)) q) else if b = 0 then coordPartial x (coordPartial y (dragW s a)) q else 0) (fun x y a b => rfl) k j
  have E : ∀ x y a b, coordPartial x (coordPartial y (restField m s a b)) q = (if a = b then 2 * m * coordPartial x (coordPartial y (farK atRest)) q else 0) +
      if a = 0 then (if b = 0 then 0 else coordPartial x (coordPartial y (dragW s b)) q) else if b = 0 then coordPartial x (coordPartial y (dragW s a)) q else 0 := fun x y a b => by rw [restField_dd m s h]; split_ifs <;> ring
  rw [eta_inv]
  exact (sum_split (fun x y a b => if a = b then 2 * m * coordPartial x (coordPartial y (farK atRest)) q else 0) _ _ E k j).trans ((congrArg₂ (· + ·) I D).trans (add_zero 0))

/-- A number made of a mass's and a spin's is at most the sum of their sizes. -/
theorem rest_bound {m X A B : ℝ} (a b : Fin 4) (f : Fin 4 → ℝ) (f0 : f 0 = 0) (fB : ∀ i : Fin 3, |f i.succ| ≤ B) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hX : 2 * |m| * |X| ≤ A) :
    |(if a = b then 2 * m else 0) * X + (if a = 0 then (if b = 0 then 0 else 1) else 0) * f b + (if a = 0 then 0 else if b = 0 then 1 else 0) * f a| ≤ A + B := by
  have hX' : |2 * m * X| ≤ A := by rw [abs_mul, abs_mul, abs_two]; exact hX
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp only [if_true, zero_mul, add_zero]; linarith
  · rw [if_neg (Fin.succ_ne_zero j).symm, if_pos rfl, if_neg (Fin.succ_ne_zero j), if_pos rfl]; simp only [zero_mul, one_mul, zero_add, add_zero]; linarith [fB j]
  · rw [if_neg (Fin.succ_ne_zero i), if_neg (Fin.succ_ne_zero i), if_neg (Fin.succ_ne_zero i), if_pos rfl]; simp only [zero_mul, one_mul, zero_add, add_zero]; linarith [fB i]
  · rw [if_neg (Fin.succ_ne_zero i), if_neg (Fin.succ_ne_zero i), if_neg (Fin.succ_ne_zero j)]; simp only [zero_mul, add_zero]
    split_ifs
    · linarith
    · rw [zero_mul, abs_zero]; linarith

/-- Its sizes near the body: of the field, of its first and of its second changes. -/
theorem restField_sizes (m : ℝ) (s : Coord 3) (h : far2 atRest q ≠ 0) (near : ‖q‖ < 1) : (∀ a b, |restField m s a b q| ≤ (96 * ‖s‖ + 16 * |m|) * farK atRest q ^ 2) ∧ (∀ c a b, |coordPartial c (restField m s a b) q| ≤ (96 * ‖s‖ + 16 * |m|) * farK atRest q ^ 3) ∧
    ∀ c d a b, |coordPartial c (coordPartial d (restField m s a b)) q| ≤ (96 * ‖s‖ + 16 * |m|) * farK atRest q ^ 4 := by
  obtain ⟨M, hM⟩ : ∃ M, M = ‖s‖ := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact norm_nonneg _
  have sM : ∀ i, |s i| ≤ M := fun i => by rw [hM]; exact norm_le_pi_norm s i
  have m0 := abs_nonneg m
  have K := (spot_le h 0).1
  obtain ⟨z1, z2, z3⟩ := rest_sizes h
  have e := K_sq h
  have s3 : far2 atRest q ≤ 4 := by
    have n := fun i => norm_le_pi_norm q i
    have b : ∀ i, q i ^ 2 ≤ 1 := fun i => by have := (n i).trans near.le; rw [Real.norm_eq_abs] at this; rw [← sq_abs]; nlinarith [abs_nonneg (q i)]
    have : far2 atRest q = q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by simp [far2, off, atRest]
    linarith [b 1, b 2, b 3]
  have w0 : ∀ i : Fin 3, |dragW s i.succ q| ≤ 4 * M * farK atRest q ^ 2 := fun i => by
    show |2 * (s (i + 1) * coordPartial (i + 2).succ (farK atRest) q - s (i + 2) * coordPartial (i + 1).succ (farK atRest) q)| ≤ _
    rw [abs_mul, abs_two]; have := bsub (bmul (sM (i + 1)) (z1 (i + 2).succ)) (bmul (sM (i + 2)) (z1 (i + 1).succ)); linarith
  have w1 : ∀ c (i : Fin 3), |coordPartial c (dragW s i.succ) q| ≤ 16 * M * farK atRest q ^ 3 := fun c i => by
    rw [dragW_d s h, abs_mul, abs_two]; have := bsub (bmul (sM (i + 1)) (z2 c (i + 2).succ)) (bmul (sM (i + 2)) (z2 c (i + 1).succ)); linarith
  have w2 : ∀ x c (i : Fin 3), |coordPartial x (coordPartial c (dragW s i.succ)) q| ≤ 96 * M * farK atRest q ^ 4 := fun x c i => by
    rw [dragW_dd s h, abs_mul, abs_two]; have := bsub (bmul (sM (i + 1)) (z3 x c (i + 2).succ)) (bmul (sM (i + 2)) (z3 x c (i + 1).succ)); linarith
  have W1 : ∀ c, coordPartial c (dragW s 0) q = 0 := fun c => (coordPartial_const _ _ _ : coordPartial c (fun _ : Coord 4 => (0 : ℝ)) q = 0)
  have W2 : ∀ x c, coordPartial x (coordPartial c (dragW s 0)) q = 0 := fun x c => by
    rw [show coordPartial c (dragW s 0) = fun _ => 0 from funext fun q => (coordPartial_const _ _ _ : coordPartial c (fun _ : Coord 4 => (0 : ℝ)) q = 0)]; exact coordPartial_const _ _ _
  rw [← hM]
  have b1 : ∀ a b, |restField m s a b q| ≤ 2 * |m| * farK atRest q + 4 * M * farK atRest q ^ 2 := fun a b => rest_bound (m := m) (X := farK atRest q) (A := 2 * |m| * farK atRest q) a b (fun a => dragW s a q) rfl w0 (by positivity) (by positivity) (by rw [abs_of_pos K])
  have b2 := fun c a b => rest_bound (m := m) (A := 2 * |m| * farK atRest q ^ 2) a b (fun a => coordPartial c (dragW s a) q) (W1 c) (w1 c) (by positivity) (by positivity) (mul_le_mul_of_nonneg_left (z1 c) (by positivity))
  have b3 := fun c d a b => rest_bound (m := m) (A := 2 * |m| * (4 * farK atRest q ^ 3)) a b (fun a => coordPartial c (coordPartial d (dragW s a)) q) (W2 c d) (w2 c d) (by positivity) (by positivity) (mul_le_mul_of_nonneg_left (z2 c d) (by positivity))
  obtain ⟨k, hk⟩ : ∃ k, k = farK atRest q := ⟨_, rfl⟩
  simp only [← hk] at b1 b2 b3 K e ⊢
  have k2 : 1 ≤ 2 * k := by have := mul_le_mul_of_nonneg_left s3 (sq_nonneg k); nlinarith
  have p2 : k ≤ 2 * k ^ 2 := by nlinarith
  have p3 : k ^ 2 ≤ 2 * k ^ 3 := by have := mul_le_mul_of_nonneg_left k2 (sq_nonneg k); nlinarith
  have p4 : k ^ 3 ≤ 2 * k ^ 4 := by have := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ k ^ 3); nlinarith
  have q2 := mul_le_mul_of_nonneg_left p2 m0; have q3 := mul_le_mul_of_nonneg_left p3 m0; have q4 := mul_le_mul_of_nonneg_left p4 m0
  have r2 : 0 ≤ M * k ^ 2 := by positivity
  have r3 : 0 ≤ M * k ^ 3 := by positivity
  have t2 : 0 ≤ |m| * k ^ 2 := by positivity
  have t3 : 0 ≤ |m| * k ^ 3 := by positivity
  have t4 : 0 ≤ |m| * k ^ 4 := by positivity
  refine ⟨fun a b => ?_, fun c a b => ?_, fun c d a b => ?_⟩
  · have := b1 a b; linarith
  · rw [restField_d m s h]; have := b2 c a b; linarith
  · rw [restField_dd m s h]; have := b3 c d a b; linarith

/-- **A body at rest with any mass and any spin, and nothing else near**, is a `SpinningBody` in flat space. -/
theorem spin_at_rest (m : ℝ) (s : Coord 3) : SpinningBody (fun _ => eta 4) (fun q => Matrix.of fun a b => restField m s a b q) atRest fun _ => s := by
  have sy : ∀ q : Coord 4, (Matrix.of fun a b => restField m s a b q : Matrix (Fin 4) (Fin 4) ℝ).IsSymm := fun q => by
    ext a b
    show restField m s b a q = restField m s a b q
    unfold restField
    by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  have dif : ∀ a b, (fun p => restField m s a b p - spinField (fun _ => s) atRest a b p) = fun p => (if a = b then 2 * m else 0) * farK atRest p := fun a b => funext fun p => by
    rw [← rest_eq, own_rest]; split_ifs <;> ring
  refine ⟨⟨fun a b => contDiffAt_const, rfl, fun c a b => coordPartial_const _ _ _⟩, rest_smooth, rfl, fun i => by simp [atRest], contDiff_const, sy, 96 * ‖s‖ + 16 * |m|, 1, one_pos, fun q hq1 hq => ?_⟩
  have K := (spot_le hq 0).1
  obtain ⟨z1, z2, z3⟩ := restField_sizes m s hq hq1
  refine ⟨fun a b => restField_smooth m s hq a b, fun k j => ?_, z1, z2, z3, fun i => ?_, fun c a b hc => ?_⟩
  · have r := hasDerivAt_ricci (h := fun q => Matrix.of fun a b => restField m s a b q) eta_det_ne eta_isSymm sy (p := q) (fun a b => (restField_smooth m s hq a b).of_le two_top) k j
    exact r.congr_deriv (restField_ricci m s hq k j)
  · have e : restField m s i.succ 0 q - spinField (fun _ => s) atRest i.succ 0 q = 0 := by
      have := congrFun (dif i.succ 0) q; rw [if_neg (Fin.succ_ne_zero i), zero_mul] at this; exact this
    show |restField m s i.succ 0 q - _| ≤ _
    rw [e, abs_zero]; positivity
  · have e : coordPartial c (fun p => restField m s a b p - spinField (fun _ => s) atRest a b p) q = 0 := by
      rw [dif, coordPartial_const_mul]
      rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h, rest_d1 hq]; simp [inSpace]
      · rw [if_neg (by rw [h1]; exact fun e => h2 e.symm), zero_mul]
      · rw [if_neg (by rw [h2]; exact h1), zero_mul]
    show |coordPartial c (fun p => restField m s a b p - spinField (fun _ => s) atRest a b p) q| ≤ _
    rw [e, abs_zero]; positivity
end rest

/-! ## 3. The spin of Kerr's hole -/

/-- **The spin is that of the tree's Kerr hole**: to the first order in `a` the metric `kerrBL M a` is changed by the field of the spin `M a` about its axis, in every direction, at every place outside. The place is `(r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
theorem kerr_spin {M r : ℝ} (hr : 0 < r) (hD : r ^ 2 - 2 * M * r ≠ 0) (t θ φ u₀ u₁ u₂ u₃ : ℝ) :
    HasDerivAt (fun a => quad (kerrBL M a) ![t, r, θ, φ] ![u₀, u₁, u₂, u₃])
      (2 * u₀ * (spinField (fun _ => ![0, 0, M]) atRest 1 0 ![t, r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] * (Real.sin θ * Real.cos φ * u₁ + r * Real.cos θ * Real.cos φ * u₂ - r * Real.sin θ * Real.sin φ * u₃) +
        spinField (fun _ => ![0, 0, M]) atRest 2 0 ![t, r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] * (Real.sin θ * Real.sin φ * u₁ + r * Real.cos θ * Real.sin φ * u₂ + r * Real.sin θ * Real.cos φ * u₃) +
        spinField (fun _ => ![0, 0, M]) atRest 3 0 ![t, r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] * (Real.cos θ * u₁ - r * Real.sin θ * u₂))) 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Coord 4, p = ![t, r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] := ⟨_, rfl⟩
  have s1 := Real.sin_sq_add_cos_sq θ; have s2 := Real.sin_sq_add_cos_sq φ
  have f2 : far2 atRest p = r ^ 2 := by
    rw [hp]; simp [far2, off, atRest]; linear_combination (r ^ 2 * Real.sin θ ^ 2) * s2 + r ^ 2 * s1
  have fn : far2 atRest p ≠ 0 := by rw [f2]; positivity
  have k : farK atRest p = r⁻¹ := by rw [farK, f2, Real.sqrt_sq hr.le]
  have w : ∀ i : Fin 3, spinField (fun _ => ![0, 0, M]) atRest i.succ 0 p = -(2 * r⁻¹ ^ 3 * ((![0, 0, M] : Fin 3 → ℝ) (i + 1) * p (i + 2).succ - (![0, 0, M] : Fin 3 → ℝ) (i + 2) * p (i + 1).succ)) := fun i => by
    rw [(spinField_eq _ _ i 0 p).1, whirl, rest_d1 fn, rest_d1 fn, k, inSpace, inSpace, if_neg (Fin.succ_ne_zero _), if_neg (Fin.succ_ne_zero _)]; ring
  have w1 := w 0; have w2 := w 1; have w3 := w 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl] at w1 w2 w3
  rw [← hp, w1, w2, w3]
  have q1 : p 1 = r * Real.sin θ * Real.cos φ := by rw [hp]; rfl
  have q2 : p 2 = r * Real.sin θ * Real.sin φ := by rw [hp]; rfl
  have q3 : p 3 = r * Real.cos θ := by rw [hp]; rfl
  rw [q1, q2, q3]
  have sq : HasDerivAt (fun a : ℝ => a ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  have S : HasDerivAt (fun a : ℝ => r ^ 2 + a ^ 2 * Real.cos θ ^ 2) 0 0 := by simpa using (sq.mul_const (Real.cos θ ^ 2)).const_add (r ^ 2)
  have L : HasDerivAt (fun a : ℝ => r ^ 2 - 2 * M * r + a ^ 2) 0 0 := sq.const_add _
  have Sn : r ^ 2 + (0 : ℝ) ^ 2 * Real.cos θ ^ 2 ≠ 0 := by positivity
  have Ln : r ^ 2 - 2 * M * r + (0 : ℝ) ^ 2 ≠ 0 := by simpa using hD
  have e : (fun a => quad (kerrBL M a) ![t, r, θ, φ] ![u₀, u₁, u₂, u₃]) = fun a => -(1 - 2 * M * r / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2)) * u₀ ^ 2 - a * (4 * M * r * Real.sin θ ^ 2) / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) * (u₀ * u₃) + (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) / (r ^ 2 - 2 * M * r + a ^ 2) * u₁ ^ 2 +
      (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) * u₂ ^ 2 + Real.sin θ ^ 2 * (r ^ 2 + a ^ 2 + a ^ 2 * (2 * M * r * Real.sin θ ^ 2) / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2)) * u₃ ^ 2 := funext fun a => by
    rw [quad_kerrBL]; simp only [RH.QueensKerr.kerr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [e]
  have D := (((((((hasDerivAt_const (0 : ℝ) (2 * M * r)).fun_div S Sn).const_sub 1).fun_neg.mul_const (u₀ ^ 2)).fun_sub ((((hasDerivAt_id' (0 : ℝ)).mul_const (4 * M * r * Real.sin θ ^ 2)).fun_div S Sn).mul_const (u₀ * u₃))).fun_add ((S.fun_div L Ln).mul_const (u₁ ^ 2))).fun_add (S.mul_const (u₂ ^ 2))).fun_add
    ((((sq.const_add (r ^ 2)).fun_add ((sq.mul_const (2 * M * r * Real.sin θ ^ 2)).fun_div S Sn)).const_mul (Real.sin θ ^ 2)).mul_const (u₃ ^ 2))
  refine D.congr_deriv ?_
  simp
  field_simp
  linear_combination (4 * M * r * Real.sin θ ^ 2 * u₀ * u₃) * s2
end RH.PairWaves

end

#print axioms RH.PairWaves.rest_sizes
#print axioms RH.PairWaves.rest_third
#print axioms RH.PairWaves.drag_ricci
#print axioms RH.PairWaves.spin_at_rest
#print axioms RH.PairWaves.kerr_spin
