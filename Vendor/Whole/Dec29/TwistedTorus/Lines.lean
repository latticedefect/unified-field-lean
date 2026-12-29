import Vendor.Whole.Dec29.TwistedTorus.Linear
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Going round a circle of `n` points

* `line_const`: a function on `ℤ/n` that does not change except across the wall is constant. `line_wall`: if it changes by an operation there, the operation fixes it.
* `Frm P ρ`: an operation `P` on fields of group elements of the form `(P φ)(x) = A(x) φ(ρ x) D(x)`; closed under composition (`Frm.comp`, `Frm.iterate`).
* **`sign_round`**: if `P Q φ = σ · Q P φ` for central signs `σ`, then `Pʲ Q φ = (∏_{i<j} σ ∘ ρ_Pⁱ) · Q Pʲ φ`.
* `quat_pair`: two unit quaternions that anticommute are `c i c⁻¹`, `c j c⁻¹` for one `c`. `central_of_pair`: what commutes with both is `±1`.

Why it is here: the zeros of the twisted action are found from the holonomies round the four circles of the box.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTorus

open StatementsV3
open scoped Quaternion

/-- The last point of the circle, where the wall is. -/
def lastPt {n : ℕ} (i : Fin n) : Prop := (i : ℕ) + 1 = n

instance {n : ℕ} (i : Fin n) : Decidable (lastPt i) := inferInstanceAs (Decidable ((i : ℕ) + 1 = n))

theorem rot_val {n : ℕ} {i : Fin n} (h : ¬ lastPt i) : (finRotate n i : ℕ) = i + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  refine coe_finRotate_of_ne_last fun h' => h ?_
  rw [h', lastPt, Fin.val_last]

theorem rot_last {n : ℕ} {i : Fin n} (h : lastPt i) : (finRotate n i : ℕ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  have : i = Fin.last m := Fin.ext (by unfold lastPt at h; rw [Fin.val_last]; omega)
  rw [this, finRotate_last, Fin.val_zero]

/-- A function that does not change off the wall is constant. -/
theorem line_const {n : ℕ} [NeZero n] {β : Sort*} {f : Fin n → β} (h : ∀ i, ¬ lastPt i → f (finRotate n i) = f i) (i : Fin n) : f i = f 0 := by
  have key : ∀ (k : ℕ) (hk : k < n), f ⟨k, hk⟩ = f 0 := fun k => by
    induction k with
    | zero => intro hk; congr 1
    | succ k ih =>
      intro hk
      have hl : ¬ lastPt (⟨k, by omega⟩ : Fin n) := by unfold lastPt; simp only; omega
      have h1 := h _ hl
      have e : finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := Fin.ext (rot_val hl)
      rw [e] at h1
      rw [h1, ih]
  exact key i i.2

/-- Across the wall it comes back to where it started. -/
theorem line_wall {n : ℕ} [NeZero n] {β : Sort*} {f : Fin n → β} (h : ∀ i, ¬ lastPt i → f (finRotate n i) = f i) {i : Fin n} (hi : lastPt i) : f (finRotate n i) = f i := by
  rw [line_const h (finRotate n i), line_const h i]

/-! ## Operations on fields of group elements -/

variable {X : Type}

/-- `(P φ)(x) = A(x) φ(ρ x) D(x)`. -/
def Frm (P : (X → SUN 2) → X → SUN 2) (ρ : X → X) : Prop := ∃ A D : X → SUN 2, ∀ φ x, P φ x = A x * φ (ρ x) * D x

theorem Frm.comp {P Q : (X → SUN 2) → X → SUN 2} {ρ σ : X → X} (hP : Frm P ρ) (hQ : Frm Q σ) : Frm (P ∘ Q) (σ ∘ ρ) := by
  obtain ⟨A, D, h⟩ := hP
  obtain ⟨A', D', h'⟩ := hQ
  exact ⟨fun x => A x * A' (ρ x), fun x => D' (ρ x) * D x, fun φ x => by simp only [Function.comp_apply, h, h']; group⟩

theorem Frm.id : Frm (_root_.id : (X → SUN 2) → X → SUN 2) _root_.id := ⟨fun _ => 1, fun _ => 1, fun φ x => by simp⟩

theorem Frm.iterate {P : (X → SUN 2) → X → SUN 2} {ρ : X → X} (hP : Frm P ρ) (n : ℕ) : Frm P^[n] ρ^[n] := by
  induction n with
  | zero => exact Frm.id
  | succ n ih =>
    rw [Function.iterate_succ', Function.iterate_succ]
    exact hP.comp ih

/-- Central signs pass through an operation. -/
theorem Frm.sign {P : (X → SUN 2) → X → SUN 2} {ρ : X → X} (hP : Frm P ρ) {σ : X → SUN 2} (hσ : ∀ x g, σ x * g = g * σ x) (φ : X → SUN 2) (x : X) :
    P (fun y => σ y * φ y) x = σ (ρ x) * P φ x := by
  obtain ⟨A, D, h⟩ := hP
  rw [h, h, ← mul_assoc (A x), ← hσ (ρ x) (A x)]
  simp only [mul_assoc]

/-- The signs met on `j` steps of `ρ`. -/
def sg (σ : X → SUN 2) (ρ : X → X) : ℕ → X → SUN 2
  | 0, _ => 1
  | j + 1, x => σ x * sg σ ρ j (ρ x)

theorem sg_central {σ : X → SUN 2} (hσ : ∀ x g, σ x * g = g * σ x) (ρ : X → X) (j : ℕ) (x : X) (g : SUN 2) : sg σ ρ j x * g = g * sg σ ρ j x := by
  induction j generalizing x with
  | zero => simp [sg]
  | succ j ih => rw [sg, mul_assoc, ih, ← mul_assoc, hσ, mul_assoc]

/-- **Signs gathered on the way round.** -/
theorem sign_round {P Q : (X → SUN 2) → X → SUN 2} {ρ : X → X} (hP : Frm P ρ) {σ : X → SUN 2} (hσ : ∀ x g, σ x * g = g * σ x) (h : ∀ φ x, P (Q φ) x = σ x * Q (P φ) x) (j : ℕ) (φ : X → SUN 2) (x : X) :
    P^[j] (Q φ) x = sg σ ρ j x * Q (P^[j] φ) x := by
  induction j generalizing x with
  | zero => simp [sg]
  | succ j ih =>
    rw [Function.iterate_succ', Function.comp_apply, Function.comp_apply, show P^[j] (Q φ) = fun y => sg σ ρ j y * Q (P^[j] φ) y from funext ih,
      hP.sign (sg_central hσ ρ j), h, sg, ← mul_assoc, sg_central hσ]

/-- Once round a circle a sign on the wall is met once. -/
theorem sg_wall {n : ℕ} {p : X → Fin n} {ρ : X → X} (hp : ∀ x, p (ρ x) = finRotate n (p x)) {σ w : X → SUN 2} (hw : ∀ x, w (ρ x) = w x) (hσ : ∀ x, σ x = if lastPt (p x) then w x else 1) (x : X) :
    sg σ ρ n x = w x := by
  have key : ∀ j, j ≤ n → ∀ x, sg σ ρ j x = if n ≤ (p x : ℕ) + j then w x else 1 := by
    intro j
    induction j with
    | zero => intro _ x; rw [sg, if_neg]; have := (p x).2; omega
    | succ j ih =>
      intro hj x
      rw [sg, ih (by omega), hσ, hw, hp]
      by_cases hl : lastPt (p x)
      · rw [rot_last hl, if_pos hl, if_neg (by omega), if_pos (by unfold lastPt at hl; omega), mul_one]
      · rw [rot_val hl, if_neg hl, one_mul]
        refine if_congr ?_ rfl rfl
        omega
  rw [key n le_rfl x, if_pos (by omega)]

/-- An operation with explicit factors on the right, repeated. -/
theorem frm_line {P : (X → SUN 2) → X → SUN 2} {ρ : X → X} {A σ : X → SUN 2} (h : ∀ φ x, P φ x = A x * φ (ρ x) * (σ x)⁻¹) (j : ℕ) :
    ∃ A' : X → SUN 2, ∀ φ x, P^[j] φ x = A' x * φ (ρ^[j] x) * (sg σ ρ j x)⁻¹ := by
  induction j with
  | zero => exact ⟨fun _ => 1, fun φ x => by simp [sg]⟩
  | succ j ih =>
    obtain ⟨A', h'⟩ := ih
    refine ⟨fun x => A x * A' (ρ x), fun φ x => ?_⟩
    rw [Function.iterate_succ', Function.comp_apply, h, h', Function.iterate_succ, Function.comp_apply, sg]
    group

/-- `k` steps from the first point reach the point `k`. -/
theorem rot_iter {n : ℕ} [NeZero n] (i : Fin n) : (finRotate n)^[(i : ℕ)] 0 = i := by
  have key : ∀ k (hk : k < n), (finRotate n)^[k] 0 = ⟨k, hk⟩ := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ', Function.comp_apply, ih (by omega)]
      exact Fin.ext (rot_val (by unfold lastPt; simp only; omega))
  exact key i i.2

/-- `n` steps go once round. -/
theorem rot_round (n : ℕ) [NeZero n] : (finRotate n)^[n] 0 = 0 := by
  have hn : 0 < n := NeZero.pos n
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := rot_iter (⟨m, by omega⟩ : Fin n)
  have h2 : (finRotate n)^[n] 0 = finRotate n ((finRotate n)^[m] 0) := by
    have h3 : (finRotate n)^[m + 1] 0 = finRotate n ((finRotate n)^[m] 0) := Function.iterate_succ_apply' _ _ _
    have h4 : (finRotate n)^[n] 0 = (finRotate n)^[m + 1] 0 := congrArg (fun k => (finRotate n)^[k] 0) hm
    exact h4.trans h3
  rw [h2, h1]
  refine Fin.ext ?_
  rw [rot_last (by unfold lastPt; simp only; omega)]; rfl

/-! ## Two anticommuting elements -/

open RH.SharedLink RH.OneBox

/-- The unit `i`. -/
def eI : SUN 2 := su2 0 1 0 0 (by norm_num)
/-- The unit `j`. -/
def eJ : SUN 2 := su2 0 0 1 0 (by norm_num)

theorem su_ext {g h : SUN 2} (e0 : c0 g = c0 h) (e1 : c1 g = c1 h) (e2 : c2 g = c2 h) (e3 : c3 g = c3 h) : g = h :=
  qu_injective (by unfold qu; rw [e0, e1, e2, e3])

theorem cI : c0 eI = 0 ∧ c1 eI = 1 ∧ c2 eI = 0 ∧ c3 eI = 0 := ⟨rfl, rfl, rfl, rfl⟩
theorem cJ : c0 eJ = 0 ∧ c1 eJ = 0 ∧ c2 eJ = 1 ∧ c3 eJ = 0 := ⟨rfl, rfl, rfl, rfl⟩

theorem qu_negOne : qu negOne = -1 := by
  have h : ((negOne : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl
  apply Quaternion.ext <;> simp [qu, c0, c1, c2, c3, h]

theorem qu_negOne_mul (g : SUN 2) : qu (negOne * g) = -qu g := by rw [qu_mul, qu_negOne, neg_one_mul]

theorem cN : c0 negOne = -1 ∧ c1 negOne = 0 ∧ c2 negOne = 0 ∧ c3 negOne = 0 := by
  have h : ((negOne : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c0, c1, c2, c3, h]

theorem c1' : c0 (1 : SUN 2) = 1 ∧ c1 (1 : SUN 2) = 0 ∧ c2 (1 : SUN 2) = 0 ∧ c3 (1 : SUN 2) = 0 := by
  have h : ((1 : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c0, c1, c2, c3, h]

theorem eI_eJ : eI * eJ = negOne * (eJ * eI) := by
  obtain ⟨a0, a1, a2, a3⟩ := cI
  obtain ⟨b0, b1, b2, b3⟩ := cJ
  obtain ⟨n0, n1, n2, n3⟩ := cN
  refine su_ext ?_ ?_ ?_ ?_ <;> simp only [c0_mul, c1_mul, c2_mul, c3_mul, a0, a1, a2, a3, b0, b1, b2, b3, n0, n1, n2, n3] <;> norm_num

/-- What commutes with `i` and `j` is `±1`. -/
theorem central_units {g : SUN 2} (h1 : g * eI = eI * g) (h2 : g * eJ = eJ * g) : g = 1 ∨ g = negOne := by
  obtain ⟨a0, a1, a2, a3⟩ := cI
  obtain ⟨b0, b1, b2, b3⟩ := cJ
  obtain ⟨n0, n1, n2, n3⟩ := cN
  obtain ⟨o0, o1, o2, o3⟩ := c1'
  have k1 := congrArg c3 h1
  have k2 := congrArg c2 h1
  have k3 := congrArg c3 h2
  simp only [c2_mul, c3_mul, a0, a1, a2, a3, b0, b1, b2, b3, mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub] at k1 k2 k3
  have d2 : c2 g = 0 := by linarith
  have d3 : c3 g = 0 := by linarith
  have d1 : c1 g = 0 := by linarith
  have hn := sum_sq g
  rw [d1, d2, d3] at hn
  have h4 : (c0 g - 1) * (c0 g + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h4 with h | h
  · exact Or.inl (su_ext (by rw [o0]; linarith) (by rw [o1, d1]) (by rw [o2, d2]) (by rw [o3, d3]))
  · exact Or.inr (su_ext (by rw [n0]; linarith) (by rw [n1, d1]) (by rw [n2, d2]) (by rw [n3, d3]))

/-- An element that anticommutes with another squares to `−1`. -/
theorem sq_of_anti {A B : SUN 2} (h : A * B = negOne * (B * A)) : qu A * qu A = -1 := by
  have h1 : qu A * qu B = -(qu B * qu A) := by rw [← qu_mul, h, qu_negOne_mul, qu_mul]
  have tr : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by rw [Quaternion.re_mul, Quaternion.re_mul]; ring
  have h2 : (qu A).re = 0 := by
    have e1 : (qu A * qu B * star (qu B)).re = (qu A).re := by rw [mul_assoc, Bg.qu_mul_star, mul_one]
    have e2 : (-(qu B * qu A) * star (qu B)).re = -(qu A).re := by rw [neg_mul, Quaternion.re_neg, tr, ← mul_assoc, Bg.star_qu_mul, one_mul]
    rw [h1, e2] at e1
    linarith
  have h3 : star (qu A) = -qu A := by
    apply Quaternion.ext <;> simp [h2]
  have h4 := Bg.star_qu_mul A
  rw [h3, neg_mul] at h4
  rw [← h4, neg_neg]

/-- **Two anticommuting elements are `i` and `j` in some frame.** -/
theorem quat_pair {A B : SUN 2} (h : A * B = negOne * (B * A)) : ∃ c : SUN 2, A * c = c * eI ∧ B * c = c * eJ := by
  have hAA := sq_of_anti h
  have h' : B * A = negOne * (A * B) := by rw [h, ← mul_assoc, negOne_sq, one_mul]
  have hBB := sq_of_anti h'
  have hAB : qu A * qu B = -(qu B * qu A) := by rw [← qu_mul, h, qu_negOne_mul, qu_mul]
  set a := qu A
  set b := qu B
  set i : ℍ[ℝ] := qu eI with hi
  set j : ℍ[ℝ] := qu eJ with hj
  have hii : i * i = -1 := sq_of_anti eI_eJ
  have hjj : j * j = -1 := sq_of_anti (show eJ * eI = negOne * (eI * eJ) by rw [eI_eJ, ← mul_assoc, negOne_sq, one_mul])
  have hij : i * j = -(j * i) := by rw [hi, hj, ← qu_mul, eI_eJ, qu_negOne_mul, qu_mul]
  -- the frame built on a quaternion `v`
  let C : ℍ[ℝ] → ℍ[ℝ] := fun v => v - a * v * i - b * v * j - a * b * v * (i * j)
  have hCa : ∀ v, a * C v = C v * i := fun v => by
    have e1 : a * C v = a * v - (a * a) * v * i - a * b * v * j - (a * a) * b * v * (i * j) := by simp only [C, mul_sub, mul_assoc]
    have e2 : C v * i = v * i - a * v * (i * i) - b * v * (j * i) - a * b * v * ((i * j) * i) := by simp only [C, sub_mul, mul_assoc]
    have e3 : (i * j) * i = j := by rw [hij, neg_mul, mul_assoc, hii, mul_neg, mul_one, neg_neg]
    have e4 : j * i = -(i * j) := by rw [hij, neg_neg]
    rw [e1, e2, e3, e4, hAA, hii]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    abel
  have hCb : ∀ v, b * C v = C v * j := fun v => by
    have e0 : b * a = -(a * b) := by rw [hAB, neg_neg]
    have e1 : b * C v = b * v - (b * a) * v * i - (b * b) * v * j - (b * a) * b * v * (i * j) := by simp only [C, mul_sub, mul_assoc]
    have e2 : C v * j = v * j - a * v * (i * j) - b * v * (j * j) - a * b * v * ((i * j) * j) := by simp only [C, sub_mul, mul_assoc]
    have e3 : (i * j) * j = -i := by rw [mul_assoc, hjj, mul_neg, mul_one]
    have e4 : (b * a) * b = a := by rw [e0, neg_mul, mul_assoc, hBB, mul_neg, mul_one, neg_neg]
    rw [e1, e2, e3, e4, e0, hBB, hjj]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    abel
  -- one of four is not zero
  have hne : ∃ v, C v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hs : C 1 - C i * i - C j * j - C (i * j) * (i * j) = 4 := by
      have k1 : (i * j) * (i * j) = -1 := by
        calc (i * j) * (i * j) = i * (j * i) * j := by simp only [mul_assoc]
          _ = i * (-(i * j)) * j := by rw [show j * i = -(i * j) by rw [hij, neg_neg]]
          _ = -((i * i) * (j * j)) := by simp only [mul_neg, neg_mul, mul_assoc]
          _ = -1 := by rw [hii, hjj]; norm_num
      have k2 : j * i = -(i * j) := by rw [hij, neg_neg]
      have k3 : i * (i * j) = -j := by rw [← mul_assoc, hii, neg_one_mul]
      have k4 : (i * j) * i = j := by rw [hij, neg_mul, mul_assoc, hii, mul_neg, mul_one, neg_neg]
      have k5 : j * (i * j) = i := by rw [← mul_assoc, k2, neg_mul, mul_assoc, hjj, mul_neg, mul_one, neg_neg]
      have k6 : (i * j) * j = -i := by rw [mul_assoc, hjj, mul_neg, mul_one]
      have q1 : C i * i = -1 + a * i - b * j - a * b * (i * j) := by
        have : C i * i = i * i - a * (i * i) * i - b * ((i * j) * i) - a * b * (i * ((i * j) * i)) := by simp only [C, sub_mul, mul_assoc]
        rw [this, hii, k4]; simp only [mul_neg, neg_mul, mul_one]; abel
      have q2 : C j * j = -1 - a * i + b * j - a * b * (i * j) := by
        have : C j * j = j * j - a * ((j * i) * j) - b * (j * j) * j - a * b * ((j * (i * j)) * j) := by simp only [C, sub_mul, mul_assoc]
        rw [this, hjj, k2, k5, neg_mul, k6]; simp only [mul_neg, neg_mul, mul_one, neg_neg]; abel
      have q3 : C (i * j) * (i * j) = -1 - a * i - b * j + a * b * (i * j) := by
        have : C (i * j) * (i * j) = (i * j) * (i * j) - a * (((i * j) * i) * (i * j)) - b * (((i * j) * j) * (i * j)) - a * b * (((i * j) * (i * j)) * (i * j)) := by
          simp only [C, sub_mul, mul_assoc]
        rw [this, k1, k4, k5, k6, neg_mul, k3]; simp only [mul_neg, neg_mul, one_mul, neg_neg]; abel
      have q0 : C 1 = 1 - a * i - b * j - a * b * (i * j) := by simp only [C, mul_one]
      rw [q0, q1, q2, q3, show (4 : ℍ[ℝ]) = 1 + 1 + 1 + 1 by norm_num]
      abel
    rw [hcon, hcon, hcon, hcon, zero_mul, zero_mul, zero_mul, sub_zero, sub_zero, sub_zero] at hs
    have h5 := congrArg (fun q : ℍ[ℝ] => q.re) hs
    have h6 : (4 : ℍ[ℝ]).re = 4 := by rw [show (4 : ℍ[ℝ]) = ((4 : ℝ) : ℍ[ℝ]) by norm_cast, Quaternion.re_coe]
    simp only [h6, Quaternion.re_zero] at h5
    norm_num at h5
  obtain ⟨v, hv⟩ := hne
  refine ⟨rt (C v), qu_injective ?_, qu_injective ?_⟩
  · rw [qu_mul, qu_mul, qu_rt hv, mul_smul_comm, smul_mul_assoc, hCa]
  · rw [qu_mul, qu_mul, qu_rt hv, mul_smul_comm, smul_mul_assoc, hCb]

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.sign_round
#print axioms RH.TwistedTorus.quat_pair
#print axioms RH.TwistedTorus.central_units
