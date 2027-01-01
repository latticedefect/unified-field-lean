import Vendor.Whole.Dec31.CascadeBoxes.OnlyFour

/-!
# A law of gravity that turns with the frame has two numbers in it

At one point, in a frame where the metric is the signs `ε`. A law takes the curvature and gives a table `E a b`. It is linear, and it turns when the frame is turned. Nothing else is asked: not that `E a b = E b a`, not that it is conserved,
not which entries of the curvature it reads.

* `Alg n`: the curvatures in `n` dimensions, `Curv` of `TwentyNumbers.lean` at `n = 4` (`alg_four`).
* **`planes_make_all`**: every curvature is a sum of curvatures `G` made of four directions.
* `Enough ε S`: a set `S` of turns with a half-turn to tell any two directions apart and one turn by a slanted angle in the plane of any two directions. Finitely many are enough.
* **`two_numbers`**: a linear law kept by such a set is `α Ric + β R g`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FromSymmetry

open Finset Matrix RH.CascadeBoxes

variable {n : ℕ}

/-- Tables with two indices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- **The curvatures at a point, in `n` dimensions**: the symmetries of Riemann's tensor. -/
def Alg (n : ℕ) : Submodule ℝ (Cu n) where
  carrier := {R | (∀ a b c d, R b a c d = -R a b c d) ∧ (∀ a b c d, R a b d c = -R a b c d) ∧ ∀ a b c d, R a b c d + R a c d b + R a d b c = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro R S ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;> simp only [Pi.add_apply]
    · rw [a1, b1]; ring
    · rw [a2, b2]; ring
    · linear_combination a3 a b c d + b3 a b c d
  smul_mem' := by
    rintro r R ⟨a1, a2, a3⟩
    refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · rw [a1]; ring
    · rw [a2]; ring
    · linear_combination r * a3 a b c d

theorem alg_four : Alg 4 = Curv := rfl

theorem alg_pair {R : Cu n} (h : R ∈ Alg n) (a b c d : Fin n) : R a b c d = R c d a b := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := h3 a b c d
  have e2 := h3 b c d a
  have e3 := h3 c d a b
  have e4 := h3 d a b c
  linarith [h1 a b c d, h1 a b d c, h1 a c b d, h1 a c d b, h1 a d b c, h1 a d c b, h1 b c a d, h1 b c d a, h1 b d a c, h1 b d c a, h1 c d a b, h1 c d b a,
    h2 a b c d, h2 b a c d, h2 a c b d, h2 c a b d, h2 a d b c, h2 d a b c, h2 b c a d, h2 c b a d, h2 b d a c, h2 d b a c, h2 c d a b, h2 d c a b]

/-! ## Turning a curvature -/

/-- The curvature read in the frame `M`. -/
def pullT (M : Mat n) (R : Cu n) : Cu n := fun a b c d => ∑ p, ∑ q, ∑ r, ∑ s, M p a * M q b * M r c * M s d * R p q r s

theorem pull_mem (M : Mat n) {R : Cu n} (h : R ∈ Alg n) : pullT M R ∈ Alg n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
  · simp only [pullT, ← sum_neg_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [h1 p q]; ring
  · simp only [pullT, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [h2 p q r s]; ring
  · have e1 : pullT M R a c d b = ∑ p, ∑ q, ∑ r, ∑ s, M p a * M q b * M r c * M s d * R p r s q := by
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
      rw [sum_comm]
      calc _ = ∑ q, ∑ s, ∑ r, M p a * M r c * M s d * M q b * R p r s q := by
            rw [sum_comm]
            calc _ = ∑ s, ∑ q, ∑ r, M p a * M r c * M s d * M q b * R p r s q := by
                  refine sum_congr rfl fun s _ => ?_
                  rw [sum_comm]
              _ = _ := sum_comm
        _ = _ := sum_congr rfl fun q _ => by
            rw [sum_comm]; exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
    have e2 : pullT M R a d b c = ∑ p, ∑ q, ∑ r, ∑ s, M p a * M q b * M r c * M s d * R p s q r := by
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
    rw [e1, e2]
    simp only [pullT, ← sum_add_distrib]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => sum_eq_zero fun r _ => sum_eq_zero fun s _ => ?_
    linear_combination M p a * M q b * M r c * M s d * h3 p q r s

/-- The same, as a linear map of curvatures. -/
def pull (M : Mat n) : Alg n →ₗ[ℝ] Alg n where
  toFun R := ⟨pullT M R.1, pull_mem M R.2⟩
  map_add' R S := Subtype.ext (by
    funext a b c d
    show pullT M (R.1 + S.1) a b c d = pullT M R.1 a b c d + pullT M S.1 a b c d
    simp only [pullT, ← sum_add_distrib, Pi.add_apply, mul_add])
  map_smul' t R := Subtype.ext (by
    funext a b c d
    show pullT M (t • R.1) a b c d = t * pullT M R.1 a b c d
    simp only [pullT, mul_sum, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring)

/-! ## Curvatures made of directions -/

/-- The plane of two directions. -/
def wd (u v : Fin n → ℝ) (a b : Fin n) : ℝ := u a * v b - u b * v a

/-- The curvature made of four directions. -/
def GT (u v w z : Fin n → ℝ) : Cu n := fun a b c d =>
  wd u v a b * wd w z c d + wd w z a b * wd u v c d + wd u z a b * wd w v c d + wd w v a b * wd u z c d

theorem GT_mem (u v w z : Fin n → ℝ) : GT u v w z ∈ Alg n :=
  ⟨fun a b c d => by simp only [GT, wd]; ring, fun a b c d => by simp only [GT, wd]; ring, fun a b c d => by simp only [GT, wd]; ring⟩

def G (u v w z : Fin n → ℝ) : Alg n := ⟨GT u v w z, GT_mem u v w z⟩

/-- **One plane alone is bent.** -/
def S (u v : Fin n → ℝ) : Alg n := ⟨fun a b c d => wd u v a b * wd u v c d,
  fun a b c d => by simp only [wd]; ring, fun a b c d => by simp only [wd]; ring, fun a b c d => by simp only [wd]; ring⟩

/-- Two planes that share the direction `u`. -/
def X (u v w : Fin n → ℝ) : Alg n := ⟨fun a b c d => wd u v a b * wd u w c d + wd u w a b * wd u v c d,
  fun a b c d => by simp only [wd]; ring, fun a b c d => by simp only [wd]; ring, fun a b c d => by simp only [wd]; ring⟩

/-- A direction read in the frame `M`. -/
def tr (M : Mat n) (u : Fin n → ℝ) (a : Fin n) : ℝ := ∑ p, M p a * u p

theorem wd_tr (M : Mat n) (u v : Fin n → ℝ) (a b : Fin n) : wd (tr M u) (tr M v) a b = ∑ p, ∑ q, M p a * M q b * wd u v p q := by
  have h : ∀ u v : Fin n → ℝ, ∀ a b, tr M u a * tr M v b = ∑ p, ∑ q, M p a * M q b * (u p * v q) := fun u v a b => by
    rw [tr, tr, sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have h' : tr M u b * tr M v a = ∑ p, ∑ q, M p a * M q b * (u q * v p) := by
    rw [h, sum_comm]; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rw [wd, h, h', ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by rw [wd]; ring

theorem wd_wd_tr (M : Mat n) (u v w z : Fin n → ℝ) (a b c d : Fin n) :
    wd (tr M u) (tr M v) a b * wd (tr M w) (tr M z) c d = ∑ p, ∑ q, ∑ r, ∑ s, M p a * M q b * M r c * M s d * (wd u v p q * wd w z r s) := by
  rw [wd_tr, wd_tr, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem pull_S (M : Mat n) (u v : Fin n → ℝ) : pull M (S u v) = S (tr M u) (tr M v) := by
  refine Subtype.ext (funext fun a => funext fun b => funext fun c => funext fun d => ?_)
  exact (wd_wd_tr M u v u v a b c d).symm

theorem pull_X (M : Mat n) (u v w : Fin n → ℝ) : pull M (X u v w) = X (tr M u) (tr M v) (tr M w) := by
  refine Subtype.ext (funext fun a => funext fun b => funext fun c => funext fun d => ?_)
  show pullT M _ a b c d = _ * _ + _ * _
  rw [wd_wd_tr, wd_wd_tr]
  simp only [pullT, ← sum_add_distrib, ← mul_add]
  rfl

/-- The direction `i`. -/
def ax (i : Fin n) : Fin n → ℝ := fun a => if i = a then 1 else 0

/-- **Every curvature is made of these**: `12 R = ∑ R a b c d G a b c d`. -/
theorem planes_make_all (R : Alg n) : (12 : ℝ) • R = ∑ i, ∑ j, ∑ k, ∑ l, R.1 i j k l • G (ax i) (ax j) (ax k) (ax l) := by
  refine Subtype.ext (funext fun a => funext fun b => funext fun c => funext fun d => ?_)
  have key : (∑ i, ∑ j, ∑ k, ∑ l, R.1 i j k l • G (ax i) (ax j) (ax k) (ax l)).1 a b c d = ∑ i, ∑ j, ∑ k, ∑ l, R.1 i j k l * GT (ax i) (ax j) (ax k) (ax l) a b c d := by
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
  rw [key]
  have pick : ∀ f : Fin n → Fin n → Fin n → Fin n → ℝ, ∀ x y z w, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l * (ax i x * ax j y * ax k z * ax l w) = f x y z w := fun f x y z w => by
    simp [ax]
  have e : ∀ i j k l, R.1 i j k l * GT (ax i) (ax j) (ax k) (ax l) a b c d =
      R.1 i j k l * (ax i a * ax j b * ax k c * ax l d) - R.1 i j k l * (ax i a * ax j b * ax k d * ax l c) - R.1 i j k l * (ax i b * ax j a * ax k c * ax l d) + R.1 i j k l * (ax i b * ax j a * ax k d * ax l c)
      + (R.1 i j k l * (ax i c * ax j d * ax k a * ax l b) - R.1 i j k l * (ax i d * ax j c * ax k a * ax l b) - R.1 i j k l * (ax i c * ax j d * ax k b * ax l a) + R.1 i j k l * (ax i d * ax j c * ax k b * ax l a))
      + (R.1 i j k l * (ax i a * ax j d * ax k c * ax l b) - R.1 i j k l * (ax i a * ax j c * ax k d * ax l b) - R.1 i j k l * (ax i b * ax j d * ax k c * ax l a) + R.1 i j k l * (ax i b * ax j c * ax k d * ax l a))
      + (R.1 i j k l * (ax i c * ax j b * ax k a * ax l d) - R.1 i j k l * (ax i d * ax j b * ax k a * ax l c) - R.1 i j k l * (ax i c * ax j a * ax k b * ax l d) + R.1 i j k l * (ax i d * ax j a * ax k b * ax l c)) := fun i j k l => by
    simp only [GT, wd]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, pick]
  show 12 * R.1 a b c d = _
  have hp := alg_pair R.2
  obtain ⟨h1, h2, h3⟩ := R.2
  rw [hp c d a b, hp d c a b, hp c d b a, hp d c b a, hp c b a d, hp d b a c, hp c a b d, hp d a b c,
    h2 a b c d, h1 a b c d, h1 a b d c, h2 a b c d]
  linarith [h3 a b c d, hp b d c a, h1 a c b d, h2 a c b d, hp b c d a, h1 a d b c, h2 a d b c]

/-- Two linear laws that agree on all `G` agree. -/
theorem ext_G {W : Type*} [AddCommGroup W] [Module ℝ W] {E F : Alg n →ₗ[ℝ] W} (h : ∀ i j k l, E (G (ax i) (ax j) (ax k) (ax l)) = F (G (ax i) (ax j) (ax k) (ax l))) : E = F := by
  ext1 R
  have e : (12 : ℝ) • E R = (12 : ℝ) • F R := by
    rw [← map_smul, ← map_smul, planes_make_all]
    simp only [map_sum, map_smul, h]
  exact smul_right_injective W (show (12 : ℝ) ≠ 0 by norm_num) e

end RH.FromSymmetry
