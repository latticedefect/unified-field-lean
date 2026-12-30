import Vendor.Whole.Dec29.FractalFabric.Phase

/-!
# The charge of the straight path is an odd multiple of `2π²`

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

On the straight path every face near the layer is a rotation about the axis by a small angle, and away from the layer the path does not move. So the charge is, up to small terms, the sum of the products of the angles of crossed faces; and that sum is twice the flux that ends in the layer, times the angle there.

* `near_way`: the ways round one site differ from the first by at most six curls.
* `two_turns`: the product of two small rotations about one axis, less one, is minus the product of the angles.
* `six_terms`: the signed sum over the directions, written out.
* **`tally`**: the charge is at least `16π²` in size, less a small multiple of the cost.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset Real

/-! ## All ways are nearly one -/

lemma chain6 {p0 p1 p2 p3 p4 p5 p6 : Q} {r : ℝ} (h1 : ‖p0 - p1‖ ≤ r) (h2 : ‖p1 - p2‖ ≤ r) (h3 : ‖p2 - p3‖ ≤ r) (h4 : ‖p3 - p4‖ ≤ r) (h5 : ‖p4 - p5‖ ≤ r) (h6 : ‖p5 - p6‖ ≤ r) : ‖p0 - p6‖ ≤ 6 * r := by
  have k1 := norm_sub_le_norm_sub_add_norm_sub p0 p1 p6
  have k2 := norm_sub_le_norm_sub_add_norm_sub p1 p2 p6
  have k3 := norm_sub_le_norm_sub_add_norm_sub p2 p3 p6
  have k4 := norm_sub_le_norm_sub_add_norm_sub p3 p4 p6
  have k5 := norm_sub_le_norm_sub_add_norm_sub p4 p5 p6
  linarith

lemma chain_srt {X : Type*} (g : X → Q) (s1 s2 s3 : X → X) {r : ℝ} (h1 : ∀ t, ‖g t - g (s1 t)‖ ≤ r) (h2 : ∀ t, ‖g t - g (s2 t)‖ ≤ r) (h3 : ∀ t, ‖g t - g (s3 t)‖ ≤ r) (t : X) :
    ‖g t - g (s1 (s2 (s1 (s3 (s2 (s1 t))))))‖ ≤ 6 * r := chain6 (h1 _) (h2 _) (h3 _) (h1 _) (h2 _) (h1 _)

section ways

variable {A : Type*} [AddCommGroup A] (e : Fin 4 → A) {W : A → Fin 4 → Q} (hW : ∀ x μ, ‖W x μ‖ = 1) {ς : ℝ} (hς : ∀ a b x, ‖curl e W a b x‖ ≤ ς)
include hW hς

lemma word_01 (x : A) (a b c d : Fin 4) : ‖word e W x a b c d - word e W x (min a b) (max a b) c d‖ ≤ ς := by
  have h0 : 0 ≤ ς := (norm_nonneg _).trans (hς 0 0 x)
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, sub_self, norm_zero]; exact h0
  · rw [min_eq_right h, max_eq_left h]
    have h1 : word e W x a b c d - word e W x b a c d = curl e W a b x * W (x + e a + e b) c * W (x + e a + e b + e c) d := by
      unfold word curl; rw [show x + e b + e a = x + e a + e b by abel]; noncomm_ring
    rw [h1, norm_mul, norm_mul, hW, hW, mul_one, mul_one]; exact hς _ _ _

lemma word_12 (x : A) (a b c d : Fin 4) : ‖word e W x a b c d - word e W x a (min b c) (max b c) d‖ ≤ ς := by
  have h0 : 0 ≤ ς := (norm_nonneg _).trans (hς 0 0 x)
  rcases le_total b c with h | h
  · rw [min_eq_left h, max_eq_right h, sub_self, norm_zero]; exact h0
  · rw [min_eq_right h, max_eq_left h]
    have h1 : word e W x a b c d - word e W x a c b d = W x a * curl e W b c (x + e a) * W (x + e a + e b + e c) d := by
      unfold word curl; rw [show x + e a + e c + e b = x + e a + e b + e c by abel]; noncomm_ring
    rw [h1, norm_mul, norm_mul, hW, hW, one_mul, mul_one]; exact hς _ _ _

lemma word_23 (x : A) (a b c d : Fin 4) : ‖word e W x a b c d - word e W x a b (min c d) (max c d)‖ ≤ ς := by
  have h0 : 0 ≤ ς := (norm_nonneg _).trans (hς 0 0 x)
  rcases le_total c d with h | h
  · rw [min_eq_left h, max_eq_right h, sub_self, norm_zero]; exact h0
  · rw [min_eq_right h, max_eq_left h]
    have h1 : word e W x a b c d - word e W x a b d c = W x a * W (x + e a) b * curl e W c d (x + e a + e b) := by
      unfold word curl; noncomm_ring
    rw [h1, norm_mul, norm_mul, hW, hW, one_mul, one_mul]; exact hς _ _ _

omit hW hς in
/-- Four directions in order, two neighbours sorted. -/
def srt1 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (min t.1 t.2.1, max t.1 t.2.1, t.2.2.1, t.2.2.2)
omit hW hς in
/-- The middle two sorted. -/
def srt2 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (t.1, min t.2.1 t.2.2.1, max t.2.1 t.2.2.1, t.2.2.2)
omit hW hς in
/-- The last two sorted. -/
def srt3 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (t.1, t.2.1, min t.2.2.1 t.2.2.2, max t.2.2.1 t.2.2.2)

/-- **All ways are nearly one.** -/
lemma near_way (x : A) {a b c d : Fin 4} (h : lc a b c d ≠ 0) : ‖word e W x a b c d - way e W x‖ ≤ 6 * ς := by
  have srt : ∀ a b c d : Fin 4, lcz a b c d ≠ 0 → srt1 (srt2 (srt1 (srt3 (srt2 (srt1 (a, b, c, d)))))) = (0, 1, 2, 3) := by decide +kernel
  have k := chain_srt (fun t : Fin 4 × Fin 4 × Fin 4 × Fin 4 => word e W x t.1 t.2.1 t.2.2.1 t.2.2.2) srt1 srt2 srt3 (r := ς)
    (fun t => by unfold srt1; dsimp only; exact word_01 e hW hς x _ _ _ _) (fun t => by unfold srt2; dsimp only; exact word_12 e hW hς x _ _ _ _) (fun t => by unfold srt3; dsimp only; exact word_23 e hW hς x _ _ _ _) (a, b, c, d)
  rw [srt a b c d (lcz_ne h)] at k
  exact k

end ways

/-! ## Two small rotations about one axis -/

lemma IsAxis.E_first {n : Q} (h : IsAxis n) {y : ℝ} (hy : |y| ≤ 1) : ‖1 - E (-y) n - y • n‖ ≤ y ^ 2 := by
  have e1 : 1 - E (-y) n - y • n = ((1 - cos y : ℝ) : Q) + (sin y - y) • n := by unfold E; rw [cos_neg, sin_neg]; push_cast; module
  have h1 : 0 ≤ 1 - cos y ∧ 1 - cos y ≤ y ^ 2 / 2 := ⟨by linarith [cos_le_one y], by linarith [one_sub_sq_div_two_le_cos (x := y)]⟩
  have h2 : |sin y - y| ≤ y ^ 2 / 2 := by
    have h3 := Real.sin_bound hy
    have h4 : |sin y - y| ≤ |sin y - (y - y ^ 3 / 6)| + |y ^ 3 / 6| := by
      rw [show sin y - y = (sin y - (y - y ^ 3 / 6)) - y ^ 3 / 6 by ring]; exact abs_sub _ _
    have h5 : |y ^ 3 / 6| = |y| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
    have h6 := abs_nonneg y
    have h7 : |y| ^ 3 ≤ |y| ^ 2 := pow_le_pow_of_le_one h6 hy (by norm_num)
    have h8 : |y| ^ 5 ≤ |y| ^ 2 := pow_le_pow_of_le_one h6 hy (by norm_num)
    rw [← sq_abs y]; linarith [sq_nonneg |y|]
  refine le_of_sq_le_sq ?_ (sq_nonneg y)
  rw [e1, sq_split _ _ h.re, h.unit, ← sq_abs (sin y - y)]
  nlinarith [abs_nonneg (sin y - y), sq_nonneg y, mul_le_mul h1.2 h1.2 h1.1 (by positivity), mul_le_mul h2 h2 (abs_nonneg _) (by positivity)]

/-- **The product of two small rotations about one axis.** -/
lemma two_turns {n : Q} (h : IsAxis n) {y y' : ℝ} (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) {M : Q} {δ : ℝ} (hM : ‖M - 1‖ ≤ δ) :
    |((1 - E (-y) n) * (1 - E (-y') n) * M).re + y * y'| ≤ |y| * |y'| * (|y| + |y'| + |y| * |y'| + δ) := by
  set r := 1 - E (-y) n - y • n with hr
  set r' := 1 - E (-y') n - y' • n with hr'
  have h1 := h.E_first hy
  have h2 := h.E_first hy'
  rw [← sq_abs] at h1 h2
  have a0 := abs_nonneg y
  have a1 := abs_nonneg y'
  have e1 : (1 - E (-y) n) * (1 - E (-y') n) = -((y * y' : ℝ) : Q) + (y • n * r' + r * (y' • n) + r * r') := by
    have : (y • n) * (y' • n) = -((y * y' : ℝ) : Q) := by rw [smul_mul_smul_comm, h.sq, smul_neg, ← real_comm, mul_one]
    rw [← this, hr, hr']; noncomm_ring
  have n1 : ∀ z : ℝ, ‖1 - E (-z) n‖ ≤ |z| := fun z => by rw [norm_sub_rev]; exact (h.E_near _).trans_eq (abs_neg z)
  have e2 : ((1 - E (-y) n) * (1 - E (-y') n) * M).re + y * y' = (y • n * r' + r * (y' • n) + r * r').re + ((1 - E (-y) n) * (1 - E (-y') n) * (M - 1)).re := by
    have : (1 - E (-y) n) * (1 - E (-y') n) * M = (1 - E (-y) n) * (1 - E (-y') n) + (1 - E (-y) n) * (1 - E (-y') n) * (M - 1) := by noncomm_ring
    rw [this, Quaternion.re_add]
    conv_lhs => rw [e1]
    rw [Quaternion.re_add, Quaternion.re_neg, Quaternion.re_coe, ← e1]; ring
  rw [e2]
  have n2 : ‖y • n‖ = |y| := by rw [norm_smul, h.unit, mul_one, Real.norm_eq_abs]
  have n3 : ‖y' • n‖ = |y'| := by rw [norm_smul, h.unit, mul_one, Real.norm_eq_abs]
  have b1 : ‖y • n * r' + r * (y' • n) + r * r'‖ ≤ |y| * |y'| ^ 2 + |y| ^ 2 * |y'| + |y| ^ 2 * |y'| ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, n2]; exact mul_le_mul_of_nonneg_left h2 a0
    · rw [norm_mul, n3]; exact mul_le_mul_of_nonneg_right h1 a1
    · rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have b2 : ‖(1 - E (-y) n) * (1 - E (-y') n) * (M - 1)‖ ≤ |y| * |y'| * δ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (n1 y) (n1 y') (norm_nonneg _) a0) hM (norm_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add ((re_le _).trans b1) ((re_le _).trans b2)).trans_eq ?_)
  ring

/-! ## The signed sum, written out -/

/-- `1` at one order of directions. -/
def dz (p q r t a b c d : Fin 4) : ℤ := if a = p ∧ b = q ∧ c = r ∧ d = t then 1 else 0

/-- **The signed sum over the directions, written out.** -/
lemma six_terms (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (h1 : ∀ a b c d, G b a c d = -G a b c d) (h2 : ∀ a b c d, G a b d c = -G a b c d) :
    S4 (fun a b c d => lc a b c d * G a b c d) = 4 * (G 0 1 2 3 + G 2 3 0 1 - G 0 2 1 3 - G 1 3 0 2 + G 0 3 1 2 + G 1 2 0 3) := by
  have v : ∀ a b c d : Fin 4, lcz a b c d = dz 0 1 2 3 a b c d - dz 0 1 3 2 a b c d - dz 1 0 2 3 a b c d + dz 1 0 3 2 a b c d + dz 2 3 0 1 a b c d - dz 2 3 1 0 a b c d - dz 3 2 0 1 a b c d + dz 3 2 1 0 a b c d - dz 0 2 1 3 a b c d + dz 0 2 3 1 a b c d + dz 2 0 1 3 a b c d - dz 2 0 3 1 a b c d - dz 1 3 0 2 a b c d + dz 1 3 2 0 a b c d + dz 3 1 0 2 a b c d - dz 3 1 2 0 a b c d + dz 0 3 1 2 a b c d - dz 0 3 2 1 a b c d - dz 3 0 1 2 a b c d + dz 3 0 2 1 a b c d + dz 1 2 0 3 a b c d - dz 1 2 3 0 a b c d - dz 2 1 0 3 a b c d + dz 2 1 3 0 a b c d := by decide +kernel
  have one : ∀ p q r t : Fin 4, S4 (fun a b c d => ((dz p q r t a b c d : ℤ) : ℝ) * G a b c d) = G p q r t := fun p q r t => by
    have e1 : ∀ a b c d, ((dz p q r t a b c d : ℤ) : ℝ) * G a b c d = if a = p then (if b = q then (if c = r then (if d = t then G a b c d else 0) else 0) else 0) else 0 := fun a b c d => by
      unfold dz; by_cases h1 : a = p <;> by_cases h2 : b = q <;> by_cases h3 : c = r <;> by_cases h4 : d = t <;> simp [h1, h2, h3, h4]
    rw [S4_congr e1]; unfold S4
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
  have sub : ∀ f g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, S4 (fun a b c d => f a b c d - g a b c d) = S4 f - S4 g := fun f g => S4_sub f g
  have e1 : S4 (fun a b c d => lc a b c d * G a b c d) = S4 (fun a b c d => ((dz 0 1 2 3 a b c d : ℤ) : ℝ) * G a b c d - ((dz 0 1 3 2 a b c d : ℤ) : ℝ) * G a b c d - ((dz 1 0 2 3 a b c d : ℤ) : ℝ) * G a b c d + ((dz 1 0 3 2 a b c d : ℤ) : ℝ) * G a b c d + ((dz 2 3 0 1 a b c d : ℤ) : ℝ) * G a b c d - ((dz 2 3 1 0 a b c d : ℤ) : ℝ) * G a b c d - ((dz 3 2 0 1 a b c d : ℤ) : ℝ) * G a b c d + ((dz 3 2 1 0 a b c d : ℤ) : ℝ) * G a b c d - ((dz 0 2 1 3 a b c d : ℤ) : ℝ) * G a b c d + ((dz 0 2 3 1 a b c d : ℤ) : ℝ) * G a b c d + ((dz 2 0 1 3 a b c d : ℤ) : ℝ) * G a b c d - ((dz 2 0 3 1 a b c d : ℤ) : ℝ) * G a b c d - ((dz 1 3 0 2 a b c d : ℤ) : ℝ) * G a b c d + ((dz 1 3 2 0 a b c d : ℤ) : ℝ) * G a b c d + ((dz 3 1 0 2 a b c d : ℤ) : ℝ) * G a b c d - ((dz 3 1 2 0 a b c d : ℤ) : ℝ) * G a b c d + ((dz 0 3 1 2 a b c d : ℤ) : ℝ) * G a b c d - ((dz 0 3 2 1 a b c d : ℤ) : ℝ) * G a b c d - ((dz 3 0 1 2 a b c d : ℤ) : ℝ) * G a b c d + ((dz 3 0 2 1 a b c d : ℤ) : ℝ) * G a b c d + ((dz 1 2 0 3 a b c d : ℤ) : ℝ) * G a b c d - ((dz 1 2 3 0 a b c d : ℤ) : ℝ) * G a b c d - ((dz 2 1 0 3 a b c d : ℤ) : ℝ) * G a b c d + ((dz 2 1 3 0 a b c d : ℤ) : ℝ) * G a b c d) := S4_congr fun a b c d => by
    unfold lc; rw [v a b c d]; push_cast; ring
  rw [e1]
  simp only [S4_add, sub, one]
  have k : ∀ a b c d, G a b d c = -G a b c d ∧ G b a c d = -G a b c d ∧ G b a d c = G a b c d := fun a b c d => ⟨h2 a b c d, h1 a b c d, by rw [h2 b a c d, h1 a b c d, neg_neg]⟩
  obtain ⟨a1, a2, a3⟩ := k 0 1 2 3
  obtain ⟨b1, b2, b3⟩ := k 2 3 0 1
  obtain ⟨c1, c2, c3⟩ := k 0 2 1 3
  obtain ⟨d1, d2, d3⟩ := k 1 3 0 2
  obtain ⟨e1, e2, e3⟩ := k 0 3 1 2
  obtain ⟨f1, f2, f3⟩ := k 1 2 0 3
  rw [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, e1, e2, e3, f1, f2, f3]; ring

/-! ## The straight path of a loop -/

section tally

variable {L : ℕ} [NeZero L] {c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q} {P : (Fin 3 → ZMod (2 * L)) → Q} {lam : (Fin 3 → ZMod (2 * L)) → ℝ} {Λ : ℝ} {w : ZMod L}

/-- The flux of a face, odd in its two directions. -/
def flo (w : ZMod L) (c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q) (P : (Fin 3 → ZMod (2 * L)) → Q) (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : ℝ :=
  if i < j then flx w c P i j x else if j < i then -flx w c P j i x else 0

lemma flo_odd (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : flo w c P j i x = -flo w c P i j x := by
  unfold flo
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg h.not_gt, if_pos h, if_pos h]
  · subst h; simp
  · rw [if_pos h, if_neg h.not_gt, if_pos h, neg_neg]

/-- The angle of a face of the straight path. -/
def angy (w : ZMod L) (c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q) (P : (Fin 3 → ZMod (2 * L)) → Q) (x : Fin 3 → ZMod (2 * L)) (a b : Fin 4) : ℝ :=
  (Fin.snoc (fun i => (Fin.snoc (fun j => flo w c P i j x) (-(fall (st3 (2 * L)) P x i / L)) : Fin 4 → ℝ)) (Fin.snoc (fun j => fall (st3 (2 * L)) P x j / L) 0) : Fin 4 → Fin 4 → ℝ) a b

/-- What bounds it. -/
def bndy (c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q) (P : (Fin 3 → ZMod (2 * L)) → Q) (x : Fin 3 → ZMod (2 * L)) (a b : Fin 4) : ℝ :=
  (Fin.snoc (fun i => (Fin.snoc (fun j => 2 * ‖curl (st3 (2 * L)) (str (st3 (2 * L)) (c 0) P) i j x‖) (|fall (st3 (2 * L)) P x i| / L) : Fin 4 → ℝ)) (Fin.snoc (fun j => |fall (st3 (2 * L)) P x j| / L) 0) : Fin 4 → Fin 4 → ℝ) a b

omit [NeZero L] in
lemma rec4 {p : Fin 4 → Prop} (h1 : ∀ k : Fin 3, p k.castSucc) (h2 : p (Fin.last 3)) (μ : Fin 4) : p μ := Fin.lastCases h2 h1 μ

omit [NeZero L] in
lemma bndy_nonneg (x : Fin 3 → ZMod (2 * L)) (a b : Fin 4) : 0 ≤ bndy c P x a b := by
  unfold bndy
  cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp only [Fin.snoc_castSucc, Fin.snoc_last] <;> positivity

variable (h : Loop (st3 (2 * L)) L c P lam Λ) (hΛ : Λ ≤ 1 / 1500) (d : Deck w (c 0) P)
include h hΛ

include d in
lemma flo_face {x : Fin 3 → ZMod (2 * L)} (hx : |ure P x| ≤ 9 / 20) (i j : Fin 3) :
    str (st3 (2 * L)) (c 0) P x j * str (st3 (2 * L)) (c 0) P (x + st3 (2 * L) j) i = E (-flo w c P i j x) (axg (P x)) * (str (st3 (2 * L)) (c 0) P x i * str (st3 (2 * L)) (c 0) P (x + st3 (2 * L) i) j) := by
  have hn := axg_axis (pim_ure _ h (hx.trans (by norm_num)))
  unfold flo
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rw [if_pos h1]; exact flx_face h hΛ d hx i j
  · subst h1; simp [IsAxis.E_zero]
  · rw [if_neg h1.not_gt, if_pos h1, flx_face h hΛ d hx j i, ← mul_assoc, ← hn.E_add, neg_neg, add_neg_cancel, IsAxis.E_zero, one_mul]

include d in
lemma flo_le {x : Fin 3 → ZMod (2 * L)} (hx : |ure P x| ≤ 9 / 20) (i j : Fin 3) : |flo w c P i j x| ≤ 2 * ‖curl (st3 (2 * L)) (str (st3 (2 * L)) (c 0) P) i j x‖ := by
  unfold flo
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rw [if_pos h1]; exact flx_le h hΛ d hx i j
  · subst h1; simp
  · rw [if_neg h1.not_gt, if_pos h1, abs_neg, curl_swap, norm_neg]; exact flx_le h hΛ d hx j i

/-- The field of the straight path. -/
abbrev wfl (c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q) (P : (Fin 3 → ZMod (2 * L)) → Q) : (Fin 3 → ZMod (2 * L)) × ZMod L → Fin 4 → Q := fld (lin (st3 (2 * L)) L (c 0) P) (fun x => rho (P x))

omit d in
lemma wfl_unit (z : (Fin 3 → ZMod (2 * L)) × ZMod L) (μ : Fin 4) : ‖wfl c P z μ‖ = 1 := by
  refine rec4 (p := fun μ => ‖wfl c P z μ‖ = 1) (fun k => ?_) ?_ μ
  · rw [wfl, fld_space]; unfold lin; rw [norm_mul, (E_fall _ h hΛ _ _ _).2, str_unit _ h hΛ, one_mul]
  · rw [wfl, fld_time]; split_ifs
    · exact rho_unit (h.pu _)
    · exact norm_one

/-- One step of the straight path turns each link. -/
lemma lin_succ (t : ℕ) (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : lin (st3 (2 * L)) L (c 0) P (t + 1) x k = E (fall (st3 (2 * L)) P x k / L) (axg (P x)) * lin (st3 (2 * L)) L (c 0) P t x k := by
  unfold lin
  rw [← mul_assoc]; congr 1
  have e1 : (((t + 1 : ℕ) : ℝ) / L * fall (st3 (2 * L)) P x k) = fall (st3 (2 * L)) P x k / L + (t : ℝ) / L * fall (st3 (2 * L)) P x k := by push_cast; ring
  rw [e1]
  by_cases hf : fall (st3 (2 * L)) P x k = 0
  · simp only [hf, zero_div, mul_zero, add_zero, IsAxis.E_zero, one_mul]
  · exact (axg_axis (pim_ure _ h ((fall_near _ h hΛ hf).trans (by norm_num)))).E_add _ _

/-- Where a link goes round, the axis goes along. -/
lemma wfl_pass {z : (Fin 3 → ZMod (2 * L)) × ZMod L} (hx : |ure P z.1| ≤ 1 / 2) (a : Fin 4) : axg (P z.1) * wfl c P z a = wfl c P z a * axg (P (z + stT (st3 (2 * L)) L a).1) := by
  have hn := axg_axis (pim_ure _ h (hx.trans (by norm_num)))
  have comm : ∀ r : ℝ, axg (P z.1) * E r (axg (P z.1)) = E r (axg (P z.1)) * axg (P z.1) := fun r => (IsAxis.E_pass (n := axg (P z.1)) (n' := axg (P z.1)) rfl r).symm
  refine rec4 (p := fun a => axg (P z.1) * wfl c P z a = wfl c P z a * axg (P (z + stT (st3 (2 * L)) L a).1)) (fun k => ?_) ?_ a
  · rw [wfl, fld_space, stT_space]; unfold lin
    rw [← mul_assoc, comm, mul_assoc, str_pass _ h hΛ hx, mul_assoc]; rfl
  · rw [wfl, fld_time, stT_time]
    show _ = _ * axg (P (z.1 + 0)); rw [add_zero]
    split_ifs
    · rw [rho_E (h.pu _) (pim_ure _ h (hx.trans (by norm_num)))]; exact comm _
    · simp

include d in
/-- **Each face of the straight path near the layer is a small rotation about the axis.** -/
lemma wfl_face {z : (Fin 3 → ZMod (2 * L)) × ZMod L} (hx : |ure P z.1| ≤ 9 / 20) (a b : Fin 4) :
    wfl c P z b * wfl c P (z + stT (st3 (2 * L)) L b) a = E (-angy w c P z.1 a b) (axg (P z.1)) * (wfl c P z a * wfl c P (z + stT (st3 (2 * L)) L a) b) := by
  have hn := axg_axis (pim_ure _ h (hx.trans (by norm_num)))
  set n := axg (P z.1) with hnd
  have cm : ∀ r r' : ℝ, E r n * E r' n = E r' n * E r n := fun r r' => by rw [← hn.E_add, ← hn.E_add, add_comm]
  -- one step in time
  have key : ∀ k : Fin 3, wfl c P z (Fin.last 3) * wfl c P (z + stT (st3 (2 * L)) L (Fin.last 3)) k.castSucc = E (fall (st3 (2 * L)) P z.1 k / L) n * (wfl c P z k.castSucc * wfl c P (z + stT (st3 (2 * L)) L k.castSucc) (Fin.last 3)) := fun k => by
    have h1 := curl_time (st3 (2 * L)) (c := lin (st3 (2 * L)) L (c 0) P) (P := fun x => rho (P x)) (fun x => ne_of_unit (rho_unit (h.pu x))) (lin_close _ h hΛ) k z
    have h2 : wfl c P z k.castSucc * wfl c P (z + stT (st3 (2 * L)) L k.castSucc) (Fin.last 3) = lin (st3 (2 * L)) L (c 0) P z.2.val z.1 k * (if z.2 + 1 = 0 then rho (P (z.1 + st3 (2 * L) k)) else 1) := by
      rw [wfl, fld_space, fld_time, stT_space]
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
    unfold curl at h1
    rw [h2, ← mul_assoc, ← lin_succ h hΛ]
    have h3 : wfl c P z (Fin.last 3) * wfl c P (z + stT (st3 (2 * L)) L (Fin.last 3)) k.castSucc = wfl c P z k.castSucc * wfl c P (z + stT (st3 (2 * L)) L k.castSucc) (Fin.last 3) - (lin (st3 (2 * L)) L (c 0) P z.2.val z.1 k - lin (st3 (2 * L)) L (c 0) P (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then rho (P (z.1 + st3 (2 * L) k)) else 1) := by
      rw [← h1]; abel
    rw [h3, h2]; noncomm_ring
  refine rec4 (p := fun a => wfl c P z b * wfl c P (z + stT (st3 (2 * L)) L b) a = E (-angy w c P z.1 a b) n * (wfl c P z a * wfl c P (z + stT (st3 (2 * L)) L a) b)) (fun i => ?_) ?_ a
  · refine rec4 (p := fun b => wfl c P z b * wfl c P (z + stT (st3 (2 * L)) L b) i.castSucc = E (-angy w c P z.1 i.castSucc b) n * (wfl c P z i.castSucc * wfl c P (z + stT (st3 (2 * L)) L i.castSucc) b)) (fun j => ?_) ?_ b
    · have e1 : angy w c P z.1 i.castSucc j.castSucc = flo w c P i j z.1 := by unfold angy; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      have e2 : ∀ p q : Fin 3, wfl c P z p.castSucc * wfl c P (z + stT (st3 (2 * L)) L p.castSucc) q.castSucc = lin (st3 (2 * L)) L (c 0) P z.2.val z.1 p * lin (st3 (2 * L)) L (c 0) P z.2.val (z.1 + st3 (2 * L) p) q := fun p q => by
        rw [wfl, fld_space, fld_space, stT_space]; simp only [Prod.fst_add, Prod.snd_add, add_zero]
      rw [e1, e2, e2, lin_face _ h hΛ hx, lin_face _ h hΛ hx, flo_face h hΛ d hx i j, ← hnd, show z.1 + st3 (2 * L) j + st3 (2 * L) i = z.1 + st3 (2 * L) i + st3 (2 * L) j by abel, ← mul_assoc, cm, mul_assoc]
    · have e1 : angy w c P z.1 i.castSucc (Fin.last 3) = -(fall (st3 (2 * L)) P z.1 i / L) := by unfold angy; rw [Fin.snoc_castSucc, Fin.snoc_last]
      rw [e1, neg_neg]; exact key i
  · refine rec4 (p := fun b => wfl c P z b * wfl c P (z + stT (st3 (2 * L)) L b) (Fin.last 3) = E (-angy w c P z.1 (Fin.last 3) b) n * (wfl c P z (Fin.last 3) * wfl c P (z + stT (st3 (2 * L)) L (Fin.last 3)) b)) (fun j => ?_) ?_ b
    · have e1 : angy w c P z.1 (Fin.last 3) j.castSucc = fall (st3 (2 * L)) P z.1 j / L := by unfold angy; rw [Fin.snoc_last, Fin.snoc_castSucc]
      rw [e1, key j, ← mul_assoc, ← hn.E_add, neg_add_cancel, IsAxis.E_zero, one_mul]
    · have e1 : angy w c P z.1 (Fin.last 3) (Fin.last 3) = 0 := by unfold angy; rw [Fin.snoc_last, Fin.snoc_last]
      rw [e1, neg_zero, IsAxis.E_zero, one_mul]

include d in
lemma angy_le {x : Fin 3 → ZMod (2 * L)} (hx : |ure P x| ≤ 9 / 20) (a b : Fin 4) : |angy w c P x a b| ≤ bndy c P x a b := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  unfold angy bndy
  cases a using Fin.lastCases with
  | last => cases b using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; rw [abs_zero]
    | cast j => simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [abs_div, abs_of_pos hL]
  | cast i => cases b using Fin.lastCases with
    | last => simp only [Fin.snoc_castSucc, Fin.snoc_last]; rw [abs_neg, abs_div, abs_of_pos hL]
    | cast j => simp only [Fin.snoc_castSucc]; exact flo_le h hΛ d hx i j

/-- A face in time where the angle does not fall is flat. -/
lemma wfl_still {z : (Fin 3 → ZMod (2 * L)) × ZMod L} {k : Fin 3} (hf : fall (st3 (2 * L)) P z.1 k = 0) : curl (stT (st3 (2 * L)) L) (wfl c P) k.castSucc (Fin.last 3) z = 0 := by
  rw [wfl, curl_time (st3 (2 * L)) (fun x => ne_of_unit (rho_unit (h.pu x))) (lin_close _ h hΛ), lin_succ h hΛ, hf, zero_div, IsAxis.E_zero, one_mul, sub_self, zero_mul]

lemma wfl_curl {ς : ℝ} (h1 : ∀ i j x, ‖curl (st3 (2 * L)) (str (st3 (2 * L)) (c 0) P) i j x‖ ≤ ς) (h2 : 7 * Λ ≤ ς) (a b : Fin 4) (z : (Fin 3 → ZMod (2 * L)) × ZMod L) : ‖curl (stT (st3 (2 * L)) L) (wfl c P) a b z‖ ≤ ς := by
  have h0 : 0 ≤ ς := (norm_nonneg _).trans (h1 0 0 0)
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have t : ∀ k : Fin 3, ‖curl (stT (st3 (2 * L)) L) (wfl c P) k.castSucc (Fin.last 3) z‖ ≤ ς := fun k => by
    rw [wfl, curl_time (st3 (2 * L)) (fun x => ne_of_unit (rho_unit (h.pu x))) (lin_close _ h hΛ), lin_succ h hΛ, norm_mul]
    have e1 : ‖(if z.2 + 1 = 0 then rho (P (z.1 + st3 (2 * L) k)) else 1 : Q)‖ = 1 := by split_ifs <;> [exact rho_unit (h.pu _); exact norm_one]
    have e2 : lin (st3 (2 * L)) L (c 0) P z.2.val z.1 k - E (fall (st3 (2 * L)) P z.1 k / L) (axg (P z.1)) * lin (st3 (2 * L)) L (c 0) P z.2.val z.1 k = -((E (1 / L * fall (st3 (2 * L)) P z.1 k) (axg (P z.1)) - 1) * lin (st3 (2 * L)) L (c 0) P z.2.val z.1 k) := by
      rw [show (1 : ℝ) / L * fall (st3 (2 * L)) P z.1 k = fall (st3 (2 * L)) P z.1 k / L by ring]; noncomm_ring
    have e3 : ‖lin (st3 (2 * L)) L (c 0) P z.2.val z.1 k‖ = 1 := by unfold lin; rw [norm_mul, (E_fall _ h hΛ _ _ _).2, str_unit _ h hΛ, one_mul]
    have e4 := (E_fall _ h hΛ (1 / L) z.1 k).1
    rw [e1, mul_one, e2, norm_neg, norm_mul, e3, mul_one]
    refine e4.trans ?_
    have l0 := h.lam_nonneg _ z.1
    rw [abs_of_pos (by positivity)]
    calc 1 / (L : ℝ) * (7 * lam z.1) ≤ 1 * (7 * Λ) := mul_le_mul (by rw [div_le_one (by linarith)]; exact hL) (by linarith [h.small z.1]) (by linarith) (by norm_num)
      _ ≤ ς := by linarith
  refine rec4 (p := fun a => ‖curl (stT (st3 (2 * L)) L) (wfl c P) a b z‖ ≤ ς) (fun i => ?_) ?_ a
  · refine rec4 (p := fun b => ‖curl (stT (st3 (2 * L)) L) (wfl c P) i.castSucc b z‖ ≤ ς) (fun j => ?_) (t i) b
    rw [wfl, curl_space, lin_curl _ h hΛ]; exact h1 _ _ _
  · refine rec4 (p := fun b => ‖curl (stT (st3 (2 * L)) L) (wfl c P) (Fin.last 3) b z‖ ≤ ς) (fun j => ?_) ?_ b
    · rw [curl_swap, norm_neg]; exact t j
    · rw [curl_self, norm_zero]; exact h0

include d in
/-- **One pair of crossed faces.** -/
lemma wfl_pair {ς : ℝ} (hς : ς ≤ 1 / 4) (h1 : ∀ i j x, ‖curl (st3 (2 * L)) (str (st3 (2 * L)) (c 0) P) i j x‖ ≤ ς) (h2 : 7 * Λ ≤ ς) {a b k m : Fin 4} (hl : lc a b k m ≠ 0) (z : (Fin 3 → ZMod (2 * L)) × ZMod L) :
    |((way (stT (st3 (2 * L)) L) (wfl c P) z)⁻¹ * (curl (stT (st3 (2 * L)) L) (wfl c P) a b z * curl (stT (st3 (2 * L)) L) (wfl c P) k m (z + stT (st3 (2 * L)) L a + stT (st3 (2 * L)) L b))).re +
      angy w c P z.1 a b * angy w c P (z + stT (st3 (2 * L)) L a + stT (st3 (2 * L)) L b).1 k m| ≤ 11 * ς * (bndy c P z.1 a b * bndy c P (z + stT (st3 (2 * L)) L a + stT (st3 (2 * L)) L b).1 k m) := by
  have h0 : 0 ≤ ς := (norm_nonneg _).trans (h1 0 0 0)
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set e := stT (st3 (2 * L)) L with he
  set W := wfl c P with hWd
  set z' := z + e a + e b with hz'
  have hWu : ∀ z μ, ‖W z μ‖ = 1 := wfl_unit h hΛ
  have hWc : ∀ a b z, ‖curl e W a b z‖ ≤ ς := wfl_curl h hΛ h1 h2
  -- if a face in time is flat both sides vanish
  have flat : ∀ (y : (Fin 3 → ZMod (2 * L)) × ZMod L) (p q : Fin 4), p ≠ q → (p = Fin.last 3 ∨ q = Fin.last 3) → |ure P y.1| ≤ 3 / 8 ∨ (curl e W p q y = 0 ∧ angy w c P y.1 p q = 0) := fun y p q hpq ho => by
    have cs : ∀ j : Fin 3, |ure P y.1| ≤ 3 / 8 ∨ fall (st3 (2 * L)) P y.1 j = 0 := fun j => by
      by_cases hf : fall (st3 (2 * L)) P y.1 j = 0
      · exact Or.inr hf
      · exact Or.inl (fall_near _ h hΛ hf)
    rcases ho with rfl | rfl
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm hpq)
      refine (cs j).imp id fun hf => ⟨?_, ?_⟩
      · rw [curl_swap, wfl_still h hΛ hf, neg_zero]
      · unfold angy; rw [Fin.snoc_last, Fin.snoc_castSucc, hf, zero_div]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hpq
      refine (cs j).imp id fun hf => ⟨wfl_still h hΛ hf, ?_⟩
      unfold angy; rw [Fin.snoc_castSucc, Fin.snoc_last, hf, zero_div, neg_zero]
  have rhs0 : 0 ≤ 11 * ς * (bndy c P z.1 a b * bndy c P z'.1 k m) := mul_nonneg (by positivity) (mul_nonneg (bndy_nonneg _ _ _) (bndy_nonneg _ _ _))
  have r0 : (0 : Q).re = 0 := rfl
  -- the layer is seen from a neighbour
  have stepu : ∀ (y : (Fin 3 → ZMod (2 * L)) × ZMod L) (p : Fin 4), |ure P y.1 - ure P (y + e p).1| ≤ 1 / 1500 := fun y p => by
    refine rec4 (p := fun p => |ure P y.1 - ure P (y + e p).1| ≤ 1 / 1500) (fun j => ?_) ?_ p
    · rw [he, stT_space]; exact ure_near _ h hΛ y.1 j
    · rw [he, stT_time]; show |ure P y.1 - ure P (y.1 + 0)| ≤ _; rw [add_zero, sub_self, abs_zero]; norm_num
  have near : |ure P z.1| ≤ 9 / 20 → |ure P (z + e a).1| ≤ 9 / 20 → |ure P z'.1| ≤ 9 / 20 →
      |((way e W z)⁻¹ * (curl e W a b z * curl e W k m z')).re + angy w c P z.1 a b * angy w c P z'.1 k m| ≤ 11 * ς * (bndy c P z.1 a b * bndy c P z'.1 k m) := fun u0 u1 u2 => by
    have hn := axg_axis (pim_ure _ h (u0.trans (by norm_num)))
    set n := axg (P z.1) with hnd
    set n' := axg (P z'.1) with hnd'
    set y := angy w c P z.1 a b with hy
    set y' := angy w c P z'.1 k m with hy'
    have by0 := angy_le h hΛ d u0 a b
    have by1 := angy_le h hΛ d u2 k m
    have bb : ∀ (x : Fin 3 → ZMod (2 * L)) (p q : Fin 4), bndy c P x p q ≤ 2 * ς := fun x p q => by
      have q1 : ∀ j : Fin 3, |fall (st3 (2 * L)) P x j| / L ≤ 2 * ς := fun j => by
        have l0 := h.lam_nonneg _ x
        have q2 := fall_le _ h x j
        have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
        rw [div_le_iff₀ hL]
        nlinarith [h.small x]
      unfold bndy
      cases p using Fin.lastCases with
      | last => cases q using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; positivity
        | cast j => simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact q1 j
      | cast i => cases q using Fin.lastCases with
        | last => simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact q1 i
        | cast j => simp only [Fin.snoc_castSucc]; linarith [h1 i j x]
    have Y0 := by0.trans (bb _ _ _)
    have Y1 := by1.trans (bb _ _ _)
    have c1 : curl e W a b z = (1 - E (-y) n) * (W z a * W (z + e a) b) := by
      unfold curl; rw [wfl_face h hΛ d u0 a b, sub_mul, one_mul]
    have c2 : curl e W k m z' = (1 - E (-y') n') * (W z' k * W (z' + e k) m) := by
      unfold curl; rw [wfl_face h hΛ d u2 k m, sub_mul, one_mul]
    have ps : n * (W z a * W (z + e a) b) = W z a * W (z + e a) b * n' := by
      rw [← mul_assoc, wfl_pass h hΛ (u0.trans (by norm_num)) a, mul_assoc, wfl_pass h hΛ (u1.trans (by norm_num)) b, mul_assoc]
    have c3 : curl e W a b z * curl e W k m z' = (1 - E (-y) n) * (1 - E (-y') n) * word e W z a b k m := by
      have q1 := IsAxis.E_pass ps (-y')
      rw [c1, c2]
      have q2 : (W z a * W (z + e a) b) * (1 - E (-y') n') = (1 - E (-y') n) * (W z a * W (z + e a) b) := by rw [mul_sub, sub_mul, mul_one, one_mul, q1]
      unfold word
      calc _ = (1 - E (-y) n) * ((W z a * W (z + e a) b) * (1 - E (-y') n')) * (W z' k * W (z' + e k) m) := by simp only [mul_assoc]
        _ = _ := by rw [q2]; simp only [mul_assoc, hz']
    have hwu : ‖way e W z‖ = 1 := by unfold way word; simp only [norm_mul, hWu, mul_one]
    have hM : ‖word e W z a b k m * (way e W z)⁻¹ - 1‖ ≤ 6 * ς := by
      have q1 : word e W z a b k m * (way e W z)⁻¹ - 1 = (word e W z a b k m - way e W z) * (way e W z)⁻¹ := by rw [sub_mul, mul_inv_cancel₀ (ne_of_unit hwu)]
      rw [q1, norm_mul, norm_inv, hwu, inv_one, mul_one]; exact near_way e hWu hWc z hl
    have t := two_turns hn (y := y) (y' := y') (by linarith) (by linarith) hM
    rw [re_comm, c3, mul_assoc]
    refine t.trans ?_
    have a0 := abs_nonneg y
    have a1 := abs_nonneg y'
    have q3 : |y| + |y'| + |y| * |y'| + 6 * ς ≤ 11 * ς := by nlinarith [mul_le_mul Y0 Y1 a1 (by linarith)]
    calc |y| * |y'| * (|y| + |y'| + |y| * |y'| + 6 * ς) ≤ (bndy c P z.1 a b * bndy c P z'.1 k m) * (11 * ς) := mul_le_mul (mul_le_mul by0 by1 a1 (bndy_nonneg _ _ _)) q3 (by positivity) (mul_nonneg (bndy_nonneg _ _ _) (bndy_nonneg _ _ _))
      _ = _ := by ring
  have dis : ∀ a b k m : Fin 4, lcz a b k m ≠ 0 → a ≠ b ∧ k ≠ m ∧ ((a = Fin.last 3 ∨ b = Fin.last 3) ∨ (k = Fin.last 3 ∨ m = Fin.last 3)) := by decide +kernel
  obtain ⟨d1, d2, d3⟩ := dis a b k m (lcz_ne hl)
  have s1 := stepu z a
  have s2 := stepu (z + e a) b
  have tri : ∀ p q r : ℝ, |p - q| ≤ 1 / 1500 → |p| ≤ r → |q| ≤ r + 1 / 1500 := fun p q r h1 h2 => by
    have := abs_sub_abs_le_abs_sub q p; rw [abs_sub_comm] at this; linarith
  have tri' : ∀ p q r : ℝ, |p - q| ≤ 1 / 1500 → |q| ≤ r → |p| ≤ r + 1 / 1500 := fun p q r h1 h2 => by
    have := abs_sub_abs_le_abs_sub p q; linarith
  rcases d3 with d3 | d3
  · rcases flat z a b d1 d3 with hu | ⟨hu, hv⟩
    · have q1 := tri _ _ _ s1 hu
      have q2 := tri _ _ _ s2 q1
      exact near (hu.trans (by norm_num)) (q1.trans (by norm_num)) (q2.trans (by norm_num))
    · rw [hu, hv]; simp only [zero_mul, mul_zero, r0, add_zero, abs_zero]; exact rhs0
  · rcases flat z' k m d2 d3 with hu | ⟨hu, hv⟩
    · have q1 := tri' _ _ _ s2 hu
      have q2 := tri' _ _ _ s1 q1
      exact near (q2.trans (by norm_num)) (q1.trans (by norm_num)) (hu.trans (by norm_num))
    · rw [hu, hv]; simp only [zero_mul, mul_zero, r0, add_zero, abs_zero]; exact rhs0

/-- What the angles cost, all together. -/
def allb (c : ℕ → (Fin 3 → ZMod (2 * L)) → Fin 3 → Q) (P : (Fin 3 → ZMod (2 * L)) → Q) : ℝ := ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, ∑ a, ∑ b, bndy c P z.1 a b ^ 2

omit h hΛ in
lemma stT_fst (z : (Fin 3 → ZMod (2 * L)) × ZMod L) (k : Fin 3) : (z + stT (st3 (2 * L)) L k.castSucc).1 = z.1 + st3 (2 * L) k := by rw [stT_space]; rfl
omit h hΛ in
lemma stT_lst (z : (Fin 3 → ZMod (2 * L)) × ZMod L) : (z + stT (st3 (2 * L)) L (Fin.last 3)).1 = z.1 := by rw [stT_time]; exact add_zero _

include d in
/-- **The sum of the products of the angles of crossed faces is twice the flux that ends in the layer, times the angle there.** -/
lemma angy_sum (hc : ∀ i j x, ‖curl (st3 (2 * L)) (str (st3 (2 * L)) (c 0) P) i j x‖ ≤ 1 / 4) :
    ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, S4 (fun a b k m => lc a b k m * (angy w c P z.1 a b * angy w c P (z + stT (st3 (2 * L)) L a + stT (st3 (2 * L)) L b).1 k m)) =
      -8 * ∑ x, ang (ure P x) * ends (st3 (2 * L)) (flx w c P) x := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  set s := st3 (2 * L) with hs
  set f := flx w c P with hf
  set r : (Fin 3 → ZMod (2 * L)) → ℝ := fun x => ang (ure P x) with hr
  have ss : ∀ i j x, i < j → angy w c P x i.castSucc j.castSucc = f i j x := fun i j x hij => by unfold angy flo; rw [Fin.snoc_castSucc, Fin.snoc_castSucc, if_pos hij]
  have st : ∀ i x, angy w c P x i.castSucc (Fin.last 3) = (r (x + s i) - r x) / L := fun i x => by
    unfold angy; rw [Fin.snoc_castSucc, Fin.snoc_last]; show -((r x - r (x + s i)) / L) = _; ring
  have odd : ∀ x a b, angy w c P x b a = -angy w c P x a b := fun x a b => by
    unfold angy
    cases a using Fin.lastCases with
    | last => cases b using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; rw [neg_zero]
      | cast j => rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    | cast i => cases b using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last, neg_neg]
      | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact flo_odd i j x
  have p0 : ∀ (z : (Fin 3 → ZMod (2 * L)) × ZMod L) (k : Fin 3), (z + stT s L k.castSucc).1 = z.1 + s k := stT_fst
  have p1 : ∀ z : (Fin 3 → ZMod (2 * L)) × ZMod L, (z + stT s L (Fin.last 3)).1 = z.1 := stT_lst
  -- written out
  set F : (Fin 3 → ZMod (2 * L)) → ℝ := fun x => f 0 1 x * (r (x + s 0 + s 1 + s 2) - r (x + s 0 + s 1)) + (r (x + s 2) - r x) * f 0 1 (x + s 2)
        - f 0 2 x * (r (x + s 0 + s 2 + s 1) - r (x + s 0 + s 2)) - (r (x + s 1) - r x) * f 0 2 (x + s 1)
        + (r (x + s 0) - r x) * f 1 2 (x + s 0) + f 1 2 x * (r (x + s 1 + s 2 + s 0) - r (x + s 1 + s 2)) with hF
  have out : ∀ z : (Fin 3 → ZMod (2 * L)) × ZMod L, S4 (fun a b k m => lc a b k m * (angy w c P z.1 a b * angy w c P (z + stT s L a + stT s L b).1 k m)) = 4 / L * F z.1 := fun z => by
    rw [six_terms]
    · have a0 : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
      have a1 : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
      have a2 : (2 : Fin 4) = (2 : Fin 3).castSucc := rfl
      have a3 : (3 : Fin 4) = Fin.last 3 := rfl
      rw [a0, a1, a2, a3]
      simp only [p0, p1, st]
      rw [ss 0 1 _ (by decide), ss 0 1 _ (by decide), ss 0 2 _ (by decide), ss 0 2 _ (by decide), ss 1 2 _ (by decide), ss 1 2 _ (by decide), hF]
      ring
    · intro a b k m; rw [show z + stT s L b + stT s L a = z + stT s L a + stT s L b by abel, odd z.1 a b]; ring
    · intro a b k m; rw [odd _ k m]; ring
  have ph := phases h hΛ d hc
  -- the layer is not at an end of flux
  have same : ∀ x, r (x + s 0 + s 1 + s 2) * ends s f x = r x * ends s f x := fun x => by
    by_cases he : ends s f x = 0
    · rw [he, mul_zero, mul_zero]
    have hu : 3 / 8 < |ure P x| := by
      by_contra hu; exact he (ph.1 x (not_lt.1 hu))
    have n0 := ure_near s h hΛ x 0
    have n1 := ure_near s h hΛ (x + s 0) 1
    have n2 := ure_near s h hΛ (x + s 0 + s 1) 2
    rw [abs_le] at n0 n1 n2
    congr 1
    show ang (ure P _) = ang (ure P x)
    rcases lt_abs.1 hu with h1 | h1
    · rw [ang_hi (by linarith [n0.2, n1.2, n2.2]), ang_hi (by linarith)]
    · rw [ang_lo (by linarith [n0.1, n1.1, n2.1]), ang_lo (by linarith)]
  have fin : ∑ x, F x = -2 * ∑ x, r x * ends s f x := by
    have q0 := shift_sum (fun x => f 0 1 x * r (x + s 0 + s 1)) (s 2)
    have q1 := shift_sum (fun x => f 0 2 x * r (x + s 0 + s 2)) (s 1)
    have q2 := shift_sum (fun x => f 1 2 x * r (x + s 1 + s 2)) (s 0)
    have q3 := shift_sum (fun x => r x * f 0 1 x) (s 2)
    have q4 := shift_sum (fun x => r x * f 0 2 x) (s 1)
    have q5 := shift_sum (fun x => r x * f 1 2 x) (s 0)
    have e1 : ∑ x, F x = ∑ x, (-(r (x + s 0 + s 1 + s 2) * ends s f x) - r x * ends s f x) +
        ((∑ x, f 0 1 (x + s 2) * r (x + s 2 + s 0 + s 1) - ∑ x, f 0 1 x * r (x + s 0 + s 1)) - (∑ x, f 0 2 (x + s 1) * r (x + s 1 + s 0 + s 2) - ∑ x, f 0 2 x * r (x + s 0 + s 2)) + (∑ x, f 1 2 (x + s 0) * r (x + s 0 + s 1 + s 2) - ∑ x, f 1 2 x * r (x + s 1 + s 2))
          + (∑ x, r (x + s 2) * f 0 1 (x + s 2) - ∑ x, r x * f 0 1 x) - (∑ x, r (x + s 1) * f 0 2 (x + s 1) - ∑ x, r x * f 0 2 x) + (∑ x, r (x + s 0) * f 1 2 (x + s 0) - ∑ x, r x * f 1 2 x)) := by
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [hF]; beta_reduce; unfold ends
      rw [show x + s 0 + s 2 + s 1 = x + s 0 + s 1 + s 2 by abel, show x + s 1 + s 2 + s 0 = x + s 0 + s 1 + s 2 by abel, show x + s 2 + s 0 + s 1 = x + s 0 + s 1 + s 2 by abel, show x + s 1 + s 0 + s 2 = x + s 0 + s 1 + s 2 by abel]
      ring
    rw [e1, q0, q1, q2, q3, q4, q5]
    simp only [same]
    rw [mul_sum, sub_self, sub_self, sub_self, sub_self, sub_self, sub_self]
    simp only [sub_self, add_zero]
    exact sum_congr rfl fun x _ => by ring
  simp only [out]
  rw [← mul_sum, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_sum, fin]
  field_simp; ring

include d in
/-- **The charge of the straight path is at least `16π²` in size**, less a small multiple of the cost. -/
theorem tally {ς : ℝ} (hς : ς ≤ 1 / 4) (h1 : ∀ i j x, ‖curl (st3 (2 * L)) (str (st3 (2 * L)) (c 0) P) i j x‖ ≤ ς) (h2 : 7 * Λ ≤ ς) :
    16 * π ^ 2 - 11 / 2 * ς * allb (L := L) c P ≤ |charge (stT (st3 (2 * L)) L) (wfl c P)| := by
  have h0 : 0 ≤ ς := (norm_nonneg _).trans (h1 0 0 0)
  set e := stT (st3 (2 * L)) L with he
  set W := wfl c P with hW
  have hs := angy_sum h hΛ d fun i j x => (h1 i j x).trans hς
  rw [← he] at hs
  have hp := (phases h hΛ d fun i j x => (h1 i j x).trans hς).2
  -- the charge against the angles
  have e1 : charge e W = ∑ z, 1 / 4 * S4 fun a b k m => lc a b k m * ((way e W z)⁻¹ * (curl e W a b z * curl e W k m (z + e a + e b))).re := by
    unfold charge
    refine sum_congr rfl fun z _ => ?_
    rw [cross_curl, mul_smul_comm, Quaternion.re_smul, ← reL_apply]
    unfold S4
    simp only [mul_sum, map_sum, mul_smul_comm, map_smul, reL_apply, smul_eq_mul]
  have cmp : ∀ z, |1 / 4 * S4 (fun a b k m => lc a b k m * ((way e W z)⁻¹ * (curl e W a b z * curl e W k m (z + e a + e b))).re) + 1 / 4 * S4 (fun a b k m => lc a b k m * (angy w c P z.1 a b * angy w c P (z + e a + e b).1 k m))| ≤
      1 / 4 * S4 fun a b k m => 11 * ς * (|lc a b k m| * (bndy c P z.1 a b ^ 2 / 2 + bndy c P (z + e a + e b).1 k m ^ 2 / 2)) := fun z => by
    rw [← mul_add, ← S4_add, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    refine mul_le_mul_of_nonneg_left ((S4_abs _).trans (S4_le fun a b k m => ?_)) (by norm_num)
    rw [← mul_add, abs_mul]
    by_cases hl : lc a b k m = 0
    · rw [hl, abs_zero, zero_mul, zero_mul, mul_zero]
    have q := wfl_pair h hΛ d hς h1 h2 hl z
    calc _ ≤ |lc a b k m| * (11 * ς * (bndy c P z.1 a b * bndy c P (z + e a + e b).1 k m)) := mul_le_mul_of_nonneg_left q (abs_nonneg _)
      _ ≤ |lc a b k m| * (11 * ς * (bndy c P z.1 a b ^ 2 / 2 + bndy c P (z + e a + e b).1 k m ^ 2 / 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg _)
          nlinarith [sq_nonneg (bndy c P z.1 a b - bndy c P (z + e a + e b).1 k m)]
      _ = _ := by ring
  set B : Fin 4 → Fin 4 → ℝ := fun a b => ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, bndy c P z.1 a b ^ 2 with hB
  have hB0 : ∀ a b, 0 ≤ B a b := fun a b => sum_nonneg fun z _ => sq_nonneg _
  have t1 : ∑ z, 1 / 4 * S4 (fun a b k m => 11 * ς * (|lc a b k m| * (bndy c P z.1 a b ^ 2 / 2 + bndy c P (z + e a + e b).1 k m ^ 2 / 2))) = 11 * ς / 4 * S4 fun a b k m => |lc a b k m| * (B a b / 2 + B k m / 2) := by
    rw [← mul_sum, S4_sum]
    have : ∀ a b k m, ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, 11 * ς * (|lc a b k m| * (bndy c P z.1 a b ^ 2 / 2 + bndy c P (z + e a + e b).1 k m ^ 2 / 2)) = 11 * ς * (|lc a b k m| * (B a b / 2 + B k m / 2)) := fun a b k m => by
      rw [← mul_sum, ← mul_sum, sum_add_distrib, ← sum_div, ← sum_div]
      simp only [add_assoc]
      rw [shift_sum (fun z : (Fin 3 → ZMod (2 * L)) × ZMod L => bndy c P z.1 k m ^ 2)]
    rw [S4_congr this]
    unfold S4; simp only [← mul_sum]; ring
  have t2 : S4 (fun a b k m => |lc a b k m| * (B a b / 2 + B k m / 2)) ≤ 2 * allb (L := L) c P := by
    have s1 : S4 (fun a b k d => |lc a b k d| * B a b) ≤ 2 * ∑ a, ∑ b, B a b := by
      unfold S4
      rw [mul_sum]; refine sum_le_sum fun a _ => ?_
      rw [mul_sum]; refine sum_le_sum fun b _ => ?_
      simp only [← sum_mul]
      exact mul_le_mul_of_nonneg_right (lc_count a b) (hB0 a b)
    have s2 : S4 (fun a b k d => |lc a b k d| * B k d) = S4 fun a b k d => |lc a b k d| * B a b := by
      rw [← S4_pair fun a b k d => |lc a b k d| * B a b]
      exact S4_congr fun a b k d => by rw [lc_pair]
    have s3 : S4 (fun a b k d => |lc a b k d| * (B a b / 2 + B k d / 2)) = 1 / 2 * S4 (fun a b k d => |lc a b k d| * B a b) + 1 / 2 * S4 (fun a b k d => |lc a b k d| * B k d) := by
      unfold S4; simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun d _ => by ring
    have s4 : ∑ a, ∑ b, B a b = allb (L := L) c P := by
      unfold allb; symm; rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
    rw [s3, s2, ← s4]; linarith
  have t3 : |charge e W + 1 / 4 * (-8 * ∑ x, ang (ure P x) * ends (st3 (2 * L)) (flx w c P) x)| ≤ 11 / 2 * ς * allb (L := L) c P := by
    rw [e1, ← hs, mul_sum, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => cmp z).trans ?_)
    rw [t1]
    calc _ ≤ 11 * ς / 4 * (2 * allb (L := L) c P) := mul_le_mul_of_nonneg_left t2 (by positivity)
      _ = _ := by ring
  set M := ∑ x, ang (ure P x) * ends (st3 (2 * L)) (flx w c P) x with hM
  have t4 : 2 * |M| ≤ |charge e W| + |charge e W + 1 / 4 * (-8 * M)| := by
    have : 2 * M = charge e W - (charge e W + 1 / 4 * (-8 * M)) := by ring
    calc 2 * |M| = |2 * M| := by rw [abs_mul]; norm_num
      _ ≤ _ := by rw [this]; exact abs_sub _ _
  linarith

end tally

end RH.ClogLimit

end

#print axioms RH.ClogLimit.near_way
#print axioms RH.ClogLimit.six_terms
#print axioms RH.ClogLimit.wfl_pair
#print axioms RH.ClogLimit.tally
