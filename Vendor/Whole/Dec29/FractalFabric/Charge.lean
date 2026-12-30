import Vendor.Whole.Dec29.FractalFabric.Curl

/-!
# The charge of a field, and why it cannot drift

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

At a site there are twenty-four ways to go one step in each of the four directions. `charge` is the sum over the sites of the signed sum of the twenty-four ways, each compared with the first.

* `cross_curl`: the signed sum of the ways is the sum of the products of the curls of crossed faces.
* **`charge_le`**: so the charge is at most twice what the field costs, for every unit field, with no error.
* **`drift`**: if the links move with speeds `b`, the charge moves at a speed of at most `10⁶ ∑ |b| (curl)²`, the curl near the link: the terms with one curl cancel, because the six faces of a cube close.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset Quaternion

/-! ## Signs of the ways -/

/-- The sign of an order of the four directions, `0` if one is missing. -/
def lcz (a b c d : Fin 4) : ℤ := ((b : ℤ) - a) * ((c : ℤ) - a) * ((d : ℤ) - a) * ((c : ℤ) - b) * ((d : ℤ) - b) * ((d : ℤ) - c) / 12

/-- The same as a real number. -/
def lc (a b c d : Fin 4) : ℝ := (lcz a b c d : ℝ)

lemma lc_01 (a b c d : Fin 4) : lc b a c d = -lc a b c d := by
  have : ∀ a b c d : Fin 4, lcz b a c d = -lcz a b c d := by decide +kernel
  unfold lc; rw [this]; push_cast; ring
lemma lc_12 (a b c d : Fin 4) : lc a c b d = -lc a b c d := by
  have : ∀ a b c d : Fin 4, lcz a c b d = -lcz a b c d := by decide +kernel
  unfold lc; rw [this]; push_cast; ring
lemma lc_23 (a b c d : Fin 4) : lc a b d c = -lc a b c d := by
  have : ∀ a b c d : Fin 4, lcz a b d c = -lcz a b c d := by decide +kernel
  unfold lc; rw [this]; push_cast; ring

lemma lc_pair (a b c d : Fin 4) : lc c d a b = lc a b c d := by
  have : ∀ a b c d : Fin 4, lcz c d a b = lcz a b c d := by decide +kernel
  unfold lc; rw [this]
lemma lc_turn (a b c d : Fin 4) : lc a c d b = lc a b c d := by rw [lc_23, lc_12, neg_neg]
lemma lc_round (a b c d : Fin 4) : lc b c d a = -lc a b c d := by rw [lc_23, lc_12, lc_01, neg_neg]

lemma lc_abs (a b c d : Fin 4) : |lc a b c d| ≤ 1 := by
  have : ∀ a b c d : Fin 4, |lcz a b c d| ≤ 1 := by decide +kernel
  unfold lc; exact_mod_cast this a b c d

lemma lc_perm {a b c d : Fin 4} (h : lc a b c d ≠ 0) : [a, b, c, d].Perm [0, 1, 2, 3] := by
  have : ∀ a b c d : Fin 4, lcz a b c d ≠ 0 → [a, b, c, d].Perm [0, 1, 2, 3] := by decide +kernel
  exact this a b c d fun h0 => h (by unfold lc; rw [h0]; simp)

lemma lc_count (a b : Fin 4) : ∑ c, ∑ d, |lc a b c d| ≤ 2 := by
  have : ∀ a b : Fin 4, ∑ c, ∑ d, |lcz a b c d| ≤ 2 := by decide +kernel
  unfold lc; exact_mod_cast this a b

/-- A sum over four directions. -/
def S4 {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) : M := ∑ a, ∑ b, ∑ c, ∑ d, f a b c d

section S4

variable {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M)

lemma S4_01 : S4 (fun a b c d => f b a c d) = S4 f := sum_comm
lemma S4_12 : S4 (fun a b c d => f a c b d) = S4 f := sum_congr rfl fun _ _ => sum_comm
lemma S4_23 : S4 (fun a b c d => f a b d c) = S4 f := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

lemma S4_pair : S4 (fun a b c d => f c d a b) = S4 f := by
  have h : ∀ g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M, S4 g = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, g p.1 p.2 q.1 q.2 := fun g => by
    unfold S4; simp only [Fintype.sum_prod_type]
  rw [h, h]; exact sum_comm

lemma S4_turn : S4 (fun a b c d => f a c d b) = S4 f := (S4_12 fun a b c d => f a b d c).trans (S4_23 f)
lemma S4_round : S4 (fun a b c d => f b c d a) = S4 f := (S4_01 fun a b c d => f a c d b).trans (S4_turn f)

variable {f}
lemma S4_congr {g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M} (h : ∀ a b c d, f a b c d = g a b c d) : S4 f = S4 g := by
  unfold S4; simp only [h]

lemma S4_add (f g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) : S4 (fun a b c d => f a b c d + g a b c d) = S4 f + S4 g := by
  unfold S4; simp only [sum_add_distrib]

lemma S4_sum {A : Type*} [Fintype A] (f : A → Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) : ∑ x, S4 (f x) = S4 fun a b c d => ∑ x, f x a b c d := by
  unfold S4
  rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun c _ => sum_comm

end S4

section odd

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M)

lemma S4_neg : S4 (fun a b c d => -f a b c d) = -S4 f := by unfold S4; simp only [sum_neg_distrib]

lemma S4_sub (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) : S4 (fun a b c d => f a b c d - g a b c d) = S4 f - S4 g := by unfold S4; simp only [sum_sub_distrib]

lemma S4_o01 : S4 (fun a b c d => lc a b c d • f b a c d) = -S4 fun a b c d => lc a b c d • f a b c d := by
  rw [← S4_01 fun a b c d => lc a b c d • f b a c d, ← S4_neg]; exact S4_congr fun a b c d => by rw [lc_01, neg_smul]

lemma S4_o23 : S4 (fun a b c d => lc a b c d • f a b d c) = -S4 fun a b c d => lc a b c d • f a b c d := by
  rw [← S4_23 fun a b c d => lc a b c d • f a b d c, ← S4_neg]; exact S4_congr fun a b c d => by rw [lc_23, neg_smul]

lemma S4_oturn : S4 (fun a b c d => lc a b c d • f a c d b) = S4 fun a b c d => lc a b c d • f a b c d := by
  rw [← S4_turn fun a b c d => lc a b c d • f a b c d]; exact S4_congr fun a b c d => by rw [lc_turn a b c d]

lemma S4_opair : S4 (fun a b c d => lc a b c d • f c d a b) = S4 fun a b c d => lc a b c d • f a b c d := by
  rw [← S4_pair fun a b c d => lc a b c d • f a b c d]; exact S4_congr fun a b c d => by rw [lc_pair]

lemma S4_oround : S4 (fun a b c d => lc a b c d • f b c d a) = -S4 fun a b c d => lc a b c d • f a b c d := by
  rw [← S4_round fun a b c d => lc a b c d • f a b c d, ← S4_neg]; exact S4_congr fun a b c d => by rw [lc_round a b c d, neg_smul, neg_neg]

/-- In a signed sum only the part that is odd in the last two directions counts. -/
lemma S4_odd : S4 (fun a b c d => lc a b c d • f a b c d) = (1 / 2 : ℝ) • S4 fun a b c d => lc a b c d • (f a b c d - f a b d c) := by
  simp only [smul_sub]
  rw [S4_sub, S4_o23]; module

end odd

lemma S4_le {f g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (h : ∀ a b c d, f a b c d ≤ g a b c d) : S4 f ≤ S4 g :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => sum_le_sum fun d _ => h a b c d

lemma S4_abs (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : |S4 f| ≤ S4 fun a b c d => |f a b c d| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => abs_sum_le_sum_abs _ _)))

lemma S4_norm (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Q) : ‖S4 f‖ ≤ S4 fun a b c d => ‖f a b c d‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => (norm_sum_le _ _).trans (sum_le_sum fun c _ => norm_sum_le _ _)))

lemma S4_const (k : ℝ) : S4 (fun _ _ _ _ => k) = 256 * k := by simp [S4]; ring

/-! ## Real parts -/

lemma re_comm (p q : Q) : (p * q).re = (q * p).re := by simp only [Quaternion.re_mul]; ring

lemma re_le (q : Q) : |q.re| ≤ ‖q‖ := by
  have h := abs_real_inner_le_norm (1 : Q) q
  rwa [Quaternion.inner_def, one_mul, Quaternion.re_star, norm_one, one_mul] at h

/-- The real part, as a continuous linear map. -/
def reL : Q →L[ℝ] ℝ := innerSL ℝ (1 : Q)

lemma reL_apply (q : Q) : reL q = q.re := by
  show inner ℝ (1 : Q) q = _
  rw [Quaternion.inner_def, one_mul, Quaternion.re_star]

/-! ## The charge -/

section charge

variable {A : Type*} [AddCommGroup A] (e : Fin 4 → A)

/-- The product of the links on the way that goes in the directions `a`, `b`, `c`, `d`. -/
def word (U : A → Fin 4 → Q) (x : A) (a b c d : Fin 4) : Q := U x a * U (x + e a) b * U (x + e a + e b) c * U (x + e a + e b + e c) d

/-- The first way. -/
def way (U : A → Fin 4 → Q) (x : A) : Q := word e U x 0 1 2 3

/-- The signed sum of the ways. -/
def cross (U : A → Fin 4 → Q) (x : A) : Q := S4 fun a b c d => lc a b c d • word e U x a b c d

/-- **The charge.** -/
def charge [Fintype A] (U : A → Fin 4 → Q) : ℝ := ∑ x, ((way e U x)⁻¹ * cross e U x).re

/-- **The signed sum of the ways is the sum of the products of the curls of crossed faces.** -/
theorem cross_curl (U : A → Fin 4 → Q) (x : A) : cross e U x = (1 / 4 : ℝ) • S4 fun a b c d => lc a b c d • (curl e U a b x * curl e U c d (x + e a + e b)) := by
  set w := word e U x with hw
  have h : ∀ a b c d, curl e U a b x * curl e U c d (x + e a + e b) = w a b c d - w a b d c - (w b a c d - w b a d c) := fun a b c d => by
    rw [hw]; unfold curl word
    rw [show x + e b + e a = x + e a + e b by abel]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  have h1 : S4 (fun a b c d => lc a b c d • w a b d c) = -cross e U x := S4_o23 w
  have h2 : S4 (fun a b c d => lc a b c d • w b a c d) = -cross e U x := S4_o01 w
  have h3 : S4 (fun a b c d => lc a b c d • w b a d c) = cross e U x := by
    rw [S4_o01 fun a b c d => w a b d c, h1, neg_neg]
  have h4 : S4 (fun a b c d => lc a b c d • (curl e U a b x * curl e U c d (x + e a + e b))) =
      S4 (fun a b c d => lc a b c d • w a b c d) - S4 (fun a b c d => lc a b c d • w a b d c) - (S4 (fun a b c d => lc a b c d • w b a c d) - S4 fun a b c d => lc a b c d • w b a d c) := by
    simp only [h]
    unfold S4; simp only [smul_sub, sum_sub_distrib]
  rw [h4, h1, h2, h3, show S4 (fun a b c d => lc a b c d • w a b c d) = cross e U x from rfl]
  module

lemma cross_le (U : A → Fin 4 → Q) (x : A) : ‖cross e U x‖ ≤ 1 / 4 * S4 fun a b c d => |lc a b c d| * (‖curl e U a b x‖ * ‖curl e U c d (x + e a + e b)‖) := by
  rw [cross_curl, norm_smul]
  refine (mul_le_mul_of_nonneg_left (S4_norm _) (norm_nonneg _)).trans_eq ?_
  rw [show ‖(1 / 4 : ℝ)‖ = 1 / 4 by norm_num]
  congr 1
  exact S4_congr fun a b c d => by rw [norm_smul, norm_mul, Real.norm_eq_abs]

variable [Fintype A]

/-- **The charge is at most twice what the field costs.** -/
theorem charge_le {U : A → Fin 4 → Q} (hU : ∀ x μ, ‖U x μ‖ = 1) : |charge e U| ≤ en e U / 2 := by
  have hw : ∀ x, ‖(way e U x)⁻¹‖ = 1 := fun x => by unfold way word; rw [norm_inv]; simp only [norm_mul, hU]; norm_num
  set c : Fin 4 → Fin 4 → A → ℝ := fun a b x => ‖curl e U a b x‖ with hc
  have h1 : |charge e U| ≤ ∑ x, 1 / 4 * S4 fun a b k d => |lc a b k d| * (c a b x ^ 2 / 2 + c k d (x + e a + e b) ^ 2 / 2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    refine ((re_le _).trans_eq (by rw [norm_mul, hw, one_mul])).trans ((cross_le e U x).trans ?_)
    refine mul_le_mul_of_nonneg_left (S4_le fun a b k d => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by norm_num)
    nlinarith [sq_nonneg (c a b x - c k d (x + e a + e b))]
  refine h1.trans ?_
  set E : Fin 4 → Fin 4 → ℝ := fun a b => ∑ x, c a b x ^ 2 with hE
  have hE0 : ∀ a b, 0 ≤ E a b := fun a b => sum_nonneg fun x _ => sq_nonneg _
  have h2 : ∑ x, 1 / 4 * S4 (fun a b k d => |lc a b k d| * (c a b x ^ 2 / 2 + c k d (x + e a + e b) ^ 2 / 2)) = 1 / 4 * S4 fun a b k d => |lc a b k d| * (E a b / 2 + E k d / 2) := by
    rw [← mul_sum, S4_sum]
    congr 1
    refine S4_congr fun a b k d => ?_
    rw [← mul_sum, sum_add_distrib, ← sum_div, ← sum_div]
    simp only [add_assoc]
    rw [shift_sum (fun x => c k d x ^ 2)]
  have h3 : S4 (fun a b k d => |lc a b k d| * E a b) ≤ 2 * ∑ a, ∑ b, E a b := by
    unfold S4
    rw [mul_sum]; refine sum_le_sum fun a _ => ?_
    rw [mul_sum]; refine sum_le_sum fun b _ => ?_
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right (lc_count a b) (hE0 a b)
  have h4 : S4 (fun a b k d => |lc a b k d| * E k d) = S4 fun a b k d => |lc a b k d| * E a b := by
    rw [← S4_pair fun a b k d => |lc a b k d| * E a b]
    exact S4_congr fun a b k d => by rw [lc_pair]
  have h5 : S4 (fun a b k d => |lc a b k d| * (E a b / 2 + E k d / 2)) = S4 fun a b k d => |lc a b k d| * E a b := by
    have : S4 (fun a b k d => |lc a b k d| * (E a b / 2 + E k d / 2)) = 1 / 2 * S4 (fun a b k d => |lc a b k d| * E a b) + 1 / 2 * S4 (fun a b k d => |lc a b k d| * E k d) := by
      unfold S4; simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun d _ => by ring
    rw [this, h4]; ring
  have h6 : ∑ a, ∑ b, E a b = en e U := by
    unfold en; symm; rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
  rw [h2, h5]
  linarith

end charge

/-! ## Boxes of steps -/

section box

variable {A : Type*} [AddCommGroup A] (e : Fin 4 → A)

/-- The place reached by a whole number of steps in each direction. -/
def emb : (Fin 4 → ℤ) →+ A where
  toFun v := ∑ i, v i • e i
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, add_smul, sum_add_distrib]

/-- One step. -/
abbrev st (i : Fin 4) : Fin 4 → ℤ := Pi.single i 1

lemma emb_st (i : Fin 4) : emb e (st i) = e i := by
  show ∑ j, (Pi.single i 1 : Fin 4 → ℤ) j • e j = e i
  rw [sum_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp)]; simp

/-- At most one step each way in each direction. -/
def box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => {-1, 0, 1}

lemma mem_box {v : Fin 4 → ℤ} (h : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) : v ∈ box := Fintype.mem_piFinset.2 fun i => by simpa using h i

/-- The square of the curl near a site. -/
def around (U : A → Fin 4 → Q) (x : A) : ℝ := ∑ v ∈ box, size e U (x + emb e v) ^ 2

lemma around_nonneg (U : A → Fin 4 → Q) (x : A) : 0 ≤ around e U x := sum_nonneg fun _ _ => sq_nonneg _

lemma two_le (U : A → Fin 4 → Q) (x : A) {v w : Fin 4 → ℤ} (hv : v ∈ box) (hw : w ∈ box) : size e U (x + emb e v) * size e U (x + emb e w) ≤ around e U x := by
  have h1 := single_le_sum (f := fun v => size e U (x + emb e v) ^ 2) (fun _ _ => sq_nonneg _) hv
  have h2 := single_le_sum (f := fun v => size e U (x + emb e v) ^ 2) (fun _ _ => sq_nonneg _) hw
  unfold around
  nlinarith [sq_nonneg (size e U (x + emb e v) - size e U (x + emb e w))]

/-- The four sites of the first way. -/
def pre : Fin 4 → Fin 4 → ℤ := ![0, st 0, st 0 + st 1, st 0 + st 1 + st 2]

lemma total {a b c d : Fin 4} (h : lc a b c d ≠ 0) : e a + e b + e c + e d = e 0 + e 1 + e 2 + e 3 := by
  have := ((lc_perm h).map e).sum_eq
  simpa [add_assoc] using this

end box

/-! ## Moving a step across the first way -/

section move

variable {A : Type*} [AddCommGroup A] [Fintype A] (e : Fin 4 → A) (U : A → Fin 4 → Q)

/-- All four steps. -/
def full : A := e 0 + e 1 + e 2 + e 3

/-- A step taken after or before going back along the first way. -/
def slip (z : A) (b : Fin 4) : Q := U (z + full e) b * (way e U (z + e b))⁻¹ - (way e U z)⁻¹ * U z b

lemma way_step (z : A) (b : Fin 4) : way e U z * U (z + full e) b - U z b * way e U (z + e b) =
    U z 0 * U (z + e 0) 1 * U (z + e 0 + e 1) 2 * curl e U 3 b (z + e 0 + e 1 + e 2) + U z 0 * U (z + e 0) 1 * curl e U 2 b (z + e 0 + e 1) * U (z + e 0 + e 1 + e 2 + e b) 3 +
      U z 0 * curl e U 1 b (z + e 0) * U (z + e 0 + e 1 + e b) 2 * U (z + e 0 + e 1 + e 2 + e b) 3 + curl e U 0 b z * U (z + e 0 + e b) 1 * U (z + e 0 + e 1 + e b) 2 * U (z + e 0 + e 1 + e 2 + e b) 3 := by
  unfold way word curl full
  rw [show z + e b + e 0 = z + e 0 + e b by abel, show z + e 0 + e b + e 1 = z + e 0 + e 1 + e b by abel, show z + e 0 + e 1 + e b + e 2 = z + e 0 + e 1 + e 2 + e b by abel,
    show z + (e 0 + e 1 + e 2 + e 3) = z + e 0 + e 1 + e 2 + e 3 by abel]
  noncomm_ring

variable {U} (h1 : ∀ x μ, ‖U x μ‖ ≤ 2) (h2 : ∀ x μ, 1 / 2 ≤ ‖U x μ‖)
include h1 h2

lemma link_ne (x : A) (μ : Fin 4) : U x μ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (h2 x μ))

lemma way_ne (z : A) : way e U z ≠ 0 := by
  unfold way word
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (link_ne h1 h2 _ _) (link_ne h1 h2 _ _)) (link_ne h1 h2 _ _)) (link_ne h1 h2 _ _)

lemma way_inv (z : A) : ‖(way e U z)⁻¹‖ ≤ 16 := by
  have : 1 / 16 ≤ ‖way e U z‖ := by
    unfold way word
    rw [norm_mul, norm_mul, norm_mul]
    calc (1 / 16 : ℝ) = 1 / 2 * (1 / 2) * (1 / 2) * (1 / 2) := by norm_num
      _ ≤ _ := by gcongr <;> exact h2 _ _
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) this).trans_eq (by norm_num)

lemma slip_le (z : A) (b : Fin 4) : ‖slip e U z b‖ ≤ 2048 * ∑ j, size e U (z + emb e (pre j)) := by
  have w1 := way_ne e h1 h2 z
  have w2 := way_ne e h1 h2 (z + e b)
  have e1 : slip e U z b = (way e U z)⁻¹ * (way e U z * U (z + full e) b - U z b * way e U (z + e b)) * (way e U (z + e b))⁻¹ := by
    unfold slip
    rw [mul_sub, inv_mul_cancel_left₀ w1, sub_mul, ← mul_assoc, mul_assoc _ (way e U (z + e b)), mul_inv_cancel₀ w2, mul_one]
  have n0 : ∀ X Y : Q, ∀ s t : ℝ, ‖X‖ ≤ s → ‖Y‖ ≤ t → 0 ≤ s → ‖X * Y‖ ≤ s * t := fun X Y s t hx hy hs => by
    rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) hs
  have p0 : z + emb e (pre 0) = z := by simp [pre]
  have p1 : z + emb e (pre 1) = z + e 0 := by show z + emb e (st 0) = _; rw [emb_st]
  have p2 : z + emb e (pre 2) = z + e 0 + e 1 := by show z + emb e (st 0 + st 1) = _; rw [map_add, emb_st, emb_st]; abel
  have p3 : z + emb e (pre 3) = z + e 0 + e 1 + e 2 := by show z + emb e (st 0 + st 1 + st 2) = _; rw [map_add, map_add, emb_st, emb_st, emb_st]; abel
  have e2 : ‖way e U z * U (z + full e) b - U z b * way e U (z + e b)‖ ≤ 8 * ∑ j, size e U (z + emb e (pre j)) := by
    rw [way_step, Fin.sum_univ_four, p0, p1, p2, p3]
    have c := curl_le_size e U
    have s := size_nonneg e U
    have t3 := n0 _ _ (2 * 2 * 2) _ (n0 _ _ _ _ (n0 _ _ _ _ (h1 z 0) (h1 (z + e 0) 1) (by norm_num)) (h1 (z + e 0 + e 1) 2) (by norm_num)) (c 3 b (z + e 0 + e 1 + e 2)) (by norm_num)
    have t2 := n0 _ _ (2 * 2 * size e U (z + e 0 + e 1)) _ (n0 _ _ _ _ (n0 _ _ _ _ (h1 z 0) (h1 (z + e 0) 1) (by norm_num)) (c 2 b (z + e 0 + e 1)) (by norm_num)) (h1 (z + e 0 + e 1 + e 2 + e b) 3) (by have := s (z + e 0 + e 1); positivity)
    have t1 := n0 _ _ (2 * size e U (z + e 0) * 2) _ (n0 _ _ _ _ (n0 _ _ _ _ (h1 z 0) (c 1 b (z + e 0)) (by norm_num)) (h1 (z + e 0 + e 1 + e b) 2) (by have := s (z + e 0); positivity)) (h1 (z + e 0 + e 1 + e 2 + e b) 3) (by have := s (z + e 0); positivity)
    have t0 := n0 _ _ (size e U z * 2 * 2) _ (n0 _ _ _ _ (n0 _ _ _ _ (c 0 b z) (h1 (z + e 0 + e b) 1) (s z)) (h1 (z + e 0 + e 1 + e b) 2) (by have := s z; positivity)) (h1 (z + e 0 + e 1 + e 2 + e b) 3) (by have := s z; positivity)
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t3 t2)) t1)) t0).trans_eq ?_)
    ring
  rw [e1]
  have hs : 0 ≤ ∑ j, size e U (z + emb e (pre j)) := sum_nonneg fun _ _ => size_nonneg _ _ _
  calc _ ≤ 16 * (8 * ∑ j, size e U (z + emb e (pre j))) * 16 := n0 _ _ _ _ (n0 _ _ _ _ (way_inv e h1 h2 z) e2 (by norm_num)) (way_inv e h1 h2 _) (by positivity)
    _ = _ := by ring

end move

/-! ## The speed of the charge -/

section speed

variable {A : Type*} [AddCommGroup A] [Fintype A] (e : Fin 4 → A)

/-- The speed of one way, when the links move with speeds `v`. -/
def dword (U v : A → Fin 4 → Q) (x : A) (a b c d : Fin 4) : Q :=
  v x a * U (x + e a) b * U (x + e a + e b) c * U (x + e a + e b + e c) d + U x a * v (x + e a) b * U (x + e a + e b) c * U (x + e a + e b + e c) d +
    U x a * U (x + e a) b * v (x + e a + e b) c * U (x + e a + e b + e c) d + U x a * U (x + e a) b * U (x + e a + e b) c * v (x + e a + e b + e c) d

/-- The speed of the charge. -/
def dcharge (U v : A → Fin 4 → Q) : ℝ :=
  ∑ x, (-((way e U x)⁻¹ * dword e U v x 0 1 2 3 * (way e U x)⁻¹ * cross e U x).re + ((way e U x)⁻¹ * S4 fun a b c d => lc a b c d • dword e U v x a b c d).re)

section parts

variable (U v : A → Fin 4 → Q)

/-- The terms with the moving link at one end of the way: together they hold a slip and a curl. -/
def H0 (a b c d : Fin 4) : ℝ := ∑ x, (slip e U (x - e b) b * (v x a * (U (x + e a) c * U (x + e a + e c) d))).re

/-- The same at the other end. -/
def H1 (a b c d : Fin 4) : ℝ := ∑ x, (slip e U (x - e b - e c - e d) b * (U (x - e c - e d) c * U (x - e c - e d + e c) d * v x a)).re

lemma ends_zero : S4 (fun a b c d => lc a b c d • ∑ x, ((way e U x)⁻¹ * (v x a * U (x + e a) b * U (x + e a + e b) c * U (x + e a + e b + e c) d)).re) +
    S4 (fun a b c d => lc a b c d • ∑ x, ((way e U x)⁻¹ * (U x a * v (x + e a) b * U (x + e a + e b) c * U (x + e a + e b + e c) d)).re) = S4 fun a b c d => lc a b c d • H0 e U v a b c d := by
  rw [← S4_oturn fun a b c d => ∑ x, ((way e U x)⁻¹ * (v x a * U (x + e a) b * U (x + e a + e b) c * U (x + e a + e b + e c) d)).re,
    ← neg_neg (S4 fun a b c d => lc a b c d • ∑ x, ((way e U x)⁻¹ * (U x a * v (x + e a) b * U (x + e a + e b) c * U (x + e a + e b + e c) d)).re),
    ← S4_o01 fun a b c d => ∑ x, ((way e U x)⁻¹ * (U x a * v (x + e a) b * U (x + e a + e b) c * U (x + e a + e b + e c) d)).re, ← S4_neg, ← S4_add]
  refine S4_congr fun a b c d => ?_
  by_cases h : lc a b c d = 0
  · simp only [h, zero_smul, neg_zero, add_zero]
  rw [← sub_eq_add_neg, ← smul_sub]
  congr 1
  refine (congrArg₂ (· - ·) rfl (shift_sum (fun x => ((way e U x)⁻¹ * (U x b * v (x + e b) a * U (x + e b + e a) c * U (x + e b + e a + e c) d)).re) (-e b)).symm).trans ?_
  unfold H0
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hx : x - e b + full e = x + e a + e c + e d := by unfold full; rw [← total e h]; abel
  unfold slip
  rw [hx, sub_add_cancel, ← sub_eq_add_neg, sub_add_cancel, sub_mul, Quaternion.re_sub]
  congr 1
  · rw [mul_assoc (U _ b), re_comm (U _ b)]; simp only [mul_assoc]
  · simp only [mul_assoc]

lemma ends_one : S4 (fun a b c d => lc a b c d • ∑ x, ((way e U x)⁻¹ * (U x a * U (x + e a) b * v (x + e a + e b) c * U (x + e a + e b + e c) d)).re) +
    S4 (fun a b c d => lc a b c d • ∑ x, ((way e U x)⁻¹ * (U x a * U (x + e a) b * U (x + e a + e b) c * v (x + e a + e b + e c) d)).re) = S4 fun a b c d => lc a b c d • H1 e U v a b c d := by
  rw [← S4_opair fun a b c d => ∑ x, ((way e U x)⁻¹ * (U x a * U (x + e a) b * v (x + e a + e b) c * U (x + e a + e b + e c) d)).re,
    ← neg_neg (S4 fun a b c d => lc a b c d • ∑ x, ((way e U x)⁻¹ * (U x a * U (x + e a) b * U (x + e a + e b) c * v (x + e a + e b + e c) d)).re),
    ← S4_oround fun a b c d => ∑ x, ((way e U x)⁻¹ * (U x a * U (x + e a) b * U (x + e a + e b) c * v (x + e a + e b + e c) d)).re, ← S4_neg, ← S4_add]
  refine S4_congr fun a b c d => ?_
  by_cases h : lc a b c d = 0
  · simp only [h, zero_smul, neg_zero, add_zero]
  rw [← sub_eq_add_neg, ← smul_sub]
  congr 1
  refine (congrArg₂ (· - ·) (shift_sum (fun x => ((way e U x)⁻¹ * (U x c * U (x + e c) d * v (x + e c + e d) a * U (x + e c + e d + e a) b)).re) (-e c - e d)).symm
    (shift_sum (fun x => ((way e U x)⁻¹ * (U x b * U (x + e b) c * U (x + e b + e c) d * v (x + e b + e c + e d) a)).re) (-e b - e c - e d)).symm).trans ?_
  unfold H1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hx : x - e b - e c - e d + full e = x + e a := by unfold full; rw [← total e h]; abel
  have s1 : x + (-e c - e d) = x - e c - e d := by abel
  have s2 : x - e c - e d + e c + e d = x := by abel
  have s3 : x + (-e b - e c - e d) = x - e b - e c - e d := by abel
  have s4 : x - e b - e c - e d + e b = x - e c - e d := by abel
  unfold slip
  rw [hx, s1, s2, s3, s4, s2, sub_mul, Quaternion.re_sub]
  congr 1
  · rw [mul_assoc (U _ b), re_comm (U _ b)]; simp only [mul_assoc]
  · simp only [mul_assoc]

end parts

/-- The square of the curl near a link, weighed by the speed of the link. -/
def pull (U v : A → Fin 4 → Q) (a : Fin 4) : ℝ := ∑ x, ‖v x a‖ * around e U x

lemma pull_nonneg (U v : A → Fin 4 → Q) (a : Fin 4) : 0 ≤ pull e U v a := sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (around_nonneg e U x)

section bound

variable {U v : A → Fin 4 → Q} (h1 : ∀ x μ, ‖U x μ‖ ≤ 2) (h2 : ∀ x μ, 1 / 2 ≤ ‖U x μ‖)
include h1 h2

omit [Fintype A] h1 h2 in
lemma lcz_ne {a b c d : Fin 4} (h : lc a b c d ≠ 0) : lcz a b c d ≠ 0 := fun h0 => h (by unfold lc; rw [h0]; simp)

lemma ends_zero_le : |S4 fun a b c d => lc a b c d • H0 e U v a b c d| ≤ 262144 * ∑ a, pull e U v a := by
  rw [S4_odd, smul_eq_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hb : ∀ a b c d, |lc a b c d • (H0 e U v a b c d - H0 e U v a b d c)| ≤ 8192 * pull e U v a := fun a b c d => by
    by_cases h : lc a b c d = 0
    · rw [h, zero_smul, abs_zero]; have := pull_nonneg e U v a; positivity
    have e1 : H0 e U v a b c d - H0 e U v a b d c = ∑ x, (slip e U (x - e b) b * (v x a * curl e U c d (x + e a))).re := by
      unfold H0 curl
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by rw [mul_sub, mul_sub, Quaternion.re_sub]
    rw [e1, smul_eq_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (lc_abs a b c d)).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    unfold pull
    rw [mul_sum]
    refine sum_le_sum fun x _ => (re_le _).trans ?_
    rw [norm_mul, norm_mul]
    have s1 := slip_le e h1 h2 (x - e b) b
    have s2 := curl_le_size e U c d (x + e a)
    have s3 : (∑ j, size e U (x - e b + emb e (pre j))) * size e U (x + e a) ≤ 4 * around e U x := by
      rw [sum_mul]
      refine (sum_le_sum (g := fun _ => around e U x) fun j _ => ?_).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
      have q1 : x - e b + emb e (pre j) = x + emb e (pre j - st b) := by rw [map_sub, emb_st]; abel
      have q2 : x + e a = x + emb e (st a) := by rw [emb_st]
      rw [q1, q2]
      refine two_le e U x (mem_box ?_) (mem_box ?_)
      · clear * -; revert j b; decide +kernel
      · clear * -; revert a; decide +kernel
    calc _ ≤ 2048 * (∑ j, size e U (x - e b + emb e (pre j))) * (‖v x a‖ * size e U (x + e a)) :=
          mul_le_mul s1 (mul_le_mul_of_nonneg_left s2 (norm_nonneg _)) (by positivity) ((norm_nonneg _).trans s1)
      _ = 2048 * ‖v x a‖ * ((∑ j, size e U (x - e b + emb e (pre j))) * size e U (x + e a)) := by ring
      _ ≤ 2048 * ‖v x a‖ * (4 * around e U x) := mul_le_mul_of_nonneg_left s3 (by positivity)
      _ = _ := by ring
  have := (S4_abs _).trans (S4_le hb)
  have e2 : S4 (fun a _ _ _ => 8192 * pull e U v a) = 524288 * ∑ a, pull e U v a := by
    unfold S4; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    exact sum_congr rfl fun a _ => by push_cast; ring
  rw [e2] at this
  linarith

lemma ends_one_le : |S4 fun a b c d => lc a b c d • H1 e U v a b c d| ≤ 262144 * ∑ a, pull e U v a := by
  rw [S4_odd, smul_eq_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hb : ∀ a b c d, |lc a b c d • (H1 e U v a b c d - H1 e U v a b d c)| ≤ 8192 * pull e U v a := fun a b c d => by
    by_cases h : lc a b c d = 0
    · rw [h, zero_smul, abs_zero]; have := pull_nonneg e U v a; positivity
    have e1 : H1 e U v a b c d - H1 e U v a b d c = ∑ x, (slip e U (x - e b - e c - e d) b * (curl e U c d (x - e c - e d) * v x a)).re := by
      unfold H1 curl
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [show x - e b - e d - e c = x - e b - e c - e d by abel, show x - e d - e c = x - e c - e d by abel, sub_mul, mul_sub, Quaternion.re_sub]
    rw [e1, smul_eq_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (lc_abs a b c d)).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    unfold pull
    rw [mul_sum]
    refine sum_le_sum fun x _ => (re_le _).trans ?_
    rw [norm_mul, norm_mul]
    have s1 := slip_le e h1 h2 (x - e b - e c - e d) b
    have s2 := curl_le_size e U c d (x - e c - e d)
    have hz := lcz_ne h
    have s3 : (∑ j, size e U (x - e b - e c - e d + emb e (pre j))) * size e U (x - e c - e d) ≤ 4 * around e U x := by
      rw [sum_mul]
      refine (sum_le_sum (g := fun _ => around e U x) fun j _ => ?_).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
      have q1 : x - e b - e c - e d + emb e (pre j) = x + emb e (pre j - st b - st c - st d) := by rw [map_sub, map_sub, map_sub, emb_st, emb_st, emb_st]; abel
      have q2 : x - e c - e d = x + emb e (-st c - st d) := by rw [map_sub, map_neg, emb_st, emb_st]; abel
      rw [q1, q2]
      refine two_le e U x (mem_box ?_) (mem_box ?_)
      · clear * - hz; revert j a b c d; decide +kernel
      · clear * - hz; revert a b c d; decide +kernel
    calc _ ≤ 2048 * (∑ j, size e U (x - e b - e c - e d + emb e (pre j))) * (size e U (x - e c - e d) * ‖v x a‖) :=
          mul_le_mul s1 (mul_le_mul_of_nonneg_right s2 (norm_nonneg _)) (by positivity) ((norm_nonneg _).trans s1)
      _ = 2048 * ‖v x a‖ * ((∑ j, size e U (x - e b - e c - e d + emb e (pre j))) * size e U (x - e c - e d)) := by ring
      _ ≤ 2048 * ‖v x a‖ * (4 * around e U x) := mul_le_mul_of_nonneg_left s3 (by positivity)
      _ = _ := by ring
  have := (S4_abs _).trans (S4_le hb)
  have e2 : S4 (fun a _ _ _ => 8192 * pull e U v a) = 524288 * ∑ a, pull e U v a := by
    unfold S4; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    exact sum_congr rfl fun a _ => by push_cast; ring
  rw [e2] at this
  linarith

omit h2 in
lemma dword_le (x : A) : ‖dword e U v x 0 1 2 3‖ ≤ 8 * ∑ j, ‖v (x + emb e (pre j)) j‖ := by
  have p0 : x + emb e (pre 0) = x := by simp [pre]
  have p1 : x + emb e (pre 1) = x + e 0 := by show x + emb e (st 0) = _; rw [emb_st]
  have p2 : x + emb e (pre 2) = x + e 0 + e 1 := by show x + emb e (st 0 + st 1) = _; rw [map_add, emb_st, emb_st]; abel
  have p3 : x + emb e (pre 3) = x + e 0 + e 1 + e 2 := by show x + emb e (st 0 + st 1 + st 2) = _; rw [map_add, map_add, emb_st, emb_st, emb_st]; abel
  rw [Fin.sum_univ_four, p0, p1, p2, p3]
  have g := fun x μ => norm_nonneg (U x μ)
  have k := fun x μ => norm_nonneg (v x μ)
  have t0 : ‖v x 0 * U (x + e 0) 1 * U (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3‖ ≤ 8 * ‖v x 0‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ ‖v x 0‖ * 2 * 2 * 2 := by gcongr <;> exact h1 _ _
      _ = _ := by ring
  have t1 : ‖U x 0 * v (x + e 0) 1 * U (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3‖ ≤ 8 * ‖v (x + e 0) 1‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ 2 * ‖v (x + e 0) 1‖ * 2 * 2 := by gcongr <;> exact h1 _ _
      _ = _ := by ring
  have t2 : ‖U x 0 * U (x + e 0) 1 * v (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3‖ ≤ 8 * ‖v (x + e 0 + e 1) 2‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ 2 * 2 * ‖v (x + e 0 + e 1) 2‖ * 2 := by gcongr <;> exact h1 _ _
      _ = _ := by ring
  have t3 : ‖U x 0 * U (x + e 0) 1 * U (x + e 0 + e 1) 2 * v (x + e 0 + e 1 + e 2) 3‖ ≤ 8 * ‖v (x + e 0 + e 1 + e 2) 3‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ 2 * 2 * 2 * ‖v (x + e 0 + e 1 + e 2) 3‖ := by gcongr <;> exact h1 _ _
      _ = _ := by ring
  unfold dword
  have a0 := norm_add_le (v x 0 * U (x + e 0) 1 * U (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3) (U x 0 * v (x + e 0) 1 * U (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3)
  have a1 := norm_add_le (v x 0 * U (x + e 0) 1 * U (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3 + U x 0 * v (x + e 0) 1 * U (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3) (U x 0 * U (x + e 0) 1 * v (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3)
  have a2 := norm_add_le (v x 0 * U (x + e 0) 1 * U (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3 + U x 0 * v (x + e 0) 1 * U (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3 + U x 0 * U (x + e 0) 1 * v (x + e 0 + e 1) 2 * U (x + e 0 + e 1 + e 2) 3) (U x 0 * U (x + e 0) 1 * U (x + e 0 + e 1) 2 * v (x + e 0 + e 1 + e 2) 3)
  linarith only [t0, t1, t2, t3, a0, a1, a2]

/-- The part of the speed that comes from the first way. -/
lemma first_le : |∑ x, ((way e U x)⁻¹ * dword e U v x 0 1 2 3 * (way e U x)⁻¹ * cross e U x).re| ≤ 131072 * ∑ a, pull e U v a := by
  have hb : ∀ j a b c d, |lc a b c d| * ∑ x, ‖v (x + emb e (pre j)) j‖ * (size e U x * size e U (x + e a + e b)) ≤ pull e U v j := fun j a b c d => by
    by_cases h : lc a b c d = 0
    · rw [h, abs_zero, zero_mul]; exact pull_nonneg e U v j
    refine (mul_le_of_le_one_left (sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (mul_nonneg (size_nonneg _ _ _) (size_nonneg _ _ _))) (lc_abs a b c d)).trans ?_
    rw [← shift_sum _ (-emb e (pre j))]
    refine sum_le_sum fun x _ => ?_
    rw [neg_add_cancel_right]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hz := lcz_ne h
    have q1 : x + -emb e (pre j) = x + emb e (-pre j) := by rw [map_neg]
    have q2 : x + -emb e (pre j) + e a + e b = x + emb e (-pre j + st a + st b) := by rw [map_add, map_add, map_neg, emb_st, emb_st]; abel
    rw [q2, q1]
    refine two_le e U x (mem_box ?_) (mem_box ?_)
    · clear * -; revert j; decide +kernel
    · clear * - hz; revert j a b c d; decide +kernel
  have hx : ∀ x, |((way e U x)⁻¹ * dword e U v x 0 1 2 3 * (way e U x)⁻¹ * cross e U x).re| ≤
      512 * ∑ j, S4 fun a b c d => |lc a b c d| * (‖v (x + emb e (pre j)) j‖ * (size e U x * size e U (x + e a + e b))) := fun x => by
    refine (re_le _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    have w := way_inv e h1 h2 x
    have d := dword_le e (v := v) h1 x
    have c : ‖cross e U x‖ ≤ 1 / 4 * S4 fun a b c d => |lc a b c d| * (size e U x * size e U (x + e a + e b)) := (cross_le e U x).trans
      (mul_le_mul_of_nonneg_left (S4_le fun a b c d => mul_le_mul_of_nonneg_left (mul_le_mul (curl_le_size e U a b x) (curl_le_size e U c d _) (norm_nonneg _) (size_nonneg _ _ _)) (abs_nonneg _)) (by norm_num))
    have hs : 0 ≤ ∑ j, ‖v (x + emb e (pre j)) j‖ := sum_nonneg fun _ _ => norm_nonneg _
    calc _ ≤ 16 * (8 * ∑ j, ‖v (x + emb e (pre j)) j‖) * 16 * (1 / 4 * S4 fun a b c d => |lc a b c d| * (size e U x * size e U (x + e a + e b))) := by gcongr
      _ = 512 * ((∑ j, ‖v (x + emb e (pre j)) j‖) * S4 fun a b c d => |lc a b c d| * (size e U x * size e U (x + e a + e b))) := by ring
      _ = _ := by
          congr 1
          rw [sum_mul]
          refine sum_congr rfl fun j _ => ?_
          unfold S4; simp only [mul_sum]
          exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hx x).trans ?_)
  rw [← mul_sum, sum_comm]
  have hj : ∀ j, ∑ x, S4 (fun a b c d => |lc a b c d| * (‖v (x + emb e (pre j)) j‖ * (size e U x * size e U (x + e a + e b)))) ≤ 256 * pull e U v j := fun j => by
    rw [S4_sum, ← S4_const]
    exact S4_le fun a b c d => by rw [← mul_sum]; exact hb j a b c d
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hj j) (by norm_num)).trans_eq ?_
  rw [← mul_sum]; ring

/-- **The charge cannot drift**: it moves at a speed of at most `10⁶ ∑ |v| (curl)²`. -/
theorem drift : |dcharge e U v| ≤ 10 ^ 6 * ∑ a, pull e U v a := by
  have hs : dcharge e U v = -(∑ x, ((way e U x)⁻¹ * dword e U v x 0 1 2 3 * (way e U x)⁻¹ * cross e U x).re) +
      ((S4 fun a b c d => lc a b c d • H0 e U v a b c d) + S4 fun a b c d => lc a b c d • H1 e U v a b c d) := by
    unfold dcharge
    rw [sum_add_distrib, sum_neg_distrib, ← ends_zero, ← ends_one]
    congr 1
    rw [← S4_add, ← S4_add, ← S4_add]
    have : ∀ x, ((way e U x)⁻¹ * S4 fun a b c d => lc a b c d • dword e U v x a b c d).re = S4 fun a b c d => lc a b c d * ((way e U x)⁻¹ * dword e U v x a b c d).re := fun x => by
      rw [← reL_apply]; unfold S4
      simp only [mul_sum, map_sum, mul_smul_comm, map_smul, reL_apply, smul_eq_mul]
    simp only [this]
    rw [S4_sum]
    refine S4_congr fun a b c d => ?_
    rw [← mul_sum, ← smul_add, ← smul_add, ← smul_add, smul_eq_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold dword
    rw [mul_add, mul_add, mul_add, Quaternion.re_add, Quaternion.re_add, Quaternion.re_add]; ring
  have f1 := first_le e (v := v) h1 h2
  have f2 := ends_zero_le e (v := v) h1 h2
  have f3 := ends_one_le e (v := v) h1 h2
  have f0 : 0 ≤ ∑ a, pull e U v a := sum_nonneg fun a _ => pull_nonneg e U v a
  rw [hs]
  have a1 := abs_add_le (-(∑ x, ((way e U x)⁻¹ * dword e U v x 0 1 2 3 * (way e U x)⁻¹ * cross e U x).re)) ((S4 fun a b c d => lc a b c d • H0 e U v a b c d) + S4 fun a b c d => lc a b c d • H1 e U v a b c d)
  have a2 := abs_add_le (S4 fun a b c d => lc a b c d • H0 e U v a b c d) (S4 fun a b c d => lc a b c d • H1 e U v a b c d)
  rw [abs_neg] at a1
  linarith only [f0, f1, f2, f3, a1, a2]

end bound

/-! ## Along a path of fields -/

/-- The charge along a path of fields. -/
theorem charge_deriv {V : ℝ → A → Fin 4 → Q} {v : A → Fin 4 → Q} {s : ℝ} (hv : ∀ x μ, HasDerivAt (fun s => V s x μ) (v x μ) s) (hn : ∀ x, way e (V s) x ≠ 0) :
    HasDerivAt (fun s => charge e (V s)) (dcharge e (V s) v) s := by
  have hw : ∀ x a b c d, HasDerivAt (fun s => word e (V s) x a b c d) (dword e (V s) v x a b c d) s := fun x a b c d => by
    refine ((((hv x a).fun_mul (hv (x + e a) b)).fun_mul (hv (x + e a + e b) c)).fun_mul (hv (x + e a + e b + e c) d)).congr_deriv ?_
    unfold dword; noncomm_ring
  have hc : ∀ x, HasDerivAt (fun s => cross e (V s) x) (S4 fun a b c d => lc a b c d • dword e (V s) v x a b c d) s := fun x => by
    unfold cross S4
    exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun d _ => (hw x a b c d).fun_const_smul (lc a b c d)
  unfold charge dcharge
  refine HasDerivAt.fun_sum fun x _ => ?_
  have hi : HasDerivAt (fun s => (way e (V s) x)⁻¹) (-((way e (V s) x)⁻¹ * dword e (V s) v x 0 1 2 3 * (way e (V s) x)⁻¹)) s := by
    have h := (hasFDerivAt_inv' (𝕜 := ℝ) (hn x)).comp_hasDerivAt s (hw x 0 1 2 3)
    refine h.congr_deriv ?_
    simp [ContinuousLinearMap.mulLeftRight_apply]
  have h := reL.hasFDerivAt.comp_hasDerivAt s (hi.fun_mul (hc x))
  simp only [Function.comp_def, reL_apply] at h
  refine h.congr_deriv ?_
  rw [neg_mul, Quaternion.re_add, Quaternion.re_neg]

/-- **Along a path of fields the charge changes by at most the speed of the links against the square of the curl.** -/
theorem charge_path {V v : ℝ → A → Fin 4 → Q} {K : ℝ} (hv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x μ, HasDerivAt (fun s => V s x μ) (v s x μ) s)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x μ, ‖V s x μ‖ ≤ 2) (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x μ, 1 / 2 ≤ ‖V s x μ‖)
    (hK : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ a, pull e (V s) (v s) a ≤ K) : |charge e (V 1) - charge e (V 0)| ≤ 10 ^ 6 * K := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => charge e (V s)) (f' := fun s => dcharge e (V s) (v s)) (s := Set.Icc (0 : ℝ) 1) (x := 0) (y := 1) (C := 10 ^ 6 * K)
    (fun s hs => (charge_deriv e (hv s hs) fun x => way_ne e (h1 s hs) (h2 s hs) x).hasDerivWithinAt)
    (fun s hs => (drift e (h1 s hs) (h2 s hs)).trans (mul_le_mul_of_nonneg_left (hK s hs) (by norm_num))) (convex_Icc 0 1) (by simp) (by simp)
  simpa using h

end speed

end RH.ClogLimit

end

#print axioms RH.ClogLimit.cross_curl
#print axioms RH.ClogLimit.charge_le
#print axioms RH.ClogLimit.slip_le
#print axioms RH.ClogLimit.drift
#print axioms RH.ClogLimit.charge_path
