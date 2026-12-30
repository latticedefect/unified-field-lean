import Vendor.Whole.Dec29.FractalFabric.Charge

/-!
# The charge bound with its remainder: a field near the bound has one hand

Tom, 2026-12-29: "the dirac 4d spinor", "chase this its there", "Yes, one-handed".

The 4D Dirac spinor is two Weyl spinors, one for each factor of `Spin(4) = SU(2) × SU(2)`, and the six planes of the lattice split
three and three between those factors: a field strength `F = F⁺ + F⁻` has a self-dual and an anti-self-dual hand. The topological
charge is `‖F⁺‖² − ‖F⁻‖²` and the action `‖F⁺‖² + ‖F⁻‖²`, so the charge is at most the action, with equality exactly when one hand
is empty. `RH.ClogLimit.charge_le` is the lattice form of that inequality: for every field of unit quaternions, `|charge| ≤ en/2`.
This file gives it its remainder.

* `term_eq`: for a unit quaternion `w` and `t = ±1`, `(‖p‖² + ‖q‖²)/2 − t Re(w⁻¹ p q) = ‖p − t w q*‖²/2`, since `⟨u, v⟩ = Re(u v*)`.
* **`hand σ U`**: the defect of one hand, `Σ_x ¼ Σ |lc| ‖curl_ab(x) − σ lc · way(x) · curl_cd(x + a + b)*‖²/2` over the ordered
  quadruples of directions, `σ = ±1` choosing the hand.
* **`hands_le`**: `σ · charge + hand σ U ≤ en/2` for every unit field, `σ = ±1`. The old bound is the case where the defect is dropped.
* **`hand_min_le`**: so the smaller of the two defects is at most `en/2 − |charge|`.
* **`one_hand_of_eq`**: a field with `|charge| = en/2` has one defect zero, and then **`face_of_hand`**: every face's curl is its crossed
  face's, carried round the corner by the way: `curl_ab(x) = σ lc · way(x) · curl_cd(x + a + b)*`. That is the lattice form of
  self-duality, or of anti-self-duality: near the identity `way ≈ 1` and a curl is a pure quaternion, `q* = −q`, so the condition reads
  `F_ab = −σ ε_abcd F_cd`.

**What it says.** The bound the cheapest clog meets is the bound between the two hands of the Dirac spinor's group. Since the cheapest
clog's cost tends to `π²` against a charge forced to an odd multiple of `2π²` (`RH.ClogLimit.clog_limit`, `odd_flux`), the clog is the
field that saturates it in the limit, and by `face_of_hand` saturation is one hand. `ClogHand.lean` exports the charge bound from
`RH.ClogLimit.cut_bound` (`cut_charge`) and proves it: the cheapest clog is one-handed up to any `ε` on large blocks (`cheapest_one_hand`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DiracHands

open Finset Quaternion RH.ClogLimit

/-! ## One term -/

theorem term_eq {p q w : Q} (hw : ‖w‖ = 1) {t : ℝ} (ht : t = 1 ∨ t = -1) :
    ‖p‖ ^ 2 / 2 + ‖q‖ ^ 2 / 2 - t * (w⁻¹ * (p * q)).re = ‖p - t • (w * star q)‖ ^ 2 / 2 := by
  have hinv : w⁻¹ = star w := by
    rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hw]; simp
  have hn : ‖w * star q‖ = ‖q‖ := by rw [norm_mul, norm_star, hw, one_mul]
  have hin : inner ℝ p (w * star q) = (w⁻¹ * (p * q)).re := by
    rw [Quaternion.inner_def, star_mul, star_star, hinv, ← mul_assoc, re_comm (p * q) (star w)]
  have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ht2, one_mul, hn, hin]
  ring

/-- The sign of an order of the four directions is `0`, `1` or `−1`. -/
theorem lc_cases (a b c d : Fin 4) : lc a b c d = 0 ∨ lc a b c d = 1 ∨ lc a b c d = -1 := by
  have h : ∀ a b c d : Fin 4, lcz a b c d = 0 ∨ lcz a b c d = 1 ∨ lcz a b c d = -1 := by decide +kernel
  unfold lc
  rcases h a b c d with h | h | h <;> rw [h] <;> norm_num

/-- One term with its sign: `|s| (‖p‖² + ‖q‖²)/2 − σ s Re(w⁻¹ p q) = |s| ‖p − σ s w q*‖²/2`. -/
theorem term_sign {p q w : Q} (hw : ‖w‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a b c d : Fin 4) :
    |lc a b c d| * (‖p‖ ^ 2 / 2 + ‖q‖ ^ 2 / 2) - σ * lc a b c d * (w⁻¹ * (p * q)).re =
      |lc a b c d| * (‖p - (σ * lc a b c d) • (w * star q)‖ ^ 2 / 2) := by
  rcases lc_cases a b c d with h | h | h <;> rw [h]
  · simp
  · rw [abs_one, one_mul, one_mul, mul_one]
    exact term_eq hw (by rcases hσ with rfl | rfl <;> norm_num)
  · rw [abs_neg, abs_one, one_mul, one_mul]
    have := term_eq (p := p) (q := q) hw (t := σ * -1) (by rcases hσ with rfl | rfl <;> norm_num)
    rw [← this]

/-! ## The two hands -/

section hands

variable {A : Type*} [AddCommGroup A] [Fintype A] (e : Fin 4 → A)

/-- **The defect of one hand**: how far each face's curl is from its crossed face's, carried round the corner by the way. -/
def hand (σ : ℝ) (U : A → Fin 4 → Q) : ℝ :=
  ∑ x, 1 / 4 * S4 fun a b c d => |lc a b c d| * (‖curl e U a b x - (σ * lc a b c d) • (way e U x * star (curl e U c d (x + e a + e b)))‖ ^ 2 / 2)

theorem hand_nonneg (σ : ℝ) (U : A → Fin 4 → Q) : 0 ≤ hand e σ U :=
  sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (by positivity))

/-- The real part of `w` times a sum over four directions. -/
theorem re_mul_S4 (w : Q) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Q) : (w * S4 f).re = S4 fun a b c d => (w * f a b c d).re := by
  have h : ∀ z : Q, z.re = reL z := fun z => (reL_apply z).symm
  rw [h]
  unfold S4
  simp only [Finset.mul_sum, map_sum, h]

/-- **The charge as a sum of signed terms.** -/
theorem charge_terms (U : A → Fin 4 → Q) : charge e U = ∑ x, 1 / 4 * S4 fun a b c d => lc a b c d * ((way e U x)⁻¹ * (curl e U a b x * curl e U c d (x + e a + e b))).re := by
  unfold charge
  refine sum_congr rfl fun x _ => ?_
  rw [cross_curl, mul_smul_comm, Quaternion.re_smul, re_mul_S4, smul_eq_mul]
  congr 1
  refine S4_congr fun a b c d => ?_
  rw [mul_smul_comm, Quaternion.re_smul, smul_eq_mul]

/-- The old bound before the defect: the half sum of the squares of the crossed curls is at most `en/2` (the steps of `charge_le`). -/
theorem half_le (U : A → Fin 4 → Q) :
    ∑ x, 1 / 4 * S4 (fun a b k d => |lc a b k d| * (‖curl e U a b x‖ ^ 2 / 2 + ‖curl e U k d (x + e a + e b)‖ ^ 2 / 2)) ≤ en e U / 2 := by
  set c : Fin 4 → Fin 4 → A → ℝ := fun a b x => ‖curl e U a b x‖ with hc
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
  show ∑ x, 1 / 4 * S4 (fun a b k d => |lc a b k d| * (c a b x ^ 2 / 2 + c k d (x + e a + e b) ^ 2 / 2)) ≤ en e U / 2
  rw [h2, h5]
  linarith

/-- **The charge bound with the defect of one hand**: `σ · charge + hand σ ≤ en/2`, for every field of unit quaternions and `σ = ±1`. -/
theorem hands_le {U : A → Fin 4 → Q} (hU : ∀ x μ, ‖U x μ‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    σ * charge e U + hand e σ U ≤ en e U / 2 := by
  have hw : ∀ x, ‖way e U x‖ = 1 := fun x => by unfold way word; simp only [norm_mul, hU]; norm_num
  have key : σ * charge e U + hand e σ U = ∑ x, 1 / 4 * S4 (fun a b k d => |lc a b k d| * (‖curl e U a b x‖ ^ 2 / 2 + ‖curl e U k d (x + e a + e b)‖ ^ 2 / 2)) := by
    rw [charge_terms, mul_sum, hand, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, mul_comm σ (1 / 4 : ℝ), mul_assoc, ← mul_add]
    congr 1
    unfold S4
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
    have := term_sign (p := curl e U a b x) (q := curl e U k d (x + e a + e b)) (hw x) hσ a b k d
    linarith
  rw [key]
  exact half_le e U

/-- **The smaller defect is at most what the charge leaves of the bound.** -/
theorem hand_min_le {U : A → Fin 4 → Q} (hU : ∀ x μ, ‖U x μ‖ = 1) : min (hand e 1 U) (hand e (-1) U) ≤ en e U / 2 - |charge e U| := by
  rcases le_total 0 (charge e U) with h | h
  · have := hands_le e hU (σ := 1) (Or.inl rfl)
    rw [abs_of_nonneg h]
    exact (min_le_left _ _).trans (by linarith)
  · have := hands_le e hU (σ := -1) (Or.inr rfl)
    rw [abs_of_nonpos h]
    exact (min_le_right _ _).trans (by linarith)

/-- **A field that meets the bound has one hand.** -/
theorem one_hand_of_eq {U : A → Fin 4 → Q} (hU : ∀ x μ, ‖U x μ‖ = 1) (h : |charge e U| = en e U / 2) : hand e 1 U = 0 ∨ hand e (-1) U = 0 := by
  have hm := hand_min_le e hU
  rw [h, sub_self] at hm
  rcases le_total (hand e 1 U) (hand e (-1) U) with h1 | h1
  · left; rw [min_eq_left h1] at hm; exact le_antisymm hm (hand_nonneg e 1 U)
  · right; rw [min_eq_right h1] at hm; exact le_antisymm hm (hand_nonneg e (-1) U)

/-- **With no defect, every face is its crossed face carried round the corner**: the lattice form of self-duality. -/
theorem face_of_hand {σ : ℝ} {U : A → Fin 4 → Q} (h : hand e σ U = 0) (x : A) (a b c d : Fin 4) (hl : lc a b c d ≠ 0) :
    curl e U a b x = (σ * lc a b c d) • (way e U x * star (curl e U c d (x + e a + e b))) := by
  set F : A → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun x a b c d => |lc a b c d| * (‖curl e U a b x - (σ * lc a b c d) • (way e U x * star (curl e U c d (x + e a + e b)))‖ ^ 2 / 2) with hF
  have F0 : ∀ x a b c d, 0 ≤ F x a b c d := fun x a b c d => mul_nonneg (abs_nonneg _) (by positivity)
  have hx : S4 (F x) = 0 := by
    have hsum : ∑ y, 1 / 4 * S4 (F y) = 0 := h
    have hy : ∀ y ∈ (univ : Finset A), 0 ≤ 1 / 4 * S4 (F y) := fun y _ =>
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 _ _ _ _ _)
    have := (sum_eq_zero_iff_of_nonneg hy).1 hsum x (mem_univ x)
    linarith
  have e4 : F x a b c d = 0 := by
    unfold S4 at hx
    have g1 := (sum_eq_zero_iff_of_nonneg fun a' _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 x a' _ _ _).1 hx a (mem_univ a)
    have g2 := (sum_eq_zero_iff_of_nonneg fun b' _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => F0 x a b' _ _).1 g1 b (mem_univ b)
    have g3 := (sum_eq_zero_iff_of_nonneg fun c' _ => sum_nonneg fun _ _ => F0 x a b c' _).1 g2 c (mem_univ c)
    exact (sum_eq_zero_iff_of_nonneg fun d' _ => F0 x a b c d').1 g3 d (mem_univ d)
  have habs : 0 < |lc a b c d| := abs_pos.2 hl
  have hn : ‖curl e U a b x - (σ * lc a b c d) • (way e U x * star (curl e U c d (x + e a + e b)))‖ ^ 2 = 0 := by
    have : |lc a b c d| * (‖curl e U a b x - (σ * lc a b c d) • (way e U x * star (curl e U c d (x + e a + e b)))‖ ^ 2 / 2) = 0 := e4
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 habs.ne'
    · linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hn))

end hands

end RH.DiracHands

end

#print axioms RH.DiracHands.hands_le
#print axioms RH.DiracHands.hand_min_le
#print axioms RH.DiracHands.one_hand_of_eq
#print axioms RH.DiracHands.face_of_hand
