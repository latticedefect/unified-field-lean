import Vendor.Whole.Jan01.TorsionForms.Laws

/-!
# Without mirrors the list is longer: six dimensions

`lovelock` asks the law to turn with the mirrors too. In four dimensions that is not needed (`FromSymmetry.flux_einstein`). In six it is:

* `pont`: the direction itself, times the curvature against itself on the other four (`θ_a ∧ tr (Ω ∧ Ω)`, the form of Pontryagin).
* **`mirrors_needed`**: it is a form, it turns with the frame under every turn of determinant one, and its table is not a sum of Lovelock's tensors.

**What it teaches.** A curvature pairs with itself as well as with the volume. In four dimensions there is no room for it: a pair of curvatures fills all three places and more. In six there is, and the law it gives can tell a space from its mirror image. So "form and turning with the frame" gives Lovelock's list in four dimensions, and in six the mirror has to be asked for.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry

/-- Two tables against each other. -/
def br {n : ℕ} (A B : Mat n) : ℝ := ∑ b, ∑ c, A b c * B b c

theorem br_trace {n : ℕ} (A B : Mat n) : br A B = (A * Bᵀ).trace := by simp only [br, trace, Matrix.diag, Matrix.mul_apply, transpose_apply]

theorem br_left {n : ℕ} (A A' B : Mat n) (s t : ℝ) : br (s • A + t • A') B = s * br A B + t * br A' B := by
  simp only [br, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem br_comm {n : ℕ} (A B : Mat n) : br A B = br B A := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem br_right {n : ℕ} (A A' B : Mat n) (s t : ℝ) : br B (s • A + t • A') = s * br B A + t * br B A' := by rw [br_comm, br_left, br_comm A, br_comm A']

theorem br_turn {n : ℕ} {M : Mat n} (h : Mᵀ * M = 1) (A B : Mat n) : br (M * A * Mᵀ) (M * B * Mᵀ) = br A B := by
  rw [br_trace, br_trace, transpose_mul, transpose_mul, transpose_transpose]
  rw [show M * A * Mᵀ * (M * (Bᵀ * Mᵀ)) = M * A * (Mᵀ * M) * (Bᵀ * Mᵀ) by simp only [Matrix.mul_assoc], h, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- One direction, and two curvatures against each other. -/
def pRead (a : Fin 6) : Reading 5 (Fin 6 → ℝ) (Mat 6) := fun x y => x 0 a * br (y 1 2) (y 3 4)

theorem pRead_row (a : Fin 6) : RowLin (pRead a) := fun x y _ i p q u w s t => by
  have n : ∀ A : Mat 6, -A = (-1 : ℝ) • A + (0 : ℝ) • A := fun A => by simp
  have bl : ∀ A B : Mat 6, br (-A) B = -br A B := fun A B => by rw [n, br_left]; ring
  have br' : ∀ A B : Mat 6, br B (-A) = -br B A := fun A B => by rw [n, br_right]; ring
  fin_cases i <;> simp [pRead, setY, Function.update, br_left, br_right, bl, br', -neg_add_rev] <;> ring

/-- **Pontryagin's law** in six dimensions. -/
def pont : FluxN 5 := fun a => alt (pRead a)

theorem pont_form : IsFormN pont := fun a e Ω h1 _ => alt_form (pRead_row a) e Ω h1

theorem pont_turns {M : Mat 6} (h : Mᵀ * M = 1) : TurnsN pont M := fun a x y _ _ => by
  have one : ∀ (x : Fin 5 → Fin 6 → ℝ) (y : Fin 5 → Fin 5 → Mat 6), ∑ b, M b a * pRead b (fun i => M *ᵥ x i) (fun i j => M * y i j * Mᵀ) = pRead a x y := fun x y => by
    simp only [pRead, br_turn h, ← mul_assoc, ← sum_mul]
    congr 1
    have := congrFun (mulVec_mulVec (x 0) Mᵀ M) a
    rw [h, one_mulVec] at this
    rw [← this]; rfl
  simp only [pont, alt, mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun σ _ => ?_
  rw [← one (fun i => x (σ i)) fun i j => y (σ i) (σ j), mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- The curvature to look at: one plane, and four directions. -/
def R6 : Alg 6 := S (ax 0) (ax 1) + G (ax 0) (ax 1) (ax 2) (ax 3)

theorem R6_apply (b c j k : Fin 6) : R6.1 b c j k = wd (ax 0) (ax 1) b c * (wd (ax 0) (ax 1) j k + wd (ax 2) (ax 3) j k) + wd (ax 2) (ax 3) b c * wd (ax 0) (ax 1) j k + wd (ax 0) (ax 3) b c * wd (ax 2) (ax 1) j k + wd (ax 2) (ax 1) b c * wd (ax 0) (ax 3) j k := by
  show wd (ax 0) (ax 1) b c * wd (ax 0) (ax 1) j k + GT (ax 0) (ax 1) (ax 2) (ax 3) b c j k = _
  simp only [GT]; ring

/-- Two planes of axes against each other. -/
theorem wd_br (i j k l : Fin 6) : ∑ b, ∑ c, wd (ax i) (ax j) b c * wd (ax k) (ax l) b c = 2 * (ax i k * ax j l - ax i l * ax j k) := by
  have e : ∀ b c, wd (ax i) (ax j) b c * wd (ax k) (ax l) b c = (ax i b * ax k b) * (ax j c * ax l c) - (ax i b * ax l b) * (ax j c * ax k c) - (ax j b * ax k b) * (ax i c * ax l c) + (ax j b * ax l b) * (ax i c * ax k c) := fun b c => by simp only [wd]; ring
  have s : ∀ p q : Fin 6, ∑ b, ax p b * ax q b = ax p q := fun p q => by simp [ax]
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, s]; ring

theorem R6_square (i j k l : Fin 6) : br (upN (fun _ => 1) R6.1 i j) (upN (fun _ => 1) R6.1 k l) =
    2 * ((wd (ax 0) (ax 1) i j + wd (ax 2) (ax 3) i j) * (wd (ax 0) (ax 1) k l + wd (ax 2) (ax 3) k l) + wd (ax 0) (ax 1) i j * wd (ax 0) (ax 1) k l + wd (ax 2) (ax 1) i j * wd (ax 2) (ax 1) k l + wd (ax 0) (ax 3) i j * wd (ax 0) (ax 3) k l) := by
  have e : ∀ b c, upN (fun _ => 1) R6.1 i j b c * upN (fun _ => 1) R6.1 k l b c =
      (wd (ax 0) (ax 1) b c * wd (ax 0) (ax 1) b c) * ((wd (ax 0) (ax 1) i j + wd (ax 2) (ax 3) i j) * (wd (ax 0) (ax 1) k l + wd (ax 2) (ax 3) k l)) + (wd (ax 2) (ax 3) b c * wd (ax 2) (ax 3) b c) * (wd (ax 0) (ax 1) i j * wd (ax 0) (ax 1) k l)
      + (wd (ax 0) (ax 3) b c * wd (ax 0) (ax 3) b c) * (wd (ax 2) (ax 1) i j * wd (ax 2) (ax 1) k l) + (wd (ax 2) (ax 1) b c * wd (ax 2) (ax 1) b c) * (wd (ax 0) (ax 3) i j * wd (ax 0) (ax 3) k l)
      + (wd (ax 0) (ax 1) b c * wd (ax 2) (ax 3) b c) * ((wd (ax 0) (ax 1) i j + wd (ax 2) (ax 3) i j) * wd (ax 0) (ax 1) k l + wd (ax 0) (ax 1) i j * (wd (ax 0) (ax 1) k l + wd (ax 2) (ax 3) k l))
      + (wd (ax 0) (ax 1) b c * wd (ax 0) (ax 3) b c) * ((wd (ax 0) (ax 1) i j + wd (ax 2) (ax 3) i j) * wd (ax 2) (ax 1) k l + wd (ax 2) (ax 1) i j * (wd (ax 0) (ax 1) k l + wd (ax 2) (ax 3) k l))
      + (wd (ax 0) (ax 1) b c * wd (ax 2) (ax 1) b c) * ((wd (ax 0) (ax 1) i j + wd (ax 2) (ax 3) i j) * wd (ax 0) (ax 3) k l + wd (ax 0) (ax 3) i j * (wd (ax 0) (ax 1) k l + wd (ax 2) (ax 3) k l))
      + (wd (ax 2) (ax 3) b c * wd (ax 0) (ax 3) b c) * (wd (ax 0) (ax 1) i j * wd (ax 2) (ax 1) k l + wd (ax 2) (ax 1) i j * wd (ax 0) (ax 1) k l)
      + (wd (ax 2) (ax 3) b c * wd (ax 2) (ax 1) b c) * (wd (ax 0) (ax 1) i j * wd (ax 0) (ax 3) k l + wd (ax 0) (ax 3) i j * wd (ax 0) (ax 1) k l)
      + (wd (ax 0) (ax 3) b c * wd (ax 2) (ax 1) b c) * (wd (ax 2) (ax 1) i j * wd (ax 0) (ax 3) k l + wd (ax 0) (ax 3) i j * wd (ax 2) (ax 1) k l) := fun b c => by
    simp only [upN, Matrix.of_apply, R6_apply]; ring
  simp only [br, e, sum_add_distrib, ← sum_mul, wd_br]
  have a : ∀ p q : Fin 6, ax p q = if p = q then 1 else 0 := fun _ _ => rfl
  simp only [a (0 : Fin 6), a (1 : Fin 6), a (2 : Fin 6), a (3 : Fin 6)]
  generalize wd _ _ i j = w1
  norm_num [Fin.ext_iff]
  try ring

/-- The volume with two planes of axes. -/
theorem vol_planes (i j k l : Fin 6) : ∑ r : Fin 5 → Fin 6, volN 5 r * (ax 4 (r 0) * (wd (ax i) (ax j) (r 1) (r 2) * wd (ax k) (ax l) (r 3) (r 4))) = 4 * volN 5 ![4, i, j, k, l] := by
  have pick : ∀ s : Fin 5 → Fin 6, ∑ r : Fin 5 → Fin 6, volN 5 r * ∏ i, ax (s i) (r i) = volN 5 s := fun s => by
    rw [sum_eq_single s (fun r _ hr => ?_) (by simp)]
    · simp [ax]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
      rw [prod_eq_zero (mem_univ i) (show ax (s i) (r i) = 0 from if_neg (Ne.symm hi)), mul_zero]
  have e : ∀ r : Fin 5 → Fin 6, volN 5 r * (ax 4 (r 0) * (wd (ax i) (ax j) (r 1) (r 2) * wd (ax k) (ax l) (r 3) (r 4))) =
      volN 5 r * ∏ x, ax ((![4, i, j, k, l] : Fin 5 → Fin 6) x) (r x) - volN 5 r * ∏ x, ax ((![4, j, i, k, l] : Fin 5 → Fin 6) x) (r x)
        - volN 5 r * ∏ x, ax ((![4, i, j, l, k] : Fin 5 → Fin 6) x) (r x) + volN 5 r * ∏ x, ax ((![4, j, i, l, k] : Fin 5 → Fin 6) x) (r x) := fun r => by
    simp only [Fin.prod_univ_five, wd]; simp; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, pick]
  have p1 : ∀ i j k l : Fin 6, volN 5 ![4, j, i, k, l] = -volN 5 ![4, i, j, k, l] := fun i j k l => by
    have := volN_swap 5 ![4, i, j, k, l] (show (1 : Fin 5) ≠ 2 by decide)
    rw [← this]; congr 1; funext x; fin_cases x <;> rfl
  have p2 : ∀ i j k l : Fin 6, volN 5 ![4, i, j, l, k] = -volN 5 ![4, i, j, k, l] := fun i j k l => by
    have := volN_swap 5 ![4, i, j, k, l] (show (3 : Fin 5) ≠ 4 by decide)
    rw [← this]; congr 1; funext x; fin_cases x <;> rfl
  rw [p1 i j k l, p2 i j k l, p1 i j l k, p2 i j k l]; ring

theorem pont_star : starN (fun _ => 1) pont R6.1 4 5 = 120 * (16 * volN 5 ![4, 0, 1, 2, 3]) := by
  have h := star_alt pRead (fun _ => 1) R6.1 4 5
  rw [show starN (fun _ => 1) pont R6.1 4 5 = starN (fun _ => 1) (fun a => alt (pRead a)) R6.1 4 5 from rfl, h, one_mul]
  have f : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [f]; congr 1
  have e : ∀ r : Fin 5 → Fin 6, volN 5 r * pRead 4 (fun i => ax (r i)) (cuN (fun _ => 1) R6.1 r) =
      2 * (volN 5 r * (ax 4 (r 0) * (wd (ax 0) (ax 1) (r 1) (r 2) * wd (ax 0) (ax 1) (r 3) (r 4)))) + 2 * (volN 5 r * (ax 4 (r 0) * (wd (ax 0) (ax 1) (r 1) (r 2) * wd (ax 2) (ax 3) (r 3) (r 4))))
      + 2 * (volN 5 r * (ax 4 (r 0) * (wd (ax 2) (ax 3) (r 1) (r 2) * wd (ax 0) (ax 1) (r 3) (r 4)))) + 2 * (volN 5 r * (ax 4 (r 0) * (wd (ax 2) (ax 3) (r 1) (r 2) * wd (ax 2) (ax 3) (r 3) (r 4))))
      + 2 * (volN 5 r * (ax 4 (r 0) * (wd (ax 0) (ax 1) (r 1) (r 2) * wd (ax 0) (ax 1) (r 3) (r 4)))) + 2 * (volN 5 r * (ax 4 (r 0) * (wd (ax 2) (ax 1) (r 1) (r 2) * wd (ax 2) (ax 1) (r 3) (r 4))))
      + 2 * (volN 5 r * (ax 4 (r 0) * (wd (ax 0) (ax 3) (r 1) (r 2) * wd (ax 0) (ax 3) (r 3) (r 4)))) := fun r => by
    have s : ax (r 0) 4 = ax 4 (r 0) := by simp only [ax, eq_comm]
    show volN 5 r * (ax (r 0) 4 * br (upN _ _ (r 1) (r 2)) (upN _ _ (r 3) (r 4))) = _
    rw [R6_square, s]; ring
  simp only [e, sum_add_distrib, ← mul_sum, vol_planes]
  have z : ∀ i j : Fin 6, volN 5 ![4, i, j, i, j] = 0 := fun i j => volN_inj fun h => by
    have := @h 2 4 rfl; exact absurd this (by decide)
  have w : volN 5 ![4, 2, 3, 0, 1] = volN 5 ![4, 0, 1, 2, 3] := by
    have a := volN_swap 5 ![4, 0, 1, 2, 3] (show (1 : Fin 5) ≠ 3 by decide)
    have b := volN_swap 5 (![4, 0, 1, 2, 3] ∘ Equiv.swap (1 : Fin 5) 3) (show (2 : Fin 5) ≠ 4 by decide)
    rw [a, neg_neg] at b
    rw [← b]; congr 1; funext x; fin_cases x <;> rfl
  rw [z, z, z, z, w]; ring

theorem pont_star_ne : starN (fun _ => 1) pont R6.1 4 5 ≠ 0 := by
  rw [pont_star]
  refine mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (volN_ne (fun i j h => ?_) fun i h => ?_))
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · fin_cases i <;> exact absurd h (by decide)

/-- Lovelock's tensors do not see a pair of directions that the curvature does not use. -/
theorem lov_blind (k : ℕ) : (lovR 6 k).val (rup (fun _ => 1) R6.1) 5 4 = 0 := by
  have h5 : ∀ b j l, R6.1 5 b j l = 0 ∧ R6.1 b 5 j l = 0 := fun b j l => by
    constructor <;> rw [R6_apply] <;> simp [wd, ax]
  refine sum_eq_zero fun c _ => sum_eq_zero fun c' _ => sum_eq_zero fun d _ => sum_eq_zero fun d' _ => ?_
  by_cases h : ∃ i, d i = 5 ∨ d' i = 5
  · obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i), mul_zero]
    show 1 * 1 * R6.1 (d i) (d' i) (c i) (c' i) = 0
    rcases hi with hi | hi <;> rw [hi]
    · rw [(h5 _ _ _).1, mul_zero]
    · rw [(h5 _ _ _).2, mul_zero]
  · push Not at h
    have : (lovR 6 k).coef 5 c c' 4 d d' = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero none fun o => ?_
      rcases o with _ | i | i
      · show (if (5 : Fin 6) = 4 then (1 : ℝ) else 0) = 0; exact if_neg (by decide)
      · exact if_neg fun e => (h i).1 e.symm
      · exact if_neg fun e => (h i).2 e.symm
    rw [this, zero_mul]

/-- **Mirrors are needed.** In six dimensions there is a law that is a form and turns with the frame under every turn of determinant one, and is no sum of Lovelock's tensors. -/
theorem mirrors_needed : ∃ Φ : FluxN 5, IsFormN Φ ∧ (∀ M ∈ Special (fun _ => 1), TurnsN Φ M) ∧
    ¬∃ α : ℕ → ℝ, ∀ R ∈ Alg 6, ∀ a d, starN (fun _ => 1) Φ R a d = 1 * ∑ k ∈ range (5 / 2 + 1), α k * (lovR 6 k).val (rup (fun _ => 1) R) d a := by
  refine ⟨pont, pont_form, fun M hM => pont_turns ?_, ?_⟩
  · have := hM.1; rw [Turn, diagonal_one, Matrix.mul_one] at this; exact this
  · rintro ⟨α, h⟩
    refine pont_star_ne ?_
    rw [h R6.1 R6.2 4 5]; simp [lov_blind]

end RH.TorsionForms
