import Vendor.Whole.Dec31.ThesisCh8.Fano

/-!
# The Fano plane can be drawn in a projective plane over a field exactly in characteristic 2

Tom, 2027-01-02: "there was a lot of little nuggets". Reader F, N2 (`intake/raw/plans_2027-01-01/fresh_start_second/reader_F.md`), on
note 56's drawing of the seven colours.

The tree's Fano plane labels its point `i` by the binary digits of `i + 1`, and three points are on a line when their labels xor to
zero (`RH.ThesisCh8.Sept.fano_is_pg22`). A drawing in the plane over a field `K` is seven vectors of `K³` of which three are dependent
exactly when they are on a line.

* **`fano_iff_two`**: such a drawing exists iff `2 = 0` in `K`.
  - With `2 = 0`, the binary labels themselves are one (`labels_realise`, checked over `𝔽₂` and carried to `K`).
  - Conversely, move four points in general position to the frame `e₁, e₂, e₃, (α, β, γ)` (`frame`); the lines through the
    diagonal points then give `2 αγ P₂Q₃R₂ = 0` with every factor nonzero (`frame_two`).
* **`isLine_iff_fanoLines`**: the xor rule is the tree's `fanoLines`.

So the seven colours of note 56, drawn as a plane figure with its seven lines straight, live only over a field of characteristic 2:
over ℝ the three diagonal points of a quadrangle are never on one line.
-/

set_option autoImplicit false

namespace RH.FreshNuggets

open Matrix

/-- Three points are on a line of the tree's Fano plane when their labels `i + 1` xor to zero. -/
def IsLine (i j k : Fin 7) : Prop := Nat.xor (Nat.xor (i.val + 1) (j.val + 1)) (k.val + 1) = 0

instance (i j k : Fin 7) : Decidable (IsLine i j k) := by unfold IsLine; infer_instance

/-- **The xor rule is the tree's `fanoLines`.** -/
theorem isLine_iff_fanoLines : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
    (IsLine i j k ↔ ∃ l ∈ RH.Connect.Octavians.fanoLines, i ∈ l ∧ j ∈ l ∧ k ∈ l) := by
  decide

variable {K : Type*} [Field K]

/-- The determinant of three vectors of `K³`. -/
def det3 (u v w : Fin 3 → K) : K :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- A drawing of the Fano plane: seven vectors, three dependent exactly on a line. -/
def Realises (v : Fin 7 → Fin 3 → K) : Prop :=
  ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → (det3 (v i) (v j) (v k) = 0 ↔ IsLine i j k)

theorem det3_vecMul (x y z : Fin 3 → K) (M : Matrix (Fin 3) (Fin 3) K) :
    det3 (x ᵥ* M) (y ᵥ* M) (z ᵥ* M) = det3 x y z * det3 (M 0) (M 1) (M 2) := by
  simp only [det3, vecMul, dotProduct, Fin.sum_univ_three]
  ring

/-! ## From a drawing to a frame -/

/-- **In the frame**: if the drawing has `w₀ = e₁`, `w₁ = e₂`, `w₃ = e₃`, then `2 = 0`. -/
theorem frame_two (w : Fin 7 → Fin 3 → K) (hw : Realises w) (h0 : w 0 = ![1, 0, 0]) (h1 : w 1 = ![0, 1, 0])
    (h3 : w 3 = ![0, 0, 1]) : (2 : K) = 0 := by
  have L : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → IsLine i j k → det3 (w i) (w j) (w k) = 0 :=
    fun i j k a b c h => (hw i j k a b c).2 h
  have N : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ IsLine i j k → det3 (w i) (w j) (w k) ≠ 0 :=
    fun i j k a b c h h' => h ((hw i j k a b c).1 h')
  have e1 := L 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have e2 := L 0 3 4 (by decide) (by decide) (by decide) (by decide)
  have e3 := L 1 3 5 (by decide) (by decide) (by decide) (by decide)
  have e4 := L 2 3 6 (by decide) (by decide) (by decide) (by decide)
  have e5 := L 1 4 6 (by decide) (by decide) (by decide) (by decide)
  have e6 := L 0 5 6 (by decide) (by decide) (by decide) (by decide)
  have e7 := L 2 4 5 (by decide) (by decide) (by decide) (by decide)
  have nγ := N 0 1 6 (by decide) (by decide) (by decide) (by decide)
  have nα := N 1 3 6 (by decide) (by decide) (by decide) (by decide)
  have nP := N 0 2 3 (by decide) (by decide) (by decide) (by decide)
  have nQ := N 0 1 4 (by decide) (by decide) (by decide) (by decide)
  have nR := N 0 3 5 (by decide) (by decide) (by decide) (by decide)
  rw [h0, h1, h3] at *
  simp only [det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue] at e1 e2 e3 e4 e5 e6 e7 nγ nα nP nQ nR
  set P := w 2
  set Q := w 4
  set R := w 5
  set D := w 6
  have hP2 : P 2 = 0 := by linear_combination e1
  have hQ1 : Q 1 = 0 := by linear_combination -e2
  have hR0 : R 0 = 0 := by linear_combination e3
  have hγ : D 2 ≠ 0 := by intro h; apply nγ; rw [h]; ring
  have hα : D 0 ≠ 0 := by intro h; apply nα; rw [h]; ring
  have hP1 : P 1 ≠ 0 := by intro h; apply nP; rw [h]; ring
  have hQ2 : Q 2 ≠ 0 := by intro h; apply nQ; rw [h]; ring
  have hR1 : R 1 ≠ 0 := by intro h; apply nR; rw [h]; ring
  have key : 2 * (D 0 * D 2 * P 1 * Q 2 * R 1) = 0 := by
    linear_combination (-(D 1 * D 2)) * e7 + (-(D 1 * D 2) * P 0 * R 2) * e2 + (D 1 * D 2 * P 1 * Q 2) * e3 +
      (D 1 * D 2 * (Q 0 * R 1 - Q 1 * R 0)) * e1 + (D 2 * Q 2 * R 1) * e4 + (P 1 * D 2 * R 1) * e5 + (P 1 * D 2 * Q 0) * e6
  rcases mul_eq_zero.1 key with h | h
  · exact h
  · exfalso
    simp only [mul_eq_zero] at h
    tauto

/-- **Any drawing can be moved to the frame.** -/
theorem frame (v : Fin 7 → Fin 3 → K) (hv : Realises v) :
    ∃ w : Fin 7 → Fin 3 → K, Realises w ∧ w 0 = ![1, 0, 0] ∧ w 1 = ![0, 1, 0] ∧ w 3 = ![0, 0, 1] := by
  set M : Matrix (Fin 3) (Fin 3) K := Matrix.of ![v 0, v 1, v 3] with hM
  have hdet3 : det3 (v 0) (v 1) (v 3) ≠ 0 := fun h => by
    have := (hv 0 1 3 (by decide) (by decide) (by decide)).1 h
    revert this; decide
  have hMdet : M.det = det3 (M 0) (M 1) (M 2) := by
    rw [Matrix.det_fin_three]; simp only [det3]; ring
  have hrows : det3 (M 0) (M 1) (M 2) = det3 (v 0) (v 1) (v 3) := rfl
  have hunit : IsUnit M.det := by rw [hMdet, hrows]; exact isUnit_iff_ne_zero.2 hdet3
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hinv' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  refine ⟨fun i => v i ᵥ* M⁻¹, ?_, ?_, ?_, ?_⟩
  · intro i j k a b c
    have hback : ∀ i, (v i ᵥ* M⁻¹) ᵥ* M = v i := fun i => by rw [vecMul_vecMul, hinv, vecMul_one]
    have key := det3_vecMul (v i ᵥ* M⁻¹) (v j ᵥ* M⁻¹) (v k ᵥ* M⁻¹) M
    simp only [hback, hrows] at key
    show det3 (v i ᵥ* M⁻¹) (v j ᵥ* M⁻¹) (v k ᵥ* M⁻¹) = 0 ↔ IsLine i j k
    rw [← hv i j k a b c, key]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.1 h).resolve_right hdet3
  · show v 0 ᵥ* M⁻¹ = ![1, 0, 0]
    have hr : (![1, 0, 0] : Fin 3 → K) ᵥ* M = v 0 := by
      funext r; simp [vecMul, dotProduct, Fin.sum_univ_three, hM]
    rw [← hr, vecMul_vecMul, hinv', vecMul_one]
  · show v 1 ᵥ* M⁻¹ = ![0, 1, 0]
    have hr : (![0, 1, 0] : Fin 3 → K) ᵥ* M = v 1 := by
      funext r; simp [vecMul, dotProduct, Fin.sum_univ_three, hM]
    rw [← hr, vecMul_vecMul, hinv', vecMul_one]
  · show v 3 ᵥ* M⁻¹ = ![0, 0, 1]
    have hr : (![0, 0, 1] : Fin 3 → K) ᵥ* M = v 3 := by
      funext r; simp [vecMul, dotProduct, Fin.sum_univ_three, hM]
    rw [← hr, vecMul_vecMul, hinv', vecMul_one]

/-! ## The binary labels draw it when `2 = 0` -/

/-- The binary labels over `𝔽₂`. -/
def labZ (j : Fin 7) (r : Fin 3) : ZMod 2 := if ((j.val + 1) / 2 ^ r.val) % 2 = 1 then 1 else 0

theorem labZ_realise : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
    (det3 (labZ i) (labZ j) (labZ k) = 0 ↔ IsLine i j k) := by
  decide

/-- **With `2 = 0` the binary labels draw the Fano plane.** -/
theorem labels_realise (h2 : (2 : K) = 0) : ∃ v : Fin 7 → Fin 3 → K, Realises v := by
  haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  let f : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  refine ⟨fun i r => f (labZ i r), fun i j k a b c => ?_⟩
  have hmap : det3 (fun r => f (labZ i r)) (fun r => f (labZ j r)) (fun r => f (labZ k r)) =
      f (det3 (labZ i) (labZ j) (labZ k)) := by
    simp only [det3, map_sub, map_mul, map_add]
  rw [hmap, ← labZ_realise i j k a b c]
  constructor
  · intro h; exact f.injective (h.trans (map_zero f).symm)
  · intro h; rw [h, map_zero]

/-- **The Fano plane can be drawn over `K` iff `2 = 0` in `K`.** -/
theorem fano_iff_two : (∃ v : Fin 7 → Fin 3 → K, Realises v) ↔ (2 : K) = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw, h0, h1, h3⟩ := frame v hv
    exact frame_two w hw h0 h1 h3
  · exact labels_realise

end RH.FreshNuggets
