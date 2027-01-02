import Mathlib
import Vendor.Whole.Dec31.ThesisCh6.Digits
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 6 (September text, α from the 167 network): the structure of the digit system

The chapter's 8 × 8 corner system `A·c = rhs` (`RH.AlphaDigits.cornerA`, `digits`, `rhs`). Searched first: the tree has the
system, its determinant and its solution (`AlphaDigits`), and the corner kernel `c* + k(a, b)` (`ThesisCh6.Digits.corner_kernel`);
it has no Smith form of `A` and no count of the balanced solutions, which are proved here (fresh).

* **The Smith form** (item 95): `U·A·V = diag(1, 1, 1, 1, 2, 2, 8, 24)` with `U`, `V` invertible over `ℤ` (their integer
  inverses are given): `A` is equivalent over `ℤ` to that diagonal, so `ℤ⁸/Aℤ⁸ ≅ ℤ/2 ⊕ ℤ/2 ⊕ ℤ/8 ⊕ ℤ/24` and `|det A| =
  768 = 2·2·8·24` (`smith_form`). The invariant factors say which right sides give integer digits: `A c = r` has an
  integer solution iff `U r` is divisible by `1, 1, 1, 1, 2, 2, 8, 24` entry by entry (`integer_solution_iff`).
* **The balanced digit vectors** (item 90): among the vectors with the chapter's six corner values — `c* + k(a, b)`, by
  `corner_kernel` — those with every entry in `[−120, 120)` are exactly the `(a, b)` with `−23 ≤ a ≤ 121`, `−94 ≤ b ≤ 112`,
  `−103 ≤ a + b ≤ 6` (`balanced_iff`), and number exactly `7,645` (`balanced_count`, by interval lengths, no enumeration); every one has digit
  sum `32` (`sum_kernel`); six have `|c|² = 24404`, the chapter's own value, listed (`balanced_norm_24404`, on the ellipse
  `3a² + 4ab + 3b² + 36a + 116b = 0`, `norm_kernel`); and `(a, b) =
  (12, −27)` is balanced with `|c|² = 21650 < 24404` (`smaller_norm`), so the norm alone does not pick `c*`: the two
  depth digits `c₅ = −97`, `c₈ = −26` do (`Digits.depth_closure`).

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test.
-/

namespace RH.ThesisCh6.DigitStructure

open Matrix RH.AlphaDigits RH.ThesisCh6.Digits

/-! ## The Smith form -/

def U : Matrix (Fin 8) (Fin 8) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; -1, 0, 1, 0, 1, 0, 0, -1;
  0, 0, -1, 0, 0, 1, 1, 0; -2, 1, 1, 1, 1, -1, 2, -2; 0, 0, 0, 1, 0, -1, 0, 0; 0, 0, -1, -1, 0, 2, 0, 0;
  9, -3, -4, -6, -6, 6, -8, 8]
def V : Matrix (Fin 8) (Fin 8) ℤ := !![-1, -1, 2, 3, 2, -2, -25, 13; 0, 1, -2, -1, -3, -2, 6, -13;
  1, -1, 1, 0, 1, 1, -2, 5; 2, 1, -2, -3, -2, 2, 27, -14; 1, 1, -1, -2, -1, 3, 21, -7; 0, -1, 2, 1, 5, 3, -6, 19;
  -1, 0, 0, 1, 0, -2, -10, 1; -1, 0, 0, 1, -2, -3, -11, -4]
def Ui : Matrix (Fin 8) (Fin 8) ℤ := !![1, 0, 0, 0, 0, 0, 0, 0; 1, 2, -4, -4, -2, 0, 4, -1; 0, 1, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 2, 1, 0; 1, 1, -2, -2, -3, -1, 2, -1; 0, 1, 0, 0, 0, 1, 1, 0; 0, 0, 0, 1, 0, -1, -1, 0;
  0, 2, -3, -2, -3, -1, 2, -1]
def Vi : Matrix (Fin 8) (Fin 8) ℤ := !![1, 1, 1, 1, 1, 1, 1, 1; 1, 2, 3, 4, 5, 6, 7, 8; 0, -1, 2, 4, 3, 4, 6, 7;
  1, -2, -4, -3, -4, -6, -7, -8; 0, -2, 2, 1, 2, -1, 7, -1; 0, -1, 2, -2, 2, -3, 4, -4; 0, 0, -1, 0, -1, 0, -2, 0;
  0, 1, -1, 0, -1, 1, -3, 1]

/-- The invariant factors of `A`. -/
def inv : Fin 8 → ℤ := ![1, 1, 1, 1, 2, 2, 8, 24]

/-- **Item 95: the Smith form of `A` is `diag(1, 1, 1, 1, 2, 2, 8, 24)`**, with `U`, `V` unimodular. -/
theorem smith_form :
    U * cornerA * V = diagonal inv ∧ U * Ui = 1 ∧ Ui * U = 1 ∧ V * Vi = 1 ∧ Vi * V = 1 ∧ ∏ i, inv i = 768 := by
  rw [cornerA_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Which right sides have integer digits**: `A c = r` has an integer solution exactly when `(U r)_i` is divisible by
the `i`-th invariant factor. -/
theorem integer_solution_iff (r : Fin 8 → ℤ) :
    (∃ c : Fin 8 → ℤ, cornerA *ᵥ c = r) ↔ ∀ i, inv i ∣ (U *ᵥ r) i := by
  obtain ⟨hS, hU, hU', hV, hV', -⟩ := smith_form
  have hA : cornerA = Ui * diagonal inv * Vi := by
    calc cornerA = (Ui * U) * cornerA * (V * Vi) := by rw [hU', hV]; simp
      _ = Ui * (U * cornerA * V) * Vi := by simp only [Matrix.mul_assoc]
      _ = Ui * diagonal inv * Vi := by rw [hS]
  constructor
  · rintro ⟨c, hc⟩ i
    refine ⟨(Vi *ᵥ c) i, ?_⟩
    have : U *ᵥ r = diagonal inv *ᵥ (Vi *ᵥ c) := by
      rw [← hc, hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU,
        Matrix.one_mul, ← Matrix.mulVec_mulVec]
    rw [this, Matrix.mulVec_diagonal]
  · intro h
    choose y hy using h
    refine ⟨V *ᵥ y, ?_⟩
    have hD : diagonal inv *ᵥ y = U *ᵥ r := by
      funext i; rw [Matrix.mulVec_diagonal, hy i]
    rw [hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show Vi *ᵥ (V *ᵥ y) = y by rw [Matrix.mulVec_mulVec, hV', Matrix.one_mulVec], hD,
      Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]

/-! ## The balanced digit vectors -/

/-- Every entry in `[−120, 120)`. -/
def Balanced (v : Fin 8 → ℤ) : Prop := ∀ k, -120 ≤ v k ∧ v k < 120

instance (v : Fin 8 → ℤ) : Decidable (Balanced v) := by unfold Balanced; infer_instance

/-- The corner-kernel family never changes the digit sum: every corner solution has `Σ c_k = 32`. -/
theorem sum_kernel (a b : ℤ) : ∑ k, (digits + kerVec a b) k = 32 := by
  simp [Fin.sum_univ_eight, digits, kerVec]; ring

/-- A balanced corner solution has `−118 ≤ a ≤ 121` and `−111 ≤ b ≤ 112` (from `c₁ = 1 − a`, `c₄ = −8 − b`, `c₈ = b − 26`). -/
theorem box {a b : ℤ} (h : Balanced (digits + kerVec a b)) : -118 ≤ a ∧ a ≤ 121 ∧ -111 ≤ b ∧ b ≤ 112 := by
  have h0 := h 0
  have h3 := h 3
  have h7 := h 7
  simp [digits, kerVec] at h0 h3 h7
  omega

/-- **The balanced corner solutions, exactly**: every entry of `c* + k(a, b)` lies in `[−120, 120)` iff
`−23 ≤ a ≤ 121`, `−94 ≤ b ≤ 112` and `−103 ≤ a + b ≤ 6` (the eight entries are `1 − a`, `−2 − a − b`, `16 − a − b`,
`−8 − b`, `a − 97`, `113 + a + b`, `35 + a + b`, `b − 26`). -/
theorem balanced_iff (a b : ℤ) : Balanced (digits + kerVec a b) ↔
    (-23 ≤ a ∧ a ≤ 121) ∧ (-94 ≤ b ∧ b ≤ 112) ∧ (-103 ≤ a + b ∧ a + b ≤ 6) := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp [digits, kerVec] at h0 h1 h2 h3 h4 h5 h6 h7
    omega
  · rintro ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hs, hs'⟩⟩ k
    fin_cases k <;> simp [digits, kerVec] <;> omega

/-- For each `a`, the balanced `b` form one interval. -/
theorem balanced_fibre (a : ℤ) :
    (Finset.Icc (-111 : ℤ) 112).filter (fun b => Balanced (digits + kerVec a b)) =
      if -23 ≤ a ∧ a ≤ 121 then Finset.Icc (max (-94) (-103 - a)) (6 - a) else ∅ := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc, balanced_iff]
  split_ifs with h
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.notMem_empty, iff_false]; omega

/-- **Item 90: exactly 7,645 balanced vectors carry the six corner values** (all of them lie in the box of `box`).
Counted by the interval of `b` over each `a`: `15·110 + (109 + 108 + ⋯ + 1) = 1650 + 5995`. -/
theorem balanced_count :
    ((Finset.Icc (-118 : ℤ) 121 ×ˢ Finset.Icc (-111 : ℤ) 112).filter fun p =>
      Balanced (digits + kerVec p.1 p.2)).card = 7645 := by
  rw [Finset.card_filter, Finset.sum_product]
  simp_rw [← Finset.card_filter, balanced_fibre, apply_ite Finset.card, Int.card_Icc, Finset.card_empty]
  decide +kernel

/-- `|c* + k(a, b)|² − |c*|² = 2(3a² + 4ab + 3b² + 36a + 116b)`. -/
theorem norm_kernel (a b : ℤ) : ∑ k, (digits + kerVec a b) k ^ 2 =
    24404 + 2 * (3 * a ^ 2 + 4 * a * b + 3 * b ^ 2 + 36 * a + 116 * b) := by
  simp [Fin.sum_univ_eight, digits, kerVec]; ring

/-- The ellipse `3a² + 4ab + 3b² + 36a + 116b = 0` lies in `[−16, 41] × [−56, 1]`. -/
theorem ellipse_box {a b : ℤ} (h : 3 * a ^ 2 + 4 * a * b + 3 * b ^ 2 + 36 * a + 116 * b = 0) :
    -16 ≤ a ∧ a ≤ 41 ∧ -56 ≤ b ∧ b ≤ 1 := by
  have ha : 20 * a ^ 2 - 496 * a - 13456 ≤ 0 := by nlinarith [sq_nonneg (6 * b + 4 * a + 116)]
  have hb : 20 * b ^ 2 + 1104 * b - 1296 ≤ 0 := by nlinarith [sq_nonneg (6 * a + 4 * b + 36)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc <;> push Not at hc <;> nlinarith

/-- **Six of them have the chapter's norm `|c|² = 24404`**: `(a, b) = (−16, −12), (−12, 0), (0, 0), (28, −56),
(40, −52), (40, −40)`. -/
theorem balanced_norm_24404 :
    ((Finset.Icc (-118 : ℤ) 121 ×ˢ Finset.Icc (-111 : ℤ) 112).filter fun p =>
      Balanced (digits + kerVec p.1 p.2) ∧ ∑ k, (digits + kerVec p.1 p.2) k ^ 2 = 24404) =
      {(-16, -12), (-12, 0), (0, 0), (28, -56), (40, -52), (40, -40)} := by
  have key : ∀ a b : ℤ, (Balanced (digits + kerVec a b) ∧ ∑ k, (digits + kerVec a b) k ^ 2 = 24404) ↔
      ((-23 ≤ a ∧ a ≤ 121) ∧ (-94 ≤ b ∧ b ≤ 112) ∧ (-103 ≤ a + b ∧ a + b ≤ 6)) ∧
        3 * a ^ 2 + 4 * a * b + 3 * b ^ 2 + 36 * a + 116 * b = 0 := by
    intro a b
    rw [balanced_iff, norm_kernel]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, key, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨-, hC, hQ⟩
    obtain ⟨h1, h2, h3, h4⟩ := ellipse_box hQ
    interval_cases a <;> (have hb : b ≤ 1 := h4; have hb' : -56 ≤ b := h3; interval_cases b) <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **`(a, b) = (12, −27)` is balanced with a smaller norm**, `21650 < 24404 = |c*|²`: the norm does not select `c*`. -/
theorem smaller_norm :
    Balanced (digits + kerVec 12 (-27)) ∧ ∑ k, (digits + kerVec 12 (-27)) k ^ 2 = 21650 ∧ ∑ k, digits k ^ 2 = 24404 := by
  refine ⟨by decide, by decide, by decide⟩

end RH.ThesisCh6.DigitStructure
