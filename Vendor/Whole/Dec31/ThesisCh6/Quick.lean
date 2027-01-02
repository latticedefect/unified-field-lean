import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh6.DigitStructure
import Vendor.Whole.Dec31.ThesisCh6.Resultants

/-!
# Thesis chapter 6 (September text, α from the 167 network): quick closes and the finite searches, restated structurally

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. Items 64, 96, 123, 126, 127, 135, 136 of
`dag/plans/2026-12-31_thesis_ch6_lean_todo.md`. Searched first: `ThesisCh4/PhiIdentities.i126` (the odds `2 + √3`),
`Dec29/DimensionVelocity/Rungs.doppler_four` (`2 + √3` as the Doppler unit), Mathlib's Pell theory (`Pell.IsFundamental`),
`ThesisCh6.DigitStructure` (the corner kernel `c* + k(a, b)`, `Balanced`). No Pfaffian in Mathlib or the tree.

* **The Satake angles of the golden pair** (item 64): for `λ² + λ − 1 = 0` (`λ = −φ, 1/φ`), `λ/(2√2) ∈ [−1, 1]` and
  `θ = arccos(λ/(2√2)) ∈ [0, π]` has `2√2 cos θ = λ` (`golden_satake`); the two cosines sum to `−1/(2√2)` and multiply to
  `−1/8` (`golden_satake_sym`).
* **`cot(π/12) = 2 + √3`, `cot(7π/12) = −(2 − √3) = −1/(2 + √3)`** (item 126, and the cot form of item 125: `cot_pi_div_12`,
  `cot_seven_pi_div_12`).
* **`ℚ(√3)`** (item 127): `2 + √3` is the fundamental solution of `x² − 3y² = 1` (`fundamental_two_sqrt3`), so every
  solution is `±(2 + √3)ⁿ` (`pell_three`); `x² − 3y² = −1` has no solution (`no_neg_pell`), so the units of `ℤ[√3]` are
  `±(2 + √3)^ℤ` (`units_sqrt3`). `ℤ[√3]` has trace-form discriminant `det[[2, 0], [0, 6]] = 12` (`disc_sqrt3`); that it is the
  full ring of integers (`3 ≡ 3 mod 4`) is not proved here.
* **The 56 slot placements** (item 96): placing `−97, −26` in the ordered slots `(i, j)` of the corner family
  `c* + k(a, b)` gives exactly the table `placeSol` (`place_iff`, every `(a, b) ∈ ℤ²` at once, by `omega`): 16 placements are
  inconsistent, 40 have one integer solution (`place_counts`), 5 of those are balanced (`place_balanced`), and `(5, 8)` is
  the unique minimum of `|c|²`, `24404`, the next two `29160`, `30524` (`place_min`).
* **The Pfaffian family** (items 135, 136): `Pf(A − Aᵀ) = −621`, i.e. `Pf(A_skew) = −621/16`, with `det(A − Aᵀ) = 621²`, so
  `A_skew` is non-degenerate (`pfaffian_A`, `det_skew_A`); with the mod-`n` rows (`k ≡ 1, 2 mod n`) in place of mod 3:
  `det = −1024`, `Pf(A_skew) = −417/8` at `n = 6`, `det = −256`, `Pf(A_skew) = −45` at `n = 7` (`mod_six`, `mod_seven`).
  The Pfaffian is defined by expansion along the first row (`pfaff`); `pfaff_two` checks the normalisation.
* **Alternative rows** (item 123): the corner characters `χ₀, χ₆, Re χ₃, Im χ₃` with `Re χ₄, Im χ₄, Re χ₂, Im χ₂` in place
  of the derivatives and the colour rows give `det = 216` (`alt_rows_det`): the real matrix is `diag(1, 1, 1, 1, ½, √3/2, ½,
  √3/2)` times the integer matrix `altZ` of determinant `1152`.
-/

set_option autoImplicit false

namespace RH.ThesisCh6.Quick

open Real Matrix RH.AlphaDigits RH.ThesisCh6.Digits RH.ThesisCh6.DigitStructure RH.ThesisCh6.Resultants

/-! ## Item 64: the golden Satake angles -/

theorem golden_bound {l : ℝ} (hl : l ^ 2 + l - 1 = 0) : -1 ≤ l / (2 * √2) ∧ l / (2 * √2) ≤ 1 := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hb : -2 ≤ l ∧ l ≤ 1 := by constructor <;> nlinarith [sq_nonneg (l + 1 / 2)]
  have h15 : 1 < √2 := by nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- **Item 64**: `cos θ₂ = a₂/(2√2)` for the golden eigenvalues. -/
theorem golden_satake {l : ℝ} (hl : l ^ 2 + l - 1 = 0) :
    ∃ θ ∈ Set.Icc 0 π, 2 * √2 * Real.cos θ = l := by
  obtain ⟨h1, h2⟩ := golden_bound hl
  refine ⟨Real.arccos (l / (2 * √2)), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  rw [Real.cos_arccos h1 h2]
  have : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  field_simp

/-- The two golden cosines `a/(2√2)`, `a = −φ, −ψ = 1/φ`, sum to `−1/(2√2)` and multiply to `−1/8`. -/
theorem golden_satake_sym : (-goldenRatio) / (2 * √2) + (-goldenConj) / (2 * √2) = -1 / (2 * √2) ∧
    ((-goldenRatio) / (2 * √2)) * ((-goldenConj) / (2 * √2)) = -1 / 8 := by
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · rw [← add_div, show -goldenRatio + -goldenConj = -(goldenRatio + goldenConj) by ring,
      goldenRatio_add_goldenConj]
  · rw [div_mul_div_comm, show -goldenRatio * -goldenConj = goldenRatio * goldenConj by ring, goldenRatio_mul_goldenConj]
    field_simp
    nlinarith

/-! ## Items 125–126: the cotangents -/

theorem s3sq : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- **`cot(π/12) = 2 + √3`** (`π/12 = π/3 − π/4`). -/
theorem cot_pi_div_12 : Real.cot (π / 12) = 2 + √3 := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 1 < √3 := by nlinarith [s3sq, Real.sqrt_nonneg 3]
  rw [Real.cot_eq_cos_div_sin, show π / 12 = π / 3 - π / 4 by ring, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [div_eq_iff (by nlinarith)]
  nlinarith [s3sq]

/-- **`cot(7π/12) = −(2 − √3) = −1/(2 + √3)`** (`7π/12 = π/3 + π/4`; numerator `7 = b`). -/
theorem cot_seven_pi_div_12 : Real.cot (7 * π / 12) = -(2 - √3) ∧ -(2 - √3) = -1 / (2 + √3) := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · rw [Real.cot_eq_cos_div_sin, show 7 * π / 12 = π / 3 + π / 4 by ring, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [div_eq_iff (by nlinarith)]
    nlinarith [s3sq]
  · rw [eq_div_iff (by positivity)]; nlinarith [s3sq]

/-! ## Item 127: `ℚ(√3)` and its unit `2 + √3` -/

/-- `2 + √3` as a solution of `x² − 3y² = 1`. -/
def u3 : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by norm_num)

/-- **`2 + √3` is the fundamental solution.** -/
theorem fundamental_two_sqrt3 : Pell.IsFundamental u3 := by
  refine ⟨by simp [u3, Pell.Solution₁.x_mk], by simp [u3, Pell.Solution₁.y_mk], fun {b} hb => ?_⟩
  simp only [u3, Pell.Solution₁.x_mk]; omega

/-- Every solution of `x² − 3y² = 1` is `±(2 + √3)ⁿ`. -/
theorem pell_three (a : Pell.Solution₁ 3) : ∃ n : ℤ, a = u3 ^ n ∨ a = -u3 ^ n :=
  fundamental_two_sqrt3.eq_zpow_or_neg_zpow a

/-- `x² − 3y² = −1` has no integer solution (mod 3). -/
theorem no_neg_pell (x y : ℤ) : x ^ 2 - 3 * y ^ 2 ≠ -1 := by
  intro h
  have h3 : ((x ^ 2 - 3 * y ^ 2 : ℤ) : ZMod 3) = ((-1 : ℤ) : ZMod 3) := by rw [h]
  push_cast at h3
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul, sub_zero] at h3
  generalize (x : ZMod 3) = t at h3
  revert t; decide

/-- **The units of `ℤ[√3]` are `±(2 + √3)^ℤ`.** -/
theorem units_sqrt3 (z : ℤ√3) (hz : IsUnit z) : ∃ n : ℤ, z = ((u3 ^ n : Pell.Solution₁ 3) : ℤ√3) ∨
    z = ((-u3 ^ n : Pell.Solution₁ 3) : ℤ√3) := by
  have hn : IsUnit z.norm := (Zsqrtd.isUnit_iff_norm_isUnit z).1 hz
  rcases Int.isUnit_iff.1 hn with h1 | h1
  · have hm : z ∈ unitary (ℤ√3) := Zsqrtd.norm_eq_one_iff_mem_unitary.1 h1
    obtain ⟨n, hn⟩ := pell_three ⟨z, hm⟩
    refine ⟨n, ?_⟩
    rcases hn with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  · exfalso
    rw [Zsqrtd.norm_def] at h1
    exact no_neg_pell z.re z.im (by linarith)

/-- The trace form of `ℤ[√3]` on the basis `1, √3`: `Tr(1·1) = 2`, `Tr(1·√3) = 0`, `Tr(√3·√3) = 6`; discriminant `12`. -/
theorem disc_sqrt3 : Matrix.det !![(2 : ℤ), 0; 0, 2 * 3] = 12 := by rw [Matrix.det_fin_two_of]; norm_num

/-! ## Item 96: the 56 slot placements -/

/-- The solution `(a, b)` of placing `−97` at slot `i` and `−26` at slot `j` (0-indexed), or `none`. -/
def placeSol : Fin 8 → Fin 8 → Option (ℤ × ℤ) :=
  ![![none, some (98, -74), some (98, -56), some (98, 18), none, some (98, -237), some (98, -159), some (98, 0)],
    ![some (27, 68), none, none, some (77, 18), some (71, 24), none, none, some (95, 0)],
    ![some (27, 86), none, none, some (95, 18), some (71, 42), none, none, some (113, 0)],
    ![some (27, 89), some (-65, 89), some (-47, 89), none, some (71, 89), some (-228, 89), some (-150, 89), none],
    ![none, some (0, 24), some (0, 42), some (0, 18), none, some (0, -139), some (0, -61), some (0, 0)],
    ![some (27, -237), none, none, some (-228, 18), some (71, -281), none, none, some (-210, 0)],
    ![some (27, -159), none, none, some (-150, 18), some (71, -203), none, none, some (-132, 0)],
    ![some (27, -71), some (95, -71), some (113, -71), none, some (71, -71), some (-68, -71), some (10, -71), none]]

/-- **The placements, for every `(a, b)` at once.** -/
theorem place_iff (i j : Fin 8) (hij : i ≠ j) (a b : ℤ) :
    ((RH.AlphaDigits.digits + kerVec a b) i = -97 ∧ (RH.AlphaDigits.digits + kerVec a b) j = -26) ↔ placeSol i j = some (a, b) := by
  fin_cases i <;> fin_cases j <;> simp_all [placeSol, RH.AlphaDigits.digits, kerVec] <;> omega

/-- The ordered pairs of distinct slots. -/
def pairs : Finset (Fin 8 × Fin 8) := Finset.univ.filter fun p => p.1 ≠ p.2

/-- **56 placements: 16 inconsistent, 40 with one integer solution.** -/
theorem place_counts : pairs.card = 56 ∧ (pairs.filter fun p => placeSol p.1 p.2 = none).card = 16 ∧
    (pairs.filter fun p => (placeSol p.1 p.2).isSome).card = 40 := by
  refine ⟨by decide, by decide, by decide⟩

/-- `|c|²` and balance of the placement solution. -/
def normOf : Option (ℤ × ℤ) → ℤ
  | none => 0
  | some (a, b) => ∑ k, (RH.AlphaDigits.digits + kerVec a b) k ^ 2

def balOf : Option (ℤ × ℤ) → Bool
  | none => false
  | some (a, b) => (List.finRange 8).all fun k =>
      decide (-120 ≤ (RH.AlphaDigits.digits + kerVec a b) k ∧ (RH.AlphaDigits.digits + kerVec a b) k < 120)

/-- **5 of the 40 are balanced.** -/
theorem place_balanced : (pairs.filter fun p => balOf (placeSol p.1 p.2) = true).card = 5 := by decide

/-- **`(5, 8)` (0-indexed `(4, 7)`, `(a, b) = (0, 0)`: the thesis RH.AlphaDigits.digits) is the unique minimum of `|c|²`, `24404`; every
other consistent placement has `|c|² ≥ 29160`, attained at `(8, 1)`, the third value `30524` at `(5, 4)`.** -/
theorem place_min :
    normOf (placeSol 4 7) = 24404 ∧ placeSol 4 7 = some (0, 0) ∧ normOf (placeSol 7 0) = 29160 ∧
      normOf (placeSol 4 3) = 30524 ∧
      ∀ p ∈ pairs, (placeSol p.1 p.2).isSome → p ≠ (4, 7) → 29160 ≤ normOf (placeSol p.1 p.2) := by
  refine ⟨by decide, rfl, by decide, by decide, by decide⟩

/-! ## Items 135–136: the Pfaffian family -/

/-- The Pfaffian, by expansion along the first row. -/
def pfaff {R : Type*} [CommRing R] : {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | 1, _ => 0
  | n + 2, M => ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * M 0 j.succ *
      pfaff (M.submatrix (fun i => (j.succAbove i).succ) (fun i => (j.succAbove i).succ))

/-- The normalisation: `Pf [[0, a], [−a, 0]] = a`. -/
theorem pfaff_two (a : ℤ) : pfaff !![0, a; -a, 0] = a := by simp [pfaff]

/-- `A` with the mod-`n` colour rows (`k ≡ 1`, `k ≡ 2 mod n`, slots `k = 1, …, 8`). -/
def Amod (n : ℕ) : Matrix (Fin 8) (Fin 8) ℤ := fun i k =>
  if i = 6 then (if (k.val + 1) % n = 1 then 1 else 0)
  else if i = 7 then (if (k.val + 1) % n = 2 then 1 else 0)
  else cornerA i k

theorem Amod_three : Amod 3 = cornerA := by
  rw [cornerA_eq]; ext i k; fin_cases i <;> fin_cases k <;> rfl

/-- **Item 135: `Pf(A − Aᵀ) = −621`**, i.e. `Pf(A_skew) = Pf((A − Aᵀ)/2) = −621/2⁴ = −621/16`. -/
theorem pfaffian_A : pfaff (cornerA - cornerAᵀ) = -621 := by
  rw [cornerA_eq]; decide +kernel

/-- **`det(A − Aᵀ) = 621²`**: `A_skew` is non-degenerate, `det A_skew = (621/16)²`. -/
theorem det_skew_A : ((cornerA - cornerAᵀ).map (Int.cast : ℤ → ℚ)).det = 621 ^ 2 := by
  have hM : (cornerA - cornerAᵀ).map (Int.cast : ℤ → ℚ) =
      !![0, 2, 0, 0, 1, 0, 0, 1; -2, 0, -3, 3, 0, 1, -1, 0; 0, 3, 0, 1, 5, 7, 7, 8; 0, -3, -1, 0, 4, -6, 6, -8;
        -1, 0, -5, -4, 0, -2, 0, 0; 0, -1, -7, 6, 2, 0, -1, 0; 0, 1, -7, -6, 0, 1, 0, 0; -1, 0, -8, 8, 0, 0, 0, 0] := by
    rw [cornerA_eq]; decide +kernel
  have hplu : (!![0, 2, 0, 0, 1, 0, 0, 1; -2, 0, -3, 3, 0, 1, -1, 0; 0, 3, 0, 1, 5, 7, 7, 8; 0, -3, -1, 0, 4, -6, 6, -8;
        -1, 0, -5, -4, 0, -2, 0, 0; 0, -1, -7, 6, 2, 0, -1, 0; 0, 1, -7, -6, 0, 1, 0, 0; -1, 0, -8, 8, 0, 0, 0, 0] :
        Matrix (Fin 8) (Fin 8) ℚ).submatrix (Equiv.swap (0 : Fin 8) 1 * Equiv.swap (2 : Fin 8) 3 * Equiv.swap (4 : Fin 8) 5 * Equiv.swap (6 : Fin 8) 7) id =
      !![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, -3/2, 1, 0, 0, 0, 0, 0; 0, 3/2, 0, 1, 0, 0, 0, 0;
        0, -1/2, 7, 6, 1, 0, 0, 0; 1/2, 0, 7/2, -11/2, 0, 1, 0, 0; 1/2, 0, 13/2, 13/2, 39/38, -7/57, 1, 0;
        0, 1/2, 7, -6, 6/19, 85/57, 0, 1] *
      !![-2, 0, -3, 3, 0, 1, -1, 0; 0, 2, 0, 0, 1, 0, 0, 1; 0, 0, -1, 0, 11/2, -6, 6, -13/2; 0, 0, 0, 1, 7/2, 7, 7, 13/2;
        0, 0, 0, 0, -57, 0, -85, 7; 0, 0, 0, 0, 0, 57, 18, 117/2; 0, 0, 0, 0, 0, 0, 207/38, 0;
        0, 0, 0, 0, 0, 0, 0, -207/38] := by decide +kernel
  rw [hM, det_of_plu _ hplu]
  · simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap, Fin.prod_univ_eight]; norm_num
  · exact lower_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  · intro i; fin_cases i <;> rfl
  · exact upper_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)

/-- **Item 136 at `n = 6`**: `det = −1024`, `Pf(A_skew) = −834/16 = −417/8`. -/
theorem mod_six : pfaff (Amod 6 - (Amod 6)ᵀ) = -834 ∧ ((Amod 6).map (Int.cast : ℤ → ℚ)).det = -1024 := by
  refine ⟨by decide +kernel, ?_⟩
  have hM : (Amod 6).map (Int.cast : ℤ → ℚ) =
      !![1, 1, 1, 1, 1, 1, 1, 1; -1, 1, -1, 1, -1, 1, -1, 1; 1, 2, 3, 4, 5, 6, 7, 8; 1, -2, 3, -4, 5, -6, 7, -8;
        0, -1, 0, 1, 0, -1, 0, 1; 1, 0, -1, 0, 1, 0, -1, 0; 1, 0, 0, 0, 0, 0, 1, 0; 0, 1, 0, 0, 0, 0, 0, 1] := by
    decide +kernel
  have hplu : (!![1, 1, 1, 1, 1, 1, 1, 1; -1, 1, -1, 1, -1, 1, -1, 1; 1, 2, 3, 4, 5, 6, 7, 8; 1, -2, 3, -4, 5, -6, 7, -8;
        0, -1, 0, 1, 0, -1, 0, 1; 1, 0, -1, 0, 1, 0, -1, 0; 1, 0, 0, 0, 0, 0, 1, 0; 0, 1, 0, 0, 0, 0, 0, 1] :
        Matrix (Fin 8) (Fin 8) ℚ).submatrix (Equiv.swap (4 : Fin 8) 5) id =
      !![1, 0, 0, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 0, 0; 1, 1/2, 1, 0, 0, 0, 0, 0; 1, -3/2, 1, 1, 0, 0, 0, 0;
        1, -1/2, -1, -1/2, 1, 0, 0, 0; 0, -1/2, 0, -1/2, 0, 1, 0, 0; 1, -1/2, -1/2, -1/4, 1/4, 0, 1, 0;
        0, 1/2, 0, 1/4, 0, -1/4, 0, 1] *
      !![1, 1, 1, 1, 1, 1, 1, 1; 0, 2, 0, 2, 0, 2, 0, 2; 0, 0, 2, 2, 4, 4, 6, 6; 0, 0, 0, -4, 0, -8, 0, -12;
        0, 0, 0, 0, 4, 0, 4, 0; 0, 0, 0, 0, 0, -4, 0, -4; 0, 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0, 2] := by
    decide +kernel
  rw [hM, det_of_plu _ hplu]
  · simp [Equiv.Perm.sign_swap, Fin.prod_univ_eight]; norm_num
  · exact lower_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  · intro i; fin_cases i <;> rfl
  · exact upper_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)

/-- **Item 136 at `n = 7`**: `det = −256`, `Pf(A_skew) = −720/16 = −45`. -/
theorem mod_seven : pfaff (Amod 7 - (Amod 7)ᵀ) = -720 ∧ ((Amod 7).map (Int.cast : ℤ → ℚ)).det = -256 := by
  refine ⟨by decide +kernel, ?_⟩
  have hM : (Amod 7).map (Int.cast : ℤ → ℚ) =
      !![1, 1, 1, 1, 1, 1, 1, 1; -1, 1, -1, 1, -1, 1, -1, 1; 1, 2, 3, 4, 5, 6, 7, 8; 1, -2, 3, -4, 5, -6, 7, -8;
        0, -1, 0, 1, 0, -1, 0, 1; 1, 0, -1, 0, 1, 0, -1, 0; 1, 0, 0, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, 0, 0] := by
    decide +kernel
  have hplu : (!![1, 1, 1, 1, 1, 1, 1, 1; -1, 1, -1, 1, -1, 1, -1, 1; 1, 2, 3, 4, 5, 6, 7, 8; 1, -2, 3, -4, 5, -6, 7, -8;
        0, -1, 0, 1, 0, -1, 0, 1; 1, 0, -1, 0, 1, 0, -1, 0; 1, 0, 0, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, 0, 0] :
        Matrix (Fin 8) (Fin 8) ℚ).submatrix (Equiv.swap (4 : Fin 8) 5) id =
      !![1, 0, 0, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 0, 0; 1, 1/2, 1, 0, 0, 0, 0, 0; 1, -3/2, 1, 1, 0, 0, 0, 0;
        1, -1/2, -1, -1/2, 1, 0, 0, 0; 0, -1/2, 0, -1/2, 0, 1, 0, 0; 1, -1/2, -1/2, -1/4, 1/4, 0, 1, 0;
        0, 1/2, 0, 1/4, 0, -1/4, 0, 1] *
      !![1, 1, 1, 1, 1, 1, 1, 1; 0, 2, 0, 2, 0, 2, 0, 2; 0, 0, 2, 2, 4, 4, 6, 6; 0, 0, 0, -4, 0, -8, 0, -12;
        0, 0, 0, 0, 4, 0, 4, 0; 0, 0, 0, 0, 0, -4, 0, -4; 0, 0, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 0, 0, 1] := by
    decide +kernel
  rw [hM, det_of_plu _ hplu]
  · simp [Equiv.Perm.sign_swap, Fin.prod_univ_eight]; norm_num
  · exact lower_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  · intro i; fin_cases i <;> rfl
  · exact upper_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)

/-! ## Item 123: alternative rows -/

/-- The integer rows: `χ₀`, `χ₆`, `Re χ₃`, `Im χ₃` (rows of `A`), `2 Re χ₄`, `(2/√3) Im χ₄`, `2 Re χ₂`, `(2/√3) Im χ₂` on the
slots `k = 1, …, 8` (`2cos(2πk/3) = −1, −1, 2, …`, `(2/√3) sin(2πk/3) = 1, −1, 0, …`, `2cos(πk/3) = 1, −1, −2, …`,
`(2/√3) sin(πk/3) = 1, 1, 0, …`). -/
def altZ : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1, 1, 1, 1, 1, 1, 1, 1; -1, 1, -1, 1, -1, 1, -1, 1; 0, -1, 0, 1, 0, -1, 0, 1; 1, 0, -1, 0, 1, 0, -1, 0;
    -1, -1, 2, -1, -1, 2, -1, -1; 1, -1, 0, 1, -1, 0, 1, -1; 1, -1, -2, -1, 1, 2, 1, -1; 1, 1, 0, -1, -1, 0, 1, 1]

theorem altZ_det : altZ.det = 1152 := by
  have hplu : altZ.submatrix (Equiv.swap (2 : Fin 8) 3 * Equiv.swap (4 : Fin 8) 5) id =
      !![1, 0, 0, 0, 0, 0, 0, 0; -1, 1, 0, 0, 0, 0, 0, 0; 1, -1/2, 1, 0, 0, 0, 0, 0; 0, -1/2, 0, 1, 0, 0, 0, 0;
        1, -1, 1/2, 1, 1, 0, 0, 0; -1, 0, -3/2, 0, 0, 1, 0, 0; 1, -1, 3/2, 0, 0, 1, 1, 0;
        1, 0, 1/2, -1, 1, -2/3, -1/3, 1] *
      !![1, 1, 1, 1, 1, 1, 1, 1; 0, 2, 0, 2, 0, 2, 0, 2; 0, 0, -2, 0, 0, 0, -2, 0; 0, 0, 0, 2, 0, 0, 0, 2;
        0, 0, 0, 0, -2, 1, 1, -2; 0, 0, 0, 0, 0, 3, -3, 0; 0, 0, 0, 0, 0, 0, 6, 0; 0, 0, 0, 0, 0, 0, 0, 4] := by
    decide +kernel
  rw [det_of_plu _ hplu]
  · simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap, Fin.prod_univ_eight]; norm_num
  · exact lower_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)
  · intro i; fin_cases i <;> rfl
  · exact upper_of (by intro i j; fin_cases i <;> fin_cases j <;> simp)

/-- **Item 123: the alternative row system has `det = 216`**: the real rows are `diag(1, 1, 1, 1, ½, √3/2, ½, √3/2)·altZ`. -/
theorem alt_rows_det :
    (Matrix.diagonal ![(1 : ℝ), 1, 1, 1, 1 / 2, √3 / 2, 1 / 2, √3 / 2] * altZ.map (Rat.cast : ℚ → ℝ)).det = 216 := by
  have hm : (altZ.map (Rat.cast : ℚ → ℝ)).det = ((altZ.det : ℚ) : ℝ) := (RingHom.map_det (Rat.castHom ℝ) altZ).symm
  rw [det_mul, det_diagonal, hm, altZ_det]
  simp [Fin.prod_univ_eight]
  have : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  nlinarith [this]

end RH.ThesisCh6.Quick
