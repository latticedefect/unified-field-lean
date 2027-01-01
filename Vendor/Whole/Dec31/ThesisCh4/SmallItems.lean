import Mathlib
import Vendor.Whole.Dec14.CMCorners.CMCorners
import Vendor.Whole.Dec18.TurokCmHartnollMp.SupersingularJ
import Vendor.Whole.Dec29.LehmerMahler.Salem
import Vendor.Whole.Dec31.ThesisCh4.Leftovers
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 4 (September text): the small items, joined to the tree

From `docs/thesis_ch4_substrate_september_2026-09-25.md`, searched in the tree by concept first:

* **The colour plane (items 3, 33, 66): the `A₂` geometry of the cube's diagonal.** The axes make `cos² = 1/3` with
  `[111]`, the face diagonals `cos² = 2/3`, `Σ c_i = 2[111]`; the face-diagonal Gram matrix is `I + J`
  (`𝒞ᵀ𝒞 = I + eeᵀ`); `P∥ = J/3` and `P⊥ = I − J/3` are complementary projectors; the projected axes `p_i = P⊥e_i` sum to
  zero with `Σ p_ip_iᵀ = P⊥`, and the Miller normals `n_i` give `Σ n_in_iᵀ = 3P⊥`; in the basis `p₁, p₂` the metric is the
  `A₂` Cartan matrix `[[2, −1], [−1, 2]]` up to `1/3`; `c_R[110] + c_G[101] + c_B[011] ∈ ℝ[111]` iff `c_R = c_G = c_B`
  (`axis_cos_sq`, `diag_cos_sq`, `diag_sum`, `face_gram`, `projectors`, `miller_frame`, `a2_metric`, `colour_neutral`;
  over `ℤ`, the projectors scaled by 3).
* **The elliptic points and the CM corners (item 14)**, on the tree's `CMCorners` and `SupersingularJ`: at 167,
  `(−4/167) = (−3/167) = −1`, so `ν₂ = 1 + (−4/p) = 0` and `ν₃ = 1 + (−3/p) = 0`, and `j = 1728`, `j = 0` are
  supersingular, so `ν₂/2 + [1728 ss] = 1 = ν₃/2 + [0 ss]` (`elliptic_167`).
* **The shapes of `a₂` in `ℚ(√5)` (items 21, 120): Deligne's bound on `ℤ[φ]`.** `a + bφ` has both conjugates in
  `[−2√2, 2√2]` iff `(t ± b√5)² ≤ 32` with `t = 2a + b` (`conjugates_bounded_iff`), an integer condition; the elements with
  `b ≠ 0` are exactly the ten `±φ^{±1}, ±φ^{±2}, ±√5` (`golden_elements`), whose minimal polynomials are the **five** shapes
  `x² ± x − 1`, `x² ± 3x + 1`, `x² − 5` (the chapter lists four; `x² − 3x + 1`, the shape of `φ²`, is the fifth).
* **Loops at the CM cells (item 22): Eichler's diagonal.** For `q ≤ 13` the loop `B_q(167)[v, v]` at each CM cell is the
  number of elements of norm `q` in its CM ring divided by its units: `ℤ[i]` (cell 0, `j = 1728`), `ℤ[ω]` (cell 11,
  `j = 0`), `ℤ[(1 + √−7)/2]` (cell 12, `j = −3375`), `ℤ[√−2]` (cell 14, `j = 8000`), on the tree's `B_q` (`cm_loops`).
* **The Fricke convention (item 84)**: `15 = 13 + 2`, the `−1` space is the golden pair (`fricke_split`).
* **`H = 3I − B` by sector (item 87)**: `Tr H = 41 = 0 + 7 + 34`, `Tr H² = 161 = 0 + 27 + 134`; the golden
  `Σ((q + 1) − λ)` is `7, 9, 14, 21` at `q = 2, 3, 5, 7` from the golden Hecke table (`energy_by_sector`, `golden_costs`).
* **`φ^{1/3}` is not Lehmer's number (item 143)**: it is a root of `x⁶ − x³ − 1` and lies below `1.174`, while the tree's
  `lehmerNumber` (the Mahler measure of the Coxeter element of `E₁₀`) lies above `1.17628` (`cube_root_phi_not_lehmer`).
-/

namespace RH.ThesisCh4.Small

open Matrix Real

/-! ## The colour plane -/

def e₁ : Fin 3 → ℤ := ![1, 0, 0]
def d111 : Fin 3 → ℤ := ![1, 1, 1]
def c₁ : Fin 3 → ℤ := ![1, 1, 0]
def c₂ : Fin 3 → ℤ := ![1, 0, 1]
def c₃ : Fin 3 → ℤ := ![0, 1, 1]

/-- **`cos²(e_i, [111]) = 1/3`**, the magic angle: `3 (e·d)² = |e|²|d|²`. -/
theorem axis_cos_sq : 3 * (e₁ ⬝ᵥ d111) ^ 2 = (e₁ ⬝ᵥ e₁) * (d111 ⬝ᵥ d111) := by decide

/-- **`cos²(c_i, [111]) = 2/3`**, the colour projection: `3 (c·d)² = 2 |c|²|d|²`. -/
theorem diag_cos_sq : 3 * (c₁ ⬝ᵥ d111) ^ 2 = 2 * ((c₁ ⬝ᵥ c₁) * (d111 ⬝ᵥ d111)) := by decide

/-- **`Σ c_i = 2[111]`**. -/
theorem diag_sum : c₁ + c₂ + c₃ = (2 : ℤ) • d111 := by decide

/-- **`𝒞ᵀ𝒞 = I + J`**: the face diagonals' Gram matrix. -/
theorem face_gram : (!![1, 1, 0; 1, 0, 1; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ)ᵀ * !![1, 1, 0; 1, 0, 1; 0, 1, 1] =
    1 + Matrix.of fun _ _ => 1 := by decide

/-- `J` and the scaled projectors `3P∥ = J`, `3P⊥ = 3I − J`. -/
def J3 : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun _ _ => 1
def P3perp : Matrix (Fin 3) (Fin 3) ℤ := 3 • 1 - J3

/-- **`P∥ = J/3`, `P⊥ = I − J/3` are complementary orthogonal projectors**: `J² = 3J`, `(3P⊥)² = 3(3P⊥)`, `J(3P⊥) = 0`,
`J + 3P⊥ = 3I`, `(3P⊥)ᵀ = 3P⊥`. -/
theorem projectors : J3 * J3 = 3 • J3 ∧ P3perp * P3perp = 3 • P3perp ∧ J3 * P3perp = 0 ∧ J3 + P3perp = 3 • 1 ∧
    P3perpᵀ = P3perp := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The scaled projected axes `3p_i = 3P⊥e_i` and the Miller normals `n_i`. -/
def p3 (i : Fin 3) : Fin 3 → ℤ := P3perp *ᵥ Pi.single i 1
def n₁ : Fin 3 → ℤ := ![1, -1, 0]
def n₂ : Fin 3 → ℤ := ![0, 1, -1]
def n₃ : Fin 3 → ℤ := ![-1, 0, 1]

/-- **`Σ p_i = 0`, `p_i·p_j = −1/3` (`i ≠ j`), `|p_i|² = 2/3`, `Σ p_ip_iᵀ = P⊥`, `Σ n_in_iᵀ = 3P⊥`** (scaled by 3, 9):
the transverse plane is an `A₂` frame. -/
theorem miller_frame : (p3 0 + p3 1 + p3 2 = 0) ∧ (p3 0 ⬝ᵥ p3 1 = -3) ∧ (p3 0 ⬝ᵥ p3 0 = 6) ∧
    (∑ i, Matrix.vecMulVec (p3 i) (p3 i) = 3 • P3perp) ∧
    (Matrix.vecMulVec n₁ n₁ + Matrix.vecMulVec n₂ n₂ + Matrix.vecMulVec n₃ n₃ = P3perp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **The metric on `p₁, p₂` is `(1/3)[[2, −1], [−1, 2]]`**, the Cartan matrix of `A₂` (scaled by 9: `3·Cartan`). -/
theorem a2_metric : !![p3 0 ⬝ᵥ p3 0, p3 0 ⬝ᵥ p3 1; p3 1 ⬝ᵥ p3 0, p3 1 ⬝ᵥ p3 1] = (3 : ℤ) • !![2, -1; -1, 2] := by decide

/-- **Colour neutrality**: `c_R[110] + c_G[101] + c_B[011]` lies on `[111]` iff `c_R = c_G = c_B`. -/
theorem colour_neutral (r g b : ℤ) :
    (∃ s : ℤ, r • c₁ + g • c₂ + b • c₃ = s • d111) ↔ r = g ∧ g = b := by
  constructor
  · rintro ⟨s, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [c₁, c₂, c₃, d111] at h0 h1 h2
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨2 * r, by ext i; fin_cases i <;> simp [c₁, c₂, c₃, d111] <;> ring⟩

/-! ## Elliptic points and CM corners at 167 -/

/-- **`ν₂ = ν₃ = 0` at 167, and `j = 1728`, `j = 0` are supersingular.** With `ν₂ = 1 + (−4/p)`, `ν₃ = 1 + (−3/p)` (the
stabilisers of `i` and `ρ`, of orders 4 and 6, `CMCorners.stabI_card`, `stabρ_card`), `(−4/167) = (−3/167) = −1`
(`CMCorners.jacobi_values_167`), and the supersingular list contains `1728` and `0` (`SupersingularJ.jss_cm`): the
elliptic points of `Γ₀(167)` are exactly traded for the two CM corners, `ν₂/2 + 1 = 1`, `ν₃/2 + 1 = 1`. -/
theorem elliptic_167 :
    1 + jacobiSym (-4) 167 = 0 ∧ 1 + jacobiSym (-3) 167 = 0 ∧ RH.CMCorners.stabI.card = 4 ∧
      RH.CMCorners.stabρ.card = 6 ∧ RH.SupersingularJ.jss 0 = 1728 ∧ RH.SupersingularJ.jss 11 = 0 := by
  obtain ⟨h4, h3⟩ := RH.CMCorners.jacobi_values_167
  obtain ⟨j0, -, j11, -, -⟩ := RH.SupersingularJ.jss_cm
  exact ⟨by rw [h4]; norm_num, by rw [h3]; norm_num, RH.CMCorners.stabI_card, RH.CMCorners.stabρ_card, j0, j11⟩

/-! ## The shapes of `a₂` in `ℚ(√5)` -/

/-- **Both conjugates in `[−2√2, 2√2]`, as an integer condition.** For `x = (t + b√5)/2`, `x' = (t − b√5)/2`:
`x², x'² ≤ 8` iff `32 − t² − 5b² ≥ 0` and `20t²b² ≤ (32 − t² − 5b²)²`. -/
theorem conjugates_bounded_iff (t b : ℤ) :
    (((t : ℝ) + b * √5) ^ 2 ≤ 32 ∧ ((t : ℝ) - b * √5) ^ 2 ≤ 32) ↔
      (0 ≤ 32 - t ^ 2 - 5 * b ^ 2 ∧ 20 * t ^ 2 * b ^ 2 ≤ (32 - t ^ 2 - 5 * b ^ 2) ^ 2) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  set R : ℝ := 32 - (t : ℝ) ^ 2 - 5 * (b : ℝ) ^ 2 with hR
  have e1 : ((t : ℝ) + b * √5) ^ 2 ≤ 32 ↔ 2 * (t * b) * √5 ≤ R := by
    constructor <;> intro h <;> nlinarith
  have e2 : ((t : ℝ) - b * √5) ^ 2 ≤ 32 ↔ -(2 * (t * b) * √5) ≤ R := by
    constructor <;> intro h <;> nlinarith
  rw [e1, e2]
  have key : (2 * (t * b) * √5 ≤ R ∧ -(2 * (t * b) * √5) ≤ R) ↔ |2 * (t * b) * √5| ≤ R := by
    rw [abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [key]
  have hsq : (2 * ((t : ℝ) * b) * √5) ^ 2 = 20 * (t : ℝ) ^ 2 * b ^ 2 := by
    rw [mul_pow, h5]; ring
  constructor
  · intro h
    have hR0 : 0 ≤ R := le_trans (abs_nonneg _) h
    have h2 : (2 * ((t : ℝ) * b) * √5) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [hsq] at h2
    have hR0' : (0 : ℝ) ≤ 32 - (t : ℝ) ^ 2 - 5 * (b : ℝ) ^ 2 := by rw [hR] at hR0; exact hR0
    refine ⟨by exact_mod_cast hR0', ?_⟩
    have : (20 * t ^ 2 * b ^ 2 : ℝ) ≤ (32 - t ^ 2 - 5 * b ^ 2) ^ 2 := by rw [hR] at h2; exact h2
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have hR0 : 0 ≤ R := by rw [hR]; exact_mod_cast h1
    have h2' : (2 * ((t : ℝ) * b) * √5) ^ 2 ≤ R ^ 2 := by
      rw [hsq, hR]; exact_mod_cast h2
    obtain ⟨a1, a2⟩ := abs_le_of_sq_le_sq' h2' hR0
    exact abs_le.2 ⟨a1, a2⟩

/-- The integer box that the condition forces: `|t| ≤ 5`, `|b| ≤ 2`. -/
theorem box {t b : ℤ} (h : 0 ≤ 32 - t ^ 2 - 5 * b ^ 2) : -5 ≤ t ∧ t ≤ 5 ∧ -2 ≤ b ∧ b ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg t, sq_nonneg b]

/-- **The golden elements under Deligne's bound.** With `t = 2a + b` (so `t ≡ b mod 2`) and `b ≠ 0`, the integer condition
holds exactly for `(t, b) = (±1, ±1), (±3, ±1), (0, ±2)`: the ten elements `φ, φ⁻¹, φ², −φ⁻², √5` and their negatives. -/
theorem golden_elements (t b : ℤ) (hb : b ≠ 0) (hp : (t - b) % 2 = 0) :
    (0 ≤ 32 - t ^ 2 - 5 * b ^ 2 ∧ 20 * t ^ 2 * b ^ 2 ≤ (32 - t ^ 2 - 5 * b ^ 2) ^ 2) ↔
      (b = 1 ∨ b = -1) ∧ (t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3) ∨ (b = 2 ∨ b = -2) ∧ t = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := box h.1
    interval_cases t <;> interval_cases b <;> simp_all <;> omega
  · rintro (⟨hb', ht⟩ | ⟨hb', ht⟩) <;> rcases hb' with rfl | rfl <;> (try rcases ht with rfl | rfl | rfl | rfl) <;>
      (try subst ht) <;> norm_num

/-- **The five shapes.** The minimal polynomial of `(t + b√5)/2` is `x² − tx + (t² − 5b²)/4`; on the ten elements it is
`x² ∓ x − 1` (`t = ±1`), `x² ∓ 3x + 1` (`t = ±3`), `x² − 5` (`t = 0`). -/
theorem five_shapes :
    ((1 : ℤ) ^ 2 - 5 * 1 ^ 2) / 4 = -1 ∧ ((3 : ℤ) ^ 2 - 5 * 1 ^ 2) / 4 = 1 ∧ ((0 : ℤ) ^ 2 - 5 * 2 ^ 2) / 4 = -5 := by
  norm_num

/-! ## Loops at the CM cells -/

/-- The number of `(x, y) ∈ [−4, 4]²` with `f(x, y) = q` (enough for `q ≤ 13`). -/
def normCount (f : ℤ → ℤ → ℤ) (q : ℤ) : ℕ :=
  (Finset.univ.filter fun v : Fin 9 × Fin 9 => f ((v.1 : ℤ) - 4) ((v.2 : ℤ) - 4) = q).card

def fI (x y : ℤ) : ℤ := x ^ 2 + y ^ 2
def fω (x y : ℤ) : ℤ := x ^ 2 + x * y + y ^ 2
def f7 (x y : ℤ) : ℤ := x ^ 2 + x * y + 2 * y ^ 2
def f2 (x y : ℤ) : ℤ := x ^ 2 + 2 * y ^ 2

open RH.ThesisCh4.HeckeLadder in
/-- **Eichler's diagonal at the CM cells**: `B_q[v, v] · |O_v^×| = #{α ∈ O_v : N(α) = q}` for `q = 2, 3, 5, 7, 11, 13`,
with `O = ℤ[i]` (cell 0, 4 units), `ℤ[ω]` (cell 11, 6), `ℤ[(1 + √−7)/2]` (cell 12, 2), `ℤ[√−2]` (cell 14, 2). The loops
see the ramification: `ℤ[i]` and `ℤ[√−2]` at 2, `ℤ[ω]` at 3, `ℤ[(1 + √−7)/2]` at 7. -/
theorem cm_loops :
    (4 * RH.Thesis.Framework.Brandt.B167 0 0 = normCount fI 2 ∧ 4 * B3 0 0 = normCount fI 3 ∧
      4 * B5 0 0 = normCount fI 5 ∧ 4 * B7 0 0 = normCount fI 7 ∧ 4 * B11 0 0 = normCount fI 11 ∧
      4 * B13 0 0 = normCount fI 13) ∧
    (6 * RH.Thesis.Framework.Brandt.B167 11 11 = normCount fω 2 ∧ 6 * B3 11 11 = normCount fω 3 ∧
      6 * B5 11 11 = normCount fω 5 ∧ 6 * B7 11 11 = normCount fω 7 ∧ 6 * B11 11 11 = normCount fω 11 ∧
      6 * B13 11 11 = normCount fω 13) ∧
    (2 * RH.Thesis.Framework.Brandt.B167 12 12 = normCount f7 2 ∧ 2 * B3 12 12 = normCount f7 3 ∧
      2 * B5 12 12 = normCount f7 5 ∧ 2 * B7 12 12 = normCount f7 7 ∧ 2 * B11 12 12 = normCount f7 11 ∧
      2 * B13 12 12 = normCount f7 13) ∧
    (2 * RH.Thesis.Framework.Brandt.B167 14 14 = normCount f2 2 ∧ 2 * B3 14 14 = normCount f2 3 ∧
      2 * B5 14 14 = normCount f2 5 ∧ 2 * B7 14 14 = normCount f2 7 ∧ 2 * B11 14 14 = normCount f2 11 ∧
      2 * B13 14 14 = normCount f2 13) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The Fricke split and the energies by sector -/

/-- **`15 = 13 + 2`**: the Fricke `+1` space has dimension 13 and the `−1` space 2, and the `−1` space is the golden pair
(`GoldenCore.frob_on_golden`). -/
theorem fricke_split :
    2 * 13 = 15 + RH.ThesisCh4.Cascade.fixCount RH.FillM8.c167 ∧ 2 * 2 = 15 - RH.ThesisCh4.Cascade.fixCount RH.FillM8.c167 ∧
      ((fun i => RH.Connect.BrandtGolden.gold1 (RH.Connect.BrandtGolden.frob167 i)) = -RH.Connect.BrandtGolden.gold1 ∧
        (fun i => RH.Connect.BrandtGolden.gold2 (RH.Connect.BrandtGolden.frob167 i)) = -RH.Connect.BrandtGolden.gold2) :=
  ⟨by decide +kernel, by decide +kernel, RH.ThesisCh4.frob_on_golden⟩

/-- **`Tr H = 41 = 0 + 7 + 34` and `Tr H² = 161 = 0 + 27 + 134`**: photon `0`, golden pair `7` and `27`
(`GoldenCore.golden_energy_two`, `_four`), orbit-b the rest. -/
theorem energy_by_sector :
    ((3 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - RH.Connect.BrandtCharpoly.brandt167).trace = 0 + 7 + 34) ∧
      (((3 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - RH.Connect.BrandtCharpoly.brandt167) ^ 2).trace = 0 + 27 + 134) ∧
      ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) - RH.Connect.BrandtGolden.goldBlock).trace = 7 ∧
      (((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) - RH.Connect.BrandtGolden.goldBlock) ^ 2).trace = 27 :=
  ⟨RH.ThesisCh4.H_traces.1, RH.ThesisCh4.H_traces.2, RH.ThesisCh4.golden_energy_two, RH.ThesisCh4.golden_energy_four⟩

/-- **The golden cost `Σ((q + 1) − λ)` is `7, 9, 14, 21` at `q = 2, 3, 5, 7`**: on the golden plane `B_q = a + bB₂`
(`HeckeLadder.golden_hecke_table`), whose trace there is `2a − b`, so the cost is `2(q + 1) − (2a − b)`. -/
theorem golden_costs :
    RH.ThesisCh4.HeckeLadder.OnGolden RH.ThesisCh4.HeckeLadder.B3 (-1) (-1) ∧
      RH.ThesisCh4.HeckeLadder.OnGolden RH.ThesisCh4.HeckeLadder.B5 (-1) 0 ∧
      RH.ThesisCh4.HeckeLadder.OnGolden RH.ThesisCh4.HeckeLadder.B7 (-2) 1 ∧
      2 * (2 + 1) - (2 * 0 - 1) = (7 : ℤ) ∧ 2 * (3 + 1) - (2 * (-1) - (-1)) = (9 : ℤ) ∧
      2 * (5 + 1) - (2 * (-1) - 0) = (14 : ℤ) ∧ 2 * (7 + 1) - (2 * (-2) - 1) = (21 : ℤ) := by
  obtain ⟨h3, h5, h7, -⟩ := RH.ThesisCh4.HeckeLadder.golden_hecke_table
  exact ⟨h3, h5, h7, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## `φ^{1/3}` and Lehmer's number -/

/-- **`φ^{1/3}` is not Lehmer's number.** `c = φ^{1/3}` satisfies `c⁶ − c³ − 1 = 0` and `c < 1.174`, while the tree's
`lehmerNumber`, the Mahler measure of the Coxeter element of `E₁₀` (`RH.LehmerMahler.mahler_lehmer`), exceeds `1.17628`
(`lehmerNumber_bounds`): the near-coincidence `1.1740 ≈ 1.1763` is not an identity. -/
theorem cube_root_phi_not_lehmer :
    (goldenRatio ^ ((1 : ℝ) / 3)) ^ 6 - (goldenRatio ^ ((1 : ℝ) / 3)) ^ 3 - 1 = 0 ∧
      goldenRatio ^ ((1 : ℝ) / 3) < 1.174 ∧ goldenRatio ^ ((1 : ℝ) / 3) ≠ RH.LehmerMahler.lehmerNumber := by
  have hφ : 0 < goldenRatio := goldenRatio_pos
  set c := goldenRatio ^ ((1 : ℝ) / 3) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hφ.le _
  have hc3 : c ^ 3 = goldenRatio := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hφ.le]; norm_num
  have h5 : √5 < 2.23607 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt : c < 1.174 := by
    by_contra h
    push_neg at h
    have : (1.174 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
    rw [hc3, goldenRatio] at this
    norm_num at this
    linarith
  refine ⟨?_, hlt, ?_⟩
  · have : c ^ 6 = (c ^ 3) ^ 2 := by ring
    rw [this, hc3, goldenRatio_sq]; ring
  · intro heq
    have := RH.LehmerMahler.lehmerNumber_bounds.1
    linarith

end RH.ThesisCh4.Small
