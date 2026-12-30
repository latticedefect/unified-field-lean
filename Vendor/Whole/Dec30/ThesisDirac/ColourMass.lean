import Vendor.Whole.Dec30.ThesisDirac.GoldenDirac

/-!
# Mass from colour: a colour has a share of the mass term by lying unevenly on the two Frobenius pairs

Tom, 2026-12-30: "Mass from colour: Prove each colour's share of Dirac's mass term and that the three cancel". Seventh file of the folder.

**The thesis.** §10.2.2 splits the step `B₂(167)` by the colour of the cell it lands on and cuts the parts down to the Frobenius-odd plane, which its §10.1.3 calls the electron's chirality pair. It looks for the mass elsewhere: in what this cut throws away, the steps between the odd plane and the
even cells ("the Yukawa-mass mixing"). This file is about what the cut keeps.

**What the tree had**, used by name: the golden plane with Dirac's matrices on it, `γ⁰ = X` and `γ⁵ = Z` (`GoldenDirac.lean`), Dirac's energy `RH.SpinSlip.ham`, `brandt167`.

* `seen T`: what the plane sees of a matrix on the cells, `T` between the two golden vectors. If `T` keeps the plane it is what `T` does there (`seen_of_plane`). `massShare T`: the coefficient of `X`, which is `γ⁰`, in it (`share_eq`).
* **`seen_landing`**: weight each step by a field `u` at the cell where it lands. Of the field the plane sees two sums: over the cells 4, 6 and over the cells 7, 8, the two pairs that Frobenius swaps.
* **`mass_of_field`**: the mass share is the mean of `u` on the second pair less its mean on the first, over `2√5`; at the other end of the step the same (`share_leaving`). **`no_mass_iff`**: it is zero exactly when the two means agree. **`shares_cancel`**: for any number of fields that add up to a constant the
  shares add up to zero.
* **`share_green`** `= −1/(2√5)`, **`share_red`** `= share_blue = 1/(4√5)`, **`three_cancel`**. `landing_green`: the green part is the matrix `green` of `colour_turns`.
* **`colouring_no_mass`**: for any three colours with no step between two different cells of one colour, no colour has a share exactly when 4 and 7 have one colour and 6 and 8 another.
* **`seen_field`**, **`cells_tilted`**: why. The two pairs of cells are not the two hands. The frame of the cells is tilted against the frame of the hands by `θ₅ = arctan 2`, so the difference of a field between the pairs has a part along `X`. **`hecke_mass`**: for every operator that commutes with the step, `a + bZ` on the plane, the
  field's part along `X` is multiplied by `a`, and `b` does not enter. For the step `a = −½` (`gAr_eq_Z`).
* **`field_on_hands`**: on the four components a field gives a constant, `γ⁵`, the mass term and `γ⁰γ⁵`, the clock's turn; the last is `√5` times as large as the mass term. **`seen_meanHop`**: with the field taken at both ends of the step the clock's part is gone.
* **`electron_of_field`**: a field `−3t` on the first pair and `2t` on the second leaves a constant and the mass term only. By `seen_meanHop` its two means are the only ones that do, up to the size `t`. With the motion put beside it the energies are `−t ± √(5t²/4 + p²)`. `pull_on_cells`: that constant and mass are what the weighted step does on the golden plane among the 15 cells.

**What it teaches.** The step has only a constant and the hand on the golden plane (`hecke_on_hands`), so what its colours have of the mass term must cancel; that part is arithmetic. What decides a share is the tilt. A field that sits on the cells cannot sit on the hands, because cells and hands are two frames `θ₅` apart, and what does not fit
is a term that exchanges the hands. In the Standard Model too the electron has no mass by itself and gets it from a field, but in another way: there the coupling to the field joins the hands already, and any value of the field gives a mass. Here the field on the cells joins them only by its difference between the two pairs.

**Triviality check.** Everything follows from the golden vectors living on four cells and from the plane being kept by `B` from both sides. `three_cancel` is `shares_cancel` for the constant 1, and holds for any split of `B`. Of the step only its half trace on the plane enters, `a = −½` (`hecke_mass`): with `B + ½` for `B` there would be no
share at all, with `3 − B` it would be `−7` times as large. The sign of a share hangs on the order and the signs of the golden vectors. The three numbers do not single out the thesis's colouring: of the 816 colourings, counted outside Lean, 496 have this pattern, 240 have `(−1, 0, 1)/(4√5)` and 80 have none.
**Readings, not theorems:** that the golden pair is the electron's hands. The three colours of the cells are a colouring of a network and are not the colours of a quark (`FccLinks.lean`), though the thesis uses one word for both. A share is the size of a mass only for the step with the field at both ends; a colour's one-sided part is not
symmetric and has no energies.

What is not here: a reason for a field that differs between the pairs, or for its size, so no value of a mass; a law for the field. The field of `electron_of_field` changes the sign of the steps on one pair, and no field with positive values has that form: any other leaves a `γ⁵`, which moves the momentum at which the gap is reached and leaves the gap itself, twice the share (`energies_of_parts` in `EvenWaves.lean`). The motion is put
in. A field that differs within a pair, as red and blue do, also takes the golden waves out of the plane; that part is `EvenWaves.lean`. The thesis's electron at the level 197.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.MeasurementFrobenius RH.Connect.BrandtGolden RH.DiracTwistor RH.SpinSlip

/-! ## What the golden plane sees of a matrix on the cells -/

/-- What the golden plane sees of a matrix `T` on the 15 cells: `T` between the two golden vectors, whose squared length is 2. -/
def seen (T : Matrix (Fin 15) (Fin 15) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (planeᵀ * T * plane)

theorem plane_gram : planeᵀ * plane = (2 : ℝ) • 1 := by
  have h : goldenRᵀ * goldenR = !![2, 0; 0, 2] := by decide +kernel
  rw [plane, ← Matrix.transpose_map, ← Matrix.map_mul, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- If `T` keeps the plane, that is what it does there. -/
theorem seen_of_plane {T : Matrix (Fin 15) (Fin 15) ℝ} {C : Matrix (Fin 2) (Fin 2) ℝ} (h : T * plane = plane * C) : seen T = C := by
  rw [seen, Matrix.mul_assoc, h, ← Matrix.mul_assoc, plane_gram, Matrix.smul_mul, Matrix.one_mul, smul_smul]; norm_num

/-- The step at 2, each arrival weighted by a field `u` on the cells. -/
def landing (u : Fin 15 → ℝ) : Matrix (Fin 15) (Fin 15) ℝ := flipR * diagonal u

/-- The step at 2, each departure weighted by the field. -/
def leaving (u : Fin 15 → ℝ) : Matrix (Fin 15) (Fin 15) ℝ := diagonal u * flipR

theorem plane_flip : planeᵀ * flipR = gAr * planeᵀ := by
  have h : goldenRᵀ * brandt167 = goldBlock * goldenRᵀ := by decide +kernel
  rw [plane, flipR, gAr, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]

theorem plane_field (u : Fin 15 → ℝ) : planeᵀ * diagonal u * plane = diagonal ![u 4 + u 6, u 7 + u 8] := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, plane, goldenR, gold1, gold2, Matrix.map_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- **The plane sees of a field only its sums over the two pairs that Frobenius swaps**, the cells 4, 6 and the cells 7, 8. -/
theorem seen_landing (u : Fin 15 → ℝ) : seen (landing u) = gAr * diagonal ![(u 4 + u 6) / 2, (u 7 + u 8) / 2] := by
  rw [seen, landing, ← Matrix.mul_assoc, plane_flip, Matrix.mul_assoc gAr, Matrix.mul_assoc gAr, plane_field, ← Matrix.mul_smul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem seen_leaving (u : Fin 15 → ℝ) : seen (leaving u) = diagonal ![(u 4 + u 6) / 2, (u 7 + u 8) / 2] * gAr := by
  rw [seen, leaving, ← Matrix.mul_assoc, Matrix.mul_assoc _ flipR, flip_plane, ← Matrix.mul_assoc, plane_field, ← Matrix.smul_mul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-! ## The four parts, and the mass among them -/

/-- `T₂` weighted by `p` on the first golden vector and `q` on the second, in the qubit's own matrices. -/
theorem weighted_split (p q : ℝ) : gAr * diagonal ![p, q] =
    (-(q / 2)) • 1 + ((2 * p + 3 * q) / 2 * (Real.sqrt 5)⁻¹) • gZ + ((q - p) / 2 * (Real.sqrt 5)⁻¹) • gX + ((q - p) / 2) • J := by
  have s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [gAr_lit, gZ_eq, gX_eq, smul_smul, smul_smul, mul_assoc, mul_assoc, s5]
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **The share of the mass**: the coefficient of `X`, which is Dirac's `γ⁰`, in what the plane sees. -/
def massShare (T : Matrix (Fin 15) (Fin 15) ℝ) : ℝ := (gX * seen T).trace / 2

/-- It is that coefficient, however the four parts were found. -/
theorem share_eq {T : Matrix (Fin 15) (Fin 15) ℝ} {a b c d : ℝ} (h : seen T = a • 1 + b • gZ + c • gX + d • J) : massShare T = c := by
  have hz : gZ.trace = 0 := by rw [gZ_eq, Matrix.trace_smul, Matrix.trace_fin_two]; simp
  have hx : gX.trace = 0 := by rw [gX_eq, Matrix.trace_smul, Matrix.trace_fin_two]; simp
  have hj : J.trace = 0 := by rw [Matrix.trace_fin_two]; simp [J]
  have hxj : gX * J = gZ := by rw [← XZ_eq_J, ← Matrix.mul_assoc, X_sq, Matrix.one_mul]
  rw [massShare, h]
  simp only [mul_add, Matrix.mul_smul, Matrix.mul_one, XZ_eq_J, X_sq, hxj, Matrix.trace_add, Matrix.trace_smul, hx, hj, hz, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast; ring

/-- **The mass a field on the cells gives**: the mean of the field on the second Frobenius pair less its mean on the first, over `2√5`. -/
theorem mass_of_field (u : Fin 15 → ℝ) : massShare (landing u) = ((u 7 + u 8) / 2 - (u 4 + u 6) / 2) / (2 * Real.sqrt 5) := by
  rw [share_eq ((seen_landing u).trans (weighted_split _ _))]; field_simp

/-- It does not matter at which end of the step the field is taken. -/
theorem share_leaving (u : Fin 15 → ℝ) : massShare (leaving u) = massShare (landing u) := by
  have hA : gArᵀ = gAr := by rw [gAr_lit]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hX : gXᵀ = gX := gX_transpose
  rw [massShare, massShare, seen_leaving, seen_landing, ← Matrix.trace_transpose (gX * _)]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hA, hX, Matrix.trace_mul_comm]

/-- **No mass exactly when the field has the same mean on the two pairs.** -/
theorem no_mass_iff (u : Fin 15 → ℝ) : massShare (landing u) = 0 ↔ u 4 + u 6 = u 7 + u 8 := by
  rw [mass_of_field, div_eq_zero_iff, or_iff_left (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Shares cancel when the fields add up to a constant.** For any number of fields. -/
theorem shares_cancel {ι : Type*} (s : Finset ι) (u : ι → Fin 15 → ℝ) {k : ℝ} (h : ∀ i, ∑ t ∈ s, u t i = k) : ∑ t ∈ s, massShare (landing (u t)) = 0 := by
  simp only [mass_of_field, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, h, sub_self, zero_div]

/-! ## Why: the cells are tilted against the hands -/

/-- **A field by itself, in the qubit's matrices.** The two pairs of cells are not the two hands: the difference of the field between them has a part along `Z` and twice as much along `X`. -/
theorem seen_field (u : Fin 15 → ℝ) : seen (diagonal u) = (((u 4 + u 6) / 2 + (u 7 + u 8) / 2) / 2) • 1 +
    (((u 4 + u 6) / 2 - (u 7 + u 8) / 2) / 2 * (Real.sqrt 5)⁻¹) • gZ + (((u 4 + u 6) / 2 - (u 7 + u 8) / 2) * (Real.sqrt 5)⁻¹) • gX := by
  have s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [seen, plane_field, gZ_eq, gX_eq, smul_smul, smul_smul, mul_assoc, mul_assoc, s5]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- That tilt is the angle `θ₅ = arctan 2` between the two frames of `gold_eq`: the cells' own `σ_z` is `cos θ₅ Z + sin θ₅ X`. -/
theorem cells_tilted : sz = Real.cos (2 * tilt) • gZ + Real.sin (2 * tilt) • gX := by
  have s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [tilt_cos, tilt_sin, gZ_eq, gX_eq, smul_smul, smul_smul, mul_assoc, s5]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sz] <;> norm_num

/-- **The law for every operator that commutes with the step at 2.** On the plane it is `a + bZ` (`hecke_plane`), and weighted by a field its mass share is `a` times the field's own part along `X`. Its `Z` does not enter. For the step itself `a = −½`. -/
theorem hecke_mass {T : Matrix (Fin 15) (Fin 15) ℝ} (hT : T * flipR = flipR * T) : ∃ a b : ℝ, T * plane = plane * (a • 1 + b • gZ) ∧
    ∀ u : Fin 15 → ℝ, massShare (diagonal u * T) = a * massShare (diagonal u) := by
  obtain ⟨a, b, h⟩ := hecke_plane hT
  refine ⟨a, b, h, fun u => ?_⟩
  have hs : seen (diagonal u * T) = seen (diagonal u) * (a • 1 + b • gZ) := by
    simp only [seen, Matrix.smul_mul, Matrix.mul_assoc, h]
  have hXZ : gX * gZ = J := XZ_eq_J
  set A := ((u 4 + u 6) / 2 + (u 7 + u 8) / 2) / 2
  have key : ∀ s z x : ℝ, (s • 1 + z • gZ + x • gX) * (a • 1 + b • gZ) = (s * a + z * b) • 1 + (s * b + z * a) • gZ + (x * a) • gX + (x * b) • J := fun s z x => by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Z_sq, hXZ, smul_smul]
    module
  have h0 : massShare (diagonal u) = ((u 4 + u 6) / 2 - (u 7 + u 8) / 2) * (Real.sqrt 5)⁻¹ := by
    refine share_eq (a := A) (b := ((u 4 + u 6) / 2 - (u 7 + u 8) / 2) / 2 * (Real.sqrt 5)⁻¹) (d := 0) ?_
    rw [seen_field, zero_smul, add_zero]
  rw [share_eq (hs.trans ((congrArg (· * (a • 1 + b • gZ)) (seen_field u)).trans (key _ _ _))), h0, mul_comm]

/-! ## The three colours -/

/-- The field that is 1 on the cells of a colour and 0 on the others. -/
def ind (S : Finset (Fin 15)) : Fin 15 → ℝ := fun i => if i ∈ S then 1 else 0

/-- The thesis's three colours (Appendix E). -/
def redCells : Finset (Fin 15) := {0, 2, 3, 5, 7, 12, 14}
def greenCells : Finset (Fin 15) := {1, 4, 6, 9, 11, 13}
def blueCells : Finset (Fin 15) := {8, 10}

/-- The steps onto green cells are the matrix `green` of `colour_turns`. -/
theorem landing_green : landing (ind greenCells) = green.map (Int.castRingHom ℝ) := by
  ext i j
  simp only [landing, Matrix.mul_diagonal, ind, greenCells, green, flipR, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- **Green has `−1/(2√5)`.** -/
theorem share_green : massShare (landing (ind greenCells)) = -(1 / (2 * Real.sqrt 5)) := by
  rw [mass_of_field]; simp [ind, greenCells, show ¬ ((7 : Fin 15) ∈ ({1, 4, 6, 9, 11, 13} : Finset (Fin 15))) by decide, show ¬ ((8 : Fin 15) ∈ ({1, 4, 6, 9, 11, 13} : Finset (Fin 15))) by decide]
  try ring

/-- **Red has `1/(4√5)`.** -/
theorem share_red : massShare (landing (ind redCells)) = 1 / (4 * Real.sqrt 5) := by
  have h : ind redCells 4 = 0 ∧ ind redCells 6 = 0 ∧ ind redCells 7 = 1 ∧ ind redCells 8 = 0 := by
    refine ⟨if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)⟩
  rw [mass_of_field, h.1, h.2.1, h.2.2.1, h.2.2.2]; field_simp; norm_num

/-- **Blue has `1/(4√5)`.** -/
theorem share_blue : massShare (landing (ind blueCells)) = 1 / (4 * Real.sqrt 5) := by
  have h : ind blueCells 4 = 0 ∧ ind blueCells 6 = 0 ∧ ind blueCells 7 = 0 ∧ ind blueCells 8 = 1 := by
    refine ⟨if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)⟩
  rw [mass_of_field, h.1, h.2.1, h.2.2.1, h.2.2.2]; field_simp; norm_num

/-- **The three cancel**, and together they are the whole step. -/
theorem three_cancel : massShare (landing (ind redCells)) + massShare (landing (ind greenCells)) + massShare (landing (ind blueCells)) = 0 ∧
    landing (ind redCells) + landing (ind greenCells) + landing (ind blueCells) = flipR := by
  constructor
  · rw [share_red, share_green, share_blue]; field_simp; norm_num
  · have h : (fun i => ind redCells i + ind greenCells i + ind blueCells i) = fun _ => 1 := by
      have : ∀ i : Fin 15, (i ∈ redCells ∧ i ∉ greenCells ∧ i ∉ blueCells) ∨ (i ∉ redCells ∧ i ∈ greenCells ∧ i ∉ blueCells) ∨ (i ∉ redCells ∧ i ∉ greenCells ∧ i ∈ blueCells) := by decide
      funext i
      rcases this i with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [ind, a, b, c]
    simp only [landing, ← Matrix.mul_add, Matrix.diagonal_add, h]
    rw [show (diagonal fun _ : Fin 15 => (1 : ℝ)) = 1 from Matrix.diagonal_one, Matrix.mul_one]

/-- **For any colouring with three colours in which no step joins two different cells of one colour**: the shares are all zero exactly when 4 and 7 have one colour and 6 and 8 another. -/
theorem colouring_no_mass {col : Fin 15 → Fin 3} (h : ∀ i j, i ≠ j → brandt167 i j ≠ 0 → col i ≠ col j) :
    (∀ k, massShare (landing fun i => if col i = k then 1 else 0) = 0) ↔ col 4 = col 7 ∧ col 6 = col 8 := by
  have h48 : col 4 ≠ col 8 := h 4 8 (by decide) (by decide)
  have h67 : col 6 ≠ col 7 := h 6 7 (by decide) (by decide)
  have h78 : col 7 ≠ col 8 := h 7 8 (by decide) (by decide)
  have e : ∀ k, massShare (landing fun i => if col i = k then 1 else 0) = 0 ↔
      ((if col 4 = k then 1 else 0) + (if col 6 = k then 1 else 0) : ℕ) = (if col 7 = k then 1 else 0) + (if col 8 = k then 1 else 0) := fun k => by
    rw [no_mass_iff]
    constructor <;> intro hk
    · exact_mod_cast hk
    · exact_mod_cast hk
  simp only [e]
  clear e h
  generalize col 4 = a at *; generalize col 6 = b at *; generalize col 7 = c at *; generalize col 8 = d at *
  revert a b c d; decide

/-! ## On the electron's four components -/

/-- **A field on the cells, on the hands**: a constant, `γ⁵`, the mass term `γ⁰`, and `γ⁰γ⁵`, which is the clock's turn. The last two have one size, up to `√5`. -/
theorem field_on_hands (u : Fin 15 → ℝ) : onHands (seen (landing u)) =
    ((-((u 7 + u 8) / 4) : ℝ) : ℂ) • 1 + ((((u 4 + u 6) + 3 * ((u 7 + u 8) / 2)) / 2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) • gold5 +
      ((massShare (landing u) : ℝ) : ℂ) • gold 0 + ((massShare (landing u) * Real.sqrt 5 : ℝ) : ℂ) • (gold 0 * gold5) := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have hJ : gold 0 * gold5 = tens (toC J) 1 := by
    rw [show gold 0 = tens (toC gX) 1 from rfl, gold5, tens_mul, one_mul, ← toC_mul, XZ_eq_J]
  have hc : ∀ (a b c d : ℝ), toC (a • 1 + b • gZ + c • gX + d • J) = (a : ℂ) • 1 + (b : ℂ) • toC gZ + (c : ℂ) • toC gX + (d : ℂ) • toC J := fun a b c d => by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [seen_landing, weighted_split, onHands, hc, tens_add, tens_add, tens_add, tens_smul, tens_smul, tens_smul, tens_smul, tens_one, hJ, mass_of_field]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · congr 2; ring
  · rw [gold5]; congr 2; ring
  · show _ = _ • tens (toC gX) 1
    congr 2; field_simp
  · congr 2; field_simp

/-- The step weighted by the mean of the field at both ends. -/
def meanHop (u : Fin 15 → ℝ) : Matrix (Fin 15) (Fin 15) ℝ := (1 / 2 : ℝ) • (landing u + leaving u)

/-- **With the field at both ends the clock's part is gone and the mass stays.** -/
theorem seen_meanHop (u : Fin 15 → ℝ) : seen (meanHop u) =
    (-((u 7 + u 8) / 4)) • 1 + (((u 4 + u 6) + 3 * ((u 7 + u 8) / 2)) / 2 * (Real.sqrt 5)⁻¹) • gZ + massShare (landing u) • gX := by
  have hl : seen (meanHop u) = (1 / 2 : ℝ) • (seen (landing u) + seen (leaving u)) := by
    simp only [seen, meanHop, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add]
  have s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hm : massShare (landing u) = ((u 7 + u 8) / 2 - (u 4 + u 6) / 2) / 2 * (Real.sqrt 5)⁻¹ := by rw [mass_of_field]; field_simp
  have m1 : ∀ p q : ℝ, (!![0, -1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![p, q] = !![0, -q; -p, -q] := fun p q => by
    ext i j; rw [Matrix.mul_diagonal]; fin_cases i <;> fin_cases j <;> simp
  have m2 : ∀ p q : ℝ, diagonal ![p, q] * (!![0, -1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -p; -q, -q] := fun p q => by
    ext i j; rw [Matrix.diagonal_mul]; fin_cases i <;> fin_cases j <;> simp
  rw [hl, seen_landing, seen_leaving, hm, gAr_lit, m1, m2, gZ_eq, gX_eq, smul_smul, smul_smul, mul_assoc, mul_assoc, s5]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The field `−3t` on the first pair and `2t` on the second. -/
def pull (t : ℝ) : Fin 15 → ℝ := ![0, 0, 0, 0, -3 * t, 0, -3 * t, 2 * t, 2 * t, 0, 0, 0, 0, 0, 0]

/-- It gives a constant and a mass term, and nothing else. -/
theorem seen_pull (t : ℝ) : seen (meanHop (pull t)) = (-t) • 1 + (Real.sqrt 5 / 2 * t) • gX := by
  have h : pull t 4 = -3 * t ∧ pull t 6 = -3 * t ∧ pull t 7 = 2 * t ∧ pull t 8 = 2 * t := ⟨rfl, rfl, rfl, rfl⟩
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have hs : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [seen_meanHop, mass_of_field, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have e1 : (-((2 * t + 2 * t) / 4)) = -t := by ring
  have e2 : ((-3 * t + -3 * t) + 3 * ((2 * t + 2 * t) / 2)) / 2 * (Real.sqrt 5)⁻¹ = 0 := by ring
  have e3 : ((2 * t + 2 * t) / 2 - (-3 * t + -3 * t) / 2) / (2 * Real.sqrt 5) = Real.sqrt 5 / 2 * t := by
    field_simp; linear_combination (-2 * t) * hs
  rw [e1, e2, e3, zero_smul, add_zero]

/-- A field that is the same within each pair keeps the golden plane. -/
theorem field_keeps_plane {u : Fin 15 → ℝ} (h1 : u 4 = u 6) (h2 : u 7 = u 8) : diagonal u * plane = plane * diagonal ![u 4, u 7] := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [plane, goldenR, gold1, gold2, h1, h2]

/-- So with `pull t` the constant and the mass term are what the weighted step does on the 15 cells, and not only what the plane sees of it. -/
theorem pull_on_cells (t : ℝ) : meanHop (pull t) * plane = plane * ((-t) • 1 + (Real.sqrt 5 / 2 * t) • gX) := by
  have hd : diagonal (pull t) * plane = plane * diagonal ![-3 * t, 2 * t] := field_keeps_plane (u := pull t) rfl rfl
  have hC : meanHop (pull t) * plane = plane * ((1 / 2 : ℝ) • (gAr * diagonal ![-3 * t, 2 * t] + diagonal ![-3 * t, 2 * t] * gAr)) := by
    rw [meanHop, landing, leaving, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc, hd, ← Matrix.mul_assoc, flip_plane, Matrix.mul_assoc (diagonal _), flip_plane, ← Matrix.mul_assoc (diagonal _), hd,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, Matrix.mul_smul]
  rw [hC, ← seen_of_plane hC, seen_pull]

/-- **A field that makes the plane's part exactly Dirac's**: a constant and a mass term. Put beside the motion with the momentum `p`, the energies are `−t ± √(5t²/4 + p²)`: the square is that, and the trace of what is squared is zero. -/
theorem electron_of_field (t : ℝ) (p : Fin 3 → ℝ) :
    let H := gold 0 * ((p 0 : ℂ) • gold 1 + (p 1 : ℂ) • gold 2 + (p 2 : ℂ) • gold 3) + onHands (seen (meanHop (pull t)))
    (H + (t : ℂ) • 1) * (H + (t : ℂ) • 1) = (((Real.sqrt 5 / 2 * t) ^ 2 + dot p p : ℝ) : ℂ) • 1 ∧ (H + (t : ℂ) • 1).trace = 0 := by
  intro H
  have hc : toC ((-t) • 1 + (Real.sqrt 5 / 2 * t) • gX) = ((-t : ℝ) : ℂ) • 1 + ((Real.sqrt 5 / 2 * t : ℝ) : ℂ) • toC gX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH : H + (t : ℂ) • 1 = clock4 (-tilt) * ham (Real.sqrt 5 / 2 * t) p * clock4 tilt := by
    rw [gold_ham, mul_add, mul_smul_comm, mul_one]
    show gold 0 * _ + onHands (seen (meanHop (pull t))) + _ = _
    rw [seen_pull, onHands, hc, tens_add, tens_smul, tens_smul, tens_one, show gold 0 = tens (toC gX) 1 from rfl]
    push_cast
    module
  have h1 : clock4 (-tilt) * clock4 tilt = 1 := by simpa using clock4_mul_neg (-tilt)
  rw [hH]
  refine ⟨?_, by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, clock4_mul_neg, one_mul, ham_trace]⟩
  calc clock4 (-tilt) * ham (Real.sqrt 5 / 2 * t) p * clock4 tilt * (clock4 (-tilt) * ham (Real.sqrt 5 / 2 * t) p * clock4 tilt)
      = clock4 (-tilt) * (ham (Real.sqrt 5 / 2 * t) p * ham (Real.sqrt 5 / 2 * t) p) * clock4 tilt := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (clock4 tilt) (clock4 (-tilt)), clock4_mul_neg, one_mul]
    _ = _ := by rw [ham_sq, energy_sq, mul_smul_comm, smul_mul_assoc, mul_one, h1]

end RH.ThesisDirac
