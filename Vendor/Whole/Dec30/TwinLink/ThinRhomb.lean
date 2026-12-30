import Vendor.Whole.Dec30.TwinLink.PentagramTurn
import Vendor.Whole.Dec25.PenroseTiles.PenroseTiles

/-!
# Penrose's thin rhomb is the pentagram turn: its 144° in shell 55's 144

Tom, 2026-12-30: "don't we have 144 with penrose", "wire the penrose thin rhomb into the 144".

In a Penrose rhomb tiling every edge runs along one of the five fifth turns `ζʲ`, `ζ = e^{2πi/5}` (de Bruijn, 1981). Two edges one fifth
apart span the thick rhomb, angles 72° and 108°; two fifths apart, the thin rhomb, angles 144° and 36°. Up to the five-fold turn the thick
rhomb is spanned by `1` and `ζ`, the thin rhomb by `1` and `ζ²`: the thin rhomb's turn is the pentagram turn of `PentagramTurn.lean`.

**What was there**, used by name: the tiles' inflation `RH.PenroseTiles.inflate` (`(2 1; 1 1)`, each thick tile to two thick and a thin, each
thin to one of each) and its eigenvector `inflate_eigen`; the pentagon cut's drift `RH.PentagonFour.drift`, its length `shift_length` and
`RH.GoldenDigamma.sin_mul_sin_five` (`sin 36° · sin 72° = √5/4`); `RH.PentagonFour.cos_144`, `sin_144`; this folder's `turn_normSq`,
`cos_72`, `inv_phi`, `fifth_is_turn`, `square_doubles`, `steps_are_turns`; shell 55's `RH.SeedShell.fifths`, `unit_mem`, `phi_smul_mem`,
`phi_inv_smul_mem`, `unit_of_norm_one`, and `RH.Connect.H4Fold.icosianRing_mul_mem`.

* `thin_angles`, `thick_angles`: the sides `1`, `ζ²` meet at 144° and, at the next corner, at 36°; `1`, `ζ` at 72° and 108°.
* `thin_area`, `thick_area`, `areas_ratio`: with unit sides the areas are `sin 36°` and `sin 72° = φ sin 36°`.
* **`area_inflates`**, `inflated_area`: the areas `(sin 72°, sin 36°)` are a left eigenvector of the tiles' inflation, eigenvalue `φ²`: inflating
  any patch multiplies its area by exactly `φ²`, so the count rule `(2 1; 1 1)` is a similarity by `φ`. This needs the thin rhomb's
  `sin 144° = sin 36°` and `sin 72°/sin 36° = φ`.
* `areas_are_drift`: the product of the two areas is the length `√5/4` of the pentagon cut's drift.
* `diag_normSq`, **`thin_short_diagonal`**, `thick_long_diagonal`: the diagonal along `1 + ζ^k` has `|1 + e^{iθ}|² = 2 + 2 cos θ`: `φ⁻²` for
  the thin rhomb, `φ²` for the thick. `diagonals_unit`: their product is 1. `norm_one_add_fifth`: `(1 + ζ)(1 + ζ²)(1 + ζ³)(1 + ζ⁴) = 1`, so
  `1 + ζ` is a unit of `ℤ[ζ₅]` (`Φ₅(−1) = 1`).
* **`step_from_diagonal`**: `|2 + e^{iθ}|² = 1 + 2 |1 + e^{iθ}|²`: shell 55's pentagram step `5 − 2φ` is `1 + 2φ⁻²`, one plus twice the thin
  rhomb's short diagonal squared; the pentagon step `3 + 2φ` is `1 + 2φ²` (`steps_from_diagonals`). `eleven_from_diagonals`:
  `(1 + 2φ²)(1 + 2φ⁻²) = 11`, from `φ² · φ⁻² = 1` and `φ² + φ⁻² = 3`.
* `icosian_thin_diagonal`, `icosian_thick_diagonal`: for each of the twelve fifth units `ζ` of shell 55, `|1 + ζ²|² = φ⁻²` and `|1 + ζ|² = φ²`
  in the quaternions. **`thin_diagonal_is_unit`**, `thick_diagonal_is_unit`: `φ (1 + ζ²)` and `φ⁻¹ (1 + ζ)` are unit icosians: the rhombs'
  diagonals are scaled points of the 600-cell.
* **`thin_rhomb_144`**: the thin rhomb's turn is 144°, its short diagonal is `1/φ`, shell 55's pentagram step is `1 + (1 + ζ²)` with squared
  length `1 + 2φ⁻² = 5 − 2φ`, the pentagon step's is `1 + 2φ² = 3 + 2φ`, their product 11, and shell 55 holds `120 · (11 · 13 + 1)` icosians.

**What it teaches.** The 144 of shell 55 is twelve thick-rhomb turns times twelve thin-rhomb turns: each vertex of the icosahedron gives a
plane in which its fifth unit `ζ` turns by 72°, the thick rhomb's angle, and `ζ²` by 144°, the thin rhomb's. The numbers `a + ζ^k` sort the
pieces: at `a = 1` they are the rhombs' diagonals, units of norm `Φ₅(−1) = 1` (lengths `φ` and `1/φ`, scaled unit icosians); at `a = 2` they are
shell 55's steps, of norm `Φ₅(−2) = 11`, and each step is one unit edge plus a diagonal, so its squared length is `1 + 2 d²`. That the
product is 11 is then `φ² · φ⁻² = 1` and `φ² + φ⁻² = 3`, the Lucas number `L₂`. On the tiling's side the same two angles make the count
rule `(2 1; 1 1)` a similarity: the thin rhomb's area `sin 144° = sin 36°` is what makes the areas an eigenvector, so inflation by `φ²` in
area is a stretch by `φ` in length, the step of the golden crystal.

**Triviality check.** The angles, areas and diagonals are the law of cosines at `72°` and `144°`; `step_from_diagonal` and
`eleven_from_diagonals` are algebra. What is particular: the areas are a left eigenvector of the tree's `inflate` (two golden identities at
once), the product of the areas is the pentagon cut's drift, and the rhombs' diagonals built on shell 55's fifth units are `φ^{∓1}` times
unit icosians (`unit_of_norm_one`). Not here: a Penrose tiling as a set of tiles in the plane, its matching rules, or its window.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real
open scoped goldenRatio

/-! ### The two rhombs -/

/-- The fifth turn `ζ = e^{2πi/5}`. The five edge directions of a Penrose rhomb tiling are its powers. -/
def fifthTurn : ℂ := Complex.exp (↑(2 * π / 5) * Complex.I)

theorem fifthTurn_sq : fifthTurn ^ 2 = Complex.exp (↑(4 * π / 5) * Complex.I) := by
  rw [fifthTurn, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem exp_eq_cos_add (θ : ℝ) : Complex.exp (↑θ * Complex.I) = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem arg_turn {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) : Complex.arg (Complex.exp (↑θ * Complex.I)) = θ := by
  rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

/-- **The thin rhomb's angles**: its sides `1` and `ζ²` meet at 144°; at the next corner, between `−1` and `ζ²`, at 36°. -/
theorem thin_angles : Complex.arg (fifthTurn ^ 2) = 4 * π / 5 ∧ Complex.arg (-1 / fifthTurn ^ 2) = π / 5 := by
  have hpi := pi_pos
  have e : -1 / fifthTurn ^ 2 = Complex.exp (↑(π / 5) * Complex.I) := by
    rw [fifthTurn_sq, ← Complex.exp_pi_mul_I, ← Complex.exp_sub]; congr 1; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [fifthTurn_sq, arg_turn (by linarith) (by linarith)]
  · rw [e, arg_turn (by linarith) (by linarith)]

/-- The thick rhomb's angles: `1` and `ζ` meet at 72°, and at the next corner at 108°. -/
theorem thick_angles : Complex.arg fifthTurn = 2 * π / 5 ∧ Complex.arg (-1 / fifthTurn) = 3 * π / 5 := by
  have hpi := pi_pos
  have e : -1 / fifthTurn = Complex.exp (↑(3 * π / 5) * Complex.I) := by
    rw [fifthTurn, ← Complex.exp_pi_mul_I, ← Complex.exp_sub]; congr 1; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [fifthTurn, arg_turn (by linarith) (by linarith)]
  · rw [e, arg_turn (by linarith) (by linarith)]

/-! ### Their areas, and the inflation -/

/-- **The thin rhomb's area** with unit sides: `Im ζ² = sin 144° = sin 36°`. -/
theorem thin_area : (fifthTurn ^ 2).im = Real.sin (π / 5) := by
  rw [fifthTurn_sq, Complex.exp_ofReal_mul_I_im, RH.PentagonFour.sin_144]

/-- The thick rhomb's area: `Im ζ = sin 72°`. -/
theorem thick_area : fifthTurn.im = Real.sin (2 * π / 5) := by
  rw [fifthTurn, Complex.exp_ofReal_mul_I_im]

theorem two_cos_36 : 2 * Real.cos (π / 5) = φ := by
  rw [Real.cos_pi_div_five]; unfold goldenRatio; ring

/-- **The areas are in the golden ratio**: `sin 72° = φ sin 36°`. -/
theorem areas_ratio : Real.sin (2 * π / 5) = φ * Real.sin (π / 5) := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.sin_two_mul, ← two_cos_36]; ring

/-- The areas of the thick and the thin tile. -/
def tileArea : Fin 2 → ℝ := ![Real.sin (2 * π / 5), Real.sin (π / 5)]

/-- **The areas are a left eigenvector of the tiles' inflation**, eigenvalue `φ²`. -/
theorem area_inflates :
    Matrix.vecMul tileArea (RH.PenroseTiles.inflate : Matrix (Fin 2) (Fin 2) ℝ) = φ ^ 2 • tileArea := by
  have h := goldenRatio_sq
  have hr := areas_ratio
  funext i
  fin_cases i <;> simp [tileArea, RH.PenroseTiles.inflate, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hr]
  · linear_combination (-(Real.sin (π / 5))) * h
  · ring

/-- **Inflation is a similarity by `φ`**: a patch of `n 0` thick and `n 1` thin tiles inflates to one of `φ²` times the area. -/
theorem inflated_area (n : Fin 2 → ℝ) :
    dotProduct tileArea ((RH.PenroseTiles.inflate : Matrix (Fin 2) (Fin 2) ℝ).mulVec n) = φ ^ 2 * dotProduct tileArea n := by
  rw [Matrix.dotProduct_mulVec, area_inflates, smul_dotProduct, smul_eq_mul]

/-- The product of the two areas is the length of the pentagon cut's drift, `√5/4`. -/
theorem areas_are_drift : Real.sin (π / 5) * Real.sin (2 * π / 5) = ‖RH.PentagonFour.drift‖ := by
  rw [RH.PentagonFour.shift_length, RH.GoldenDigamma.sin_mul_sin_five]

/-! ### Their diagonals -/

/-- The diagonal along `1 + e^{iθ}`: `|1 + e^{iθ}|² = 2 + 2 cos θ`. -/
theorem diag_normSq (θ : ℝ) : Complex.normSq (1 + Complex.exp (↑θ * Complex.I)) = 2 + 2 * Real.cos θ := by
  rw [Complex.exp_mul_I, Complex.normSq_apply]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- **The thin rhomb's short diagonal is `1/φ`.** -/
theorem thin_short_diagonal : Complex.normSq (1 + fifthTurn ^ 2) = φ⁻¹ ^ 2 := by
  rw [fifthTurn_sq, diag_normSq, RH.PentagonFour.cos_144, inv_phi]
  linear_combination (-1 : ℝ) * goldenRatio_sq

/-- The thick rhomb's long diagonal is `φ`. -/
theorem thick_long_diagonal : Complex.normSq (1 + fifthTurn) = φ ^ 2 := by
  rw [fifthTurn, diag_normSq, cos_72]
  linear_combination (-1 : ℝ) * goldenRatio_sq

theorem diagonals_unit : Complex.normSq (1 + fifthTurn) * Complex.normSq (1 + fifthTurn ^ 2) = 1 := by
  rw [thick_long_diagonal, thin_short_diagonal, ← mul_pow, mul_inv_cancel₀ goldenRatio_ne_zero, one_pow]

/-- `Φ₅(−1) = 1`: for every fifth root of unity `ζ ≠ 1`, `(1 + ζ)(1 + ζ²)(1 + ζ³)(1 + ζ⁴) = 1`. -/
theorem norm_one_add_fifth {ζ : ℂ} (h : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) :
    (1 + ζ) * (1 + ζ ^ 2) * (1 + ζ ^ 3) * (1 + ζ ^ 4) = 1 := by
  linear_combination (ζ + ζ ^ 3 + ζ ^ 6) * h

/-! ### Shell 55's steps are a unit edge and a diagonal -/

/-- `|2 + e^{iθ}|² = 1 + 2 |1 + e^{iθ}|²`. -/
theorem step_from_diagonal (θ : ℝ) :
    Complex.normSq (2 + Complex.exp (↑θ * Complex.I)) = 1 + 2 * Complex.normSq (1 + Complex.exp (↑θ * Complex.I)) := by
  rw [turn_normSq, diag_normSq]; ring

theorem steps_from_diagonals : 3 + 2 * φ = 1 + 2 * φ ^ 2 ∧ 5 - 2 * φ = 1 + 2 * φ⁻¹ ^ 2 := by
  rw [inv_phi]
  constructor
  · linear_combination (-2 : ℝ) * goldenRatio_sq
  · linear_combination (-2 : ℝ) * goldenRatio_sq

/-- `(1 + 2φ²)(1 + 2φ⁻²) = 11`, from `φ² · φ⁻² = 1` and `φ² + φ⁻² = 3`. -/
theorem eleven_from_diagonals : (1 + 2 * φ ^ 2) * (1 + 2 * φ⁻¹ ^ 2) = 11 := by
  rw [inv_phi]
  linear_combination (4 * φ ^ 2 - 4 * φ + 8) * goldenRatio_sq

/-! ### In the icosians -/

open GoldenIcosian RH.SeedShell

theorem one_add_re (u : Quaternion ℝ) : (1 + u).re = 1 + u.re := by rw [Quaternion.re_add]; rfl
theorem one_add_imI (u : Quaternion ℝ) : (1 + u).imI = u.imI := by rw [Quaternion.imI_add]; exact zero_add _
theorem one_add_imJ (u : Quaternion ℝ) : (1 + u).imJ = u.imJ := by rw [Quaternion.imJ_add]; exact zero_add _
theorem one_add_imK (u : Quaternion ℝ) : (1 + u).imK = u.imK := by rw [Quaternion.imK_add]; exact zero_add _

/-- For a unit quaternion, `|1 + u|² = 2 + 2 Re u`. -/
theorem quat_diag_normSq {u : Quaternion ℝ} (hu : Quaternion.normSq u = 1) :
    Quaternion.normSq (1 + u) = 2 + 2 * u.re := by
  rw [Quaternion.normSq_def'] at hu ⊢
  rw [one_add_re, one_add_imI, one_add_imJ, one_add_imK]
  linear_combination hu

/-- The thin rhomb's short diagonal on a fifth unit of shell 55: `|1 + ζ²|² = φ⁻²`. -/
theorem icosian_thin_diagonal {z : Q8} (hz : z ∈ fifths) : Quaternion.normSq (1 + R φ z * R φ z) = φ⁻¹ ^ 2 := by
  obtain ⟨h1, hre⟩ := fifth_is_turn hz
  obtain ⟨h1', hre'⟩ := square_doubles h1 hre
  rw [quat_diag_normSq h1', hre', show 2 * (2 * π / 5) = 4 * π / 5 by ring, RH.PentagonFour.cos_144, inv_phi]
  linear_combination (-1 : ℝ) * goldenRatio_sq

/-- The thick rhomb's long diagonal on a fifth unit: `|1 + ζ|² = φ²`. -/
theorem icosian_thick_diagonal {z : Q8} (hz : z ∈ fifths) : Quaternion.normSq (1 + R φ z) = φ ^ 2 := by
  obtain ⟨h1, hre⟩ := fifth_is_turn hz
  rw [quat_diag_normSq h1, hre, cos_72]
  linear_combination (-1 : ℝ) * goldenRatio_sq

theorem R_one0 : R φ one0 = 1 := by
  ext
  · rw [R_re_vendored]; simp [one0, one, cv]; rfl
  · rw [R_imI_vendored]; simp [one0, zero, cv]; rfl
  · rw [R_imJ_vendored]; simp [one0, zero, cv]; rfl
  · rw [R_imK_vendored]; simp [one0, zero, cv]; rfl

theorem one_mem_ring : (1 : Quaternion ℝ) ∈ RH.Connect.H4Fold.icosianRing := by
  rw [← R_one0]; exact unit_mem (by decide +kernel)

/-- **The thin rhomb's short diagonal is a scaled unit icosian**: `φ (1 + ζ²)` is one of the 120 units. -/
theorem thin_diagonal_is_unit {z : Q8} (hz : z ∈ fifths) : ∃ u ∈ units, R φ u = φ • (1 + R φ z * R φ z) := by
  have hu := (List.mem_filter.1 hz).1
  have hmem : φ • (1 + R φ z * R φ z) ∈ RH.Connect.H4Fold.icosianRing :=
    phi_smul_mem (add_mem one_mem_ring (RH.Connect.H4Fold.icosianRing_mul_mem (unit_mem hu) (unit_mem hu)))
  refine unit_of_norm_one hmem ?_
  rw [Quaternion.normSq_smul, icosian_thin_diagonal hz, ← mul_pow, mul_inv_cancel₀ goldenRatio_ne_zero, one_pow]

/-- The thick rhomb's long diagonal is a scaled unit icosian: `φ⁻¹ (1 + ζ)` is one of the 120 units. -/
theorem thick_diagonal_is_unit {z : Q8} (hz : z ∈ fifths) : ∃ u ∈ units, R φ u = φ⁻¹ • (1 + R φ z) := by
  have hu := (List.mem_filter.1 hz).1
  have hmem : φ⁻¹ • (1 + R φ z) ∈ RH.Connect.H4Fold.icosianRing := phi_inv_smul_mem (add_mem one_mem_ring (unit_mem hu))
  refine unit_of_norm_one hmem ?_
  rw [Quaternion.normSq_smul, icosian_thick_diagonal hz, ← mul_pow, inv_mul_cancel₀ goldenRatio_ne_zero, one_pow]

/-! ### The thin rhomb in the 144 -/

/-- **Penrose's thin rhomb in shell 55's 144.** Its turn is 144° and its short diagonal `1/φ`; for each fifth unit `ζ` of shell 55 the
pentagram step is a unit edge and the thin rhomb's diagonal, `2 + ζ² = 1 + (1 + ζ²)`, of squared length `1 + 2φ⁻² = 5 − 2φ`; the pentagon
step's is `1 + 2φ² = 3 + 2φ`; the product is 11, and shell 55 holds `120 · (11 · 13 + 1)` icosians of squared length 11. -/
theorem thin_rhomb_144 {z : Q8} (hz : z ∈ fifths) :
    Complex.arg (fifthTurn ^ 2) = 4 * π / 5 ∧ Complex.normSq (1 + fifthTurn ^ 2) = φ⁻¹ ^ 2 ∧
    R φ (addInt 2 (z.mulRaw z).half) = 1 + (1 + R φ z * R φ z) ∧
    Quaternion.normSq (R φ (addInt 2 (z.mulRaw z).half)) = 1 + 2 * φ⁻¹ ^ 2 ∧
    Quaternion.normSq (R φ (addInt 2 z)) = 1 + 2 * φ ^ 2 ∧
    (1 + 2 * φ ^ 2) * (1 + 2 * φ⁻¹ ^ 2) = 11 ∧
    {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (11 * 13 + 1) := by
  obtain ⟨hA, -, hB, -, hnA, hnB⟩ := steps_are_turns hz
  refine ⟨thin_angles.1, thin_short_diagonal, ?_, ?_, ?_, eleven_from_diagonals, shell_is_twin_square.1⟩
  · rw [hB, ← add_assoc, one_add_one_eq_two]
  · rw [hnB, step_from_diagonal, ← fifthTurn_sq, thin_short_diagonal]
  · rw [hnA, step_from_diagonal, show Complex.exp (↑(2 * π / 5) * Complex.I) = fifthTurn from rfl, thick_long_diagonal]

end RH.TwinLink
