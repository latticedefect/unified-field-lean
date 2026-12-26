import Vendor.Whole.Dec14.Jitterbug.Jitterbug

/-!
# The jitterbug is a phase: one uniform turn on the Grassmannian `Gr(3, 6)`

Tom, 2026-12-26: "I thought alpha was the shear effect on the graassmmian jittberbugging is the resosnece of the lattice"; "trust me".

The jitterbug's cell `P(t)` (`RH.Jitterbug`) is twelve points, six axes and their opposites (`mem_P_iff`). Six axes in three dimensions are a `3 × 6` matrix (`cell`), and its row space is a three-dimensional space in six: a point of `Gr(3, 6)`.

* **`turn_phase`**: with `t = tan θ` the jitterbug is `θ ↦ (octahedron) · e^{θJ}`, `J² = −1` (`J_sq`): multiplying by a phase, at a uniform rate. The six dimensions are three complex ones, and the jitterbug is the phase that turns them all together.
* `turn_turn`: the three angles between two stages are all equal, the difference of their `θ`.
* **`all_shear`**: the rate of the motion is perpendicular to the cell's own three dimensions. All of it slides the cell against the other three dimensions; none of it stretches the cell inside its own.
* **`one_frequency`**: measured from its middle the cell's projector is a cosine and a sine of `2θ`: one frequency and nothing else.
* **`perp_iff`**, **`golden_perp`**: two stages are perpendicular exactly when `s = −1/t`. The icosahedron at `φ` and the one at its Galois partner `−1/φ` are perpendicular, and a quarter turn on the cell is the rest of the six dimensions (`quarter_and_half`).
* `five_stages`: octahedron, icosahedron at `1/φ`, cuboctahedron, icosahedron at `φ`, octahedron: up and back. `golden_window`: between the two icosahedra it turns by `arctan ½`.

**What it teaches.** Both halves of the sentence are right about the Grassmannian. The jitterbug is a shear there, and only a shear. It is an oscillation with one frequency. And what oscillates is a phase, as in light. The two golden cells
that the crystal and its Galois mirror use, the space we see and the space across it, are one cell a quarter turn apart.

**Triviality check.** `P(t)` is the tree's jitterbug, not a new one, and `J` is made from its two ends (`J`, from `A` and `B`). The turn of six dimensions that joins an octahedron's symmetry to an icosahedron's through the tetrahedron's is known as
the Schur rotation (Kramer; Zappa, Dykeman, Geraets and Twarock, arXiv:1512.02101, where it is shown to be a strain of the lattice); that Fuller's jitterbug is that turn was not found written down.

What is not here: that this phase is the phase of light; and `α`. The turn has an angle and a frequency but no strength (`Dec26/ScratchAlpha/OneCoupling.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Matrix Real RH.Jitterbug
open scoped goldenRatio

/-! ## The cell as a point of `Gr(3, 6)` -/

/-- The octahedron's six axes, each vertex counted twice. -/
def A : Matrix (Fin 3) (Fin 6) ℝ := !![0, 0, 0, 0, 1, 1; 1, 1, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0]
/-- What the jitterbug adds. -/
def B : Matrix (Fin 3) (Fin 6) ℝ := !![0, 0, 1, -1, 0, 0; 0, 0, 0, 0, 1, -1; 1, -1, 0, 0, 0, 0]

/-- The six axes of the jitterbug's cell `P(t)`, as the columns of a `3 × 6` matrix: its row space is a point of `Gr(3, 6)`. -/
def cell (t : ℝ) : Matrix (Fin 3) (Fin 6) ℝ := A + t • B

/-- The twelve points of the jitterbug are the six columns and their opposites. -/
theorem mem_P_iff (t : ℝ) (v : V3) : v ∈ P t ↔ ∃ j, v = (cell t).col j ∨ v = -(cell t).col j := by
  have h : ∀ j, (cell t).col j = ![![0, 1, t], ![0, 1, -t], ![t, 0, 1], ![-t, 0, 1], ![1, t, 0], ![1, -t, 0]] j := fun j => by
    funext i; fin_cases i <;> fin_cases j <;> simp [cell, A, B, Matrix.col]
  simp only [h, P, List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_succ]
  simp
  tauto

theorem AA : A * Aᵀ = (2 : ℝ) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
theorem BB : B * Bᵀ = (2 : ℝ) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
theorem AB : A * Bᵀ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_succ]
theorem BA : B * Aᵀ = 0 := by simpa using congrArg Matrix.transpose AB
/-- The octahedron's space and what the jitterbug adds fill the six dimensions. -/
theorem full : Aᵀ * A + Bᵀ * B = (2 : ℝ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- Any two mixtures of the two against each other. -/
theorem mix (x y x' y' : ℝ) : (x • A + y • B) * (x' • A + y' • B)ᵀ = (2 * (x * x' + y * y')) • 1 := by
  rw [transpose_add, transpose_smul, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, AA, AB, BA, BB, smul_zero, add_zero, zero_add]
  module

/-- Two stages `t`, `s` of the jitterbug against each other. -/
theorem cell_cell (t s : ℝ) : cell t * (cell s)ᵀ = (2 * (1 + t * s)) • 1 := by
  have h := mix 1 t 1 s
  rwa [one_smul, one_mul] at h

/-- **Two stages are perpendicular in the six dimensions exactly when `s = −1/t`**, the crossover. -/
theorem perp_iff (t s : ℝ) : cell t * (cell s)ᵀ = 0 ↔ t * s = -1 := by
  rw [cell_cell, smul_eq_zero, or_iff_left one_ne_zero]
  constructor <;> intro h <;> linarith

/-- **The two golden cells**: the icosahedron at `φ` and the one at its Galois partner `ψ = −1/φ` are perpendicular in the six dimensions. -/
theorem golden_perp : cell φ * (cell ψ)ᵀ = 0 := (perp_iff _ _).2 goldenRatio_mul_goldenConj

/-! ## The turn -/

/-- The cell at the angle `θ`, all axes at one length. -/
def turn (θ : ℝ) : Matrix (Fin 3) (Fin 6) ℝ := cos θ • A + sin θ • B

/-- The stage `t` is the angle `θ` with `tan θ = t`. -/
theorem cell_eq_turn {θ : ℝ} (h : cos θ ≠ 0) : cell (tan θ) = (cos θ)⁻¹ • turn θ := by
  rw [cell, turn, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h, one_smul, tan_eq_sin_div_cos, div_eq_inv_mul]

/-- **All three angles between two stages are the same**, the difference of the two `θ`. -/
theorem turn_turn (θ η : ℝ) : turn θ * (turn η)ᵀ = (2 * cos (θ - η)) • 1 := by
  rw [turn, turn, mix, cos_sub]

/-- A square root of minus one on the six dimensions. -/
def J : Matrix (Fin 6) (Fin 6) ℝ := (1 / 2 : ℝ) • (Aᵀ * B - Bᵀ * A)

theorem A_J : A * J = B := by
  rw [J, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, AA, AB, Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul]; module
theorem B_J : B * J = -A := by
  rw [J, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, BB, BA, Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul]; module
theorem J_transpose : Jᵀ = -J := by
  rw [J, transpose_smul, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, ← smul_neg, neg_sub]
theorem J_sq : J * J = -1 := by
  have h : J * J = (1 / 2 : ℝ) • (Aᵀ * (B * J) - Bᵀ * (A * J)) := by
    conv_lhs => enter [1]; rw [J]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h, A_J, B_J, Matrix.mul_neg, ← neg_add', full]; module

/-- The phase `e^{θJ} = cos θ + sin θ J`. -/
def phase (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := cos θ • 1 + sin θ • J

theorem phase_zero : phase 0 = 1 := by rw [phase, cos_zero, sin_zero, one_smul, zero_smul, add_zero]
theorem phase_add (θ η : ℝ) : phase θ * phase η = phase (θ + η) := by
  rw [phase, phase, phase, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, J_sq, cos_add, sin_add]
  module
theorem phase_unit (θ : ℝ) : (phase θ)ᵀ * phase θ = 1 := by
  have h : (phase θ)ᵀ = phase (-θ) := by rw [phase, phase, transpose_add, transpose_smul, transpose_smul, transpose_one, J_transpose, cos_neg, sin_neg]; module
  rw [h, phase_add, neg_add_cancel, phase_zero]

/-- **The jitterbug is a phase**: going on by the angle `η` is multiplying by `e^{ηJ}`, from every stage. -/
theorem turn_phase (θ η : ℝ) : turn (θ + η) = turn θ * phase η := by
  rw [turn, turn, phase, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, A_J, B_J, cos_add, sin_add]
  module

/-- **The motion is all shear**: its rate is the stage a quarter turn on, which is perpendicular to the cell. Nothing of it is a stretch inside the cell's three dimensions. -/
theorem all_shear (θ : ℝ) : (∀ i j, HasDerivAt (fun x => turn x i j) (turn (θ + π / 2) i j) θ) ∧ turn (θ + π / 2) * (turn θ)ᵀ = 0 ∧
    turn (θ + π / 2) * (turn (θ + π / 2))ᵀ = (2 : ℝ) • 1 := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_cos θ).mul_const (A i j)).add ((hasDerivAt_sin θ).mul_const (B i j))
    refine h.congr_deriv ?_
    simp [turn, cos_add_pi_div_two, sin_add_pi_div_two]
  · rw [turn_turn, add_sub_cancel_left, cos_pi_div_two, mul_zero, zero_smul]
  · rw [turn_turn, sub_self, cos_zero, mul_one]

/-! ## One frequency -/

/-- The projector onto the cell's three dimensions in the six. -/
def proj (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := (1 / 2 : ℝ) • ((turn θ)ᵀ * turn θ)

theorem proj_sq (θ : ℝ) : proj θ * proj θ = proj θ := by
  have h : proj θ * proj θ = (1 / 4 : ℝ) • ((turn θ)ᵀ * (turn θ * (turn θ)ᵀ) * turn θ) := by
    rw [proj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · norm_num
    · simp only [Matrix.mul_assoc]
  rw [h, turn_turn, sub_self, cos_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, proj]
  module

theorem proj_eq (θ : ℝ) : proj θ = (1 / 2 : ℝ) • 1 + cos (2 * θ) • ((1 / 4 : ℝ) • (Aᵀ * A - Bᵀ * B)) + sin (2 * θ) • ((1 / 4 : ℝ) • (Aᵀ * B + Bᵀ * A)) := by
  have hc : cos (2 * θ) = 2 * cos θ ^ 2 - 1 := cos_two_mul θ
  have hs : sin (2 * θ) = 2 * sin θ * cos θ := sin_two_mul θ
  have h1 : sin θ ^ 2 = 1 - cos θ ^ 2 := by have := sin_sq_add_cos_sq θ; linarith
  have h2 : (1 : Matrix (Fin 6) (Fin 6) ℝ) = (1 / 2 : ℝ) • (Aᵀ * A + Bᵀ * B) := by rw [full]; module
  have h3 : proj θ = (cos θ ^ 2 / 2) • (Aᵀ * A) + (sin θ ^ 2 / 2) • (Bᵀ * B) + (sin θ * cos θ / 2) • (Aᵀ * B + Bᵀ * A) := by
    rw [proj, turn, transpose_add, transpose_smul, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    module
  rw [h3, h2, hc, hs, h1]
  module

/-- **The jitterbug swings at one frequency**: measured from the middle, `½`, the cell's projector is a cosine and a sine of `2θ` and nothing else. -/
theorem one_frequency (θ : ℝ) : proj θ - (1 / 2 : ℝ) • 1 = cos (2 * θ) • (proj 0 - (1 / 2 : ℝ) • 1) + sin (2 * θ) • (proj (π / 4) - (1 / 2 : ℝ) • 1) := by
  rw [proj_eq θ, proj_eq 0, proj_eq (π / 4), show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two, sin_pi_div_two, mul_zero, cos_zero, sin_zero]
  module

/-- **A quarter turn on, the cell is the rest of the six dimensions**, and after a half turn it is back. -/
theorem quarter_and_half (θ : ℝ) : proj θ + proj (θ + π / 2) = 1 ∧ proj (θ + π) = proj θ := by
  constructor
  · rw [proj_eq θ, proj_eq (θ + π / 2), show 2 * (θ + π / 2) = 2 * θ + π by ring, cos_add_pi, sin_add_pi]; module
  · rw [proj_eq θ, proj_eq (θ + π), show 2 * (θ + π) = 2 * θ + 2 * π by ring, cos_add_two_pi, sin_add_two_pi]

/-! ## The five stages -/

/-- **Up and back**: the octahedron at `0`, the icosahedron at `1/φ`, the cuboctahedron at the middle, the icosahedron at `φ`, the octahedron at a quarter turn; the way back is the way up in the mirror. -/
theorem five_stages : arctan 0 = 0 ∧ arctan φ⁻¹ = π / 2 - arctan φ ∧ arctan 1 = π / 4 ∧ 0 < arctan φ⁻¹ ∧ arctan φ⁻¹ < π / 4 ∧ π / 4 < arctan φ ∧ arctan φ < π / 2 := by
  have h1 : arctan φ⁻¹ < arctan 1 := arctan_strictMono (inv_lt_one_of_one_lt₀ one_lt_goldenRatio)
  have h2 : arctan 1 < arctan φ := arctan_strictMono one_lt_goldenRatio
  rw [arctan_one] at h1 h2
  exact ⟨arctan_zero, arctan_inv_of_pos goldenRatio_pos, arctan_one, by rw [← arctan_zero]; exact arctan_strictMono (inv_pos.2 goldenRatio_pos), h1, h2, arctan_lt_pi_div_two _⟩

/-- **The golden window**: between the two icosahedra the jitterbug turns by `arctan ½`. -/
theorem golden_window : arctan φ - arctan φ⁻¹ = arctan (1 / 2) := by
  have h1 : φ * (-φ⁻¹) < 1 := by rw [mul_neg, mul_inv_cancel₀ goldenRatio_ne_zero]; norm_num
  have h2 := arctan_add h1
  rw [arctan_neg, ← sub_eq_add_neg, mul_neg, mul_inv_cancel₀ goldenRatio_ne_zero, inv_goldenRatio, neg_neg] at h2
  rw [inv_goldenRatio, h2, goldenRatio_add_goldenConj]
  norm_num

end RH.JitterbugPhase
