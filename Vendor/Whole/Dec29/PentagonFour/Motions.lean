import Theorems.Thm_RH_GoldenDigamma_sin_mul_sin_five
import Theorems.Thm_RH_GoldenDigamma_cos_two_pi_div_five_phi
import Vendor.Nov03.GoldenDigamma
import Vendor.Whole.Dec29.PentagonFour.Obstruction

/-!
# Turn 144°, reflect: what the two motions of the cut close to

Tom, 2026-12-29: "what if 144 is just the rotation of the pentagon 144deg", "rotate or reflection 144 degrees", "its the same turn
reflect turn reflect", "prove it in lean and wire it".

**What the tree had**, used here by name: the golden cosine and the product of the two pentagon sines
(`RH.GoldenDigamma.cos_four_pi_div_five_phi_vendored`, `sin_mul_sin_five`: `sin 36° · sin 72° = √5/4`), and the motions of dtq1997's cut
(`Pentagon.turnIsometry`, `turnCenter`, `reflectIsometry`, `returnTurnIsometry_eq_conj`), in this folder.

Write `turnAbout c θ` for the turn by `θ` about `c`, and `reflectIsometry` for the mirror through the centre and a vertex.

* **`turn_reflect_twice`**: turn about `c`, reflect, turn about `c`, reflect: a pure shift, by `2 sin θ · c₁` along the mirror and
  `2 (cos θ − 1) · c₁` across it, `c₁` the height of the pivot over the mirror.
* **`closes_iff`**: for a turn that is not a whole number of turns the four moves close exactly when the pivot is on the mirror.
* **`turn_eq`**: the cut's motion is `turnAbout turnCenter (4π/5)`. **`pivot_place`**: its pivot is at the distance `1/(4φ)` from the centre,
  on the line to the next vertex (`pivot_on_ray`).
* **`shift_length`**: there the four moves are a shift of length `√5/4`, by the tree's product of sines. **`never_closes`**: repeated `n`
  times they are `n` shifts, and come back only for `n = 0`.
* **`loop_closes`**: with the second turn about the mirrored pivot they do close: that is the round trip through the four parts.
* `turn_trace`: `2 cos 144° = −φ`.

**What it teaches.** The same two moves close about a pivot on the mirror and drift about a pivot off it, and the drift is `√5/4`. A finite group
closes after ten places and cannot cut the pentagon in four (`four_needs_another_motion`); the drift is what gets past that count. It is no
matter that the pivot leaves the centre; it has to leave the mirror.

**Triviality check.** `turn_reflect_twice` is a line of matrix algebra, true for every angle and pivot. What is particular to the pentagon is the
pivot, and that the drift is the product `sin 36° · sin 72°`, which the tree had from the digamma values at fifths.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PentagonFour

open Set Pentagon Real
open scoped goldenRatio

/-- The turn by `θ` about `c`, in coordinates. -/
def turnAbout (c : Plane) (θ : ℝ) (p : Plane) : Plane :=
  !₂[c 0 + cos θ * (p 0 - c 0) - sin θ * (p 1 - c 1), c 1 + sin θ * (p 0 - c 0) + cos θ * (p 1 - c 1)]

/-- The cut's motion: a turn by 144° about `turnCenter`. -/
theorem turn_eq (p : Plane) : turnIsometry p = turnAbout turnCenter (4 * π / 5) p := turnIsometry_coords p

/-- **Turn, reflect, turn, reflect is a shift**, for every angle and every pivot. -/
theorem turn_reflect_twice (c : Plane) (θ : ℝ) (p : Plane) :
    reflectIsometry (turnAbout c θ (reflectIsometry (turnAbout c θ p))) = p + !₂[2 * sin θ * c 1, 2 * (cos θ - 1) * c 1] := by
  have h := cos_sq_add_sin_sq θ
  apply Plane.ext
  · simp only [reflectIsometry_apply_zero, reflectIsometry_apply_one, turnAbout, plane_vec_zero, plane_vec_one, vec2_zero, vec2_one,
      plane_add_apply]
    linear_combination (p 0 - c 0) * h
  · simp only [reflectIsometry_apply_zero, reflectIsometry_apply_one, turnAbout, plane_vec_zero, plane_vec_one, vec2_zero, vec2_one,
      plane_add_apply]
    linear_combination (p 1 - c 1) * h

/-- The square of the shift's length: `8 (1 − cos θ) c₁²`. -/
theorem shift_norm_sq (c : Plane) (θ : ℝ) :
    ‖(!₂[2 * sin θ * c 1, 2 * (cos θ - 1) * c 1] : Plane)‖ ^ 2 = 8 * (1 - cos θ) * c 1 ^ 2 := by
  rw [plane_norm_sq, plane_vec_zero, plane_vec_one]
  linear_combination 4 * c 1 ^ 2 * cos_sq_add_sin_sq θ

/-- **The four moves close exactly when the pivot is on the mirror** (for a turn that turns). -/
theorem closes_iff (c : Plane) {θ : ℝ} (hθ : cos θ ≠ 1) :
    (∀ p, reflectIsometry (turnAbout c θ (reflectIsometry (turnAbout c θ p))) = p) ↔ c 1 = 0 := by
  constructor
  · intro h
    have h0 := h 0
    rw [turn_reflect_twice, zero_add] at h0
    have := shift_norm_sq c θ
    rw [h0, norm_zero] at this
    have h1 : 8 * (1 - cos θ) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.2 (Ne.symm hθ))
    have h2 : 8 * (1 - cos θ) * c 1 ^ 2 = 0 := by rw [← this]; norm_num
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 h2).resolve_left h1)
  · intro h p
    rw [turn_reflect_twice, h]
    apply Plane.ext <;> simp

/-! ### The pivot of the cut -/

theorem cos_144 : cos (4 * π / 5) = -(φ / 2) := RH.GoldenDigamma.cos_four_pi_div_five_phi_vendored

/-- `2 cos 144° = −φ`. -/
theorem turn_trace : 2 * cos (4 * π / 5) = -φ := by rw [cos_144]; ring

theorem sin_144 : sin (4 * π / 5) = sin (π / 5) := by
  rw [show 4 * π / 5 = π - π / 5 by ring, sin_pi_sub]

theorem golden_step {x : ℝ} (hx : 0 < x) (h : x ^ 2 = x + 1) : (1 + -(x / 2)) / 4 = 1 / (4 * x) * (x⁻¹ / 2) := by
  have h3 : x ^ 2 * (2 - x) = 1 := by linear_combination (1 - x) * h
  have hx0 := hx.ne'
  have e : 1 / (4 * x) * (x⁻¹ / 2) = 1 / x ^ 2 / 8 := by field_simp; norm_num
  rw [e, eq_div_iff (by norm_num), eq_div_iff (by positivity)]
  linear_combination h3

/-- The pivot is on the line from the centre to the next vertex. -/
theorem pivot_on_ray : turnCenter = (1 / (4 * φ)) • pentagonVertex 1 := by
  have hc : cos (2 * π / 5) = φ⁻¹ / 2 := RH.GoldenDigamma.cos_two_pi_div_five_phi
  apply Plane.ext
  · simp only [turnCenter, pentagonVertex, plane_vec_zero, vec2_zero, plane_smul_apply, Fin.val_one, Nat.cast_one, mul_one]
    rw [cos_144, hc]
    exact golden_step goldenRatio_pos goldenRatio_sq
  · simp only [turnCenter, pentagonVertex, plane_vec_one, vec2_one, plane_smul_apply, Fin.val_one, Nat.cast_one, mul_one]
    rw [show 4 * π / 5 = 2 * (2 * π / 5) by ring, sin_two_mul, hc, one_div, mul_inv]
    ring

/-- **The pivot is `1/(4φ)` from the centre.** -/
theorem pivot_place : ‖turnCenter‖ = 1 / (4 * φ) := by
  have h : ‖pentagonVertex 1‖ = 1 := by rw [← dist_zero_right]; exact dist_pentagonVertex_zero 1
  have hφ := goldenRatio_pos
  rw [pivot_on_ray, norm_smul, h, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The pivot is off the mirror. -/
theorem pivot_off_mirror : turnCenter 1 ≠ 0 := by
  simp only [turnCenter, plane_vec_one]
  rw [sin_144]
  exact (div_pos sin_pi_div_five_pos (by norm_num)).ne'

/-- The shift of the cut's four moves. -/
def drift : Plane := !₂[2 * sin (4 * π / 5) * turnCenter 1, 2 * (cos (4 * π / 5) - 1) * turnCenter 1]

/-- **The cut's four moves are a shift.** -/
theorem cut_drifts (p : Plane) : reflectIsometry (turnIsometry (reflectIsometry (turnIsometry p))) = p + drift := by
  rw [turn_eq, turn_eq, turn_reflect_twice]; rfl

/-- **Its length is `√5/4`**: the product of the pentagon's two sines. -/
theorem shift_length : ‖drift‖ = √5 / 4 := by
  have h1 : 1 - cos (4 * π / 5) = 2 * sin (2 * π / 5) ^ 2 := by
    rw [show 4 * π / 5 = 2 * (2 * π / 5) by ring, cos_two_mul']
    linear_combination -cos_sq_add_sin_sq (2 * π / 5)
  have h2 : ‖drift‖ ^ 2 = (sin (π / 5) * sin (2 * π / 5)) ^ 2 := by
    rw [drift, shift_norm_sq, h1]
    simp only [turnCenter, plane_vec_one, sin_144]
    ring
  rw [← RH.GoldenDigamma.sin_mul_sin_five]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_pos sin_pi_div_five_pos sin_two_pi_div_five_pos).le).1 h2

/-- **It never closes**: `n` rounds are `n` shifts, and only no round at all brings a point back. -/
theorem never_closes (n : ℕ) (p : Plane) :
    (fun q => reflectIsometry (turnIsometry (reflectIsometry (turnIsometry q))))^[n] p = p ↔ n = 0 := by
  have h : ∀ m : ℕ, (fun q => reflectIsometry (turnIsometry (reflectIsometry (turnIsometry q))))^[m] p = p + (m : ℝ) • drift := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, cut_drifts]; push_cast; rw [add_smul, one_smul, add_assoc]
  rw [h n, add_eq_left, smul_eq_zero]
  have hd : drift ≠ 0 := by
    rw [← norm_pos_iff, shift_length]; positivity
  simp [hd]

/-- **The round trip through the four parts closes**: turn about the pivot, reflect, turn about the mirrored pivot, reflect. -/
theorem loop_closes (p : Plane) : reflectIsometry (returnTurnIsometry (reflectIsometry (turnIsometry p))) = p := by
  rw [returnTurnIsometry_eq_conj]
  simp only [IsometryEquiv.trans_apply, reflectIsometry_involutive, IsometryEquiv.symm_apply_apply]

end RH.PentagonFour

end
