import Vendor.Whole.Dec26.JitterbugPhase.PrimeTwo
import Vendor.Whole.Dec26.JitterbugPhase.LightRung

/-!
# Space is gauge on `Gr(3, 6)`: the flips of the prime three do nothing to light

Tom, 2026-12-26: "Push and chase", to test the four flips on light's phase.

Matter on light's rung is shapes on the directions of space, and the prime three flips them (`FourFlips.lean`). Light is the phase of the cell on `Gr(3, 6)`. The files before this one set what light keeps against what matter keeps. Do the flips act on light at all?

**They do not.**
* **`frame_proj`**: however the cell is turned in space, its point of `Gr(3, 6)` is the same. The point is the space that the three rows span, and a turn of space only mixes the rows.
* **`flips_miss_light`**: so the four flips do nothing to light's phase. **`light_keeps_all`**: whatever light's wave is, at three it keeps all of itself, at every strength of light. `quarter_misses_light`: nor does the quarter turn of the prime two; what turns the phase back in `two_turns_phase_back` is the change of
  places of the six axes that goes with it.
* **`flip_leaves`**: a flipped cell is no stage of the jitterbug either. At every stage a vertex goes to where no stage has one. The prime two keeps the cell in the jitterbug, the prime three throws it out.

**What the glue sees.**
* `frame_overlap`: two cells against each other, as frames, see the difference of the phases and the turn between them.
* **`glue_misses_matter`**: light's glue, the overlap of the two points of `Gr(3, 6)`, sees the phases only. It is a quarter of the square of the frames' overlap, in which the turn drops out (`glue_is_square`).

**What it teaches.** On `Gr(3, 6)` the way the cell lies in space is gauge: nothing there depends on it. Light is what is left when it is forgotten, and matter is what is forgotten. That is why light is not matter, at every `α`, and why the prime three is a law for matter and not for light.

**What it corrects.** `light_is_not_matter`, `light_clear_iff`, `dimension_brackets`, `light_on_ladder`, `ladder_brackets` and `both_ladders` compare light's loop, a step along the glue, with Ramanujan's bound, a step of flips. The numbers in them are right. As limits on `α` (`113 … 202`, `113 … 188`) they do not stand: the two are
shares of different steps, and on matter's step light keeps `1`.

**Triviality check.** `frame_proj` is that a Grassmannian forgets the basis of its rows, which is its definition; the same is called the `GL(k)` of the amplituhedron. What it adds is that the flips are such changes of basis, so that the whole of `HurwitzWalk` at three is invisible to light on this rung.

What is not here: a glue that sees both, by `frame_overlap`, in which light and matter would share one strength.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Matrix RH.GrassmannCluster RH.Jitterbug

/-! ## A turn of space does not move the point of `Gr(3, 6)` -/

/-- The cell at the angle `θ`, turned in space by `R`: a frame. -/
def frame (R : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 6) ℝ := R * turn θ

/-- **However the cell is turned in space, its point of `Gr(3, 6)` is the same.** -/
theorem frame_proj {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (θ : ℝ) : (1 / 2 : ℝ) • ((frame R θ)ᵀ * frame R θ) = proj θ := by
  rw [frame, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul, proj]

/-- The flip about the diagonal `l`, as a matrix. -/
def flipM (l : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => 2 / 3 * diagZ l i * diagZ l j - if i = j then 1 else 0

theorem flipM_eq (l : Fin 4) (v : V3) : flipM l *ᵥ v = flip l v := by
  funext i; fin_cases l <;> fin_cases i <;> simp [flipM, flip, diagZ, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem flipM_orth (l : Fin 4) : (flipM l)ᵀ * flipM l = 1 := by
  ext i j; fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [flipM, diagZ, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- **The four flips of the prime three do nothing to light's phase.** -/
theorem flips_miss_light (l : Fin 4) (θ : ℝ) : (1 / 2 : ℝ) • ((frame (flipM l) θ)ᵀ * frame (flipM l) θ) = proj θ := frame_proj (flipM_orth l) θ

/-- **So whatever light's wave is, at three it keeps all of itself**: a function of the point of `Gr(3, 6)` is its own mean over the four flips, at every strength of light. -/
theorem light_keeps_all (F : Matrix (Fin 6) (Fin 6) ℝ → ℝ) (θ : ℝ) : (∑ l, F ((1 / 2 : ℝ) • ((frame (flipM l) θ)ᵀ * frame (flipM l) θ))) / 4 = 1 * F (proj θ) := by
  simp only [flips_miss_light, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- The quarter turn alone does nothing to it either. What takes `θ` to `π/2 − θ` (`two_turns_phase_back`) is the change of places of the six axes that goes with it. -/
theorem quarter_misses_light (θ : ℝ) : (1 / 2 : ℝ) • ((frame quarterM θ)ᵀ * frame quarterM θ) = proj θ :=
  frame_proj (by ext i j; fin_cases i <;> fin_cases j <;> simp [quarterM, Matrix.mul_apply, Fin.sum_univ_succ]) θ

/-! ## Nor is a flipped cell another stage of the jitterbug -/

/-- Every point of a stage has a coordinate that is nothing. -/
theorem stage_has_zero {s : ℝ} {v : V3} (h : v ∈ P s) : v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0 := by
  rw [mem_P] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **A flip takes the cell out of the jitterbug**: at every stage it has a vertex that goes to no stage. The prime two keeps the cell in it (`two_is_mirror`). -/
theorem flip_leaves (t : ℝ) : ∃ v ∈ P t, ∀ s, flip 0 v ∉ P s := by
  have key : ∀ u : ℝ, u ≠ -1 → u ≠ 1 / 2 → u ≠ 2 → ∀ s, flip 0 ![0, 1, u] ∉ P s := fun u h1 h2 h3 s hs => by
    rcases stage_has_zero hs with h | h | h <;> simp [flip, diagZ] at h
    · exact h1 (by linarith)
    · exact h2 (by linarith)
    · exact h3 (by linarith)
  by_cases h : t ≠ -1 ∧ t ≠ 1 / 2 ∧ t ≠ 2
  · exact ⟨![0, 1, t], by rw [mem_P]; simp, key t h.1 h.2.1 h.2.2⟩
  · refine ⟨![0, 1, -t], by rw [mem_P]; simp, key (-t) ?_ ?_ ?_⟩ <;> intro h' <;> apply h <;> refine ⟨?_, ?_, ?_⟩ <;> intro h'' <;> linarith

/-! ## What the glue sees -/

/-- **Two frames against each other** see both: the difference of the phases and the turn between them. -/
theorem frame_overlap (R R' : Matrix (Fin 3) (Fin 3) ℝ) (θ η : ℝ) : frame R θ * (frame R' η)ᵀ = (2 * Real.cos (θ - η)) • (R * R'ᵀ) := by
  rw [frame, frame, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (turn θ), turn_turn]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

/-- **The glue of light sees the phases only**: the overlap of two cells is the same however each is turned in space. So no shape is handed on by it. -/
theorem glue_misses_matter {R R' : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (hR' : R'ᵀ * R' = 1) (θ η : ℝ) :
    (((1 / 2 : ℝ) • ((frame R θ)ᵀ * frame R θ)) * ((1 / 2 : ℝ) • ((frame R' η)ᵀ * frame R' η))).trace = 3 / 2 + 3 / 2 * Real.cos (2 * θ - 2 * η) := by
  rw [frame_proj hR, frame_proj hR', overlap]

/-- It is a quarter of the square of the frames' own overlap, in which the turn drops out. -/
theorem glue_is_square {R R' : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * Rᵀ = 1) (hR' : R'ᵀ * R' = 1) (θ η : ℝ) :
    ((frame R θ * (frame R' η)ᵀ) * (frame R θ * (frame R' η)ᵀ)ᵀ).trace = 4 * (3 / 2 + 3 / 2 * Real.cos (2 * θ - 2 * η)) := by
  rw [frame_overlap, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc R'ᵀ, hR', Matrix.one_mul, hR, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul, show 2 * θ - 2 * η = 2 * (θ - η) by ring, Real.cos_two_mul]
  push_cast; ring

end RH.JitterbugPhase
