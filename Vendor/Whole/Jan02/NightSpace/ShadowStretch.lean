import Vendor.Whole.Dec25.AbcStacking.ColourStack
import Vendor.Whole.Jan02.NightLight.HorizonLatitudes

/-!
# The golden shadow is a stretch of space along the one axis [111]

**In plain words.** Chapter 4 folds the eight dimensions of `E₈` to four by a golden matrix. Put space in the first three of the eight coordinates and look at what the fold does to it. It does one thing: along the axis `(1,1,1)` it stretches by `φ²`, and across that axis by `√2`, the same in all directions. The twelve contacts of the crystal fall on two shells, six on each, because six of them have no height along the axis.

* `fold t`: the chapter's 4 by 8 matrix (§4.5.2b), at `t = φ` the shadow and at `t = ψ` the space across it. **`frame`**, **`frame_across`**: its rows are orthogonal and of one length, and the two spaces are at right angles.
* **`shadow_length`**: on space `|R v|² = 2|v|² + φ (v₁ + v₂ + v₃)²`. **`stretch`**, **`golden_stretch`**: that is `φ⁴` times the square along `(1,1,1)` and `2` times the square across it; for the other space `ψ⁴` and `2`.
* **`crystal_shadow`**: for a place `x` of the crystal `|R x|² = 2|x|² + 4φ (height x)²`, with `RH.ColourStack.height`, the number of the layer. **`contact_shell`**, **`six_and_six`**: so the six contacts that stay in the layer are on the shell `4` and the six that leave it on the shell `4φ²`.
* **`shadow_latitude`**: for a vector of whole numbers it is `|v|² (2 + 3φ cos²θ)`, with `θ` the angle to the axis, the latitude of `RH.NightLight.HorizonLatitudes`.
* **`shape`**: the chapter's family `(±1, ±t, 0)` and its turns has the two values `(2 + φ)(1 + t²) ± 2φt`. **`ratio_iff`**: their ratio is `φ²`, the ratio of the shells, only for `t = 1`. **`only_cuboctahedron`**: so for `t ≥ 0` no other member of the family has vertices on both shells, whatever its size.

**Correction of the chapter (§4.3.3c and its table).** The octahedron's `2 + φ` is right. For the icosahedron two things are wrong.
1. The values. It gives `7 + 8φ` and `11 + 16φ`. Those belong to `t = φ²`, which is not a regular icosahedron (`chapter_numbers`). At `t = φ` they are `3φ²` and `7φ²`, about 7.85 and 18.33 (**`icosahedron`**).
2. The place. It says the icosahedron lies as a whole beyond the outer shell, and that rolling off the saddle "sends all 12 into one sector". But `4 < 3φ² < 4φ² < 7φ²` (**`icosahedron_place`**): six vertices lie between the shells and six beyond the outer one.

The place depends on the size, and at no natural size are all twelve beyond: with the cuboctahedron's radius all twelve lie between the shells (`icosahedron_same_radius`, about 4.34 and 10.13), with its edge six lie just inside the inner shell and six between (`icosahedron_same_edge`, about 3.93 and 9.16). What stands is that the cuboctahedron alone is on both shells, and that holds at every size. The check of 25 September 2026 in the thesis folder had found the slip in the values.

**What it teaches.** The fold has one preferred axis in space, the axis of the layers. The sign pattern that decides the shell in the chapter is the height.

**What it is not.** `RH.ColourStack` reads this axis as time (`time_period`, `time_crystal_colour`, and `interval` with a speed of light put in); nothing here uses or supports that. That the chapter's matrix is the tree's fold of `RH.ThesisCh4.FoldShells`, which has other coordinates, is not proved here. Which three of the eight coordinates are space is the chapter's choice.

**Triviality check.** It is one Gram matrix, 3 by 3: `2 + φ` on the diagonal and `φ` off it. New is that it was read.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.ShadowStretch

open Matrix Finset RH.ColourStack

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

/-- **The chapter's matrix**, with `t` for `φ` and `t − 1` for `1/φ`. -/
def fold (t : ℝ) : Matrix (Fin 4) (Fin 8) ℝ :=
  !![1, t, 0, -1, t, 0, 0, 0; t, 0, 1, t, 0, -1, 0, 0; 0, 1, t, 0, -1, t, 0, 0; 0, 0, 0, 0, 0, 0, t ^ 2, t - 1]

/-- Space as the first three of the eight coordinates. -/
def inSpace (v : Fin 3 → ℝ) : Fin 8 → ℝ := ![v 0, v 1, v 2, 0, 0, 0, 0, 0]

/-- The square of the length of the shadow. -/
def shadow (t : ℝ) (v : Fin 3 → ℝ) : ℝ := ∑ r, (fold t *ᵥ inSpace v) r ^ 2

/-- The square of the length. -/
def lenSq (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- The square of the part along `(1,1,1)`. -/
def alongSq (v : Fin 3 → ℝ) : ℝ := (v 0 + v 1 + v 2) ^ 2 / 3

/-- The square of the part across it. -/
def acrossSq (v : Fin 3 → ℝ) : ℝ := ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2) / 3

theorem parts (v : Fin 3 → ℝ) : lenSq v = alongSq v + acrossSq v := by simp only [lenSq, alongSq, acrossSq]; ring

variable {t : ℝ}

/-- **The rows are orthogonal and of one length.** -/
theorem frame (ht : t ^ 2 = t + 1) : fold t * (fold t)ᵀ = (2 * t + 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have h4 : t ^ 4 = 3 * t + 2 := by linear_combination (t ^ 2 + t + 2) * ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fold, Matrix.mul_apply, Fin.sum_univ_eight]
  · linear_combination 2 * ht
  · linear_combination 2 * ht
  · linear_combination 2 * ht
  · linear_combination h4 + ht

/-- **The shadow and the space across it are at right angles.** -/
theorem frame_across (ht : t ^ 2 = t + 1) : fold t * (fold (1 - t))ᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fold, Matrix.mul_apply, Fin.sum_univ_eight]
  · linear_combination -2 * ht
  · linear_combination -2 * ht
  · linear_combination -2 * ht
  · linear_combination (t ^ 2 - t) * ht

/-- The other golden number is `1 − φ`. -/
theorem conj_eq : ψ = 1 - φ := by linarith [Real.goldenRatio_add_goldenConj]

/-- **The shadow of space.** -/
theorem shadow_length (ht : t ^ 2 = t + 1) (v : Fin 3 → ℝ) : shadow t v = 2 * lenSq v + t * (v 0 + v 1 + v 2) ^ 2 := by
  simp [shadow, fold, inSpace, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_four, lenSq]
  linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * ht

/-- **One stretch along the axis, one across it.** -/
theorem stretch (ht : t ^ 2 = t + 1) (v : Fin 3 → ℝ) : shadow t v = t ^ 4 * alongSq v + 2 * acrossSq v := by
  have h4 : t ^ 4 = 3 * t + 2 := by linear_combination (t ^ 2 + t + 2) * ht
  rw [shadow_length ht, parts, h4]; simp only [alongSq]; ring

/-- **By `φ²` along and `√2` across**; in the other space by `ψ²` along and `√2` across. -/
theorem golden_stretch (v : Fin 3 → ℝ) : shadow φ v = (φ ^ 2) ^ 2 * alongSq v + √2 ^ 2 * acrossSq v ∧ shadow ψ v = (ψ ^ 2) ^ 2 * alongSq v + √2 ^ 2 * acrossSq v := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [stretch Real.goldenRatio_sq, h2]; ring
  · rw [stretch Real.goldenConj_sq, h2]; ring

/-! ## The crystal -/

/-- A place of the crystal as a vector. -/
def real (x : Disp) : Fin 3 → ℝ := fun i => (x i : ℝ)

/-- **The shadow of a place is read from its length and its layer.** -/
theorem crystal_shadow {x : Disp} (h : Fcc x) : shadow φ (real x) = 2 * lenSq (real x) + 4 * φ * (height x : ℝ) ^ 2 := by
  have e : 2 * (height x : ℝ) = x 0 + x 1 + x 2 := by exact_mod_cast two_height h
  rw [shadow_length Real.goldenRatio_sq]
  simp only [real]
  rw [← e]; ring

theorem step_length {x : Disp} (hx : x ∈ steps) : lenSq (real x) = 2 := by
  have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 := (Finset.mem_filter.1 hx).2
  simp only [lenSq, real]; exact_mod_cast h

theorem step_height : ∀ x ∈ steps, height x = 0 ∨ height x ^ 2 = 1 := by decide

/-- **A contact in the layer is on the inner shell, one between layers on the outer.** -/
theorem contact_shell {x : Disp} (hx : x ∈ steps) : (shadow φ (real x) = 4 ↔ height x = 0) ∧ (shadow φ (real x) = 4 * φ ^ 2 ↔ height x ≠ 0) := by
  have s := crystal_shadow (twelve_neighbours.2.1 x hx)
  rw [step_length hx] at s
  have g := Real.goldenRatio_pos
  rcases step_height x hx with h | h
  · rw [h] at s
    have s' : shadow φ (real x) = 4 := by rw [s]; push_cast; ring
    refine ⟨⟨fun _ => h, fun _ => s'⟩, ⟨fun k => ?_, fun k => absurd h k⟩⟩
    rw [s', Real.goldenRatio_sq] at k; linarith
  · have h1 : (height x : ℝ) ^ 2 = 1 := by exact_mod_cast h
    have s' : shadow φ (real x) = 4 * φ ^ 2 := by rw [s, h1, Real.goldenRatio_sq]; ring
    have h0 : height x ≠ 0 := fun k => by rw [k] at h; norm_num at h
    refine ⟨⟨fun k => ?_, fun k => absurd k h0⟩, ⟨fun _ => h0, fun _ => s'⟩⟩
    rw [s', Real.goldenRatio_sq] at k; linarith

open Classical in
/-- **Six on each shell.** -/
theorem six_and_six : (steps.filter fun x => shadow φ (real x) = 4).card = 6 ∧ (steps.filter fun x => shadow φ (real x) = 4 * φ ^ 2).card = 6 := by
  have a : (steps.filter fun x => height x = 0).card = 6 := by decide
  have b : (steps.filter fun x => height x ≠ 0).card = 6 := by decide
  constructor
  · rw [Finset.filter_congr fun x hx => (contact_shell hx).1]; convert a
  · rw [Finset.filter_congr fun x hx => (contact_shell hx).2]; convert b

/-! ## The latitude -/

open RH.NightLight.HorizonLatitudes in
/-- **The shadow is read from the latitude**: `|v|² (2 + 3φ cos²θ)`. -/
theorem shadow_latitude {v : ℤ × ℤ × ℤ} (hv : 0 < len v) {θ : ℝ} (hθ : Real.cos θ = along v / (√3 * √(len v))) :
    shadow φ ![(v.1 : ℝ), v.2.1, v.2.2] = len v * (2 + 3 * φ * Real.cos θ ^ 2) := by
  have h : (0 : ℝ) < len v := by exact_mod_cast hv
  rw [shadow_length Real.goldenRatio_sq, hθ, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h.le]
  have e1 : lenSq ![(v.1 : ℝ), v.2.1, v.2.2] = len v := by simp [lenSq, len]
  have e2 : (![(v.1 : ℝ), v.2.1, v.2.2] 0 + ![(v.1 : ℝ), v.2.1, v.2.2] 1 + ![(v.1 : ℝ), v.2.1, v.2.2] 2) = along v := by simp [along]
  rw [e1, e2]
  field_simp

/-! ## The chapter's family of shapes -/

/-- Turning the coordinates changes nothing. -/
theorem turn_same (a b c : ℝ) : shadow φ ![a, b, c] = shadow φ ![b, c, a] := by
  simp only [shadow_length Real.goldenRatio_sq, lenSq]
  simp; ring

/-- A shape of another size has its shadow in the same proportion. -/
theorem shadow_size (k : ℝ) (v : Fin 3 → ℝ) : shadow φ (k • v) = k ^ 2 * shadow φ v := by
  simp only [shadow_length Real.goldenRatio_sq, lenSq, Pi.smul_apply, smul_eq_mul]; ring

/-- The value of the vertices with equal signs, and of those with opposite signs. -/
def far (s : ℝ) : ℝ := (2 + φ) * (1 + s ^ 2) + 2 * φ * s
def near (s : ℝ) : ℝ := (2 + φ) * (1 + s ^ 2) - 2 * φ * s

/-- **The shapes `(±1, ±s, 0)`.** -/
theorem shape (s : ℝ) : shadow φ ![1, s, 0] = far s ∧ shadow φ ![-1, -s, 0] = far s ∧ shadow φ ![1, -s, 0] = near s ∧ shadow φ ![-1, s, 0] = near s := by
  simp only [shadow_length Real.goldenRatio_sq, lenSq, far, near]
  simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The octahedron, `s = 0`. -/
theorem octahedron : shadow φ ![1, 0, 0] = 2 + φ := by rw [(shape 0).1, far]; ring

/-- **The icosahedron, `s = φ`: `7φ²` and `3φ²`.** -/
theorem icosahedron : far φ = 7 * φ ^ 2 ∧ near φ = 3 * φ ^ 2 := by
  have h := Real.goldenRatio_sq
  constructor
  · rw [far]; linear_combination (φ - 2) * h
  · rw [near]; linear_combination (φ - 2) * h

/-- `3/2 < φ < 5/3`. -/
theorem phi_bounds : 3 / 2 < φ ∧ φ < 5 / 3 := by
  have h := Real.goldenRatio_sq
  have g := Real.goldenRatio_pos
  constructor <;> nlinarith

/-- **Where the icosahedron lies**: six vertices between the shells, six beyond the outer one. -/
theorem icosahedron_place : 4 < near φ ∧ near φ < 4 * φ ^ 2 ∧ 4 * φ ^ 2 < far φ := by
  obtain ⟨b1, b2⟩ := phi_bounds
  rw [icosahedron.1, icosahedron.2, Real.goldenRatio_sq]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- With the radius of the cuboctahedron, `|v|² = 2`, all twelve lie between the shells. -/
theorem icosahedron_same_radius : 4 < 2 / (1 + φ ^ 2) * near φ ∧ 2 / (1 + φ ^ 2) * far φ < 4 * φ ^ 2 := by
  obtain ⟨b1, b2⟩ := phi_bounds
  have h := Real.goldenRatio_sq
  have p : 0 < 1 + φ ^ 2 := by positivity
  rw [icosahedron.1, icosahedron.2, div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ p, div_lt_iff₀ p, h]
  constructor <;> nlinarith

/-- With the edge of the cuboctahedron, half the square length, six lie inside the inner shell and six between. -/
theorem icosahedron_same_edge : near φ / 2 < 4 ∧ 4 < far φ / 2 ∧ far φ / 2 < 4 * φ ^ 2 := by
  obtain ⟨b1, b2⟩ := phi_bounds
  rw [icosahedron.1, icosahedron.2, Real.goldenRatio_sq]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The chapter's two numbers belong to `s = φ²`. -/
theorem chapter_numbers : far (φ ^ 2) = 11 + 16 * φ ∧ near (φ ^ 2) = 7 + 8 * φ := by
  have h := Real.goldenRatio_sq
  rw [far, near, h]
  constructor
  · linear_combination (φ + 7) * h
  · linear_combination (φ + 3) * h

/-- **The two values are in the ratio of the shells only for the cuboctahedron.** -/
theorem ratio_iff (s : ℝ) : far s = φ ^ 2 * near s ↔ s = 1 := by
  have h := Real.goldenRatio_sq
  have g := Real.goldenRatio_pos
  have e : far s - φ ^ 2 * near s = -(φ * (2 + φ)) * (s - 1) ^ 2 := by
    rw [far, near]; linear_combination (-(2 + φ) * (1 + s ^ 2) + 2 * φ * s) * h
  constructor
  · intro k
    have z : (φ * (2 + φ)) * (s - 1) ^ 2 = 0 := by linear_combination e - k
    have := (mul_eq_zero.1 z).resolve_left (by positivity)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
  · rintro rfl; linear_combination e

/-- **At every size only the cuboctahedron has vertices on both shells.** For `s ≥ 0` and a size `k`, the two kinds of vertices of `k · (±1, ±s, 0)` are on the two shells, in one order or the other, exactly when `s = 1` and `k² = 1`. -/
theorem only_cuboctahedron {s : ℝ} (hs : 0 ≤ s) (k : ℝ) :
    ((shadow φ (k • ![1, s, 0]) = 4 * φ ^ 2 ∧ shadow φ (k • ![1, -s, 0]) = 4) ∨ (shadow φ (k • ![1, s, 0]) = 4 ∧ shadow φ (k • ![1, -s, 0]) = 4 * φ ^ 2)) ↔ s = 1 ∧ k ^ 2 = 1 := by
  have h := Real.goldenRatio_sq
  have g := Real.goldenRatio_pos
  rw [shadow_size, shadow_size, (shape s).1, (shape s).2.2.1]
  have n1 : near 1 = 4 := by rw [near]; ring
  have f1 : far 1 = 4 * φ ^ 2 := by rw [(ratio_iff 1).2 rfl, n1]; ring
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · have k0 : k ^ 2 ≠ 0 := fun z => by rw [z, zero_mul] at b; norm_num at b
      have s1 : s = 1 := (ratio_iff s).1 (mul_left_cancel₀ k0 (by linear_combination a - φ ^ 2 * b))
      refine ⟨s1, ?_⟩
      rw [s1, n1] at b; linarith
    · exfalso
      have d0 : k ^ 2 * (4 * φ * s) = k ^ 2 * far s - k ^ 2 * near s := by rw [far, near]; ring
      have d : k ^ 2 * (4 * φ * s) = 4 - 4 * φ ^ 2 := by rw [d0, a, b]
      have : 0 ≤ k ^ 2 * (4 * φ * s) := by positivity
      rw [d, h] at this; linarith
  · rintro ⟨rfl, k1⟩
    left; rw [k1, n1, f1]; exact ⟨one_mul _, one_mul _⟩

end RH.NightSpace.ShadowStretch

#print axioms RH.NightSpace.ShadowStretch.frame
#print axioms RH.NightSpace.ShadowStretch.frame_across
#print axioms RH.NightSpace.ShadowStretch.conj_eq
#print axioms RH.NightSpace.ShadowStretch.shadow_length
#print axioms RH.NightSpace.ShadowStretch.stretch
#print axioms RH.NightSpace.ShadowStretch.golden_stretch
#print axioms RH.NightSpace.ShadowStretch.crystal_shadow
#print axioms RH.NightSpace.ShadowStretch.contact_shell
#print axioms RH.NightSpace.ShadowStretch.six_and_six
#print axioms RH.NightSpace.ShadowStretch.shadow_latitude
#print axioms RH.NightSpace.ShadowStretch.turn_same
#print axioms RH.NightSpace.ShadowStretch.shape
#print axioms RH.NightSpace.ShadowStretch.octahedron
#print axioms RH.NightSpace.ShadowStretch.icosahedron
#print axioms RH.NightSpace.ShadowStretch.icosahedron_place
#print axioms RH.NightSpace.ShadowStretch.icosahedron_same_radius
#print axioms RH.NightSpace.ShadowStretch.icosahedron_same_edge
#print axioms RH.NightSpace.ShadowStretch.chapter_numbers
#print axioms RH.NightSpace.ShadowStretch.ratio_iff
#print axioms RH.NightSpace.ShadowStretch.only_cuboctahedron
