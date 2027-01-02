import Vendor.Whole.Dec30.MassRule.MassRule

/-!
# Three strings meet at 120°, and the three colours of the crystal do

Tom's derivation chain, §4.5.2 (`docs/DERIVATION_CHAIN_CLEAN.md`): "Y-junction at 120° minimises energy"; §16.1: the three colours are the face diagonals, at 120° seen along time.

**What the tree had**, used by name. The crystal's three steps up (`RH.MassRule.red`, `green`, `blue`, `rgb`), that an equal number of each comes back over its place (`rest_iff`), and that two opposite colours at the distance `d` cost `d` (`RH.ColourStack.pair_energy`, `confinement`).

* **`junction_least`**: let strings run from `q` to three ends, in directions whose unit vectors add up to nothing. Then no other meeting point has a smaller total length.
* **`angle_iff`**: three unit vectors add up to nothing exactly if each two have the inner product `−½`: an angle of 120°.
* `shade`: a step of the crystal seen along time, its part across `(1, 1, 1)`. `shade_sum`, `shade_size`, **`colours_at_120`**: the three colours add up to nothing there, have one size, and stand at 120°.
* **`colours_meet`**: so for three ends at `r` red, `g` green and `b` blue steps the start is the best meeting point, and the least length is `(r + g + b) √(2/3)`.
* `three_phases`: `sin θ + sin(θ + 2π/3) + sin(θ + 4π/3) = 0`.

**What it teaches.** Three quarks held by strings that cost their length pull into a Y whose arms are in balance, and the crystal's three colours are such a Y, for any numbers of steps.

**Triviality check.** Fermat's and Torricelli's point, known; the proof is Cauchy and Schwarz with three unit vectors whose sum is zero.

**What it is not.** That strings between quarks cost their length is put in; the tree has it from the area law at strong coupling. That colours of the layers are colours of quarks is a reading. No energy in any unit, and no claim that the meeting point is the only best one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.Junction

open RH.ColourStack RH.MassRule
open scoped InnerProductSpace

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The meeting point of three strings that pull evenly has the least total length.** -/
theorem junction_least {q : V} {p u : Fin 3 → V} {r : Fin 3 → ℝ} (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, ‖u i‖ = 1) (h0 : u 0 + u 1 + u 2 = 0)
    (hp : ∀ i, p i = q + r i • u i) (x : V) : ∑ i, ‖p i - q‖ ≤ ∑ i, ‖p i - x‖ := by
  have a : ∀ i, ‖p i - q‖ = r i := fun i => by rw [hp, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg (hr i)]
  have b : ∀ i, r i + ⟪q - x, u i⟫_ℝ ≤ ‖p i - x‖ := fun i => by
    have c := real_inner_le_norm (p i - x) (u i)
    rw [hu, mul_one] at c
    have e : p i - x = (q - x) + r i • u i := by rw [hp]; abel
    have f : ⟪p i - x, u i⟫_ℝ = r i + ⟪q - x, u i⟫_ℝ := by
      rw [e, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
    rwa [f] at c
  have z : ⟪q - x, u 0⟫_ℝ + ⟪q - x, u 1⟫_ℝ + ⟪q - x, u 2⟫_ℝ = 0 := by rw [← inner_add_right, ← inner_add_right, h0, inner_zero_right]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, a, a, a]
  linarith [b 0, b 1, b 2]

/-- **Three unit vectors add up to nothing exactly if they stand at 120°.** -/
theorem angle_iff {u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    u + v + w = 0 ↔ ⟪u, v⟫_ℝ = -(1 / 2) ∧ ⟪v, w⟫_ℝ = -(1 / 2) ∧ ⟪w, u⟫_ℝ = -(1 / 2) := by
  have su : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have sv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have sw : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  constructor
  · intro h
    have a := congrArg (fun z => ⟪u, z⟫_ℝ) h
    have b := congrArg (fun z => ⟪v, z⟫_ℝ) h
    have c := congrArg (fun z => ⟪w, z⟫_ℝ) h
    simp only [inner_add_right, inner_zero_right, su, sv, sw] at a b c
    have e1 := real_inner_comm u v; have e2 := real_inner_comm v w; have e3 := real_inner_comm w u
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, c⟩
    have e1 := real_inner_comm u v; have e2 := real_inner_comm v w; have e3 := real_inner_comm w u
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_add_left, inner_add_right, su, sv, sw]
    linarith

end General

/-! ## The three colours -/

/-- Three-dimensional space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A displacement of the crystal seen along time: its part across `(1, 1, 1)`. -/
def shade (x : Disp) : Space := WithLp.toLp 2 fun i => (x i : ℝ) - ((x 0 : ℝ) + x 1 + x 2) / 3

theorem shade_add (x y : Disp) : shade (x + y) = shade x + shade y := by ext i; simp [shade]; ring

theorem shade_smul (c : ℤ) (x : Disp) : shade (c • x) = (c : ℝ) • shade x := by ext i; simp [shade]; ring

/-- The three colours add up to nothing across time. -/
theorem shade_sum : shade red + shade green + shade blue = 0 := by
  ext i; fin_cases i <;> simp [shade, red, green, blue] <;> norm_num

theorem shade_inner (x y : Disp) : ⟪shade x, shade y⟫_ℝ = ∑ i, ((x i : ℝ) - ((x 0 : ℝ) + x 1 + x 2) / 3) * ((y i : ℝ) - ((y 0 : ℝ) + y 1 + y 2) / 3) := by
  rw [PiLp.inner_apply]; simp [shade, mul_comm]

theorem shade_size : ‖shade red‖ = √(2 / 3) ∧ ‖shade green‖ = √(2 / 3) ∧ ‖shade blue‖ = √(2 / 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [norm_eq_sqrt_real_inner, shade_inner, Fin.sum_univ_three] <;> congr 1 <;> simp [red, green, blue] <;> norm_num

/-- The direction of each colour across time. -/
def ray : Fin 3 → Space := ![(√(2 / 3))⁻¹ • shade red, (√(2 / 3))⁻¹ • shade green, (√(2 / 3))⁻¹ • shade blue]

theorem root_pos : (0 : ℝ) < √(2 / 3) := Real.sqrt_pos.2 (by norm_num)

theorem ray_unit (i : Fin 3) : ‖ray i‖ = 1 := by
  obtain ⟨a, b, c⟩ := shade_size
  have h : ∀ y : Space, ‖y‖ = √(2 / 3) → ‖(√(2 / 3))⁻¹ • y‖ = 1 := fun y hy => by
    rw [norm_smul, hy, norm_inv, Real.norm_of_nonneg root_pos.le, inv_mul_cancel₀ root_pos.ne']
  fin_cases i
  exacts [h _ a, h _ b, h _ c]

theorem ray_sum : ray 0 + ray 1 + ray 2 = 0 := by
  show (√(2 / 3))⁻¹ • shade red + (√(2 / 3))⁻¹ • shade green + (√(2 / 3))⁻¹ • shade blue = 0
  rw [← smul_add, ← smul_add, shade_sum, smul_zero]

/-- **The three colours stand at 120°**, seen along time. -/
theorem colours_at_120 : ⟪ray 0, ray 1⟫_ℝ = -(1 / 2) ∧ ⟪ray 1, ray 2⟫_ℝ = -(1 / 2) ∧ ⟪ray 2, ray 0⟫_ℝ = -(1 / 2) :=
  (angle_iff (ray_unit 0) (ray_unit 1) (ray_unit 2)).1 ray_sum

/-- **The three colours are a junction in balance**: for three ends at `r` red, `g` green and `b` blue steps the start is the best meeting point, and the least length is `(r + g + b) √(2/3)`. -/
theorem colours_meet {r g b : ℤ} (hr : 0 ≤ r) (hg : 0 ≤ g) (hb : 0 ≤ b) (x : Space) :
    ((r + g + b : ℤ) : ℝ) * √(2 / 3) ≤ ‖shade (r • red) - x‖ + ‖shade (g • green) - x‖ + ‖shade (b • blue) - x‖ := by
  have hs := root_pos
  have e : ∀ (n : ℤ) (y : Disp), shade (n • y) = 0 + ((n : ℝ) * √(2 / 3)) • ((√(2 / 3))⁻¹ • shade y) := fun n y => by
    rw [zero_add, smul_smul, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one, shade_smul]
  have nn : ∀ n : ℤ, 0 ≤ n → 0 ≤ (n : ℝ) * √(2 / 3) := fun n hn => mul_nonneg (by exact_mod_cast hn) hs.le
  have h := junction_least (q := (0 : Space)) (p := ![shade (r • red), shade (g • green), shade (b • blue)]) (u := ray)
    (r := ![(r : ℝ) * √(2 / 3), (g : ℝ) * √(2 / 3), (b : ℝ) * √(2 / 3)]) (fun i => by fin_cases i; exacts [nn r hr, nn g hg, nn b hb]) ray_unit ray_sum
    (fun i => by fin_cases i; exacts [e r red, e g green, e b blue]) x
  have l : ∀ (n : ℤ) (y : Disp), 0 ≤ n → ‖shade y‖ = √(2 / 3) → ‖shade (n • y) - 0‖ = n * √(2 / 3) := fun n y hn hy => by
    rw [sub_zero, shade_smul, norm_smul, hy, Real.norm_of_nonneg (by exact_mod_cast hn)]
  obtain ⟨s1, s2, s3⟩ := shade_size
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rw [l r red hr s1, l g green hg s2, l b blue hb s3] at h
  push_cast
  linarith

/-- Three waves a third of a turn apart cancel. -/
theorem three_phases (θ : ℝ) : Real.sin θ + Real.sin (θ + 2 * Real.pi / 3) + Real.sin (θ + 4 * Real.pi / 3) = 0 := by
  have c1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have c2 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have s1 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have s2 : Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  rw [Real.sin_add, Real.sin_add, c1, c2, s1, s2]; ring

end RH.NightLight.Junction

#print axioms RH.NightLight.Junction.junction_least
#print axioms RH.NightLight.Junction.angle_iff
#print axioms RH.NightLight.Junction.colours_at_120
#print axioms RH.NightLight.Junction.colours_meet
#print axioms RH.NightLight.Junction.three_phases
