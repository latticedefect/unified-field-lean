import Vendor.Whole.Dec26.JitterbugPhase.JitterbugPhase
import Vendor.Whole.Dec25.PositiveGeometry.Amplituhedron

/-!
# The resting cell is a resonance of the six-particle amplitude

Tom, 2026-12-26: "jittberbugging is the resosnece of the lattice"; "just stick with the penrose grassmianan amplitudedrone work".

The six axes of the jitterbug's cell are a point of `Gr(3, 6)` (`JitterbugPhase.lean`). That Grassmannian carries the amplitude of six gluons, three of each hand: the integrand is one over the product of the six minors of
neighbouring columns (Arkani-Hamed, Cachazo, Cheung and Kaplan, arXiv:0907.5418). Here that product on the jitterbug.

* `four_sizes`: the twenty minors of the cell at the stage `t` are `±2t`, `±2t²`, `±(1 − t³)`, `±(1 + t³)`.
* **`poles_eq`**: with the three axes of one triangle of the cell first and then the other three (`ax`), the product is `(1 − t⁶)³`.
* **`resonance`**: so for `t ≥ 0` the amplitude has a pole at one stage only, the cuboctahedron, `t = 1`: the cell at rest.
* `poles_golden`, `golden_sizes`: at the folded icosahedron the product is `64 φ⁻⁹`, and every minor is `±2φ⁻¹` or `±2φ⁻²`.
* **`never_positive`**: at no other stage `t > 0`, in no order of the axes and with no signs, are all the minors positive. The jitterbug passes outside the positive part of `Gr(3, 6)`, where the amplituhedron's cells are.

**What it teaches.** A resonance is a pole of an amplitude, and the lattice's own cell at rest is one: there three of the six poles come together, because four times three axes of the cuboctahedron lie in a plane, its four hexagons. Twisting the cell
either way moves it off the pole. And the cell is not a point of the amplituhedron: the amplituhedron's six directions are in convex position, the cell's are not, at any stage.

**Triviality check.** The minors are determinants of the cell's own axes, `mem_P_iff`. The order of the axes is a choice: of the sixty ways to put six axes in a circle, 4 have the pole at the cuboctahedron only, as here, 48 there and at the octahedron `t = 0`,
and 8 at the octahedron only (enumeration, run outside Lean). `never_positive` is for all orders at once; it comes from two products of four minors in which every axis appears an even number of times.

What is not here: the amplitude itself, which is a residue of this integrand with the momenta put in; a physical process whose six directions are the cell's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Matrix Real
open scoped goldenRatio

/-! ## The twenty minors -/

/-- The two integer matrices, and the determinant of three columns. -/
def Az : Fin 3 → Fin 6 → ℤ := ![![0, 0, 0, 0, 1, 1], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0]]
def Bz : Fin 3 → Fin 6 → ℤ := ![![0, 0, 1, -1, 0, 0], ![0, 0, 0, 0, 1, -1], ![1, -1, 0, 0, 0, 0]]
def d3 (X Y Z : Fin 3 → Fin 6 → ℤ) (a b c : Fin 6) : ℤ :=
  X 0 a * (Y 1 b * Z 2 c - Z 1 c * Y 2 b) - Y 0 b * (X 1 a * Z 2 c - Z 1 c * X 2 a) + Z 0 c * (X 1 a * Y 2 b - Y 1 b * X 2 a)

/-- The minor of the cell at the stage `t` on the axes `a, b, c`: `k0 + k1 t + k2 t² + k3 t³`. -/
def k0 (a b c : Fin 6) : ℤ := d3 Az Az Az a b c
def k1 (a b c : Fin 6) : ℤ := d3 Bz Az Az a b c + d3 Az Bz Az a b c + d3 Az Az Bz a b c
def k2 (a b c : Fin 6) : ℤ := d3 Az Bz Bz a b c + d3 Bz Az Bz a b c + d3 Bz Bz Az a b c
def k3 (a b c : Fin 6) : ℤ := d3 Bz Bz Bz a b c

/-- The minor of the cell on three of its axes, a coordinate of the point of `Gr(3, 6)`. -/
def minor (t : ℝ) (a b c : Fin 6) : ℝ := ((cell t).submatrix id ![a, b, c]).det

theorem cell_entry (t : ℝ) (i : Fin 3) (j : Fin 6) : cell t i j = (Az i j : ℝ) + t * (Bz i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [cell, A, B, Az, Bz]

theorem minor_eq (t : ℝ) (a b c : Fin 6) : minor t a b c = k0 a b c + k1 a b c * t + k2 a b c * t ^ 2 + k3 a b c * t ^ 3 := by
  rw [minor, det_fin_three]
  simp only [submatrix_apply, id, cons_val_zero, cons_val_one, cons_val, cell_entry, k0, k1, k2, k3, d3]
  push_cast
  ring

/-- **The twenty minors have four sizes**, `2t`, `2t²`, `1 − t³`, `1 + t³`. -/
theorem four_sizes (a b c : Fin 6) : (a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ((k0 a b c, k1 a b c, k2 a b c, k3 a b c) = (0, 2 * s, 0, 0) ∨ (k0 a b c, k1 a b c, k2 a b c, k3 a b c) = (0, 0, 2 * s, 0) ∨
      (k0 a b c, k1 a b c, k2 a b c, k3 a b c) = (s, 0, 0, -s) ∨ (k0 a b c, k1 a b c, k2 a b c, k3 a b c) = (s, 0, 0, s)) := by
  have h : ∀ a b c : Fin 6, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ s ∈ ({1, -1} : Finset ℤ),
    ((k0 a b c, k1 a b c, k2 a b c, k3 a b c) = (0, 2 * s, 0, 0) ∨ (k0 a b c, k1 a b c, k2 a b c, k3 a b c) = (0, 0, 2 * s, 0) ∨
      (k0 a b c, k1 a b c, k2 a b c, k3 a b c) = (s, 0, 0, -s) ∨ (k0 a b c, k1 a b c, k2 a b c, k3 a b c) = (s, 0, 0, s)) := by decide +kernel
  intro hd
  obtain ⟨s, hs, h'⟩ := h a b c hd
  exact ⟨s, by simpa using hs, h'⟩

/-! ## The resonance -/

/-- The six axes, one triangle of the cell and then the other three. -/
def ax : Fin 6 → Fin 6 := ![0, 2, 4, 1, 3, 5]

/-- The product of the six minors of neighbours: what stands under the one in the six-particle amplitude on `Gr(3, 6)`. -/
def poles (t : ℝ) : ℝ := ∏ i : Fin 6, minor t (ax i) (ax (i + 1)) (ax (i + 2))

/-- **Along the jitterbug the six poles are `(1 − t⁶)³`.** -/
theorem poles_eq (t : ℝ) : poles t = (1 - t ^ 6) ^ 3 := by
  have h : ∀ i : Fin 6, (k0 (ax i) (ax (i + 1)) (ax (i + 2)), k1 (ax i) (ax (i + 1)) (ax (i + 2)), k2 (ax i) (ax (i + 1)) (ax (i + 2)), k3 (ax i) (ax (i + 1)) (ax (i + 2))) =
      if (i : ℕ) % 2 = 0 then (1, 0, 0, 1) else (1, 0, 0, -1) := by decide +kernel
  have m : ∀ i : Fin 6, minor t (ax i) (ax (i + 1)) (ax (i + 2)) = if (i : ℕ) % 2 = 0 then 1 + t ^ 3 else 1 - t ^ 3 := fun i => by
    have hi := h i
    rw [minor_eq]
    split_ifs at hi ⊢ <;> simp only [Prod.mk.injEq] at hi <;> obtain ⟨h0, h1, h2, h3⟩ := hi <;> rw [h0, h1, h2, h3] <;> push_cast <;> ring
  rw [poles, Finset.prod_congr rfl fun i _ => m i, Fin.prod_univ_six]
  simp
  ring

/-- **The resting cell is the resonance**: for `t ≥ 0` the amplitude has a pole at the cuboctahedron, `t = 1`, and nowhere else. -/
theorem resonance {t : ℝ} (ht : 0 ≤ t) : poles t = 0 ↔ t = 1 := by
  rw [poles_eq, pow_eq_zero_iff three_ne_zero, sub_eq_zero, eq_comm, pow_eq_one_iff_of_nonneg ht (by norm_num)]

/-- The two icosahedra on either side have the same strength, up to the scale of the axes: `t ↦ 1/t`. -/
theorem poles_mirror {t : ℝ} (ht : t ≠ 0) : poles t⁻¹ * t ^ 18 = -poles t := by
  rw [poles_eq, poles_eq]; field_simp; ring

/-- At the folded icosahedron the product is `64 φ⁻⁹`. -/
theorem poles_golden : poles φ⁻¹ = 64 * φ⁻¹ ^ 9 := by
  have h : φ⁻¹ ^ 2 = 1 - φ⁻¹ := by
    rw [inv_goldenRatio]; linear_combination goldenConj_sq
  rw [poles_eq]
  set x := φ⁻¹
  have h3 : x ^ 3 = 2 * x - 1 := by linear_combination (x - 1) * h
  have h6 : 1 - x ^ 6 = 4 * x ^ 3 := by
    have : x ^ 6 = (x ^ 3) ^ 2 := by ring
    rw [this, h3]; linear_combination -4 * h
  rw [h6]; ring

/-- **At the golden cell the twenty minors have two sizes**, `2φ⁻¹` and `2φ⁻²`. -/
theorem golden_sizes {a b c : Fin 6} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c) : |minor φ⁻¹ a b c| = 2 * φ⁻¹ ∨ |minor φ⁻¹ a b c| = 2 * φ⁻¹ ^ 2 := by
  have h : φ⁻¹ ^ 2 = 1 - φ⁻¹ := by rw [inv_goldenRatio]; linear_combination goldenConj_sq
  have h0 : 0 < φ⁻¹ := inv_pos.2 goldenRatio_pos
  obtain ⟨s, hs, hk⟩ := four_sizes a b c hd
  have hs' : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
  rw [minor_eq]
  set x := φ⁻¹
  have h3 : x ^ 3 = 2 * x - 1 := by linear_combination (x - 1) * h
  rcases hk with hk | hk | hk | hk <;> simp only [Prod.mk.injEq] at hk <;> obtain ⟨e0, e1, e2, e3⟩ := hk <;> rw [e0, e1, e2, e3] <;> push_cast
  · left; rw [show (0 + 2 * (s : ℝ) * x + 0 * x ^ 2 + 0 * x ^ 3) = s * (2 * x) by ring, abs_mul, hs', one_mul, abs_of_pos (by positivity)]
  · right; rw [show (0 + 0 * x + 2 * (s : ℝ) * x ^ 2 + 0 * x ^ 3) = s * (2 * x ^ 2) by ring, abs_mul, hs', one_mul, abs_of_pos (by positivity)]
  · right; rw [show ((s : ℝ) + 0 * x + 0 * x ^ 2 + -s * x ^ 3) = s * (2 * x ^ 2) by linear_combination -s * h3 - 2 * s * h, abs_mul, hs', one_mul, abs_of_pos (by positivity)]
  · left; rw [show ((s : ℝ) + 0 * x + 0 * x ^ 2 + s * x ^ 3) = s * (2 * x) by linear_combination s * h3, abs_mul, hs', one_mul, abs_of_pos (by positivity)]

/-! ## The jitterbug is never in the positive part -/

/-- The sign of a minor before the cuboctahedron, and after it. -/
def sgnIn (a b c : Fin 6) : ℤ := Int.sign (8 * k0 a b c + 4 * k1 a b c + 2 * k2 a b c + k3 a b c)
def sgnOut (a b c : Fin 6) : ℤ := Int.sign (k0 a b c + 2 * k1 a b c + 4 * k2 a b c + 8 * k3 a b c)

theorem sgn_in {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {a b c : Fin 6} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c) : 0 < (sgnIn a b c : ℝ) * minor t a b c := by
  have h3 : t ^ 3 < 1 := pow_lt_one₀ h0.le h1 three_ne_zero
  obtain ⟨s, hs, h⟩ := four_sizes a b c hd
  have e : sgnIn a b c = s := by
    rw [sgnIn]
    rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨e0, e1, e2, e3⟩ := h <;> rw [e0, e1, e2, e3] <;> rcases hs with rfl | rfl <;> decide
  have h2 : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have p2 := pow_pos h0 2
  have p3 := pow_pos h0 3
  rw [minor_eq, e]
  rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨e0, e1, e2, e3⟩ := h <;> rw [e0, e1, e2, e3] <;> push_cast
  · rw [show (s : ℝ) * (0 + 2 * s * t + 0 * t ^ 2 + 0 * t ^ 3) = 2 * t by linear_combination 2 * t * h2]; linarith
  · rw [show (s : ℝ) * (0 + 0 * t + 2 * s * t ^ 2 + 0 * t ^ 3) = 2 * t ^ 2 by linear_combination 2 * t ^ 2 * h2]; linarith
  · rw [show (s : ℝ) * (s + 0 * t + 0 * t ^ 2 + -s * t ^ 3) = 1 - t ^ 3 by linear_combination (1 - t ^ 3) * h2]; linarith
  · rw [show (s : ℝ) * (s + 0 * t + 0 * t ^ 2 + s * t ^ 3) = 1 + t ^ 3 by linear_combination (1 + t ^ 3) * h2]; linarith

theorem sgn_out {t : ℝ} (h1 : 1 < t) {a b c : Fin 6} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c) : 0 < (sgnOut a b c : ℝ) * minor t a b c := by
  have h0 : 0 < t := by linarith
  have h3 : 1 < t ^ 3 := one_lt_pow₀ h1 three_ne_zero
  obtain ⟨s, hs, h⟩ := four_sizes a b c hd
  have h2 : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have p2 := pow_pos h0 2
  rw [minor_eq, sgnOut]
  rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨e0, e1, e2, e3⟩ := h <;> rw [e0, e1, e2, e3]
  · rw [show Int.sign (0 + 2 * (2 * s) + 4 * 0 + 8 * 0) = s by rcases hs with rfl | rfl <;> decide]; push_cast
    rw [show (s : ℝ) * (0 + 2 * s * t + 0 * t ^ 2 + 0 * t ^ 3) = 2 * t by linear_combination 2 * t * h2]; linarith
  · rw [show Int.sign (0 + 2 * 0 + 4 * (2 * s) + 8 * 0) = s by rcases hs with rfl | rfl <;> decide]; push_cast
    rw [show (s : ℝ) * (0 + 0 * t + 2 * s * t ^ 2 + 0 * t ^ 3) = 2 * t ^ 2 by linear_combination 2 * t ^ 2 * h2]; linarith
  · rw [show Int.sign (s + 2 * 0 + 4 * 0 + 8 * -s) = -s by rcases hs with rfl | rfl <;> decide]; push_cast
    rw [show -(s : ℝ) * (s + 0 * t + 0 * t ^ 2 + -s * t ^ 3) = t ^ 3 - 1 by linear_combination (t ^ 3 - 1) * h2]; linarith
  · rw [show Int.sign (s + 2 * 0 + 4 * 0 + 8 * s) = s by rcases hs with rfl | rfl <;> decide]; push_cast
    rw [show (s : ℝ) * (s + 0 * t + 0 * t ^ 2 + s * t ^ 3) = 1 + t ^ 3 by linear_combination (1 + t ^ 3) * h2]; linarith

/-- In no order of the axes can both of two products of four minors be positive. -/
theorem no_order : ∀ s ∈ [sgnIn, sgnOut], ∀ a b : Fin 6, b ≠ a → ∀ c, c ≠ a ∧ c ≠ b → ∀ d, d ≠ a ∧ d ≠ b ∧ d ≠ c → ∀ e, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d → ∀ f, f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ e →
    s a b c * s a b e * s a c d * s a d e = -1 ∨ s a b d * s a b f * s b d e * s b e f = -1 := by decide +kernel

theorem pos_of_signs {m₁ m₂ m₃ m₄ e₁ e₂ e₃ e₄ s₁ s₂ s₃ s₄ x y z w v : ℝ} (p₁ : 0 < e₁ * m₁) (p₂ : 0 < e₂ * m₂) (p₃ : 0 < e₃ * m₃) (p₄ : 0 < e₄ * m₄) (q₁ : 0 < s₁ * m₁) (q₂ : 0 < s₂ * m₂)
    (q₃ : 0 < s₃ * m₃) (q₄ : 0 < s₄ * m₄) (he : e₁ * e₂ * e₃ * e₄ = (x * y * z * w * v) ^ 2) (hs : s₁ * s₂ * s₃ * s₄ = -1) : False := by
  have a1 := mul_pos (mul_pos (mul_pos p₁ p₂) p₃) p₄
  have a2 := mul_pos (mul_pos (mul_pos q₁ q₂) q₃) q₄
  have a3 : e₁ * m₁ * (e₂ * m₂) * (e₃ * m₃) * (e₄ * m₄) = (x * y * z * w * v) ^ 2 * (m₁ * m₂ * m₃ * m₄) := by rw [← he]; ring
  have a4 : s₁ * m₁ * (s₂ * m₂) * (s₃ * m₃) * (s₄ * m₄) = -(m₁ * m₂ * m₃ * m₄) := by linear_combination (m₁ * m₂ * m₃ * m₄) * hs
  rw [a3] at a1
  rw [a4] at a2
  have := sq_nonneg (x * y * z * w * v)
  nlinarith

/-- **The jitterbug never enters the positive part of `Gr(3, 6)`**, where the amplituhedron's cells are: at no stage `t > 0` but the resonance itself, in no order `p` of the six axes and with no choice of sign and length `ε` for
each, are all ordered minors positive. -/
theorem never_positive {t : ℝ} (h0 : 0 < t) (h1 : t ≠ 1) (p : Equiv.Perm (Fin 6)) (ε : Fin 6 → ℝ) :
    ¬∀ a b c : Fin 6, a < b → b < c → 0 < ε a * ε b * ε c * minor t (p a) (p b) (p c) := fun h => by
  obtain ⟨s, hs, hsg⟩ : ∃ s ∈ [sgnIn, sgnOut], ∀ {a b c : Fin 6}, (a ≠ b ∧ a ≠ c ∧ b ≠ c) → 0 < (s a b c : ℝ) * minor t a b c := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨sgnIn, by simp, fun hd => sgn_in h0 h hd⟩
    · exact ⟨sgnOut, by simp, fun hd => sgn_out h hd⟩
  have n : ∀ {i j : Fin 6}, i ≠ j → p i ≠ p j := fun hij => p.injective.ne hij
  have g : ∀ a b c : Fin 6, a < b → b < c → 0 < (s (p a) (p b) (p c) : ℝ) * minor t (p a) (p b) (p c) := fun a b c hab hbc =>
    hsg ⟨n hab.ne, n (hab.trans hbc).ne, n hbc.ne⟩
  rcases no_order s hs (p 0) (p 1) (n (by decide)) (p 2) ⟨n (by decide), n (by decide)⟩ (p 3) ⟨n (by decide), n (by decide), n (by decide)⟩ (p 4)
    ⟨n (by decide), n (by decide), n (by decide), n (by decide)⟩ (p 5) ⟨n (by decide), n (by decide), n (by decide), n (by decide), n (by decide)⟩ with hq | hq
  · exact pos_of_signs (x := ε 0) (y := ε 0) (z := ε 1 * ε 2) (w := ε 3) (v := ε 4) (h 0 1 2 (by decide) (by decide)) (h 0 1 4 (by decide) (by decide)) (h 0 2 3 (by decide) (by decide)) (h 0 3 4 (by decide) (by decide))
      (g 0 1 2 (by decide) (by decide)) (g 0 1 4 (by decide) (by decide)) (g 0 2 3 (by decide) (by decide)) (g 0 3 4 (by decide) (by decide)) (by ring) (by exact_mod_cast hq)
  · exact pos_of_signs (x := ε 1) (y := ε 1) (z := ε 0 * ε 3) (w := ε 4) (v := ε 5) (h 0 1 3 (by decide) (by decide)) (h 0 1 5 (by decide) (by decide)) (h 1 3 4 (by decide) (by decide)) (h 1 4 5 (by decide) (by decide))
      (g 0 1 3 (by decide) (by decide)) (g 0 1 5 (by decide) (by decide)) (g 1 3 4 (by decide) (by decide)) (g 1 4 5 (by decide) (by decide)) (by ring) (by exact_mod_cast hq)

end RH.JitterbugPhase
