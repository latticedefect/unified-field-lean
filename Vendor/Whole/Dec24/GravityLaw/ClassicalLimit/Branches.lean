import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The composites of the branches of the Gauss map

For a word `l` of digits `m₀, m₁, …` (the letter `m` standing for the partial quotient `m + 1`),

* `psi l z` is the composite of the inverse branches `z ↦ 1/(z + m + 1)` of the Gauss map, the first letter applied first;
* `phi s l z` is its weight, the product of the factors `(z + m + 1)^{−2s}` along the way;
* `den l x` is the product of the `x + m + 1` along the way for real `x`.

Proved: they are holomorphic on `Re z > −1`; `psi l` sends the disc `|z − 1| ≤ 3/2` into `|z − 1| ≤ 1`; it has exactly one fixed
point there, in `(0, 1)` (`exists_fixed`, `fixed_unique`); at real `x ≥ 0` its derivative is `(−1)^{|l|}/den²` and its weight
`den^{−2s}`.

On the proof path: the fixed points are the closed orbits of the billiard's era map and `den` is `e^{ℓ/2}` for the length `ℓ` of
the orbit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology
open Filter Metric Set

/-- The composite of the inverse branches. -/
def psi : List ℕ → ℂ → ℂ
  | [], z => z
  | m :: l, z => psi l (z + (m + 1))⁻¹

/-- The weight of the composite. -/
def phi (s : ℂ) : List ℕ → ℂ → ℂ
  | [], _ => 1
  | m :: l, z => (z + (m + 1)) ^ (-(2 * s)) * phi s l (z + (m + 1))⁻¹

/-- The composite on the reals. -/
def psiR : List ℕ → ℝ → ℝ
  | [], x => x
  | m :: l, x => psiR l (x + (m + 1))⁻¹

/-- The product of the denominators. -/
def den : List ℕ → ℝ → ℝ
  | [], _ => 1
  | m :: l, x => (x + (m + 1)) * den l (x + (m + 1))⁻¹

theorem psi_ofReal (l : List ℕ) (x : ℝ) : psi l x = psiR l x := by
  induction l generalizing x with
  | nil => rfl
  | cons m l ih => simp only [psi, psiR]; rw [← ih]; push_cast; rfl

theorem inv_pos_re {w : ℂ} (h : 0 < w.re) : 0 < (w⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.2 fun h0 => by simp [h0] at h)

theorem re_add_letter {z : ℂ} (hz : -1 < z.re) (m : ℕ) : 0 < (z + (m + 1)).re := by
  simp; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

theorem psi_re {l : List ℕ} {z : ℂ} (hz : -1 < z.re) : -1 < (psi l z).re := by
  induction l generalizing z with
  | nil => exact hz
  | cons m l ih => exact ih (by linarith [inv_pos_re (re_add_letter hz m)])

/-- The half plane on which everything is holomorphic. -/
def halfPl : Set ℂ := {z | -1 < z.re}

theorem isOpen_halfPl : IsOpen halfPl := isOpen_lt continuous_const Complex.continuous_re

theorem ne_zero_letter {z : ℂ} (hz : z ∈ halfPl) (m : ℕ) : z + ((m : ℂ) + 1) ≠ 0 := fun h => by
  have := re_add_letter hz m
  rw [h] at this; simp at this

theorem differentiableOn_letter (m : ℕ) : DifferentiableOn ℂ (fun z : ℂ => (z + ((m : ℂ) + 1))⁻¹) halfPl :=
  (differentiableOn_id.add_const _).inv fun _ hz => ne_zero_letter hz m

theorem mapsTo_letter (m : ℕ) : MapsTo (fun z : ℂ => (z + ((m : ℂ) + 1))⁻¹) halfPl halfPl := fun z hz => by
  show -1 < ((z + ((m : ℂ) + 1))⁻¹).re
  linarith [inv_pos_re (re_add_letter hz m)]

theorem differentiableOn_psi (l : List ℕ) : DifferentiableOn ℂ (psi l) halfPl := by
  induction l with
  | nil => exact differentiableOn_id
  | cons m l ih => exact ih.comp (differentiableOn_letter m) (mapsTo_letter m)

theorem differentiableOn_phi (s : ℂ) (l : List ℕ) : DifferentiableOn ℂ (phi s l) halfPl := by
  induction l with
  | nil => exact differentiableOn_const _
  | cons m l ih =>
    refine DifferentiableOn.mul ?_ (ih.comp (differentiableOn_letter m) (mapsTo_letter m))
    exact (differentiableOn_id.add_const _).cpow_const fun z hz => Or.inl (re_add_letter hz m)

/-- `Re w ≥ ½` puts `1/w` in the disc `|z − 1| ≤ 1`. -/
theorem norm_inv_sub_one_le {w : ℂ} (hw : 1 / 2 ≤ w.re) : ‖w⁻¹ - 1‖ ≤ 1 := by
  have h0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw; linarith
  have e : w⁻¹ - 1 = (1 - w) / w := by field_simp
  rw [e, norm_div, div_le_one (norm_pos_iff.2 h0), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

theorem re_ge_of_norm_sub_one_le {z : ℂ} {r : ℝ} (h : ‖z - 1‖ ≤ r) : 1 - r ≤ z.re := by
  have := (Complex.abs_re_le_norm (z - 1)).trans h
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith [(abs_le.1 this).1]

/-- The composites send `Re z ≥ −½` into the disc `|z − 1| ≤ 1`. -/
theorem norm_psi_sub_one_le {l : List ℕ} (hl : l ≠ []) {z : ℂ} (hz : -(1 / 2) ≤ z.re) : ‖psi l z - 1‖ ≤ 1 := by
  induction l generalizing z with
  | nil => exact absurd rfl hl
  | cons m l ih =>
    have h1 : 1 / 2 ≤ (z + (m + 1)).re := by simp; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have h2 := norm_inv_sub_one_le h1
    rcases eq_or_ne l [] with rfl | hl'
    · exact h2
    · exact ih hl' (by linarith [re_ge_of_norm_sub_one_le h2])

/-- The composites are Möbius maps with non-negative coefficients, larger on the constant side. -/
theorem psi_mobius {l : List ℕ} (hl : l ≠ []) : ∃ p p' q q' : ℝ, 0 ≤ p' ∧ p' ≤ p ∧ 0 < q' ∧ q' ≤ q ∧
    ∀ z : ℂ, -(1 / 2) ≤ z.re → (q' : ℂ) * z + q ≠ 0 ∧ psi l z = ((p' : ℂ) * z + p) / (q' * z + q) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons m l ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rcases eq_or_ne l [] with rfl | hl'
    · refine ⟨1, 0, m + 1, 1, le_rfl, zero_le_one, one_pos, by linarith, fun z hz => ?_⟩
      have h0 : z + ((m : ℂ) + 1) ≠ 0 := ne_zero_letter (show -1 < z.re by linarith) m
      refine ⟨by push_cast; rwa [one_mul], ?_⟩
      simp [psi]
    · obtain ⟨p, p', q, q', h1, h2, h3, h4, h5⟩ := ih hl'
      refine ⟨p * (m + 1) + p', p, q * (m + 1) + q', q, h1.trans h2, by nlinarith, by linarith, by nlinarith, fun z hz => ?_⟩
      have h0 : z + ((m : ℂ) + 1) ≠ 0 := ne_zero_letter (show -1 < z.re by linarith) m
      have h6 : 0 < ((z + ((m : ℂ) + 1))⁻¹).re := inv_pos_re (re_add_letter (by linarith) m)
      obtain ⟨h7, h8⟩ := h5 (z + (m + 1))⁻¹ (by linarith)
      have e : (q : ℂ) * z + ((q * (m + 1) + q' : ℝ) : ℂ) =
          (z + (m + 1)) * ((q' : ℂ) * (z + (m + 1))⁻¹ + q) := by push_cast; field_simp; ring
      refine ⟨by rw [e]; exact mul_ne_zero h0 h7, ?_⟩
      show psi l (z + (m + 1))⁻¹ = _
      rw [h8, e]
      push_cast
      field_simp
      ring

/-- **At most one fixed point**: a fixed point in `Re z ≥ −½` equals any given positive real one. -/
theorem fixed_unique {l : List ℕ} (hl : l ≠ []) {x : ℝ} (hx : 0 < x) (hfx : psi l x = x) {z : ℂ} (hz : -(1 / 2) ≤ z.re)
    (hfz : psi l z = z) : z = x := by
  obtain ⟨p, p', q, q', h1, h2, h3, h4, h5⟩ := psi_mobius hl
  obtain ⟨a1, a2⟩ := h5 x (by simp; linarith)
  obtain ⟨b1, b2⟩ := h5 z hz
  rw [hfx, eq_div_iff a1] at a2
  rw [hfz, eq_div_iff b1] at b2
  by_contra hne
  have h6 : (q' : ℂ) * (z + x) + q - p' = 0 := by
    have : (z - x) * ((q' : ℂ) * (z + x) + q - p') = 0 := by linear_combination b2 - a2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have h7 : q' * (z.re + x) + q - p' = 0 := by
    have := congrArg Complex.re h6
    simpa using this
  have h8 : x * (q' * x + q) = p' * x + p := by exact_mod_cast a2
  nlinarith [mul_pos h3 hx, mul_nonneg h3.le (by linarith : 0 ≤ z.re + 1 / 2),
    mul_nonneg (mul_pos h3 hx).le (by linarith : 0 ≤ z.re + 1 / 2)]

/-! ## The real orbit -/

theorem psiR_mem {l : List ℕ} (hl : l ≠ []) {x : ℝ} (hx : 0 < x) : psiR l x ∈ Ioo (0 : ℝ) 1 := by
  induction l generalizing x with
  | nil => exact absurd rfl hl
  | cons m l ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have h0 : 0 < (x + (m + 1))⁻¹ := by positivity
    rcases eq_or_ne l [] with rfl | hl'
    · exact ⟨h0, inv_lt_one_of_one_lt₀ (by linarith)⟩
    · exact ih hl' h0

theorem psiR_nonneg {l : List ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psiR l x := by
  induction l generalizing x with
  | nil => exact hx
  | cons m l ih => exact ih (by positivity)

theorem psiR_pos_of_nonneg {l : List ℕ} (hl : l ≠ []) {x : ℝ} (hx : 0 ≤ x) : 0 < psiR l x := by
  induction l generalizing x with
  | nil => exact absurd rfl hl
  | cons m l ih =>
    have h0 : 0 < (x + (m + 1))⁻¹ := by positivity
    rcases eq_or_ne l [] with rfl | hl'
    · exact h0
    · exact ih hl' h0.le

theorem psiR_le_one {l : List ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : psiR l x ≤ 1 := by
  induction l generalizing x with
  | nil => exact hx.2
  | cons m l ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hx0 := hx.1
    exact ih ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

theorem continuousOn_psiR (l : List ℕ) : ContinuousOn (psiR l) (Icc 0 1) := by
  induction l with
  | nil => exact continuousOn_id
  | cons m l ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    refine ih.comp (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_) fun x hx => ?_
    · have := hx.1; positivity
    · have hx0 := hx.1
      exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

/-- **The fixed point exists in `(0, 1)`.** -/
theorem exists_fixed {l : List ℕ} (hl : l ≠ []) : ∃ x ∈ Ioo (0 : ℝ) 1, psiR l x = x := by
  obtain ⟨x, hx, hfx⟩ := exists_mem_Icc_isFixedPt_of_mapsTo (continuousOn_psiR l) zero_le_one
    fun x hx => ⟨psiR_nonneg hx.1, psiR_le_one hx⟩
  have h0 : 0 < x := by rw [← hfx.eq]; exact psiR_pos_of_nonneg hl hx.1
  exact ⟨x, by rw [← hfx.eq]; exact psiR_mem hl h0, hfx⟩

theorem den_ge_one {l : List ℕ} {x : ℝ} (hx : 0 ≤ x) : 1 ≤ den l x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons m l ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have := ih (x := (x + (m + 1))⁻¹) (by positivity)
    exact one_le_mul_of_one_le_of_one_le (by linarith) this

theorem den_gt_one {l : List ℕ} (hl : l ≠ []) {x : ℝ} (hx : 0 < x) : 1 < den l x := by
  cases l with
  | nil => exact absurd rfl hl
  | cons m l =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have := den_ge_one (l := l) (x := (x + (m + 1))⁻¹) (by positivity)
    exact one_lt_mul_of_lt_of_le (by linarith) this

/-- **The weight at a real point** is `den^{−2s}`. -/
theorem phi_ofReal (s : ℂ) (l : List ℕ) {x : ℝ} (hx : 0 ≤ x) : phi s l x = (den l x : ℂ) ^ (-(2 * s)) := by
  induction l generalizing x with
  | nil => simp [phi, den]
  | cons m l ih =>
    have h1 : (0 : ℝ) ≤ x + (m + 1) := by positivity
    have h2 : (0 : ℝ) ≤ (x + (m + 1))⁻¹ := by positivity
    have e : ((x : ℂ) + (m + 1))⁻¹ = (((x + (m + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    simp only [phi, den]
    rw [e, ih h2]
    push_cast
    rw [show ((x : ℂ) + (m + 1)) = ((x + (m + 1) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.mul_cpow_ofReal_nonneg h1 (zero_le_one.trans (den_ge_one (by positivity)))]

/-- **The derivative at a real point** is `(−1)^{|l|} / den²`. -/
theorem hasDerivAt_psi (l : List ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (psi l) ((-1) ^ l.length / (den l x : ℂ) ^ 2) x := by
  induction l generalizing x with
  | nil => simpa [psi, den] using! hasDerivAt_id (x : ℂ)
  | cons m l ih =>
    have h1 : (0 : ℝ) < x + (m + 1) := by positivity
    have h2 : (0 : ℝ) ≤ (x + (m + 1))⁻¹ := by positivity
    have h3 : (x : ℂ) + (m + 1) ≠ 0 := by exact_mod_cast h1.ne'
    have e : ((x : ℂ) + (m + 1))⁻¹ = (((x + (m + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have h4 : HasDerivAt (fun z : ℂ => (z + (m + 1))⁻¹) (-1 / ((x : ℂ) + (m + 1)) ^ 2) x :=
      ((hasDerivAt_id (x : ℂ)).add_const _).inv h3
    have h5 := ih h2
    rw [← e] at h5
    have h6 := HasDerivAt.comp (x : ℂ) h5 h4
    have h7 : (den l (x + (m + 1))⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans_le (den_ge_one h2)).ne'
    convert! h6 using 1
    simp only [den, List.length_cons, pow_succ]
    push_cast
    field_simp

end RH.GravityLaw.ClassicalLimit
