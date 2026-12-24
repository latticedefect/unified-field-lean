import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Billiard
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.Real.Irrational

/-!
# Endpoint coordinates and the action of `GL(2, ℤ)`

A state with forward endpoint `b`, backward endpoint `a` and direction coordinate `p` is at the point
`x = (a p² + b)/(1 + p²)`, `y = (b − a) p/(1 + p²)` (`toB`). In these coordinates the free motion is `p ↦ e^{−t} p`
(`geo_toB`), and the isometries of the half-plane with integer entries act on `a` and `b` by the same Möbius map.

* `GState`: the generic states. Both endpoints are irrational and no `GL(2, ℤ)`-image of the geodesic meets a corner of the
  table.
* The action of `GL(2, ℤ)` on `GState`, commuting with the free motion (`smul_gfl`), and its effect on the point
  (`hpt_smul`, Mathlib's action on `ℍ`).

On the path: the billiard path is the free motion folded into the table by this group.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open Set Filter Topology RH.BilliardBound Matrix
open scoped MatrixGroups

/-- The group `GL(2, ℤ)`. -/
abbrev G2 := GL (Fin 2) ℤ

/-- The entries of an element, as real numbers. -/
def en (g : G2) (i j : Fin 2) : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ)

/-- The determinant, `±1`. -/
def sg (g : G2) : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ).det : ℤ) : ℝ)

/-- The denominator `c a + d`. -/
def den (g : G2) (a : ℝ) : ℝ := en g 1 0 * a + en g 1 1

/-- The Möbius map on endpoints. -/
def mob (g : G2) (a : ℝ) : ℝ := (en g 0 0 * a + en g 0 1) / den g a

theorem sg_eq (g : G2) : sg g = en g 0 0 * en g 1 1 - en g 0 1 * en g 1 0 := by
  simp only [sg, en, Matrix.det_fin_two]; push_cast; ring

theorem sg_cases (g : G2) : sg g = 1 ∨ sg g = -1 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  rcases Int.isUnit_iff.1 h with h | h <;> simp [sg, h]

theorem sg_sq (g : G2) : sg g * sg g = 1 := by rcases sg_cases g with h | h <;> simp [h]

theorem sg_ne (g : G2) : sg g ≠ 0 := by rcases sg_cases g with h | h <;> simp [h]

theorem en_mul (g h : G2) (i j : Fin 2) : en (g * h) i j = en g i 0 * en h 0 j + en g i 1 * en h 1 j := by
  simp only [en, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring

theorem sg_mul (g h : G2) : sg (g * h) = sg g * sg h := by
  simp only [sg, Units.val_mul, Matrix.det_mul]; push_cast; ring

theorem en_one (i j : Fin 2) : en 1 i j = if i = j then 1 else 0 := by
  simp only [en, Units.val_one, Matrix.one_apply]; split_ifs <;> simp

/-- An integer combination `m a + n` of an irrational vanishes only for `m = n = 0`. -/
theorem int_comb {a : ℝ} (ha : Irrational a) {m n : ℤ} (h : (m : ℝ) * a + n = 0) : m = 0 ∧ n = 0 := by
  by_cases hm : m = 0
  · subst hm; simpa using h
  · exfalso
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    apply ha
    refine ⟨(-n : ℚ) / m, ?_⟩
    push_cast
    rw [div_eq_iff hm']
    linarith

theorem den_ne {a : ℝ} (ha : Irrational a) (g : G2) : den g a ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := int_comb ha h
  have := sg_eq g
  have e1 : en g 1 0 = 0 := by simp only [en]; exact_mod_cast h1
  have e2 : en g 1 1 = 0 := by simp only [en]; exact_mod_cast h2
  rw [e1, e2] at this
  exact sg_ne g (by linarith)

theorem mob_irrational {a : ℝ} (ha : Irrational a) (g : G2) : Irrational (mob g a) := by
  rintro ⟨q, hq⟩
  have hd := den_ne ha g
  rw [mob, eq_div_iff hd, den] at hq
  have hqd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq2 : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [hq2] at hq
  have h1 : (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * q.den - q.num * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * a +
      (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q.den - q.num * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) = 0 := by
    push_cast
    simp only [en] at hq
    field_simp at hq
    linarith
  obtain ⟨h2, h3⟩ := int_comb ha h1
  have h2' : en g 0 0 * q.den = q.num * en g 1 0 := by
    simp only [en]; exact_mod_cast sub_eq_zero.1 h2
  have h3' : en g 0 1 * q.den = q.num * en g 1 1 := by
    simp only [en]; exact_mod_cast sub_eq_zero.1 h3
  have : sg g * q.den = 0 := by
    rw [sg_eq]; linear_combination en g 1 1 * h2' - en g 1 0 * h3'
  exact (mul_ne_zero (sg_ne g) hqd) this

theorem den_mul {a : ℝ} (ha : Irrational a) (g h : G2) : den (g * h) a = den g (mob h a) * den h a := by
  have := den_ne ha h
  rw [den, mob, en_mul, en_mul, den]
  field_simp
  simp only [den]
  ring

theorem mob_mul {a : ℝ} (ha : Irrational a) (g h : G2) : mob (g * h) a = mob g (mob h a) := by
  have h1 := den_ne ha h
  have h2 := den_ne (mob_irrational ha h) g
  have e : en (g * h) 0 0 * a + en (g * h) 0 1 = (en g 0 0 * mob h a + en g 0 1) * den h a := by
    rw [en_mul, en_mul, mob]
    field_simp
    simp only [den]
    ring
  rw [show mob (g * h) a = (en (g * h) 0 0 * a + en (g * h) 0 1) / den (g * h) a from rfl, den_mul ha, e,
    mul_div_mul_right _ _ h1]
  rfl

theorem mob_one (a : ℝ) : mob 1 a = a := by simp [mob, den, en_one]

theorem den_one (a : ℝ) : den 1 a = 1 := by simp [den, en_one]

theorem mob_sub {a b : ℝ} (ha : Irrational a) (hb : Irrational b) (g : G2) :
    mob g b - mob g a = sg g * (b - a) / (den g a * den g b) := by
  have h1 := den_ne ha g
  have h2 := den_ne hb g
  rw [mob, mob, sg_eq]
  field_simp
  simp only [den]
  ring

/-! ## 1. Generic states -/

/-- The geodesic from `a` to `b` misses the corners `i` and `(1 + i√3)/2` of the table. -/
def NoCorner (a b : ℝ) : Prop := a * b ≠ -1 ∧ 2 * a * b - a - b + 2 ≠ 0

/-- The generic pairs of endpoints: irrational, distinct, and no image under `GL(2, ℤ)` meets a corner. -/
def GoodPair (z : ℝ × ℝ) : Prop :=
  Irrational z.1 ∧ Irrational z.2 ∧ z.1 ≠ z.2 ∧ ∀ g : G2, NoCorner (mob g z.1) (mob g z.2)

theorem GoodPair.mob {z : ℝ × ℝ} (h : GoodPair z) (g : G2) : GoodPair (mob g z.1, mob g z.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨mob_irrational h1 g, mob_irrational h2 g, fun he => h3 ?_, fun k => ?_⟩
  · have := mob_sub h1 h2 g
    rw [show GaussErgodic.mob g z.2 - GaussErgodic.mob g z.1 = 0 from sub_eq_zero.2 he.symm, eq_comm,
      div_eq_zero_iff] at this
    rcases this with h | h
    · exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sg_ne g))).symm
    · exact absurd h (mul_ne_zero (den_ne h1 g) (den_ne h2 g))
  · have := h4 (k * g)
    rwa [mob_mul h1, mob_mul h2] at this

/-- The set of generic states in the coordinates `((a, b), p)`; `p` has the sign of `b − a`. -/
def goodSet : Set ((ℝ × ℝ) × ℝ) := {s | GoodPair s.1 ∧ 0 < s.2 * (s.1.2 - s.1.1)}

/-- The generic states. -/
abbrev GState := goodSet

/-- The Möbius action on the coordinates: `p ↦ det(g) · p · (c a + d)/(c b + d)`. -/
def actC (g : G2) (s : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((mob g s.1.1, mob g s.1.2), sg g * s.2 * (den g s.1.1 / den g s.1.2))

theorem actC_mem (g : G2) {s : (ℝ × ℝ) × ℝ} (h : s ∈ goodSet) : actC g s ∈ goodSet := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.mob g, ?_⟩
  have d1 := den_ne h1.1 g
  have d2 := den_ne h1.2.1 g
  have e : (actC g s).2 * ((actC g s).1.2 - (actC g s).1.1) = s.2 * (s.1.2 - s.1.1) / den g s.1.2 ^ 2 := by
    simp only [actC]
    rw [mob_sub h1.1 h1.2.1]
    field_simp
    linear_combination (s.1.2 - s.1.1) * s.2 * sg_sq g
  rw [e]
  positivity

instance : MulAction G2 GState where
  smul g s := ⟨actC g s.1, actC_mem g s.2⟩
  one_smul s := by
    apply Subtype.ext
    show actC 1 s.1 = s.1
    have : sg 1 = 1 := by simp [sg]
    simp [actC, mob_one, den_one, this]
  mul_smul g h s := by
    apply Subtype.ext
    show actC (g * h) s.1 = actC g (actC h s.1)
    obtain ⟨h1, h2⟩ := s.2
    have d1 := den_ne h1.1 h
    have d2 := den_ne h1.2.1 h
    have d3 := den_ne (mob_irrational h1.1 h) g
    have d4 := den_ne (mob_irrational h1.2.1 h) g
    simp only [actC, mob_mul h1.1, mob_mul h1.2.1, den_mul h1.1, den_mul h1.2.1, sg_mul, Prod.mk.injEq, true_and]
    field_simp

theorem smul_val (g : G2) (s : GState) : (g • s).1 = actC g s.1 := rfl

/-- The free motion in the coordinates: `p ↦ e^{−t} p`. -/
def flC (t : ℝ) (s : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (s.1, Real.exp (-t) * s.2)

theorem flC_mem (t : ℝ) {s : (ℝ × ℝ) × ℝ} (h : s ∈ goodSet) : flC t s ∈ goodSet := by
  refine ⟨h.1, ?_⟩
  have := h.2
  have he := Real.exp_pos (-t)
  show 0 < Real.exp (-t) * s.2 * (s.1.2 - s.1.1)
  rw [mul_assoc]
  positivity

/-- The free motion on the generic states. -/
def gfl (t : ℝ) (s : GState) : GState := ⟨flC t s.1, flC_mem t s.2⟩

theorem gfl_add (t u : ℝ) (s : GState) : gfl (t + u) s = gfl t (gfl u s) := by
  apply Subtype.ext
  show flC (t + u) s.1 = flC t (flC u s.1)
  simp only [flC, neg_add, Real.exp_add, mul_assoc]

theorem gfl_zero (s : GState) : gfl 0 s = s := by
  apply Subtype.ext
  show flC 0 s.1 = s.1
  simp [flC]

/-- **The isometries commute with the free motion.** -/
theorem smul_gfl (g : G2) (t : ℝ) (s : GState) : g • gfl t s = gfl t (g • s) := by
  apply Subtype.ext
  show actC g (flC t s.1) = flC t (actC g s.1)
  simp only [actC, flC, Prod.mk.injEq, true_and]
  ring

/-! ## 2. The physical state -/

/-- The physical state of the coordinates `((a, b), p)`. -/
def toB (s : (ℝ × ℝ) × ℝ) : BState :=
  (((s.1.1 * s.2 ^ 2 + s.1.2) / (1 + s.2 ^ 2), (s.1.2 - s.1.1) * s.2 / (1 + s.2 ^ 2)), s.2)

theorem toB_height (s : GState) : 0 < (toB s.1).1.2 := by
  have := s.2.2
  have := one_add_sq_pos s.1.2
  show 0 < (s.1.1.2 - s.1.1.1) * s.1.2 / (1 + s.1.2 ^ 2)
  rw [mul_comm (s.1.1.2 - s.1.1.1)]
  positivity

theorem p_ne (s : GState) : s.1.2 ≠ 0 := fun h => by have := s.2.2; rw [h] at this; simp at this

theorem toB_injOn : InjOn toB goodSet := by
  rintro ⟨⟨a, b⟩, p⟩ h ⟨⟨a', b'⟩, p'⟩ h' e
  have hp : p ≠ 0 := p_ne ⟨_, h⟩
  simp only [toB, Prod.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, rfl⟩ := e
  have q := one_add_sq_pos p
  rw [div_left_inj' q.ne'] at e1 e2
  have e3 := mul_right_cancel₀ hp e2
  have e4 : a * (p ^ 2 + 1) = a' * (p ^ 2 + 1) := by linarith
  have e5 := mul_right_cancel₀ (by positivity) e4
  subst e5
  have : b = b' := by linarith
  rw [this]

/-- **In the coordinates the free motion is `p ↦ e^{−t} p`.** -/
theorem geo_toB (t : ℝ) (s : (ℝ × ℝ) × ℝ) : geo t (toB s) = toB (flC t s) := by
  obtain ⟨⟨a, b⟩, p⟩ := s
  have q := one_add_sq_pos p
  have q2 := one_add_sq_pos (Real.exp (-t) * p)
  have hy : Real.exp (-t) * ((b - a) * p / (1 + p ^ 2) * (1 + p ^ 2)) / (1 + (Real.exp (-t) * p) ^ 2) =
      (b - a) * (Real.exp (-t) * p) / (1 + (Real.exp (-t) * p) ^ 2) := by
    rw [div_mul_cancel₀ _ q.ne']; ring
  have hb : (a * p ^ 2 + b) / (1 + p ^ 2) + (b - a) * p / (1 + p ^ 2) * p = b := by field_simp; ring
  simp only [geo, toB, flC, Prod.mk.injEq, and_true]
  rw [hy, hb]
  refine ⟨?_, rfl⟩
  field_simp
  ring

/-- The point of a generic state in Mathlib's upper half-plane. -/
def hpt (s : GState) : UpperHalfPlane := ⟨⟨(toB s.1).1.1, (toB s.1).1.2⟩, toB_height s⟩

theorem hpt_coe (s : GState) :
    ((hpt s : UpperHalfPlane) : ℂ) = (s.1.1.2 - Complex.I * s.1.2 * s.1.1.1) / (1 - Complex.I * s.1.2) := by
  obtain ⟨⟨⟨a, b⟩, p⟩, h⟩ := s
  have q := one_add_sq_pos p
  have h1 : (1 - Complex.I * (p : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  rw [eq_div_iff h1]
  apply Complex.ext
  · show ((⟨(a * p ^ 2 + b) / (1 + p ^ 2), (b - a) * p / (1 + p ^ 2)⟩ : ℂ) * (1 - Complex.I * p)).re = _
    simp [Complex.mul_re]
    field_simp
    ring
  · show ((⟨(a * p ^ 2 + b) / (1 + p ^ 2), (b - a) * p / (1 + p ^ 2)⟩ : ℂ) * (1 - Complex.I * p)).im = _
    simp [Complex.mul_im]
    field_simp
    ring

/-- An element of `SL(2, ℤ)` as an element of `GL(2, ℤ)`. -/
def ofSL (g : SL(2, ℤ)) : G2 :=
  ⟨g.1, (g⁻¹).1,
    (Matrix.SpecialLinearGroup.coe_mul g g⁻¹).symm.trans
      ((congrArg _ (mul_inv_cancel g)).trans Matrix.SpecialLinearGroup.coe_one),
    (Matrix.SpecialLinearGroup.coe_mul g⁻¹ g).symm.trans
      ((congrArg _ (inv_mul_cancel g)).trans Matrix.SpecialLinearGroup.coe_one)⟩

theorem ofSL_mul (g h : SL(2, ℤ)) : ofSL (g * h) = ofSL g * ofSL h := Units.ext (Matrix.SpecialLinearGroup.coe_mul g h)

theorem ofSL_one : ofSL 1 = 1 := Units.ext Matrix.SpecialLinearGroup.coe_one

theorem ofSL_inv (g : SL(2, ℤ)) : ofSL g⁻¹ = (ofSL g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ofSL_mul, inv_mul_cancel, ofSL_one]

theorem sg_ofSL (g : SL(2, ℤ)) : sg (ofSL g) = 1 := by
  show (((g.1).det : ℤ) : ℝ) = 1
  rw [g.2]; simp

/-- An element of determinant one comes from `SL(2, ℤ)`. -/
theorem exists_ofSL {g : G2} (h : sg g = 1) : ∃ k : SL(2, ℤ), ofSL k = g := by
  have : (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by simp only [sg] at h; exact_mod_cast h
  exact ⟨⟨g.1, this⟩, Units.ext rfl⟩

/-- **The action on states covers Mathlib's action on the half-plane.** -/
theorem hpt_smul (g : SL(2, ℤ)) (s : GState) : hpt (ofSL g • s) = g • hpt s := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, hpt_coe, hpt_coe, smul_val]
  obtain ⟨h1, h2⟩ := s.2
  have d1 := den_ne h1.1 (ofSL g)
  have d2 := den_ne h1.2.1 (ofSL g)
  set a := s.1.1.1
  set b := s.1.1.2
  set p := s.1.2
  simp only [actC, sg_ofSL, one_mul]
  have e : ∀ i j, (algebraMap ℤ ℝ (g i j) : ℝ) = en (ofSL g) i j := fun i j => rfl
  simp only [e]
  have c1 : (1 - Complex.I * (p : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have c2 : (1 - Complex.I * ((p * (den (ofSL g) a / den (ofSL g) b) : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have d1' : ((den (ofSL g) a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast d1
  have d2' : ((den (ofSL g) b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast d2
  have ed : (en (ofSL g) 1 0 : ℂ) * ((b - Complex.I * p * a) / (1 - Complex.I * p)) + en (ofSL g) 1 1 =
      (den (ofSL g) b : ℂ) * (1 - Complex.I * ((p * (den (ofSL g) a / den (ofSL g) b) : ℝ) : ℂ)) /
        (1 - Complex.I * p) := by
    push_cast
    field_simp
    simp only [den]
    push_cast
    ring
  have hnum : (en (ofSL g) 0 0 : ℂ) * ((b - Complex.I * p * a) / (1 - Complex.I * p)) + en (ofSL g) 0 1 =
      (den (ofSL g) b : ℂ) * ((mob (ofSL g) b : ℝ) - Complex.I *
        ((p * (den (ofSL g) a / den (ofSL g) b) : ℝ) : ℂ) * (mob (ofSL g) a : ℝ)) / (1 - Complex.I * p) := by
    simp only [mob]
    push_cast
    field_simp
    ring
  rw [ed, hnum, div_div_div_cancel_right₀ c1, mul_div_mul_left _ _ d2']

/-! ## 3. The three reflections -/

/-- The reflection `x ↦ −x`. -/
def r0 : G2 := ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩

/-- The reflection `x ↦ 1 − x`. -/
def r1 : G2 := ⟨!![-1, 1; 0, 1], !![-1, 1; 0, 1], by decide, by decide⟩

/-- The reflection `z ↦ 1/z̄` in the unit circle. -/
def r2 : G2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

theorem act_r0 (s : (ℝ × ℝ) × ℝ) : actC r0 s = ((-s.1.1, -s.1.2), -s.2) := by
  simp [actC, mob, den, en, sg, r0, Matrix.det_fin_two]

theorem act_r1 (s : (ℝ × ℝ) × ℝ) : actC r1 s = ((1 - s.1.1, 1 - s.1.2), -s.2) := by
  simp [actC, mob, den, en, sg, r1, Matrix.det_fin_two]
  constructor <;> ring

theorem act_r2 (s : (ℝ × ℝ) × ℝ) : actC r2 s = ((s.1.1⁻¹, s.1.2⁻¹), -(s.2 * (s.1.1 / s.1.2))) := by
  simp [actC, mob, den, en, sg, r2, Matrix.det_fin_two]

theorem r0_mul_self : r0 * r0 = 1 := by decide

theorem r1_mul_self : r1 * r1 = 1 := by decide

theorem r2_mul_self : r2 * r2 = 1 := by decide

theorem sg_r0 : sg r0 = -1 := by simp [sg, r0, Matrix.det_fin_two]

end RH.GravityLaw.GaussErgodic
