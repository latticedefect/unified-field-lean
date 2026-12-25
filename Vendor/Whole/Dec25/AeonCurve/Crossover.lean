import Vendor.Whole.Dec14.FreyStitch.FreyStitch

/-!
# Penrose's crossover is a point of order two on the universe's elliptic curve

Tom, 2026-12-25: "can we look up more hardcore penrose math and science and apply it here", "look up penrose stuff".

**Penrose.** In conformal cyclic cosmology the conformal factors of two consecutive aeons satisfy `Ω̂ Ω̌ = −1` (the reciprocal
hypothesis; P. Tod, arXiv:1309.7248 and arXiv:2202.10864). For a universe with radiation and a cosmological constant the next aeon's
scale factor is then `−1/a` in the units where the two constants agree, and Friedmann's equation is unchanged.

**What the tree had.** `RH.GravityLaw.Friedmann.einstein_inversion_same_iff` (`a ↦ 1/a`), `einstein_neg_iff` (`a ↦ −a`, Boyle and
Turok's sheet swap), `RH.CongruentNumber.finrank_cn_two`, and `RH.DensityFunctional.curveL_one_ne_zero_iff_finite` (from the rank
statement of Birch and Swinnerton-Dyer).

**The join** (this file: the curve and the two translations; `Epochs.lean`: Einstein's equations, the rational epochs, the `L`-function). In those units Friedmann's equation is `a'² = a⁴ − K a² + 1` (`Epoch`, `constraint_iff_epoch`): the pairs `(a, a')` are
the points of a curve of genus one.

* `epochPoint`: with `X = 2(a' + a²) − K`, `Y = 2aX` it is the Frey curve `y² = x(x − (2 − K))(x + (2 + K))`, of the triple
  `(2 − K) + (2 + K) = 4`. The points `0` and `scri = (0, 0)` are the two infinities; `bang = (2 − K, 0)` is the big bang
  (`epochPoint_bang`).
* **`epochPoint_crossover`**: Penrose's crossover `(a, a') ↦ (−1/a, a'/a²)` is the translation by `bang`, a point of order two
  (`bang_add_bang`). `epochPoint_sheet`: the sheet swap `(a, a') ↦ (−a, −a')` is the translation by `scri`, of order two as well.
* `crossover_universe`: `−1/a` solves Einstein's equations with the same constants. `dust_iff`: with a dust term `μ a` the quartic keeps
  the symmetry only for `μ = 0`, which is Penrose's requirement that rest mass fades out.
* **`curveL_one_eq_zero_iff_infinite`**: for rational `K ≠ ±2` the universe has infinitely many rational epochs exactly when the
  `L`-function of its curve vanishes at `1`. (`K = ±2` are the singular curves; `K = 2` is Einstein's static universe.)
* **`flat_epochs`**, `flat_curveL_ne_zero`: in the flat universe the only rational epoch is the big bang. This is Fermat's theorem on
  `x⁴ + y⁴ = z²`, the curve is the congruent-number curve of `2` (`aeonCurve_zero`), and its `L`-value at `1` is not zero.

**Triviality check.** `epochPoint_crossover` is an identity between the group law of the curve and a map defined without it; it is not
true by construction. That the crossover commutes with the flow makes it a translation of the complex torus; the content here is which
point it is, and that it is rational. `curveL_one_eq_zero_iff_infinite` is `curveL_one_ne_zero_iff_finite` carried through the bijection
`exists_epoch`; all its depth is in that theorem.

What is not here: a rational epoch is a statement about the pair `(a, a')` in the units where the radiation constant equals the
cosmological constant, and has no known physical meaning. The length of an aeon in conformal time, `∫₀^∞ da/√(a⁴ − K a² + 1)`, is a
rational multiple of `L(E, 1)` in every rank-zero case computed (`K = 0`: twice `L(E, 1)`); that is computation, not a theorem here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AeonCurve

open WeierstrassCurve WeierstrassCurve.Affine RH.FreyStitch

/-! ## 1. The epochs -/

section Algebra

variable {F : Type*} [Field F] {K x y : F}

/-- The epochs of the universe of curvature `K`: pairs `(a, a')` with `a'² = a⁴ − K a² + 1`. -/
def Epoch (K x y : F) : Prop := y ^ 2 = x ^ 4 - K * x ^ 2 + 1

/-- Penrose's crossover to the next aeon: `a ↦ −1/a`, so `a' ↦ a'/a²`. -/
theorem Epoch.crossover (h : Epoch K x y) (hx : x ≠ 0) : Epoch K (-1 / x) (y / x ^ 2) := by
  unfold Epoch at *
  field_simp
  linear_combination h

/-- Boyle and Turok's sheet swap: `a ↦ −a`, so `a' ↦ −a'`. -/
theorem Epoch.sheet (h : Epoch K x y) : Epoch K (-x) (-y) := by
  unfold Epoch at *
  linear_combination h

theorem epoch_bang (K : F) : Epoch K 0 1 := by
  unfold Epoch; ring

/-- The curve of the universe of curvature `K`: the Frey curve of `(2 − K) + (2 + K) = 4`. -/
abbrev aeonCurve (K : F) : WeierstrassCurve F := freyAB (2 - K) (2 + K)

theorem aeonCurve_isElliptic (h2 : (2 : F) ≠ 0) (hm : 2 - K ≠ 0) (hp : 2 + K ≠ 0) : (aeonCurve K).IsElliptic := by
  refine (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr ?_)
  rw [freyAB_Δ]
  have e : 16 * ((2 - K) * (2 + K) * (2 - K + (2 + K))) ^ 2 = 2 ^ 8 * ((2 - K) * (2 + K)) ^ 2 := by ring
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ (mul_ne_zero hm hp))

theorem ne_of_isElliptic [hE : (aeonCurve K).IsElliptic] : (2 : F) ≠ 0 ∧ 2 - K ≠ 0 ∧ 2 + K ≠ 0 := by
  have h := ((isElliptic_iff _).mp hE).ne_zero
  rw [freyAB_Δ] at h
  have e : 16 * ((2 - K) * (2 + K) * (2 - K + (2 + K))) ^ 2 = 2 ^ 8 * ((2 - K) * (2 + K)) ^ 2 := by ring
  rw [e] at h
  refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> apply h <;> rw [h0] <;> ring

/-- The first coordinate of an epoch on the curve. -/
def epX (K x y : F) : F := 2 * (y + x ^ 2) - K

theorem epoch_factor (h : Epoch K x y) : (y + x ^ 2) ^ 2 - 1 = x ^ 2 * epX K x y := by
  unfold epX
  unfold Epoch at h
  linear_combination h

theorem epX_ne_zero (hm : 2 - K ≠ 0) (hp : 2 + K ≠ 0) (h : Epoch K x y) : epX K x y ≠ 0 := by
  intro h0
  have h1 := epoch_factor h
  rw [h0] at h1
  unfold epX at h0
  refine mul_ne_zero hm hp ?_
  linear_combination (-4) * h1 + (2 * (y + x ^ 2) + K) * h0

theorem epoch_equation (h : Epoch K x y) :
    (aeonCurve K).toAffine.Equation (epX K x y) (2 * x * epX K x y) := by
  have h1 := epoch_factor h
  rw [equation_iff]
  simp only [aeonCurve, freyAB]
  have e : epX K x y = 2 * (y + x ^ 2) - K := rfl
  generalize epX K x y = X at *
  obtain rfl : K = 2 * (y + x ^ 2) - X := by linear_combination e
  linear_combination (-4 * X) * h1

variable [(aeonCurve K).IsElliptic]

/-- The point of the curve at an epoch. -/
def epochPoint (h : Epoch K x y) : (aeonCurve K).toAffine.Point := .mk (epoch_equation h)

theorem bang_equation (K : F) : (aeonCurve K).toAffine.Equation (2 - K) 0 := by
  rw [equation_iff]; simp only [aeonCurve, freyAB]; ring

theorem scri_equation (K : F) : (aeonCurve K).toAffine.Equation 0 0 := by
  rw [equation_iff]; simp only [aeonCurve, freyAB]; ring

/-- The big bang, `(2 − K, 0)`. -/
def bang (K : F) [(aeonCurve K).IsElliptic] : (aeonCurve K).toAffine.Point := .mk (bang_equation K)

/-- One of the two infinities, `(0, 0)`; the other is the origin of the group. -/
def scri (K : F) [(aeonCurve K).IsElliptic] : (aeonCurve K).toAffine.Point := .mk (scri_equation K)

theorem mk_eq {W : WeierstrassCurve F} [W.IsElliptic] {x₁ y₁ x₂ y₂ : F} {h₁ : W.toAffine.Equation x₁ y₁}
    {h₂ : W.toAffine.Equation x₂ y₂} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (Point.mk h₁ : W.toAffine.Point) = Point.mk h₂ := by
  subst hx hy; rfl

theorem some_eq {W : WeierstrassCurve.Affine F} {x₁ y₁ x₂ y₂ : F} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) : (Point.some _ _ h₁ : W.Point) = Point.some _ _ h₂ := by
  subst hx hy; rfl

/-- **The big bang `a = 0`, `a' = 1` is the point `bang`.** -/
theorem epochPoint_bang : epochPoint (epoch_bang K) = bang K :=
  mk_eq (by unfold epX; ring) (by ring)

/-! ## 2. The crossover and the sheet swap are translations -/

variable [DecidableEq F]

theorem mk_add_mk {W : WeierstrassCurve F} [W.IsElliptic] {x₁ y₁ x₂ y₂ x₃ y₃ : F} {h₁ : W.toAffine.Equation x₁ y₁}
    {h₂ : W.toAffine.Equation x₂ y₂} {h₃ : W.toAffine.Equation x₃ y₃} (hne : x₁ ≠ x₂) {l : F}
    (hl : y₁ - y₂ = l * (x₁ - x₂)) (hx : l ^ 2 + W.a₁ * l - W.a₂ - x₁ - x₂ = x₃)
    (hy : -(l * (x₃ - x₁) + y₁) - W.a₁ * x₃ - W.a₃ = y₃) :
    (Point.mk h₁ + Point.mk h₂ : W.toAffine.Point) = Point.mk h₃ := by
  have hs : W.toAffine.slope x₁ x₂ y₁ y₂ = l := by
    rw [slope_of_X_ne hne, div_eq_iff (sub_ne_zero.2 hne), hl]
  have hX : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) = x₃ := by rw [hs, ← hx]; rfl
  have hY : W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) = y₃ := by
    rw [addY, negAddY, hX, hs, ← hy]; rfl
  have h3 : (Point.mk h₁ + Point.mk h₂ : W.toAffine.Point) = _ := Point.add_of_X_ne hne
  rw [h3]
  exact some_eq hX hY

/-- **Penrose's crossover is the translation by the big bang**: `(a, a') ↦ (−1/a, a'/a²)` is `P ↦ P + bang` on the universe's curve. -/
theorem epochPoint_crossover (h : Epoch K x y) (hx : x ≠ 0) :
    epochPoint h + bang K = epochPoint (h.crossover hx) := by
  obtain ⟨h2, hm, hp⟩ := ne_of_isElliptic (K := K)
  have h1 := epoch_factor h
  have hH : y ^ 2 - (x ^ 4 - K * x ^ 2 + 1) = 0 := sub_eq_zero.2 h
  have hne : epX K x y ≠ 2 - K := by
    intro h0
    have hw : y + x ^ 2 = 1 := by
      have : 2 * (y + x ^ 2 - 1) = 0 := by unfold epX at h0; linear_combination h0
      linear_combination (mul_eq_zero.1 this).resolve_left h2
    rw [hw, one_pow, sub_self] at h1
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact hx (pow_eq_zero_iff two_ne_zero |>.1 h3)
    · exact epX_ne_zero hm hp h h3
  refine mk_add_mk hne (l := (y + x ^ 2 + 1) / x) ?_ ?_ ?_
  · unfold epX at h1 ⊢
    field_simp
    linear_combination (-2) * h1
  · simp only [aeonCurve, freyAB, epX]
    rw [← sub_eq_zero]
    have e : ((y + x ^ 2 + 1) / x) ^ 2 + 0 * ((y + x ^ 2 + 1) / x) - (2 + K - (2 - K)) - (2 * (y + x ^ 2) - K) - (2 - K) -
        (2 * (y / x ^ 2 + (-1 / x) ^ 2) - K) = (y ^ 2 - (x ^ 4 - K * x ^ 2 + 1)) / x ^ 2 := by
      field_simp; ring
    rw [e, hH, zero_div]
  · simp only [aeonCurve, freyAB, epX]
    rw [← sub_eq_zero]
    have e : -((y + x ^ 2 + 1) / x * (2 * (y / x ^ 2 + (-1 / x) ^ 2) - K - (2 * (y + x ^ 2) - K)) + 2 * x * (2 * (y + x ^ 2) - K)) -
        0 * (2 * (y / x ^ 2 + (-1 / x) ^ 2) - K) - 0 - 2 * (-1 / x) * (2 * (y / x ^ 2 + (-1 / x) ^ 2) - K) =
        (2 * x ^ 2 - 2) * (y ^ 2 - (x ^ 4 - K * x ^ 2 + 1)) / x ^ 3 := by
      field_simp; ring
    rw [e, hH, mul_zero, zero_div]

/-- **Boyle and Turok's sheet swap is the translation by the other infinity**: `(a, a') ↦ (−a, −a')` is `P ↦ P + scri`. -/
theorem epochPoint_sheet (h : Epoch K x y) : epochPoint h + scri K = epochPoint h.sheet := by
  obtain ⟨-, hm, hp⟩ := ne_of_isElliptic (K := K)
  refine mk_add_mk (epX_ne_zero hm hp h) (l := 2 * x) ?_ ?_ ?_
  · ring
  · simp only [aeonCurve, freyAB, epX]; ring
  · simp only [aeonCurve, freyAB, epX]; ring

/-- The big bang is a point of order two. -/
theorem bang_add_bang : bang K + bang K = 0 :=
  Point.add_self_of_Y_eq (by simp [negY, aeonCurve, freyAB])

theorem scri_add_scri : scri K + scri K = 0 :=
  Point.add_self_of_Y_eq (by simp [negY, aeonCurve, freyAB])

omit [DecidableEq F] in
theorem bang_ne_zero : bang K ≠ 0 := Point.some_ne_zero _

omit [DecidableEq F] in
theorem bang_ne_scri : bang K ≠ scri K := by
  intro h
  have h1 : (2 - K = 0 ∧ (0 : F) = 0) := by simpa [bang, scri, Point.mk] using h
  exact (ne_of_isElliptic (K := K)).2.1 h1.1

/-- **Two crossovers are the identity**: after two aeons the universe is where it was. -/
theorem two_crossovers (P : (aeonCurve K).toAffine.Point) : P + bang K + bang K = P := by
  rw [add_assoc, bang_add_bang, add_zero]

/-! ## 3. Every point is an epoch or an infinity -/

omit [DecidableEq F] in
theorem exists_epoch (P : (aeonCurve K).toAffine.Point) :
    P = 0 ∨ P = scri K ∨ ∃ p : {p : F × F // Epoch K p.1 p.2}, epochPoint p.2 = P := by
  obtain ⟨h2, -, -⟩ := ne_of_isElliptic (K := K)
  rcases P with _ | ⟨X, Y, hP⟩
  · exact Or.inl rfl
  refine Or.inr ?_
  have hE := (equation_iff _ _).1 hP.1
  simp only [aeonCurve, freyAB] at hE
  by_cases hX : X = 0
  · subst hX
    have hY : Y = 0 := by
      have : Y ^ 2 = 0 := by linear_combination hE
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    subst hY
    exact Or.inl rfl
  · refine Or.inr ⟨⟨(Y / (2 * X), (X + K) / 2 - (Y / (2 * X)) ^ 2), ?_⟩, ?_⟩
    · show ((X + K) / 2 - (Y / (2 * X)) ^ 2) ^ 2 = (Y / (2 * X)) ^ 4 - K * (Y / (2 * X)) ^ 2 + 1
      have e : ((X + K) / 2 - (Y / (2 * X)) ^ 2) ^ 2 - ((Y / (2 * X)) ^ 4 - K * (Y / (2 * X)) ^ 2 + 1) =
          -(Y ^ 2 - X * (X + K - 2) * (X + K + 2)) / (4 * X) := by
        have h4 : (4 : F) ≠ 0 := by
          rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
        field_simp; ring
      rw [← sub_eq_zero, e]
      have : Y ^ 2 - X * (X + K - 2) * (X + K + 2) = 0 := by linear_combination hE
      rw [this, neg_zero, zero_div]
    · refine mk_eq (h₂ := hP.1) ?_ ?_
      · show 2 * ((X + K) / 2 - (Y / (2 * X)) ^ 2 + (Y / (2 * X)) ^ 2) - K = X
        field_simp; ring
      · show 2 * (Y / (2 * X)) * (2 * ((X + K) / 2 - (Y / (2 * X)) ^ 2 + (Y / (2 * X)) ^ 2) - K) = Y
        field_simp; ring

omit [DecidableEq F] in
theorem epochPoint_injective :
    Function.Injective fun p : {p : F × F // Epoch K p.1 p.2} => epochPoint p.2 := by
  obtain ⟨h2, hm, hp⟩ := ne_of_isElliptic (K := K)
  rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ he
  have h1 : epX K x y = epX K x' y' ∧ 2 * x * epX K x y = 2 * x' * epX K x' y' := by
    simpa [epochPoint, Point.mk] using he
  have hX := epX_ne_zero hm hp h'
  have hxx : x = x' := by
    have h3 := h1.2
    rw [h1.1] at h3
    exact mul_left_cancel₀ h2 (mul_right_cancel₀ hX h3)
  subst hxx
  have hyy : y = y' := by
    have h3 := h1.1
    unfold epX at h3
    exact mul_left_cancel₀ h2 (by linear_combination h3)
  subst hyy
  rfl

omit [DecidableEq F] in
/-- The curve has finitely many points exactly when the universe has finitely many epochs over the field. -/
theorem finite_point_iff : Finite (aeonCurve K).toAffine.Point ↔ {p : F × F | Epoch K p.1 p.2}.Finite := by
  constructor
  · intro _
    exact Set.finite_coe_iff.1 (Finite.of_injective _ (epochPoint_injective (K := K)))
  · intro h
    have : Finite {p : F × F // Epoch K p.1 p.2} := Set.finite_coe_iff.2 h
    have h3 : (Set.univ : Set (aeonCurve K).toAffine.Point) ⊆
        {0, scri K} ∪ Set.range fun p : {p : F × F // Epoch K p.1 p.2} => epochPoint p.2 := by
      intro P _
      rcases exists_epoch P with h0 | h0 | ⟨p, hp⟩
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr h0)
      · exact Or.inr ⟨p, hp⟩
    exact Set.finite_univ_iff.1 (((Set.toFinite _).union (Set.finite_range _)).subset h3)

end Algebra

end RH.AeonCurve

#print axioms RH.AeonCurve.epochPoint_bang
#print axioms RH.AeonCurve.epochPoint_crossover
#print axioms RH.AeonCurve.epochPoint_sheet
#print axioms RH.AeonCurve.bang_add_bang
#print axioms RH.AeonCurve.scri_add_scri
#print axioms RH.AeonCurve.two_crossovers
#print axioms RH.AeonCurve.exists_epoch
#print axioms RH.AeonCurve.finite_point_iff
