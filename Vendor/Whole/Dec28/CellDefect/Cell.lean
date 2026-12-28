import Vendor.Whole.Dec25.PositiveGeometry.Amplituhedron
import Vendor.Whole.Dec28.CellGap.CellGap

/-!
# The defect of the gluons on the cell of the positive Grassmannian

Tom, 2026-12-28: "I don't think you're going to figure this our until you start mapping defects in the amplitudhedron grassmanian"; "strong coupling should happened when two maases are close to tetoher and are exncahnge colour charge".

Two charges `0, 2` and the pair `1, 3` they exchange are the four columns of a point of `Gr(2, 4)`. The Plücker relation is `Δ₀₂Δ₁₃ = Δ₀₁Δ₂₃ + Δ₀₃Δ₁₂` (`all_eq`), so on the positive part `x = Δ₀₁Δ₂₃/Δ₀₂Δ₁₃` lies between 0 and 1 (`place_mem`), and every such `x` occurs (`place_onto`).

The two gluons going round are `x⁴ + (1 - x)⁴`. In the amplituhedron's theory, `N = 4`, four fermions and six scalars go round with them, and the sum is `(x + (1 - x))⁴ = 1` (`content_full`): the fourth power of the Plücker relation.

* **`defect_on_cell`**: the gluons alone fall short of that by `Δ₀₁Δ₂₃Δ₀₃Δ₁₂ (4 (Δ₀₂Δ₁₃)² - 2 Δ₀₁Δ₂₃Δ₀₃Δ₁₂)`. **`defect_pos`**: that is positive at every point of the positive part, and **`defect_zero_iff`**: on the closed part it vanishes exactly on the boundary.
* **`density_glue`**: against the cell's own form `dx/(x (1 - x))` it is `4 - 2 x (1 - x)`. The `4` is the defect, `2 x (1 - x)` the screening. **`defect_wins`**: at every point of the cell the first is at least eight times the second.
* **`cell_running`**: over the cell, with `f` fermions and `s` scalars in the adjoint, the integral is `11/3 - 2 f/3 - s/6`. `glue_parts`: for gluons alone `4 - 1/3`.
* **`flat_iff`**: it vanishes at every point only for four fermions and six scalars. `balanced_not_flat`: five and two give the integral zero and not the density.
* **`susy_flat`**: with 1, 2, 4 supersymmetries the sum is `x³ + (1 - x)³`, `x² + (1 - x)²`, `1` and the density `3`, `2`, `0`, the same all over the cell. Only the gluons alone have a screening that depends on the place.
* **`spin_rule`**: a pair of `N` spin states each, spin `(N - 1)/2`, gives `±((N - 1)² - 1/3)`.
* `screening_share`: at the place `x = q/(q + 1)` the screening is half the square of what a wave keeps of light at the step `q`; it is largest where that gap closes, at `45°`.

**Physics, not Lean**: that the sum over the states going round is the one of the two-particle cut of the one-loop amplitude of four gluons, that the integral is the coefficient of the running, and the names defect and screening for its two parts (Nielsen and Hughes). ym_gap's `OneLoopShells` names the `4 - 1/3` and leaves it out.

**Triviality check.** The identities are the binomial theorem for `x + (1 - x) = 1`. What the Grassmannian gives is that relation itself and the sign: positivity puts `x` between 0 and 1, and there the defect has one sign.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CellDefect

open Real Set MeasureTheory RH.PositiveGeometry RH.GrassmannJoin

/-! ### The cell -/

/-- The minor of two columns. -/
def pr (C : Matrix (Fin 2) (Fin 4) ℝ) (i j : Fin 4) : ℝ := minor C ![i, j]

/-- `Δ₀₁Δ₂₃`. -/
def near (C : Matrix (Fin 2) (Fin 4) ℝ) : ℝ := pr C 0 1 * pr C 2 3

/-- `Δ₀₃Δ₁₂`. -/
def far (C : Matrix (Fin 2) (Fin 4) ℝ) : ℝ := pr C 0 3 * pr C 1 2

/-- `Δ₀₂Δ₁₃`, the two charges against the exchanged pair. -/
def all (C : Matrix (Fin 2) (Fin 4) ℝ) : ℝ := pr C 0 2 * pr C 1 3

/-- **The Plücker relation**: the two ways to exchange add to the whole. -/
theorem all_eq (C : Matrix (Fin 2) (Fin 4) ℝ) : all C = near C + far C := plucker_three_term C 0 1 2 3 ![]

/-- Every ordered minor is positive: the open positive part. -/
def Pos (C : Matrix (Fin 2) (Fin 4) ℝ) : Prop := ∀ g : Fin 2 → Fin 4, StrictMono g → 0 < minor C g

lemma mono_pair {i j : Fin 4} (h : i < j) : StrictMono ![i, j] := by
  intro a b hab
  have h2 := Fin.lt_def.1 hab
  have hb2 := b.2
  have ha : a = 0 := Fin.ext (by show a.val = 0; omega)
  have hb : b = 1 := Fin.ext (by show b.val = 1; omega)
  subst ha; subst hb
  exact h

lemma pr_pos {C : Matrix (Fin 2) (Fin 4) ℝ} (hC : Pos C) {i j : Fin 4} (h : i < j) : 0 < pr C i j := hC _ (mono_pair h)

lemma pr_nonneg {C : Matrix (Fin 2) (Fin 4) ℝ} (hC : TNN C) {i j : Fin 4} (h : i < j) : 0 ≤ pr C i j := hC _ (mono_pair h)

lemma near_pos {C : Matrix (Fin 2) (Fin 4) ℝ} (hC : Pos C) : 0 < near C := mul_pos (pr_pos hC (by decide)) (pr_pos hC (by decide))
lemma far_pos {C : Matrix (Fin 2) (Fin 4) ℝ} (hC : Pos C) : 0 < far C := mul_pos (pr_pos hC (by decide)) (pr_pos hC (by decide))

/-- The place of the exchange on the cell. -/
def place (C : Matrix (Fin 2) (Fin 4) ℝ) : ℝ := near C / all C

/-- **On the positive part the place is between 0 and 1.** -/
theorem place_mem {C : Matrix (Fin 2) (Fin 4) ℝ} (hC : Pos C) : place C ∈ Ioo (0 : ℝ) 1 := by
  have h1 := near_pos hC
  have h2 := far_pos hC
  have h3 : 0 < all C := by rw [all_eq]; positivity
  exact ⟨div_pos h1 h3, by rw [place, div_lt_one h3, all_eq]; linarith⟩

lemma pr_rows (a b c d e f g h : ℝ) (i j : Fin 4) : pr !![a, b, c, d; e, f, g, h] i j = ![a, b, c, d] i * ![e, f, g, h] j - ![a, b, c, d] j * ![e, f, g, h] i := by
  unfold pr minor
  rw [Matrix.det_fin_two]; simp [Matrix.submatrix]

lemma rows_pos {a : ℝ} (a0 : 0 < a) (a1 : a < 1) {i j : Fin 4} (h : i < j) : 0 < (![1, 1, 1, 1] : Fin 4 → ℝ) i * (![0, a, 1, 2] : Fin 4 → ℝ) j - (![1, 1, 1, 1] : Fin 4 → ℝ) j * (![0, a, 1, 2] : Fin 4 → ℝ) i := by
  have e1 : ∀ k, (![1, 1, 1, 1] : Fin 4 → ℝ) k = 1 := fun k => by fin_cases k <;> rfl
  rw [e1, e1, one_mul, one_mul, sub_pos]
  have m : StrictMono (![0, a, 1, 2] : Fin 4 → ℝ) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · show (1 : ℝ) < 2; norm_num
  exact m h

/-- **Every place occurs.** -/
theorem place_onto {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ C, Pos C ∧ place C = x := by
  have h0 := hx.1
  have h1 := hx.2
  set a := 2 * x / (1 + x) with ha
  have a0 : 0 < a := by positivity
  have a1 : a < 1 := by rw [ha, div_lt_one (by linarith)]; linarith
  refine ⟨!![1, 1, 1, 1; 0, a, 1, 2], fun g hg => ?_, ?_⟩
  · have e : g = ![g 0, g 1] := by ext i; fin_cases i <;> rfl
    have hlt : g 0 < g 1 := hg (by decide)
    rw [e]
    show 0 < pr _ (g 0) (g 1)
    rw [pr_rows]
    exact rows_pos a0 a1 hlt
  · unfold place near all
    simp only [pr_rows]
    simp
    rw [ha]; field_simp; ring

/-! ### What goes round -/

/-- Two gluons, `f` fermions and `s` scalars going round, at the place `x`. -/
def content (f s x : ℝ) : ℝ := x ^ 4 + (1 - x) ^ 4 + f * (x ^ 3 * (1 - x) + x * (1 - x) ^ 3) + s * (x ^ 2 * (1 - x) ^ 2)

/-- **The amplituhedron's theory**: the sum is the fourth power of `x + (1 - x)`. -/
theorem content_full (x : ℝ) : content 4 6 x = 1 := by unfold content; ring

/-- **The defect on the cell**, in minors: the fourth power of the whole less the two gluons. -/
theorem defect_on_cell (C : Matrix (Fin 2) (Fin 4) ℝ) : all C ^ 4 - (near C ^ 4 + far C ^ 4) = near C * far C * (4 * all C ^ 2 - 2 * (near C * far C)) := by
  rw [all_eq]; ring

/-- **It is positive at every point of the positive part.** -/
theorem defect_pos {C : Matrix (Fin 2) (Fin 4) ℝ} (hC : Pos C) : 0 < all C ^ 4 - (near C ^ 4 + far C ^ 4) := by
  have h1 := near_pos hC
  have h2 := far_pos hC
  rw [defect_on_cell, all_eq]
  have : 0 < 4 * (near C + far C) ^ 2 - 2 * (near C * far C) := by nlinarith [mul_pos h1 h2]
  positivity

/-- **On the closed part it vanishes exactly on the boundary**, where one of the four neighbouring minors is zero. -/
theorem defect_zero_iff {C : Matrix (Fin 2) (Fin 4) ℝ} (hC : TNN C) : all C ^ 4 - (near C ^ 4 + far C ^ 4) = 0 ↔ (pr C 0 1 = 0 ∨ pr C 2 3 = 0) ∨ pr C 0 3 = 0 ∨ pr C 1 2 = 0 := by
  have h1 : 0 ≤ near C := mul_nonneg (pr_nonneg hC (by decide)) (pr_nonneg hC (by decide))
  have h2 : 0 ≤ far C := mul_nonneg (pr_nonneg hC (by decide)) (pr_nonneg hC (by decide))
  rw [defect_on_cell, all_eq, ← mul_eq_zero, ← mul_eq_zero]
  show _ ↔ near C = 0 ∨ far C = 0
  constructor
  · intro h
    rcases h1.eq_or_lt with a | a
    · exact Or.inl a.symm
    rcases h2.eq_or_lt with b | b
    · exact Or.inr b.symm
    have : 0 < 4 * (near C + far C) ^ 2 - 2 * (near C * far C) := by nlinarith [mul_pos a b]
    exact absurd h (by positivity)
  · rintro h
    rcases h with h | h <;> rw [h] <;> ring

/-! ### Against the form of the cell -/

/-- What the sum falls short of 1 by, against `dx/(x (1 - x))`. -/
def density (f s x : ℝ) : ℝ := (1 - content f s x) / (x * (1 - x))

theorem density_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (f s : ℝ) : density f s x = 4 - 2 * (x * (1 - x)) - f * (x ^ 2 + (1 - x) ^ 2) - s * (x * (1 - x)) := by
  have h0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  unfold density content
  rw [div_eq_iff (mul_ne_zero h0 h1)]; ring

/-- **Gluons alone**: the defect `4`, less the screening `2 x (1 - x)`. -/
theorem density_glue {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : density 0 0 x = 4 - 2 * (x * (1 - x)) := by rw [density_eq hx]; ring

/-- The same at a point of the positive Grassmannian. -/
theorem density_at {C : Matrix (Fin 2) (Fin 4) ℝ} (hC : Pos C) : density 0 0 (place C) = (all C ^ 4 - (near C ^ 4 + far C ^ 4)) / (near C * far C * all C ^ 2) := by
  have h1 := near_pos hC
  have h2 := far_pos hC
  have h3 : 0 < near C + far C := by positivity
  rw [density_glue (place_mem hC), defect_on_cell]
  unfold place
  rw [all_eq]; field_simp; ring

lemma quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]

/-- **At every point of the cell the defect is at least eight times the screening**, and `7/2` is left; that is reached only in the middle. -/
theorem defect_wins {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 8 * (2 * (x * (1 - x))) ≤ 4 ∧ 7 / 2 ≤ density 0 0 x ∧ density 0 0 x < 4 ∧ (density 0 0 x = 7 / 2 ↔ x = 1 / 2) := by
  have h := quarter x
  have h0 : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  rw [density_glue hx]
  refine ⟨by linarith, by linarith, by linarith, fun e => ?_, fun e => by rw [e]; norm_num⟩
  have : (x - 1 / 2) ^ 2 = 0 := by nlinarith
  have := pow_eq_zero_iff two_ne_zero |>.1 this
  linarith

lemma over_cell (f s : ℝ) : ∫ x in (0 : ℝ)..1, density f s x = ∫ x in (0 : ℝ)..1, (4 - 2 * (x * (1 - x)) - f * (x ^ 2 + (1 - x) ^ 2) - s * (x * (1 - x))) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => density_eq hx f s

lemma prim (f s : ℝ) (x : ℝ) : HasDerivAt (fun x : ℝ => 4 * x - 2 * (x ^ 2 / 2 - x ^ 3 / 3) - f * (x ^ 3 / 3 - (1 - x) ^ 3 / 3) - s * (x ^ 2 / 2 - x ^ 3 / 3)) (4 - 2 * (x * (1 - x)) - f * (x ^ 2 + (1 - x) ^ 2) - s * (x * (1 - x))) x := by
  have a1 := hasDerivAt_id x
  have a2 := (a1.pow 2).div_const 2
  have a3 := (a1.pow 3).div_const 3
  have a4 := (((hasDerivAt_const x (1 : ℝ)).sub a1).pow 3).div_const 3
  refine ((((a1.const_mul 4).sub ((a2.sub a3).const_mul 2)).sub ((a3.sub a4).const_mul f)).sub ((a2.sub a3).const_mul s)).congr_deriv ?_
  simp; ring

/-- **Over the cell**, with `f` fermions and `s` scalars in the adjoint: `11/3 - 2f/3 - s/6`. -/
theorem cell_running (f s : ℝ) : ∫ x in (0 : ℝ)..1, density f s x = 11 / 3 - 2 / 3 * f - 1 / 6 * s := by
  rw [over_cell, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => prim f s x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- **The two parts for gluons alone**: the defect `4` and the screening `1/3`. -/
theorem glue_parts : ∫ x in (0 : ℝ)..1, density 0 0 x = 11 / 3 ∧ (∫ _ in (0 : ℝ)..1, (4 : ℝ)) = 4 ∧ ∫ x in (0 : ℝ)..1, 2 * (x * (1 - x)) = 1 / 3 := by
  refine ⟨by rw [cell_running]; ring, by simp, ?_⟩
  have h : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * (x ^ 2 / 2 - x ^ 3 / 3)) (2 * (x * (1 - x))) x := fun x => by
    refine ((((hasDerivAt_id x).pow 2).div_const 2).sub (((hasDerivAt_id x).pow 3).div_const 3)).const_mul 2 |>.congr_deriv ?_
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- **Flat at every point only for the amplituhedron's theory.** -/
theorem flat_iff (f s : ℝ) : (∀ x ∈ Ioo (0 : ℝ) 1, density f s x = 0) ↔ f = 4 ∧ s = 6 := by
  constructor
  · intro h
    have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 := h (1 / 4) ⟨by norm_num, by norm_num⟩
    rw [density_eq ⟨by norm_num, by norm_num⟩] at h1 h2
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ x _
    unfold density; rw [content_full]; simp

/-- Five fermions and two scalars: nothing over the whole cell, and not nothing at a point. -/
theorem balanced_not_flat : ∫ x in (0 : ℝ)..1, density 5 2 x = 0 ∧ density 5 2 (1 / 2) ≠ 0 := by
  refine ⟨by rw [cell_running]; norm_num, ?_⟩
  rw [density_eq ⟨by norm_num, by norm_num⟩]; norm_num

/-- **With supersymmetry the defect is the same all over the cell**: `3`, `2` and `0`. -/
theorem susy_flat {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (content 1 0 x = x ^ 3 + (1 - x) ^ 3 ∧ density 1 0 x = 3) ∧ (content 2 2 x = x ^ 2 + (1 - x) ^ 2 ∧ density 2 2 x = 2) ∧ content 4 6 x = 1 ∧ density 4 6 x = 0 := by
  refine ⟨⟨by unfold content; ring, by rw [density_eq hx]; ring⟩, ⟨by unfold content; ring, by rw [density_eq hx]; ring⟩, content_full x, ?_⟩
  exact (flat_iff 4 6).2 ⟨rfl, rfl⟩ x hx

/-- **The rule for the spin `(N - 1)/2`**: what one more pair adds, for `N = 1, 2` and, against the bare cell, `N = 3`: the sign, times `(N - 1)²` for the defect less `1/3` for the screening. -/
theorem spin_rule :
    (∫ x in (0 : ℝ)..1, density 0 2 x) - ∫ x in (0 : ℝ)..1, density 0 0 x = ((1 - 1) ^ 2 - 1 / 3) ∧
      (∫ x in (0 : ℝ)..1, density 1 0 x) - ∫ x in (0 : ℝ)..1, density 0 0 x = -((2 - 1) ^ 2 - 1 / 3) ∧
        ∫ x in (0 : ℝ)..1, density 0 0 x = (3 - 1) ^ 2 - 1 / 3 := by
  simp only [cell_running]; norm_num

/-- **The screening at the place `q/(q + 1)`** is half the square of what a wave keeps of light at the step `q`, `sin` of twice the stage of the cell. -/
theorem screening_share {q : ℝ} (hq : 0 < q) : 2 * (q / (q + 1) * (1 - q / (q + 1))) = sin (2 * arctan √q) ^ 2 / 2 := by
  rw [← RH.CellGap.share_on_cell hq, div_pow, mul_pow, sq_sqrt hq.le]
  field_simp; ring

end RH.CellDefect

end
