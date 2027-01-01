import Vendor.Whole.Jan01.QuarkFirst.Walk
import Vendor.Whole.Dec27.ColourOrbits.QuarkLink

/-!
# The averages of `SU(3)` against a class function obey the walk

`Fn p q g = g₀₀ᵖ · (conj g₂₂)^q`, and for a continuous class function `c` on `SU(3)`, `L c p q = ∫ c · Fn p q`.

* `turn_zero`: turning `g` by a one-parameter group does not change `∫ c f`, so the derivative of `f` along `[X, g]` has average `0`; over the complex numbers also for
  `X = E_ij` (`average_zero`).
* **`trace_step`**: `∫ c · tr g · Fn p q` is the sum of `L c` over the three neighbours that a quark gives, with the weights of `Walk.lean`. **`trace_conj_step`**: the same for an
  antiquark. They are three such derivatives, unitarity and `det g = 1`; no characters are used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.QuarkFirst

open MeasureTheory StatementsV3 RH.TransferOperator
open scoped ComplexConjugate Matrix

/-- `SU(3)`. -/
abbrev Su : Type := SUN 3
/-- A table of nine complex numbers. -/
abbrev Tab : Type := Fin 3 → Fin 3 → ℂ

/-- The entries. -/
def en (g : Su) : Tab := fun i j => (g : Matrix (Fin 3) (Fin 3) ℂ) i j

theorem continuous_en (i j : Fin 3) : Continuous fun g : Su => en g i j := continuous_subtype_val.matrix_elem i j

theorem en_mul (g h : Su) (i j : Fin 3) : en (g * h) i j = ∑ k, en g i k * en h k j := rfl

theorem en_inv (g : Su) (i j : Fin 3) : en g⁻¹ i j = conj (en g j i) := rfl

theorem mul_star_self' (g : Su) : (g : Matrix (Fin 3) (Fin 3) ℂ) * star (g : Matrix (Fin 3) (Fin 3) ℂ) = 1 := Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1
theorem star_mul_self' (g : Su) : star (g : Matrix (Fin 3) (Fin 3) ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1
theorem det_one (g : Su) : (g : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 g.2).2

/-- The minor of the first two rows and columns. -/
def mi (M : Tab) : ℂ := M 0 0 * M 1 1 - M 0 1 * M 1 0

theorem star_eq_adj (g : Su) : star (g : Matrix (Fin 3) (Fin 3) ℂ) = (g : Matrix (Fin 3) (Fin 3) ℂ).adjugate := by
  have h1 : (g : Matrix (Fin 3) (Fin 3) ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ).adjugate = 1 := by rw [Matrix.mul_adjugate, det_one, one_smul]
  calc star (g : Matrix (Fin 3) (Fin 3) ℂ) = star (g : Matrix (Fin 3) (Fin 3) ℂ) * ((g : Matrix (Fin 3) (Fin 3) ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ).adjugate) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, star_mul_self', one_mul]

theorem conj_22 (g : Su) : conj (en g 2 2) = mi (en g) := by
  have h := congrFun (congrFun (star_eq_adj g) 2) 2
  rw [Matrix.adjugate_fin_three] at h
  simpa [Matrix.star_apply, mi, en] using h

theorem conj_11 (g : Su) : conj (en g 1 1) = en g 0 0 * en g 2 2 - en g 0 2 * en g 2 0 := by
  have h := congrFun (congrFun (star_eq_adj g) 1) 1
  rw [Matrix.adjugate_fin_three] at h
  simpa [Matrix.star_apply, en] using h

/-- The determinant along the last column. -/
theorem det_row (g : Su) : en g 2 2 * mi (en g) = 1 + en g 1 2 * (en g 0 0 * en g 2 1 - en g 0 1 * en g 2 0) - en g 0 2 * (en g 1 0 * en g 2 1 - en g 1 1 * en g 2 0) := by
  have h := det_one g
  rw [Matrix.det_fin_three] at h
  unfold mi en
  linear_combination h

/-- `g₀₀ᵖ (conj g₂₂)^q`, the second factor as a minor. -/
def Fm (p q : ℕ) (M : Tab) : ℂ := M 0 0 ^ p * mi M ^ q

/-- The function of the colour `(p, q)`. -/
def Fn (p q : ℕ) (g : Su) : ℂ := Fm p q (en g)

theorem Fn_eq (p q : ℕ) (g : Su) : Fn p q g = en g 0 0 ^ p * conj (en g 2 2) ^ q := by unfold Fn Fm; rw [conj_22]

theorem continuous_mi : Continuous fun g : Su => mi (en g) := by
  unfold mi
  exact ((continuous_en 0 0).mul (continuous_en 1 1)).sub ((continuous_en 0 1).mul (continuous_en 1 0))

theorem continuous_Fn (p q : ℕ) : Continuous (Fn p q) := ((continuous_en 0 0).pow p).mul (continuous_mi.pow q)

/-- A continuous class function. -/
structure Cl (c : Su → ℂ) : Prop where
  cont : Continuous c
  cls : ∀ h g, c (h * g * h⁻¹) = c g

theorem ic {f : Su → ℂ} (hf : Continuous f) : Integrable f (sunHaar 3) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The average of the colour `(p, q)`. -/
def L (c : Su → ℂ) (p q : ℕ) : ℂ := ∫ g, c g * Fn p q g ∂sunHaar 3

/-- The Haar measure does not see a conjugation. -/
theorem integral_conj_eq (h : Su) (f : Su → ℂ) : ∫ g, f (h * g * h⁻¹) ∂sunHaar 3 = ∫ g, f g ∂sunHaar 3 :=
  (integral_mul_right_eq_self (μ := sunHaar 3) (fun g => f g) h⁻¹ |>.symm ▸ integral_mul_left_eq_self (μ := sunHaar 3) (fun g => f (g * h⁻¹)) h)

/-! ## One-parameter groups -/

/-- The turn in the plane `(i, j)` with the cosine `C`, the sine `S` and the phase `ζ`. -/
def ro (i j : Fin 3) (ζ C S : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun k l =>
  if k = l then (if k = i ∨ k = j then C else 1) else if k = i ∧ l = j then ζ * S else if k = j ∧ l = i then -(conj ζ * S) else 0

/-- Its derivative along the turn. -/
def rd (i j : Fin 3) (ζ C S : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun k l =>
  if k = l then (if k = i ∨ k = j then -S else 0) else if k = i ∧ l = j then ζ * C else if k = j ∧ l = i then -(conj ζ * C) else 0

/-- What it is to first order. -/
def Xe (i j : Fin 3) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun k l => if k = i ∧ l = j then ζ else if k = j ∧ l = i then -conj ζ else 0

theorem ro_mem {i j : Fin 3} (hij : i ≠ j) {ζ C S : ℂ} (hζ : ζ * conj ζ = 1) (hC : conj C = C) (hS : conj S = S) (h : C * C + S * S = 1) :
    ro i j ζ C S ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext k l
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.star_apply, ro, Matrix.one_apply, Complex.star_def]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases k <;> fin_cases l <;> simp [hC, hS] <;> first | ring1 | linear_combination h + S ^ 2 * hζ)
  · rw [Matrix.det_fin_three]
    simp only [ro]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp <;> linear_combination h + S ^ 2 * hζ)

theorem rd_eq {i j : Fin 3} (hij : i ≠ j) {ζ C S : ℂ} (hζ : ζ * conj ζ = 1) : rd i j ζ C S = Xe i j ζ * ro i j ζ C S := by
  ext k l
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [rd, Xe, ro]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases k <;> fin_cases l <;> simp <;> first | ring1 | linear_combination S * hζ | linear_combination -S * hζ)

theorem star_Xe {i j : Fin 3} (hij : i ≠ j) (ζ : ℂ) : star (Xe i j ζ) = -Xe i j ζ := by
  ext k l
  simp only [Matrix.star_apply, Matrix.neg_apply, Xe, Complex.star_def]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases k <;> fin_cases l <;> simp)

/-- The turn by `t`. -/
def tu (i j : Fin 3) (ζ : ℂ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := ro i j ζ (Real.cos t : ℝ) (Real.sin t : ℝ)

theorem tu_mem {i j : Fin 3} (hij : i ≠ j) {ζ : ℂ} (hζ : ζ * conj ζ = 1) (t : ℝ) : tu i j ζ t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  refine ro_mem hij hζ (Complex.conj_ofReal _) (Complex.conj_ofReal _) ?_
  have := Real.cos_sq_add_sin_sq t
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, this, Complex.ofReal_one]

theorem hasDerivAt_tu (i j : Fin 3) (ζ : ℂ) (t : ℝ) (k l : Fin 3) :
    HasDerivAt (fun s => tu i j ζ s k l) (rd i j ζ (Real.cos t : ℝ) (Real.sin t : ℝ) k l) t := by
  have hc : HasDerivAt (fun s : ℝ => ((Real.cos s : ℝ) : ℂ)) (-((Real.sin t : ℝ) : ℂ)) t := by
    have := (Real.hasDerivAt_cos t).ofReal_comp
    simpa using this
  have hs : HasDerivAt (fun s : ℝ => ((Real.sin s : ℝ) : ℂ)) ((Real.cos t : ℝ) : ℂ) t := (Real.hasDerivAt_sin t).ofReal_comp
  unfold tu ro rd
  split_ifs
  · exact hc
  · exact hasDerivAt_const _ _
  · exact hs.const_mul ζ
  · exact (hs.const_mul (conj ζ)).neg
  · exact hasDerivAt_const _ _

/-- The derivative of a product of matrices, entry by entry. -/
theorem hasDerivAt_mul {A B : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {A' B' : Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ} (hA : ∀ k l, HasDerivAt (fun s => A s k l) (A' k l) t)
    (hB : ∀ k l, HasDerivAt (fun s => B s k l) (B' k l) t) (k l : Fin 3) : HasDerivAt (fun s => (A s * B s) k l) ((A' * B t + A t * B') k l) t := by
  have e : (A' * B t + A t * B') k l = ∑ a, (A' k a * B t a l + A t k a * B' a l) := by
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [e]
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun a _ => (hA k a).mul (hB a l)

/-- The commutator with a table. -/
def br (X : Matrix (Fin 3) (Fin 3) ℂ) (M : Tab) : Tab := fun k l => (X * (Matrix.of M) - (Matrix.of M) * X) k l

/-- The group element of the turn. -/
def tg {i j : Fin 3} (hij : i ≠ j) {ζ : ℂ} (hζ : ζ * conj ζ = 1) (t : ℝ) : Su := ⟨tu i j ζ t, tu_mem hij hζ t⟩

theorem continuous_tg {i j : Fin 3} (hij : i ≠ j) {ζ : ℂ} (hζ : ζ * conj ζ = 1) : Continuous (tg hij hζ) :=
  Continuous.subtype_mk (continuous_matrix fun k l => continuous_iff_continuousAt.2 fun t => (hasDerivAt_tu i j ζ t k l).continuousAt) _

theorem hasDerivAt_turn {i j : Fin 3} (hij : i ≠ j) {ζ : ℂ} (hζ : ζ * conj ζ = 1) (g : Su) (t : ℝ) (k l : Fin 3) :
    HasDerivAt (fun s => en (tg hij hζ s * g * (tg hij hζ s)⁻¹) k l) (br (Xe i j ζ) (en (tg hij hζ t * g * (tg hij hζ t)⁻¹)) k l) t := by
  set R := rd i j ζ (Real.cos t : ℝ) (Real.sin t : ℝ) with hR
  have h1 := hasDerivAt_tu i j ζ t
  have h2 : ∀ k l, HasDerivAt (fun s => (tu i j ζ s * (g : Matrix (Fin 3) (Fin 3) ℂ)) k l) ((R * (g : Matrix (Fin 3) (Fin 3) ℂ)) k l) t := fun k l => by
    have := hasDerivAt_mul (B := fun _ => (g : Matrix (Fin 3) (Fin 3) ℂ)) (B' := 0) h1 (fun _ _ => hasDerivAt_const _ _) k l
    rwa [mul_zero, add_zero] at this
  have h3 : ∀ k l, HasDerivAt (fun s => (star (tu i j ζ s)) k l) ((star R) k l) t := fun k l => by
    exact (h1 l k).star
  have h4 := hasDerivAt_mul h2 h3 k l
  have e : br (Xe i j ζ) (en (tg hij hζ t * g * (tg hij hζ t)⁻¹)) k l =
      (R * (g : Matrix (Fin 3) (Fin 3) ℂ) * star (tu i j ζ t) + tu i j ζ t * (g : Matrix (Fin 3) (Fin 3) ℂ) * star R) k l := by
    have e1 : R = Xe i j ζ * tu i j ζ t := rd_eq hij hζ
    have e2 : star R = -(star (tu i j ζ t) * Xe i j ζ) := by rw [e1, star_mul, star_Xe hij, mul_neg]
    have e3 : Matrix.of (en (tg hij hζ t * g * (tg hij hζ t)⁻¹)) = tu i j ζ t * (g : Matrix (Fin 3) (Fin 3) ℂ) * star (tu i j ζ t) := rfl
    unfold br
    rw [e3, e2, e1]
    noncomm_ring
  rw [e]
  exact h4

/-- A function of a table with its derivative. -/
structure Dif (f : Tab → ℂ) (D : Tab → Tab → ℂ) : Prop where
  cont : Continuous f
  contD : Continuous fun p : Tab × Tab => D p.1 p.2
  lin : ∀ M N N' (a b : ℂ), D M (fun k l => a * N k l + b * N' k l) = a * D M N + b * D M N'
  der : ∀ (M : ℝ → Tab) (M' : Tab) (t : ℝ), (∀ k l, HasDerivAt (fun s => M s k l) (M' k l) t) → HasDerivAt (fun s => f (M s)) (D (M t) M') t

theorem continuous_en' : Continuous en := continuous_pi fun i => continuous_pi fun j => continuous_en i j

theorem continuous_br (X : Matrix (Fin 3) (Fin 3) ℂ) : Continuous (br X) := by
  refine continuous_pi fun k => continuous_pi fun l => ?_
  unfold br
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop

/-- The turned group elements, by what is needed of them. -/
theorem exists_turn {i j : Fin 3} (hij : i ≠ j) {ζ : ℂ} (hζ : ζ * conj ζ = 1) : ∃ T : ℝ → Su → Su, (Continuous fun p : ℝ × Su => T p.1 p.2) ∧ (∀ g, T 0 g = g) ∧
    (∀ t (f : Su → ℂ), ∫ g, f (T t g) ∂sunHaar 3 = ∫ g, f g ∂sunHaar 3) ∧ (∀ c : Su → ℂ, Cl c → ∀ t g, c (T t g) = c g) ∧
    ∀ g t k l, HasDerivAt (fun s => en (T s g) k l) (br (Xe i j ζ) (en (T t g)) k l) t := by
  have c1 : Continuous fun p : ℝ × Su => tg hij hζ p.1 := (continuous_tg hij hζ).comp continuous_fst
  have c2 : Continuous fun p : ℝ × Su => (tg hij hζ p.1)⁻¹ := continuous_inv.comp c1
  have c3 : Continuous fun p : ℝ × Su => tg hij hζ p.1 * p.2 := c1.mul continuous_snd
  refine ⟨fun t g => tg hij hζ t * g * (tg hij hζ t)⁻¹, c3.mul c2, fun g => ?_, fun t f => integral_conj_eq (tg hij hζ t) f, fun c hc t g => hc.cls _ _,
    fun g t k l => hasDerivAt_turn hij hζ g t k l⟩
  have h1 : tg hij hζ 0 = 1 := by
    apply Subtype.ext
    show tu i j ζ 0 = 1
    ext k l
    unfold tu ro
    rw [Matrix.one_apply]
    split_ifs <;> simp
  simp only []; rw [h1]; simp

/-- **Turning `g` does not change the average**, so the derivative has average zero. -/
theorem turn_zero {c : Su → ℂ} (hc : Cl c) {f : Tab → ℂ} {D : Tab → Tab → ℂ} (hf : Dif f D) {i j : Fin 3} (hij : i ≠ j) {ζ : ℂ} (hζ : ζ * conj ζ = 1) :
    ∫ g, c g * D (en g) (br (Xe i j ζ) (en g)) ∂sunHaar 3 = 0 := by
  obtain ⟨T, cT, e0, hinv, hcl, hder⟩ := exists_turn hij hζ
  have cE : Continuous fun p : ℝ × Su => en (T p.1 p.2) := continuous_en'.comp cT
  have cPr : Continuous fun p : ℝ × Su => c p.2 * f (en (T p.1 p.2)) := (hc.cont.comp continuous_snd).mul (hf.cont.comp cE)
  have cP' : Continuous fun p : ℝ × Su => c p.2 * D (en (T p.1 p.2)) (br (Xe i j ζ) (en (T p.1 p.2))) :=
    (hc.cont.comp continuous_snd).mul (hf.contD.comp (cE.prodMk ((continuous_br _).comp cE)))
  have sec : ∀ {F : ℝ × Su → ℂ}, Continuous F → ∀ t : ℝ, Continuous fun g : Su => F (t, g) := fun hF t => hF.comp (Continuous.prodMk_right t)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_univ (X := Su))).exists_bound_of_continuousOn cP'.continuousOn
  have key : ∀ t : ℝ, ∫ g, c g * f (en (T t g)) ∂sunHaar 3 = ∫ g, c g * f (en g) ∂sunHaar 3 := fun t => by
    rw [← hinv t fun g => c g * f (en g)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by show c g * _ = c _ * _; rw [hcl c hc])
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sunHaar 3) (F := fun (t : ℝ) (g : Su) => c g * f (en (T t g)))
    (F' := fun (t : ℝ) (g : Su) => c g * D (en (T t g)) (br (Xe i j ζ) (en (T t g)))) (x₀ := (0 : ℝ)) (s := Set.Icc (-1) 1) (bound := fun _ => B)
    (Icc_mem_nhds (by norm_num) (by norm_num)) (Filter.Eventually.of_forall fun t => (sec cPr t).aestronglyMeasurable) (ic (sec cPr 0))
    (sec cP' 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g t ht => hB (t, g) ⟨ht, Set.mem_univ _⟩) (integrable_const _)
    (Filter.Eventually.of_forall fun g t _ => (hf.der (fun s => en (T s g)) _ t (fun k l => hder g t k l)).const_mul (c g))
  have h1 := h.2
  simp only [key] at h1
  have h2 := h1.unique (hasDerivAt_const _ _)
  simpa only [e0] using h2

/-- What `E_ij` does to a table. -/
def eb (i j : Fin 3) (M : Tab) : Tab := fun k l => (if k = i then M j l else 0) - if l = j then M k i else 0

/-- **The derivative along `[E_ij, g]` has average zero.** -/
theorem average_zero {c : Su → ℂ} (hc : Cl c) {f : Tab → ℂ} {D : Tab → Tab → ℂ} (hf : Dif f D) {i j : Fin 3} (hij : i ≠ j) :
    ∫ g, c g * D (en g) (eb i j (en g)) ∂sunHaar 3 = 0 := by
  have h1 := turn_zero hc hf hij (ζ := 1) (by simp)
  have h2 := turn_zero hc hf hij (ζ := Complex.I) (by simp)
  have e : ∀ M : Tab, eb i j M = fun k l => (1 / 2 : ℂ) * br (Xe i j 1) M k l + (-(Complex.I / 2)) * br (Xe i j Complex.I) M k l := fun M => by
    funext k l
    unfold eb br
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Xe, map_one, Complex.conj_I, neg_neg]
    have hI := Complex.I_mul_I
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (fin_cases k <;> fin_cases l <;> simp <;> ring_nf <;> simp <;> ring)
  have i1 : ∀ ζ, Integrable (fun g => c g * D (en g) (br (Xe i j ζ) (en g))) (sunHaar 3) := fun ζ =>
    ic (hc.cont.mul (hf.contD.comp (continuous_en'.prodMk ((continuous_br _).comp continuous_en'))))
  have e2 : ∀ g, c g * D (en g) (eb i j (en g)) = (1 / 2 : ℂ) * (c g * D (en g) (br (Xe i j 1) (en g))) + (-(Complex.I / 2)) * (c g * D (en g) (br (Xe i j Complex.I) (en g))) := fun g => by
    rw [e, hf.lin]; ring
  simp_rw [e2]
  rw [integral_add ((i1 _).const_mul _) ((i1 _).const_mul _), integral_const_mul, integral_const_mul, h1, h2]; simp

end RH.QuarkFirst
