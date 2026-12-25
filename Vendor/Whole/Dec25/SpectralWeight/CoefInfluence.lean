import Vendor.Whole.Dec25.SpectralWeight.SlabRatio
import Vendor.Whole.Dec25.HurwitzGauge.HurwitzFourD

/-!
# The influence of a plaquette from the character coefficients of its weight

* `cs`, `popoviciu`: Cauchy–Schwarz and the variance bound `d²/4` for a positive weight.
* `l2_influence`: two weights `u Q`, `u' Q` move a mean by at most `(d/2) √R` when `∫ (u - u')²/u' Q ≤ R ∫ u Q` and the same with
  `u`, `u'` exchanged.
* **`coef_infl`**: for `w = A (1 + ∑_{n ≥ 1} a_n χ_n)` on `SU(2)` with `S = ∑ (n+1) |a_n| < 1` and `V = ∑ a_n²`, the influence is at
  most `√(V (1+S)⁵/(1-S)⁶)`. `V` is the `L²` distance of the weight to a constant.
* **`uniformGapW_of_coef`**: `196 V (1+S)⁵ < (1-S)⁶` gives a volume-uniform gap of the 4D theory.
* **`oneChar_*`**: the weight `(25 + χ₁)/27` is covered; the pointwise criterion of `WeightGap.lean` is not met (`rateW ≥ 1`), and
  neither is the floor criterion `14 (1-c)/(1+c) < 1` of `SlabRatio.lean`.
* **`hurwitz_uniformGapW_coef`**, **`hurwitz_three_steps`**: the Hurwitz weight; at `p = 3`, `73` steps.

Used by name: `inner_cls`; `char_orthonormal`, `integral_tsum_of_bound`, `abs_chiK_le_dim`, `term_le`, `dens`, `hurwitzWeight`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.HurwitzGauge YMCentre.Toy2D

/-! ## Cauchy–Schwarz -/

section l2

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem cs {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x * f x ∂μ) * ∫ x, g x * g x ∂μ := by
  have h := real_inner_mul_inner_self_le (cls μ ⟨f, hf⟩) (cls μ ⟨g, hg⟩)
  rw [inner_cls, inner_cls, inner_cls] at h
  rw [sq]
  exact h

/-- The variance of a function with oscillation `d` is at most `d²/4`. -/
theorem popoviciu {ρ φ : X → ℝ} (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) (hφ : Continuous φ) {c d : ℝ}
    (h : ∀ x, c ≤ φ x ∧ φ x ≤ c + d) :
    ∫ x, (φ x - mean μ ρ φ) ^ 2 * ρ x ∂μ ≤ d ^ 2 / 4 * ∫ x, ρ x ∂μ := by
  have hZ := int_pos μ hρ hp
  set m := mean μ ρ φ with hm
  have hmZ : ∫ x, φ x * ρ x ∂μ = m * ∫ x, ρ x ∂μ := (div_mul_cancel₀ _ hZ.ne').symm
  have h1 : ∫ x, (φ x - m) ^ 2 * ρ x ∂μ ≤
      ∫ x, ((2 * c + d - 2 * m) * (φ x * ρ x) + (m ^ 2 - c * (c + d)) * ρ x) ∂μ := by
    refine integral_mono (integrable_cont μ (by fun_prop)) (integrable_cont μ (by fun_prop)) fun x => ?_
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 (h x).1) (sub_nonneg.2 (h x).2)) (hp x).le
    show (φ x - m) ^ 2 * ρ x ≤ (2 * c + d - 2 * m) * (φ x * ρ x) + (m ^ 2 - c * (c + d)) * ρ x
    nlinarith
  rw [integral_add (integrable_cont μ (by fun_prop)) (integrable_cont μ (by fun_prop)), integral_const_mul,
    integral_const_mul, hmZ] at h1
  refine h1.trans ?_
  nlinarith [mul_nonneg (sq_nonneg (m - c - d / 2)) hZ.le]

theorem l2_half {Q u u' φ : X → ℝ} (hQ : Continuous Q) (hQ0 : ∀ x, 0 < Q x) (hu : Continuous u) (hu0 : ∀ x, 0 < u x)
    (hu' : Continuous u') (hu0' : ∀ x, 0 < u' x) (hφ : Continuous φ) {c d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, c ≤ φ x ∧ φ x ≤ c + d) {R : ℝ} (hR : 0 ≤ R)
    (h1 : ∫ x, (u x - u' x) ^ 2 / u' x * Q x ∂μ ≤ R * ∫ x, u x * Q x ∂μ)
    (hle : ∫ x, u' x * Q x ∂μ ≤ ∫ x, u x * Q x ∂μ) :
    |mean μ (fun x => u x * Q x) φ - mean μ (fun x => u' x * Q x) φ| ≤ Real.sqrt R / 2 * d := by
  have c1 : Continuous fun x => u x * Q x := hu.mul hQ
  have c2 : Continuous fun x => u' x * Q x := hu'.mul hQ
  have hZ := int_pos μ c1 fun x => mul_pos (hu0 x) (hQ0 x)
  have hZ' := int_pos μ c2 fun x => mul_pos (hu0' x) (hQ0 x)
  have hpop := popoviciu μ c2 (fun x => mul_pos (hu0' x) (hQ0 x)) hφ h
  set m := mean μ (fun x => u' x * Q x) φ with hm
  set Z := ∫ x, u x * Q x ∂μ with hZd
  set Z' := ∫ x, u' x * Q x ∂μ with hZd'
  have hmZ : ∫ x, φ x * (u' x * Q x) ∂μ = m * Z' := (div_mul_cancel₀ _ hZ'.ne').symm
  have e : mean μ (fun x => u x * Q x) φ - m = (∫ x, (φ x - m) * ((u x - u' x) * Q x) ∂μ) / Z := by
    have e1 : ∀ x, (φ x - m) * ((u x - u' x) * Q x) =
        (φ x * (u x * Q x) - m * (u x * Q x)) - (φ x * (u' x * Q x) - m * (u' x * Q x)) := fun x => by ring
    simp only [e1]
    rw [integral_sub (integrable_cont μ (by fun_prop)) (integrable_cont μ (by fun_prop)),
      integral_sub (integrable_cont μ (by fun_prop)) (integrable_cont μ (by fun_prop)),
      integral_sub (integrable_cont μ (by fun_prop)) (integrable_cont μ (by fun_prop)), integral_const_mul,
      integral_const_mul, hmZ, ← hZd, ← hZd', sub_self, sub_zero, sub_div, mul_div_cancel_right₀ _ hZ.ne']
    rfl
  have hc := cs μ (f := fun x => (φ x - m) * Real.sqrt (u' x * Q x)) (g := fun x => (u x - u' x) * Real.sqrt (Q x / u' x))
    ((hφ.sub continuous_const).mul (Real.continuous_sqrt.comp c2))
    ((hu.sub hu').mul (Real.continuous_sqrt.comp (hQ.div hu' fun x => (hu0' x).ne')))
  have e2 : ∀ x, (φ x - m) * Real.sqrt (u' x * Q x) * ((u x - u' x) * Real.sqrt (Q x / u' x)) =
      (φ x - m) * ((u x - u' x) * Q x) := fun x => by
    have h3 : Real.sqrt (u' x * Q x) * Real.sqrt (Q x / u' x) = Q x := by
      rw [← Real.sqrt_mul (mul_pos (hu0' x) (hQ0 x)).le,
        show u' x * Q x * (Q x / u' x) = Q x ^ 2 by have := (hu0' x).ne'; field_simp, Real.sqrt_sq (hQ0 x).le]
    calc _ = (φ x - m) * (u x - u' x) * (Real.sqrt (u' x * Q x) * Real.sqrt (Q x / u' x)) := by ring
      _ = _ := by rw [h3]; ring
  have e3 : ∀ x, (φ x - m) * Real.sqrt (u' x * Q x) * ((φ x - m) * Real.sqrt (u' x * Q x)) =
      (φ x - m) ^ 2 * (u' x * Q x) := fun x => by
    have h3 := Real.mul_self_sqrt (mul_pos (hu0' x) (hQ0 x)).le
    calc _ = (φ x - m) ^ 2 * (Real.sqrt (u' x * Q x) * Real.sqrt (u' x * Q x)) := by ring
      _ = _ := by rw [h3]
  have e4 : ∀ x, (u x - u' x) * Real.sqrt (Q x / u' x) * ((u x - u' x) * Real.sqrt (Q x / u' x)) =
      (u x - u' x) ^ 2 / u' x * Q x := fun x => by
    have h3 := Real.mul_self_sqrt (div_pos (hQ0 x) (hu0' x)).le
    calc _ = (u x - u' x) ^ 2 * (Real.sqrt (Q x / u' x) * Real.sqrt (Q x / u' x)) := by ring
      _ = _ := by rw [h3]; ring
  simp only [e2, e3, e4] at hc
  have hI : 0 ≤ ∫ x, (u x - u' x) ^ 2 / u' x * Q x ∂μ := integral_nonneg fun x =>
    mul_nonneg (div_nonneg (sq_nonneg _) (hu0' x).le) (hQ0 x).le
  rw [e, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  refine abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => h
  have hsq : (Real.sqrt R / 2 * d * Z) ^ 2 = d ^ 2 / 4 * Z * (R * Z) := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hR]; ring
  rw [hsq]
  exact hc.trans (mul_le_mul (hpop.trans (mul_le_mul_of_nonneg_left hle (by positivity))) h1 hI (by positivity))

/-- **The influence from an `L²` distance of the two weights.** -/
theorem l2_influence {Q u u' φ : X → ℝ} (hQ : Continuous Q) (hQ0 : ∀ x, 0 < Q x) (hu : Continuous u) (hu0 : ∀ x, 0 < u x)
    (hu' : Continuous u') (hu0' : ∀ x, 0 < u' x) (hφ : Continuous φ) {c d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, c ≤ φ x ∧ φ x ≤ c + d) {R : ℝ} (hR : 0 ≤ R)
    (h1 : ∫ x, (u x - u' x) ^ 2 / u' x * Q x ∂μ ≤ R * ∫ x, u x * Q x ∂μ)
    (h2 : ∫ x, (u' x - u x) ^ 2 / u x * Q x ∂μ ≤ R * ∫ x, u' x * Q x ∂μ) :
    |mean μ (fun x => u x * Q x) φ - mean μ (fun x => u' x * Q x) φ| ≤ Real.sqrt R / 2 * d := by
  rcases le_total (∫ x, u' x * Q x ∂μ) (∫ x, u x * Q x ∂μ) with hle | hle
  · exact l2_half μ hQ hQ0 hu hu0 hu' hu0' hφ hd h hR h1 hle
  · rw [abs_sub_comm]
    exact l2_half μ hQ hQ0 hu' hu0' hu hu0 hφ hd h hR h2 hle

end l2

/-! ## A weight given by its coefficients -/

/-- **The coefficients of a plaquette weight on `SU(2)`**: `w = A (1 + ∑_{n ≥ 1} a_n χ_n)`, `a n` the coefficient of `χ_{n+1}`,
with `∑ (n+2) |a n| ≤ S < 1` and `∑ (a n)² ≤ V`. -/
structure Coefs (ω : PlaqWeight 2) (A : ℝ) (a : ℕ → ℝ) (S V : ℝ) : Prop where
  A_pos : 0 < A
  summable : Summable fun n : ℕ => ((n : ℝ) + 2) * |a n|
  sum_le : ∑' n : ℕ, ((n : ℝ) + 2) * |a n| ≤ S
  S_lt : S < 1
  sq_le : ∑' n : ℕ, a n ^ 2 ≤ V
  eq : ∀ U, ω.w U = A * (1 + ∑' n : ℕ, a n * chiK (n + 1) U)

section coefs

variable {ω : PlaqWeight 2} {A S V : ℝ} {a : ℕ → ℝ}

theorem abs_term_le (a : ℕ → ℝ) (n : ℕ) (U : SUN 2) : ‖a n * chiK (n + 1) U‖ ≤ ((n : ℝ) + 2) * |a n| := by
  have h := abs_chiK_le_dim (n + 1) U
  push_cast at h
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- The non-constant part. -/
def tailF (a : ℕ → ℝ) (U : SUN 2) : ℝ := ∑' n : ℕ, a n * chiK (n + 1) U

theorem continuous_tailF (hs : Summable fun n : ℕ => ((n : ℝ) + 2) * |a n|) : Continuous (tailF a) :=
  continuous_tsum (fun n => continuous_const.mul (continuous_chiK _)) hs fun n U => abs_term_le a n U

theorem abs_tailF_le (hs : Summable fun n : ℕ => ((n : ℝ) + 2) * |a n|) (U : SUN 2) :
    |tailF a U| ≤ ∑' n : ℕ, ((n : ℝ) + 2) * |a n| :=
  tsum_of_norm_bounded hs.hasSum fun n => abs_term_le a n U

theorem integral_tailF_mul (hs : Summable fun n : ℕ => ((n : ℝ) + 2) * |a n|) (l : ℕ) :
    ∫ U, tailF a U * chiK l U ∂(sunHaar 2) = if l = 0 then 0 else a (l - 1) := by
  have e : ∀ U, tailF a U * chiK l U = ∑' n : ℕ, a n * chiK (n + 1) U * chiK l U := fun U => by
    rw [tailF, tsum_mul_right]
  simp_rw [e]
  rw [integral_tsum_of_bound (F := fun n U => a n * chiK (n + 1) U * chiK l U) (sunHaar 2) (hs.mul_right ((l : ℝ) + 1))
    (fun n => integrable_sunHaar ((continuous_const.mul (continuous_chiK _)).mul (continuous_chiK l)))
    (fun n U => by
      rw [norm_mul]
      exact mul_le_mul (abs_term_le a n U) (abs_chiK_le_dim l U) (norm_nonneg _)
        ((norm_nonneg _).trans (abs_term_le a n U)))]
  have e2 : ∀ n : ℕ, ∫ U, a n * chiK (n + 1) U * chiK l U ∂(sunHaar 2) = if n + 1 = l then a n else 0 := fun n => by
    simp only [mul_assoc]
    rw [integral_const_mul, char_orthonormal openSU2CharacterStatements]
    split_ifs <;> simp
  simp_rw [e2]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [if_neg hl.ne', tsum_eq_single (l - 1) fun n hn => if_neg (by omega), if_pos (by omega)]

theorem integral_tailF (hs : Summable fun n : ℕ => ((n : ℝ) + 2) * |a n|) : ∫ U, tailF a U ∂(sunHaar 2) = 0 := by
  have := integral_tailF_mul hs 0
  simpa [chiK_zero] using this

/-- **Parseval**: `∫ F² = ∑ a_n²`. -/
theorem integral_tailF_sq (hs : Summable fun n : ℕ => ((n : ℝ) + 2) * |a n|) :
    ∫ U, tailF a U ^ 2 ∂(sunHaar 2) = ∑' n : ℕ, a n ^ 2 := by
  set B := ∑' n : ℕ, ((n : ℝ) + 2) * |a n| with hB
  have e : ∀ U, tailF a U ^ 2 = ∑' n : ℕ, a n * (tailF a U * chiK (n + 1) U) := fun U => by
    have h1 : ∀ n : ℕ, a n * (tailF a U * chiK (n + 1) U) = tailF a U * (a n * chiK (n + 1) U) := fun n => by ring
    simp only [h1]
    rw [tsum_mul_left, sq]; rfl
  simp_rw [e]
  rw [integral_tsum_of_bound (F := fun n U => a n * (tailF a U * chiK (n + 1) U)) (sunHaar 2) (hs.mul_left B)
    (fun n => integrable_sunHaar (continuous_const.mul ((continuous_tailF hs).mul (continuous_chiK _))))
    (fun n U => by
      rw [show a n * (tailF a U * chiK (n + 1) U) = tailF a U * (a n * chiK (n + 1) U) by ring, norm_mul]
      exact mul_le_mul (abs_tailF_le hs U) (abs_term_le a n U) (norm_nonneg _)
        ((abs_nonneg _).trans (abs_tailF_le hs U)))]
  refine tsum_congr fun n => ?_
  rw [integral_const_mul, integral_tailF_mul hs, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]; ring

variable (h : Coefs ω A a S V)

include h

theorem Coefs.w_eq (U : SUN 2) : ω.w U = A * (1 + tailF a U) := h.eq U

theorem Coefs.bound (U : SUN 2) : |tailF a U| ≤ S := (abs_tailF_le h.summable U).trans h.sum_le

theorem Coefs.S_nonneg : 0 ≤ S := (abs_nonneg _).trans (h.bound 1)

theorem Coefs.prod_bounds (l : List (SUN 2)) (hl : l.length ≤ 5) (g : SUN 2) :
    A ^ l.length * (1 - S) ^ 5 ≤ (l.map fun s => ω.w (g * s)).prod ∧
      (l.map fun s => ω.w (g * s)).prod ≤ A ^ l.length * (1 + S) ^ 5 := by
  have hS := h.S_nonneg
  have hS1 := h.S_lt
  have hA := h.A_pos
  have key : A ^ l.length * (1 - S) ^ l.length ≤ (l.map fun s => ω.w (g * s)).prod ∧
      (l.map fun s => ω.w (g * s)).prod ≤ A ^ l.length * (1 + S) ^ l.length := by
    clear hl
    induction l with
    | nil => simp
    | cons s l ih =>
      have h1 := abs_le.1 (h.bound (g * s))
      have hp : 0 ≤ (l.map fun s => ω.w (g * s)).prod := le_trans (by have := sub_pos.2 hS1; positivity) ih.1
      have h3 : A * (1 - S) ≤ ω.w (g * s) := by rw [h.w_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hA.le
      have h4 : ω.w (g * s) ≤ A * (1 + S) := by rw [h.w_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hA.le
      have h5 : 0 ≤ A * (1 - S) := mul_nonneg hA.le (by linarith)
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      constructor
      · calc A ^ (l.length + 1) * (1 - S) ^ (l.length + 1) = A * (1 - S) * (A ^ l.length * (1 - S) ^ l.length) := by ring
          _ ≤ _ := mul_le_mul h3 ih.1 (by have := sub_pos.2 hS1; positivity) (ω.w_pos _).le
      · calc _ ≤ A * (1 + S) * (A ^ l.length * (1 + S) ^ l.length) := mul_le_mul h4 ih.2 hp (by positivity)
          _ = _ := by ring
  have hAk : 0 ≤ A ^ l.length := by positivity
  exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) hl) hAk).trans key.1,
    key.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hl) hAk)⟩

/-- **The influence from the coefficients.** -/
theorem coef_infl : Infl ω (Real.sqrt (V * (1 + S) ^ 5 / (1 - S) ^ 6)) := by
  intro l hl x y φ d hφ hd
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 1 1)
  have hS := h.S_nonneg
  have hS1 : 0 < 1 - S := sub_pos.2 h.S_lt
  have hA := h.A_pos
  have hs := h.summable
  have hV : 0 ≤ V := (tsum_nonneg fun n => sq_nonneg _).trans h.sq_le
  have hF := continuous_tailF hs
  obtain ⟨c₀, hc₀⟩ := exists_range hφ hd
  set Q : SUN 2 → ℝ := fun g => (l.map fun s => ω.w (g * s)).prod with hQ
  have hQc : Continuous Q := by
    simp only [hQ]
    exact continuous_list_prod _ fun s _ => ω.cont.comp (by fun_prop)
  set K := A ^ l.length with hK
  have hK0 : 0 < K := pow_pos hA _
  have hQb : ∀ g, K * (1 - S) ^ 5 ≤ Q g ∧ Q g ≤ K * (1 + S) ^ 5 := h.prod_bounds l hl
  have hQ0 : ∀ g, 0 < Q g := fun g => lt_of_lt_of_le (by positivity) (hQb g).1
  have hwc : ∀ z : SUN 2, Continuous fun g => ω.w (g * z) := fun z => ω.cont.comp (by fun_prop)
  have hFz : ∀ z : SUN 2, Continuous fun g => tailF a (g * z) := fun z => hF.comp (by fun_prop)
  set R := 4 * (V * (1 + S) ^ 5 / (1 - S) ^ 6) with hR
  have hR0 : 0 ≤ R := by positivity
  have hsq : ∀ z : SUN 2, ∫ g, tailF a (g * z) ^ 2 ∂(sunHaar 2) ≤ V := fun z => by
    rw [integral_mul_right_eq_self (fun g => tailF a g ^ 2) z, integral_tailF_sq hs]; exact h.sq_le
  have hone : ∀ z : SUN 2, K * (1 - S) ^ 5 * A ≤ ∫ g, ω.w (g * z) * Q g ∂(sunHaar 2) := fun z => by
    have h1 : ∫ g, ω.w (g * z) * (K * (1 - S) ^ 5) ∂(sunHaar 2) = K * (1 - S) ^ 5 * A := by
      rw [integral_mul_const, integral_mul_right_eq_self (fun g => ω.w g) z]
      simp only [h.w_eq]
      rw [integral_const_mul, integral_add (integrable_const _) (integrable_sunHaar hF), integral_tailF hs]
      simp [mul_comm]
    rw [← h1]
    exact integral_mono (integrable_sunHaar ((hwc z).mul continuous_const)) (integrable_sunHaar ((hwc z).mul hQc))
      fun g => mul_le_mul_of_nonneg_left (hQb g).1 (ω.w_pos _).le
  have htwo : ∀ z z' : SUN 2, ∫ g, (ω.w (g * z) - ω.w (g * z')) ^ 2 / ω.w (g * z') * Q g ∂(sunHaar 2) ≤
      R * ∫ g, ω.w (g * z) * Q g ∂(sunHaar 2) := fun z z' => by
    have h1 : ∫ g, (ω.w (g * z) - ω.w (g * z')) ^ 2 / ω.w (g * z') * Q g ∂(sunHaar 2) ≤
        ∫ g, A / (1 - S) * (K * (1 + S) ^ 5) * (2 * tailF a (g * z) ^ 2 + 2 * tailF a (g * z') ^ 2) ∂(sunHaar 2) := by
      refine integral_mono (integrable_sunHaar ((((hwc z).sub (hwc z')).pow 2 |>.div (hwc z')
        fun g => (ω.w_pos _).ne').mul hQc)) (integrable_sunHaar (continuous_const.mul
          ((continuous_const.mul ((hFz z).pow 2)).add (continuous_const.mul ((hFz z').pow 2))))) fun g => ?_
      show (ω.w (g * z) - ω.w (g * z')) ^ 2 / ω.w (g * z') * Q g ≤ _
      have h2 : A * (1 - S) ≤ ω.w (g * z') := by
        rw [h.w_eq]; exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (h.bound (g * z'))).1]) hA.le
      have h3 : (ω.w (g * z) - ω.w (g * z')) ^ 2 ≤ A ^ 2 * (2 * tailF a (g * z) ^ 2 + 2 * tailF a (g * z') ^ 2) := by
        rw [h.w_eq, h.w_eq]
        have h4 : (A * (1 + tailF a (g * z)) - A * (1 + tailF a (g * z'))) ^ 2 =
            A ^ 2 * (tailF a (g * z) - tailF a (g * z')) ^ 2 := by ring
        rw [h4]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (tailF a (g * z) + tailF a (g * z'))]) (sq_nonneg A)
      have h5 : (ω.w (g * z) - ω.w (g * z')) ^ 2 / ω.w (g * z') ≤
          A / (1 - S) * (2 * tailF a (g * z) ^ 2 + 2 * tailF a (g * z') ^ 2) := by
        refine (div_le_div₀ (by positivity) h3 (by positivity) h2).trans (le_of_eq ?_)
        field_simp
      calc _ ≤ A / (1 - S) * (2 * tailF a (g * z) ^ 2 + 2 * tailF a (g * z') ^ 2) * (K * (1 + S) ^ 5) :=
            mul_le_mul h5 (hQb g).2 (hQ0 g).le (by positivity)
        _ = _ := by ring
    have ct : ∀ z : SUN 2, Continuous fun g => 2 * tailF a (g * z) ^ 2 := fun z => continuous_const.mul ((hFz z).pow 2)
    rw [integral_const_mul, integral_add (integrable_sunHaar (ct z)) (integrable_sunHaar (ct z')), integral_const_mul,
      integral_const_mul] at h1
    refine h1.trans ?_
    calc A / (1 - S) * (K * (1 + S) ^ 5) * (2 * ∫ g, tailF a (g * z) ^ 2 ∂(sunHaar 2) + 2 * ∫ g, tailF a (g * z') ^ 2 ∂(sunHaar 2))
        ≤ A / (1 - S) * (K * (1 + S) ^ 5) * (4 * V) :=
          mul_le_mul_of_nonneg_left (by linarith [hsq z, hsq z']) (by positivity)
      _ = R * (K * (1 - S) ^ 5 * A) := by rw [hR]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hone z) hR0
  have hfin := l2_influence (sunHaar 2) hQc hQ0 (hwc x) (fun g => ω.w_pos _) (hwc y) (fun g => ω.w_pos _) hφ hd0 hc₀ hR0
    (htwo x y) (htwo y x)
  have hrt : Real.sqrt R / 2 = Real.sqrt (V * (1 + S) ^ 5 / (1 - S) ^ 6) := by
    rw [hR, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le]
    ring
  rw [hrt] at hfin
  exact hfin

/-- **A volume-uniform gap of the 4D theory from the character coefficients of the plaquette weight.** -/
theorem uniformGapW_of_coef (hc : 196 * V * (1 + S) ^ 5 < (1 - S) ^ 6) : UniformGapW ω := by
  have hS1 : 0 < 1 - S := sub_pos.2 h.S_lt
  refine uniformGapW_of_infl ω (coef_infl h) ?_
  have h1 : V * (1 + S) ^ 5 / (1 - S) ^ 6 < (1 / 14) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have h2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 14)).2 h1
  linarith

end coefs

/-! ## A weight the pointwise criteria do not reach -/

/-- The weight `(25 + χ₁)/27`. -/
def oneChar : PlaqWeight 2 where
  w U := (25 + chiK 1 U) / 27
  cont := (continuous_const.add (continuous_chiK 1)).div_const _
  conj g h := by rw [chiK_conj]
  inv g := by unfold chiK; rw [halfReTr_inv]
  c := 23 / 27
  c_pos := by norm_num
  lo U := by
    have := (abs_le.1 (abs_chiK_le_dim 1 U)).1
    push_cast at this
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  hi U := by
    have := (abs_le.1 (abs_chiK_le_dim 1 U)).2
    push_cast at this
    rw [div_le_one (by norm_num)]; linarith

/-- Its coefficients. -/
theorem oneChar_coefs : Coefs oneChar (25 / 27) (fun n => if n = 0 then 1 / 25 else 0) (2 / 25) (1 / 625) where
  A_pos := by norm_num
  summable := summable_of_finite_support ((Set.finite_singleton 0).subset fun n hn => by
    by_contra h; exact hn (by simp [show n ≠ 0 from h]))
  sum_le := by rw [tsum_eq_single 0 fun n hn => by simp [hn]]; norm_num
  S_lt := by norm_num
  sq_le := by rw [tsum_eq_single 0 fun n hn => by simp [hn]]; norm_num
  eq U := by
    rw [tsum_eq_single 0 fun n hn => by simp [hn]]
    show (25 + chiK 1 U) / 27 = _
    simp; ring

/-- **The 4D theory with the weight `(25 + χ₁)/27` has a volume-uniform gap.** -/
theorem oneChar_uniformGapW : UniformGapW oneChar := uniformGapW_of_coef oneChar_coefs (by norm_num)

/-- **The pointwise criterion `rateW < 1` is not met**, nor is the floor criterion `14 (1-c)/(1+c) < 1`. -/
theorem oneChar_not_pointwise : 1 ≤ rateW oneChar ∧ 1 ≤ 14 * ((1 - oneChar.c) / (1 + oneChar.c)) := by
  have hc : oneChar.c = 23 / 27 := rfl
  unfold rateW
  rw [hc]; norm_num

/-- The floor `23/27` is the least value of the weight, so no better constant `c` helps the pointwise criteria. -/
theorem oneChar_floor_attained : oneChar.w YMIRBasin.ConcreteHaar.negOne = oneChar.c := by
  have h : YMCentre.Compactified.halfReTr YMIRBasin.ConcreteHaar.negOne = -1 := by
    simp [YMCentre.Compactified.halfReTr]
  show (25 + chiK 1 _) / 27 = 23 / 27
  rw [← two_halfReTr_mul_chiK_zero, chiK_zero, h]; norm_num

/-! ## The Hurwitz weight -/

section hurwitz

open RH.EichlerHurwitz RH.DLadder.Four RH.SpinCharacters RH.HurwitzWalk

variable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hk : 4 ≤ k) {ε : ℝ} (hε1 : ε < 1)
  (hε : ∀ U, |dens (S p) (hurwitzPoint p) k U - 1| ≤ ε)

/-- **The coefficients of the Hurwitz weight** in the form of `Coefs`, from any bound `r` of the Hecke coefficients:
`S = r^{k-4}/σ⁴`, `V = r^k · S`. -/
theorem hurwitz_coefs {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ n, 1 ≤ n → |coef (S p) (hurwitzPoint p) n| ≤ r)
    (h1 : r ^ (k - 4) / sig p ^ 4 < 1) :
    Coefs (hurwitzWeight hp hp2 hk hε1 hε) (1 / (1 + ε))
      (fun n => ((n : ℝ) + 2) * coef (S p) (hurwitzPoint p) (n + 1) ^ k)
      (r ^ (k - 4) / sig p ^ 4) (r ^ k * (r ^ (k - 4) / sig p ^ 4)) := by
  have hs := S_prime_nonempty hp hp2
  have hσ := sig_pos hp.pos
  have ho := hurwitzPoint_off_centre hp
  have hT : Summable fun n : ℕ => tb r (sig p) k (n + 1) := (summable_nat_add_iff 1).2 (summable_tb r (sig p) k)
  have hTs : ∑' n : ℕ, tb r (sig p) k (n + 1) ≤ r ^ (k - 4) / sig p ^ 4 := by
    unfold tb
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (div_nonneg (pow_nonneg hr0 _) (by positivity)) tsum_inv_sq_le
  have hb : ∀ n : ℕ, ((n : ℝ) + 2) * |((n : ℝ) + 2) * coef (S p) (hurwitzPoint p) (n + 1) ^ k| ≤ tb r (sig p) k (n + 1) :=
    fun n => by
      have h := term_le hs hσ ho hk hr0 (hr (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
      rw [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      refine le_trans (le_of_eq ?_) h
      push_cast; ring
  have hsum := Summable.of_nonneg_of_le (fun n => by positivity) hb hT
  have hq : ∀ n : ℕ, (((n : ℝ) + 2) * coef (S p) (hurwitzPoint p) (n + 1) ^ k) ^ 2 ≤ r ^ k * tb r (sig p) k (n + 1) := fun n => by
    have h2 : |coef (S p) (hurwitzPoint p) (n + 1)| ^ k ≤ r ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (hr (n + 1) (Nat.succ_le_succ (Nat.zero_le n))) k
    have h3 := hb n
    rw [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)] at h3
    calc _ = |coef (S p) (hurwitzPoint p) (n + 1)| ^ k *
          (((n : ℝ) + 2) * (((n : ℝ) + 2) * |coef (S p) (hurwitzPoint p) (n + 1)| ^ k)) := by
          rw [← sq_abs, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; ring
      _ ≤ _ := mul_le_mul h2 h3 (by positivity) (pow_nonneg hr0 k)
  have hq2 := hT.mul_left (r ^ k)
  exact
    { A_pos := by have := (abs_nonneg _).trans (hε 1); positivity
      summable := hsum
      sum_le := (hsum.tsum_le_tsum hb hT).trans hTs
      S_lt := h1
      sq_le := ((Summable.of_nonneg_of_le (fun n => sq_nonneg _) hq hq2).tsum_le_tsum hq hq2).trans (by
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hTs (pow_nonneg hr0 k))
      eq := fun U => by
        show dens (S p) (hurwitzPoint p) k U / (1 + ε) = _
        have hS : Summable fun n : ℕ => ((n : ℝ) + 1) * coef (S p) (hurwitzPoint p) n ^ k * chiK n U :=
          Summable.of_norm_bounded (summable_tb0 (sig p) k) fun n => norm_dens_term_le hs hσ ho hk n U
        have h0 : dens (S p) (hurwitzPoint p) k U =
            1 + ∑' n : ℕ, ((n : ℝ) + 2) * coef (S p) (hurwitzPoint p) (n + 1) ^ k * chiK (n + 1) U := by
          rw [dens, hS.tsum_eq_zero_add]
          congr 1
          · simp [coef_zero hs, chiK_zero]
          · refine tsum_congr fun n => ?_
            push_cast; ring
        rw [h0]; ring }

/-- **The Hurwitz weight by its coefficients.** -/
theorem hurwitz_uniformGapW_coef {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ n, 1 ≤ n → |coef (S p) (hurwitzPoint p) n| ≤ r)
    (h1 : r ^ (k - 4) / sig p ^ 4 < 1)
    (hc : 196 * (r ^ k * (r ^ (k - 4) / sig p ^ 4)) * (1 + r ^ (k - 4) / sig p ^ 4) ^ 5 < (1 - r ^ (k - 4) / sig p ^ 4) ^ 6) :
    UniformGapW (hurwitzWeight hp hp2 hk hε1 hε) :=
  uniformGapW_of_coef (hurwitz_coefs hp hp2 hk hε1 hε hr0 hr h1) hc

/-- The gap of the coefficients at `p = 3`: `r = (1 + √3/2)/2`, between `0.93301` and `0.93302`. -/
theorem gapR_three : 0.93301 < gapR (sig 3) ∧ gapR (sig 3) < 0.93302 := by
  unfold gapR
  rw [sig_sq]
  have h1 : (0.86602 : ℝ) < Real.sqrt (1 - 3 / (4 * ((3 : ℕ) : ℝ))) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt (1 - 3 / (4 * ((3 : ℕ) : ℝ))) < 0.86604 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

/-- **At `p = 3`, `73` or more Hurwitz steps give a volume-uniform gap**, no hypothesis. -/
theorem hurwitz_three_steps {k : ℕ} (hk : 73 ≤ k) : ∃ (ω : PlaqWeight 2) (ε : ℝ), 0 ≤ ε ∧ ε < 1 ∧
    (∀ U, ω.w U = dens (S 3) (hurwitzPoint 3) k U / (1 + ε)) ∧ UniformGapW ω := by
  have h3 : Nat.Prime 3 := Nat.prime_three
  obtain ⟨hg1, hg2⟩ := gapR_three
  set r := gapR (sig 3) with hr
  have hr0 : 0 < r := gapR_pos _
  have hr1 : r < 1 := by linarith
  have hσ : sig 3 ^ 4 = 1 / 16 := by rw [show sig 3 ^ 4 = (sig 3 ^ 2) ^ 2 by ring, sig_sq]; norm_num
  have hco : ∀ n, 1 ≤ n → |coef (S 3) (hurwitzPoint 3) n| ≤ r := fun n hn =>
    abs_coef_le_gap (S_prime_nonempty h3 (by norm_num)) (sig_pos h3.pos) (hurwitzPoint_off_centre h3) hn
  set E := r ^ (k - 4) / sig 3 ^ 4 with hE
  have hEb : E < 0.135 := by
    rw [hE, hσ, div_lt_iff₀ (by norm_num)]
    calc r ^ (k - 4) ≤ r ^ 69 := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      _ < 0.93302 ^ 69 := pow_lt_pow_left₀ hg2 hr0.le (by norm_num)
      _ < 0.135 * (1 / 16) := by norm_num
  have hE0 : 0 ≤ E := by rw [hE, hσ]; positivity
  have hrk : r ^ k ≤ 0.0064 := by
    calc r ^ k ≤ r ^ 73 := pow_le_pow_of_le_one hr0.le hr1.le hk
      _ ≤ 0.93302 ^ 73 := pow_le_pow_left₀ hr0.le hg2.le _
      _ ≤ 0.0064 := by norm_num
  have hdens := abs_dens_sub_one_le (S_prime_nonempty h3 (by norm_num)) (sig_pos h3.pos) (hurwitzPoint_off_centre h3)
    (by omega : 4 ≤ k) hr0.le hco
  refine ⟨hurwitzWeight h3 (by norm_num) (by omega) (by linarith : E < 1) hdens, E, hE0, by linarith, fun U => rfl, ?_⟩
  refine hurwitz_uniformGapW_coef h3 (by norm_num) (by omega) _ hdens hr0.le hco (by linarith) ?_
  have a1 : (1 + E) ^ 5 ≤ 1.135 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
  have a2 : (0.865 : ℝ) ^ 6 ≤ (1 - E) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
  have a3 : r ^ k * E ≤ 0.0064 * 0.135 := mul_le_mul hrk hEb.le hE0 (by norm_num)
  calc 196 * (r ^ k * E) * (1 + E) ^ 5 ≤ 196 * (0.0064 * 0.135) * 1.135 ^ 5 :=
        mul_le_mul (mul_le_mul_of_nonneg_left a3 (by norm_num)) a1 (by positivity) (by norm_num)
    _ < 0.865 ^ 6 := by norm_num
    _ ≤ _ := a2

/-- **The pointwise criterion with the same bound of the defect needs `118` steps at `p = 3`**: at `117` it is not met. -/
theorem hurwitz_three_pointwise : 1 ≤ 160 * (gapR (sig 3) ^ (117 - 4) / sig 3 ^ 4) := by
  have hσ : sig 3 ^ 4 = 1 / 16 := by rw [show sig 3 ^ 4 = (sig 3 ^ 2) ^ 2 by ring, sig_sq]; norm_num
  rw [hσ]
  have h : (0.93301 : ℝ) ^ 113 ≤ gapR (sig 3) ^ 113 := pow_le_pow_left₀ (by norm_num) gapR_three.1.le _
  have h2 : (1 : ℝ) / 2560 ≤ 0.93301 ^ 113 := by norm_num
  show 1 ≤ 160 * (gapR (sig 3) ^ 113 / (1 / 16))
  linarith

end hurwitz

end RH.SpectralWeight

#print axioms RH.SpectralWeight.coef_infl
#print axioms RH.SpectralWeight.uniformGapW_of_coef
#print axioms RH.SpectralWeight.oneChar_uniformGapW
#print axioms RH.SpectralWeight.oneChar_not_pointwise
#print axioms RH.SpectralWeight.oneChar_floor_attained
#print axioms RH.SpectralWeight.hurwitz_three_steps
#print axioms RH.SpectralWeight.hurwitz_three_pointwise
