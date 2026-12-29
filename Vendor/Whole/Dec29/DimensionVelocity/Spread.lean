import Vendor.Whole.Nov17.YmGapNewer.SurfaceGravity
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# The projection is the relative difference of the dimensions

Tom, 2026-12-29: "can you look at the math and see if relativistic dimensios make sense.. the projection is he relative difference in the
dimensions".

**Used by name.** `YangMills.SurfaceGravity.velocity x y = (x − y)/(x + y)` and its composition law `velocity_mul`; the rapidity
`RH.BoostRotation.rapidity q = ½ log q` with `tanh_rapidity`.

**1. The law of dimensions.** `velocity_chain`: for any three positive numbers `A, B, C` the relative differences compose by Einstein's rule,
`v(A, C) = (v(A, B) + v(B, C))/(1 + v(A, B) v(B, C))`. `velocity_eq_tanh`: `v(A, B) = tanh(½ log A − ½ log B)`, so the rapidity of a dimension
is half its logarithm.

**2. The projection.** `P` is an orthogonal projection of `ℝⁿ` (`P² = P`, `Pᵀ = P`); it keeps `A = rank P` dimensions and hides
`B = rank (1 − P)`. The velocity of a vector under `P` (`vel`) is that of the pair (length² kept, length² hidden). `Round4 S x r` says that
the vectors `x i`, `i ∈ S`, all of length² `r`, have the second and fourth moments of the sphere.
* **`mean_velocity`**: the mean of the velocities is `velocity A B`: the projection is, on average, the relative difference of the dimensions.
* **`spread`**: their variance is `(1 − velocity A B ²) · 2/(n + 2)`. The factor `1 − v²` is the contraction `κ` of the tree
  (`RH.RapidityFreeze.response_eq_kappa`), so the spread is the time dilation squared times a number that knows only `n`.
* `mean_sq_half`: for `A = B` the mean is `0` and the mean square is `2/(n + 2)`.

**3. From moments to `Round4`.** `polar_four`, `polar_two`: a sum of fourth powers `Σ (x·u)⁴ = c (u·u)²` for every `u` determines the sums
`Σ (x·a)(x·b)(x·c)(x·d)`. `Round4.of_rat`: so moments known for rational `u`, which is how the tree has them, give the statement for every real
projection, the golden ones included.

**Test for triviality.** The mean needs only the second moments and the variance the fourth ones; `Shells.lean` has the vectors they hold for.
They fail without that hypothesis: the eight vectors `±eᵢ` of `ℤ⁴` have not the fourth moments (`RH.FourD.cubic_not_isotropic_four`), and on
the coordinate planes all their velocities are `±1`. The formula for the variance is the fourth moment of the sphere applied to a reflection,
which is classical; that the factor left over is `1 − v²` is the computation.

**What is not here.** This velocity is the relative difference of two dimensions. It is not the velocity of a motion in space-time, and the
number of dimensions does not change under a boost.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DimensionVelocity

open Finset Matrix YangMills.SurfaceGravity RH.BoostRotation

/-! ## 1. The law of dimensions -/

/-- **Relative differences compose by Einstein's rule**, for any three positive numbers. -/
theorem velocity_chain {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    velocity A C = (velocity A B + velocity B C) / (1 + velocity A B * velocity B C) := by
  rw [← velocity_mul hA hB hB hC]
  unfold velocity
  rw [show A * B - B * C = B * (A - C) by ring, show A * B + B * C = B * (A + C) by ring, mul_div_mul_left _ _ hB.ne']

/-- **The rapidity of a dimension is half its logarithm.** -/
theorem velocity_eq_tanh {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    velocity A B = Real.tanh (rapidity (A / B)) ∧ rapidity (A / B) = Real.log A / 2 - Real.log B / 2 := by
  constructor
  · rw [tanh_rapidity (div_pos hA hB)]
    unfold velocity
    field_simp
  · unfold rapidity
    rw [Real.log_div hA.ne' hB.ne']
    ring

/-! ## 2. Vectors with the second and fourth moments of the sphere -/

variable {ι : Type*} {n : ℕ}

/-- The vectors `x i`, `i ∈ S`, have length² `r` and the second and fourth moments of the sphere. -/
structure Round4 (S : Finset ι) (x : ι → Fin n → ℝ) (r : ℝ) : Prop where
  norm : ∀ i ∈ S, x i ⬝ᵥ x i = r
  two : ∀ a b, ∑ i ∈ S, x i a * x i b = S.card * r / n * (1 : Matrix (Fin n) (Fin n) ℝ) a b
  four : ∀ a b c d, ∑ i ∈ S, x i a * x i b * (x i c * x i d) = S.card * r ^ 2 / (n * (n + 2)) *
    ((1 : Matrix (Fin n) (Fin n) ℝ) a b * (1 : Matrix (Fin n) (Fin n) ℝ) c d +
      (1 : Matrix (Fin n) (Fin n) ℝ) a c * (1 : Matrix (Fin n) (Fin n) ℝ) b d +
      (1 : Matrix (Fin n) (Fin n) ℝ) a d * (1 : Matrix (Fin n) (Fin n) ℝ) b c)

/-- The quadratic form of a matrix, in coordinates. -/
theorem quad_eq (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = ∑ a, ∑ b, M a b * (v a * v b) := by
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- The mean of a quadratic form is its trace. -/
theorem Round4.sum_quad {S : Finset ι} {x : ι → Fin n → ℝ} {r : ℝ} (h : Round4 S x r) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i ∈ S, x i ⬝ᵥ (M *ᵥ x i) = S.card * r / n * M.trace := by
  simp only [quad_eq]
  rw [sum_comm]
  have e : ∀ a, ∑ i ∈ S, ∑ b, M a b * (x i a * x i b) = S.card * r / n * M a a := fun a => by
    rw [sum_comm]
    simp only [← mul_sum, h.two, one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    ring
  simp only [e, ← mul_sum, trace, diag_apply]

/-- The mean square of a quadratic form. -/
theorem Round4.sum_quad_sq {S : Finset ι} {x : ι → Fin n → ℝ} {r : ℝ} (h : Round4 S x r) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i ∈ S, (x i ⬝ᵥ (M *ᵥ x i)) ^ 2 =
      S.card * r ^ 2 / (n * (n + 2)) * (M.trace ^ 2 + (M * Mᵀ).trace + (M * M).trace) := by
  have e1 : ∀ i, (x i ⬝ᵥ (M *ᵥ x i)) ^ 2 = ∑ a, ∑ b, ∑ c, ∑ d, M a b * M c d * (x i a * x i b * (x i c * x i d)) := fun i => by
    rw [quad_eq, sq, sum_mul_sum]
    simp only [sum_mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
  have e2 : ∑ i ∈ S, (x i ⬝ᵥ (M *ᵥ x i)) ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ d, M a b * M c d * ∑ i ∈ S, x i a * x i b * (x i c * x i d) := by
    simp only [e1, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
  have t1 : M.trace ^ 2 = ∑ a, ∑ b, ∑ c, ∑ d, M a b * M c d *
      ((1 : Matrix (Fin n) (Fin n) ℝ) a b * (1 : Matrix (Fin n) (Fin n) ℝ) c d) := by
    simp [trace, one_apply, sq, sum_mul_sum]
  have t2 : (M * Mᵀ).trace = ∑ a, ∑ b, ∑ c, ∑ d, M a b * M c d *
      ((1 : Matrix (Fin n) (Fin n) ℝ) a c * (1 : Matrix (Fin n) (Fin n) ℝ) b d) := by
    simp [trace, one_apply, mul_apply]
  have t3 : (M * M).trace = ∑ a, ∑ b, ∑ c, ∑ d, M a b * M c d *
      ((1 : Matrix (Fin n) (Fin n) ℝ) a d * (1 : Matrix (Fin n) (Fin n) ℝ) b c) := by
    simp [trace, one_apply, mul_apply]
  rw [e2, t1, t2, t3]
  simp only [h.four, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

/-! ## 3. The velocity of a vector under a projection -/

/-- The velocity of `v` under `P`: the relative difference of the length² that `P` keeps and the length² that it hides. -/
def vel (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  velocity ((P *ᵥ v) ⬝ᵥ (P *ᵥ v)) (((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v))

/-- An orthogonal projection. -/
structure IsOrthProj (P : Matrix (Fin n) (Fin n) ℝ) : Prop where
  idem : P * P = P
  symm : Pᵀ = P

theorem IsOrthProj.compl {P : Matrix (Fin n) (Fin n) ℝ} (h : IsOrthProj P) : IsOrthProj (1 - P) :=
  ⟨by rw [sub_mul, mul_sub, mul_sub, h.idem]; simp, by rw [transpose_sub, transpose_one, h.symm]⟩

/-- The length² kept is the quadratic form of `P`. -/
theorem IsOrthProj.kept {P : Matrix (Fin n) (Fin n) ℝ} (h : IsOrthProj P) (v : Fin n → ℝ) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
  rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, h.symm, h.idem]

/-- The trace of a projection is the number of dimensions it keeps. -/
theorem IsOrthProj.trace_eq {P : Matrix (Fin n) (Fin n) ℝ} (h : IsOrthProj P) : P.trace = (P.rank : ℝ) := by
  have hi : IsIdempotentElem (toLin' P) := by
    change toLin' P ∘ₗ toLin' P = toLin' P
    rw [← toLin'_mul, h.idem]
  have := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rwa [trace_toLin'_eq] at this

/-- Kept and hidden dimensions add up to `n`. -/
theorem IsOrthProj.rank_add {P : Matrix (Fin n) (Fin n) ℝ} (h : IsOrthProj P) : (P.rank : ℝ) + ((1 - P).rank : ℝ) = n := by
  rw [← h.trace_eq, ← h.compl.trace_eq, trace_sub, trace_one, Fintype.card_fin]
  ring

/-- On a vector of length² `r` the velocity is `2 (length² kept)/r − 1`. -/
theorem IsOrthProj.vel_eq {P : Matrix (Fin n) (Fin n) ℝ} (h : IsOrthProj P) {v : Fin n → ℝ} {r : ℝ} (hr : v ⬝ᵥ v = r) :
    vel P v = (2 * (v ⬝ᵥ (P *ᵥ v)) - r) / r := by
  unfold vel velocity
  rw [h.kept, h.compl.kept, sub_mulVec, one_mulVec, dotProduct_sub, hr]
  congr 1 <;> ring

variable {S : Finset ι} {x : ι → Fin n → ℝ} {r : ℝ}

/-- `n` is not zero when there is a vector that is not zero. -/
theorem Round4.pos (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) : (0 : ℝ) < n := by
  obtain ⟨i, hi⟩ := hS
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have := h.norm i hi
    simp only [dotProduct, univ_eq_empty, sum_empty] at this
    exact absurd this hr.ne
  · exact_mod_cast h0

/-- **The projection is the relative difference of the dimensions**: the mean velocity of the vectors under `P` is
`(A − B)/(A + B)`, `A` the dimensions kept and `B` the dimensions hidden. -/
theorem mean_velocity (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) :
    (∑ i ∈ S, vel P (x i)) / S.card = velocity P.rank (1 - P).rank := by
  have hn := h.pos hS hr
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hAB := hP.rank_add
  have e : ∑ i ∈ S, vel P (x i) = 2 / r * ∑ i ∈ S, x i ⬝ᵥ (P *ᵥ x i) - S.card := by
    rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hP.vel_eq (h.norm i hi)]
    field_simp
    push_cast
    ring
  rw [e, h.sum_quad, hP.trace_eq]
  unfold velocity
  rw [hAB, show ((1 - P).rank : ℝ) = n - P.rank by linarith]
  field_simp
  ring

/-- **The spread**: the variance of the velocities is `(1 − v²) · 2/(n + 2)`, `v` the relative difference of the dimensions. -/
theorem spread (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) :
    (∑ i ∈ S, (vel P (x i) - velocity P.rank (1 - P).rank) ^ 2) / S.card =
      (1 - velocity P.rank (1 - P).rank ^ 2) * (2 / (n + 2)) := by
  have hn := h.pos hS hr
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hAB := hP.rank_add
  have hB : ((1 - P).rank : ℝ) = n - P.rank := by linarith
  have hv : velocity P.rank (1 - P).rank = 2 * P.rank / n - 1 := by
    unfold velocity
    rw [hAB, hB]
    field_simp
    ring
  have e : ∑ i ∈ S, (vel P (x i) - velocity P.rank (1 - P).rank) ^ 2 =
      4 / r ^ 2 * ∑ i ∈ S, (x i ⬝ᵥ (P *ᵥ x i)) ^ 2 - 8 * P.rank / (n * r) * ∑ i ∈ S, x i ⬝ᵥ (P *ᵥ x i) +
        S.card * (2 * P.rank / n) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, card_eq_sum_ones, Nat.cast_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hP.vel_eq (h.norm i hi), hv]
    field_simp
    push_cast
    ring
  rw [e, h.sum_quad, h.sum_quad_sq, hP.symm, hP.idem, hP.trace_eq, hv]
  field_simp
  ring

/-- **Half kept, half hidden**: the mean velocity is `0` and the mean square is `2/(n + 2)`. -/
theorem mean_sq_half (h : Round4 S x r) (hS : S.Nonempty) (hr : 0 < r) {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P)
    (hhalf : P.rank = (1 - P).rank) :
    (∑ i ∈ S, vel P (x i)) / S.card = 0 ∧ (∑ i ∈ S, vel P (x i) ^ 2) / S.card = 2 / (n + 2) := by
  have h0 : velocity (P.rank : ℝ) ((1 - P).rank : ℝ) = 0 := by rw [hhalf]; simp [velocity]
  have h1 := mean_velocity h hS hr hP
  have h2 := spread h hS hr hP
  rw [h0] at h1 h2
  refine ⟨h1, ?_⟩
  simpa using h2

/-! ## 4. From the moments to `Round4` -/

section Polar

variable {K : Type*} [Field K] [CharZero K]

/-- Second moments, polarised. -/
theorem polar_two {S : Finset ι} {y : ι → Fin n → K} {c : K} (h : ∀ u, ∑ i ∈ S, (y i ⬝ᵥ u) ^ 2 = c * (u ⬝ᵥ u)) (a b : Fin n → K) :
    ∑ i ∈ S, (y i ⬝ᵥ a) * (y i ⬝ᵥ b) = c * (a ⬝ᵥ b) := by
  have e : ∑ i ∈ S, (y i ⬝ᵥ a) * (y i ⬝ᵥ b) = 1 / 4 * (∑ i ∈ S, (y i ⬝ᵥ (a + b)) ^ 2 - ∑ i ∈ S, (y i ⬝ᵥ (a - b)) ^ 2) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [dotProduct_add, dotProduct_sub]
    ring
  rw [e, h, h]
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_comm b a]
  ring

/-- Fourth moments, polarised. -/
theorem polar_four {S : Finset ι} {y : ι → Fin n → K} {c : K} (h : ∀ u, ∑ i ∈ S, (y i ⬝ᵥ u) ^ 4 = c * (u ⬝ᵥ u) ^ 2)
    (a b s t : Fin n → K) :
    ∑ i ∈ S, (y i ⬝ᵥ a) * (y i ⬝ᵥ b) * ((y i ⬝ᵥ s) * (y i ⬝ᵥ t)) =
      c / 3 * ((a ⬝ᵥ b) * (s ⬝ᵥ t) + (a ⬝ᵥ s) * (b ⬝ᵥ t) + (a ⬝ᵥ t) * (b ⬝ᵥ s)) := by
  have e : ∑ i ∈ S, (y i ⬝ᵥ a) * (y i ⬝ᵥ b) * ((y i ⬝ᵥ s) * (y i ⬝ᵥ t)) = 1 / 192 *
      (∑ i ∈ S, (y i ⬝ᵥ (a + b + s + t)) ^ 4 - ∑ i ∈ S, (y i ⬝ᵥ (a + b + s - t)) ^ 4 - ∑ i ∈ S, (y i ⬝ᵥ (a + b - s + t)) ^ 4 +
        ∑ i ∈ S, (y i ⬝ᵥ (a + b - s - t)) ^ 4 - ∑ i ∈ S, (y i ⬝ᵥ (a - b + s + t)) ^ 4 + ∑ i ∈ S, (y i ⬝ᵥ (a - b + s - t)) ^ 4 +
        ∑ i ∈ S, (y i ⬝ᵥ (a - b - s + t)) ^ 4 - ∑ i ∈ S, (y i ⬝ᵥ (a - b - s - t)) ^ 4) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [dotProduct_add, dotProduct_sub]
    ring
  rw [e, h, h, h, h, h, h, h, h]
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_comm b a, dotProduct_comm s a,
    dotProduct_comm t a, dotProduct_comm s b, dotProduct_comm t b, dotProduct_comm t s]
  ring

end Polar

/-- **Moments over `ℚ` give `Round4` over `ℝ`.** The second and fourth moments of rational vectors, known for every rational `u`, are those
of the sphere for every real matrix. -/
theorem Round4.of_rat {S : Finset ι} {y : ι → Fin n → ℚ} {ρ : ℚ} (hy : ∀ i ∈ S, y i ⬝ᵥ y i = ρ)
    (h2 : ∀ u, ∑ i ∈ S, (y i ⬝ᵥ u) ^ 2 = S.card * ρ / n * (u ⬝ᵥ u))
    (h4 : ∀ u, ∑ i ∈ S, (y i ⬝ᵥ u) ^ 4 = 3 * (S.card * ρ ^ 2 / (n * (n + 2))) * (u ⬝ᵥ u) ^ 2) :
    Round4 S (fun i a => (y i a : ℝ)) ρ := by
  have one : ∀ a b : Fin n, (Pi.single a (1 : ℚ) : Fin n → ℚ) ⬝ᵥ Pi.single b 1 = (1 : Matrix (Fin n) (Fin n) ℚ) a b := fun a b => by
    rw [dotProduct_single_one, one_apply, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have cast : ∀ a b : Fin n, (((1 : Matrix (Fin n) (Fin n) ℚ) a b : ℚ) : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) a b := fun a b => by
    rw [one_apply, one_apply]; split_ifs <;> simp
  refine ⟨fun i hi => ?_, fun a b => ?_, fun a b s t => ?_⟩
  · have := hy i hi
    simp only [dotProduct] at this ⊢
    exact_mod_cast this
  · have := polar_two h2 (Pi.single a 1) (Pi.single b 1)
    simp only [one] at this
    simp only [dotProduct_single_one] at this
    rw [← cast]
    exact_mod_cast this
  · have := polar_four h4 (Pi.single a 1) (Pi.single b 1) (Pi.single s 1) (Pi.single t 1)
    simp only [one] at this
    simp only [dotProduct_single_one] at this
    simp only [← cast]
    rw [mul_div_cancel_left₀ _ (by norm_num : (3 : ℚ) ≠ 0)] at this
    exact_mod_cast this

end RH.DimensionVelocity
