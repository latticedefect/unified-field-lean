import Vendor.Whole.Dec24.MetricCodes.Part10
import Vendor.Dec12.Designs
import Vendor.Whole.Nov01.E8Theta
import Vendor.Whole.Dec24.ColourLattice.E8Models

/-!
# The 240 roots of E8 are a kissing configuration in dimension 8

What the Lean states:

* `e8Point` sends a vector `x ∈ ℤ⁸` to `x / (2√2)` in `SpherePacking.Euclidean 8 = EuclideanSpace ℝ (Fin 8)`.
  `e8Point_inner`: `⟪e8Point x, e8Point y⟫ = (x · y) / 8`. `e8Point_injective`: the map is injective.
* `sq_sum_of_mem_e8RootsDbl`: every root of `RH.GluedGenus.e8RootsDbl` (doubled coordinates) has `∑ xᵢ² = 8`, so
  `e8Point_norm`: its image has norm 1.
* `e8_dist_sq`: for two roots, `∑ (xᵢ − yᵢ)² = 16 − 2 x · y`; `e8_eq_of_dot_eq_eight`: `x · y = 8` only for `x = y`;
  `e8_dot_le_four`: two distinct roots have `x · y ≤ 4`; `e8Point_inner_le_half`: their images have inner product at
  most `1/2`.
* `e8Code`: the 240 images as an element of OpenAI's `SpherePacking.SphericalCode 8 (1/2)`; `e8Code_card`: it has 240
  points.
* **`e8_kissing`**: `240 ≤ SpherePacking.kissingNumber 8`.
* `e8Count_one_set`: the set counted by `RH.Thesis.PackingE8.e8Count 1` (the vectors of `E8` of norm 2, in doubled
  coordinates) is `e8RootsDbl`; `e8Code_points_eq`: the code is the image of that set under `e8Point`;
  `e8Code_card_eq_e8Count`: the code has `e8Count 1` points; **`e8Count_one_le_kissingNumber`**:
  `e8Count 1 ≤ SpherePacking.kissingNumber 8`.
* `E4_coeff_one_eq_e8Count`: the first `q`-coefficient of Mathlib's `E₄` is `e8Count 1`;
  **`E4_coeff_one_le_kissingNumber`**: that coefficient is a natural number at most `SpherePacking.kissingNumber 8`.

Which objects it joins, and why this is on the path: OpenAI's kissing number (`SpherePacking.kissingNumber`, the largest
spherical code at angle `1/2`, from openai/ten-proofs `MetricCodes.lean`) is a supremum over codes. The tree's E8 roots
(`RH.GluedGenus.e8RootsDbl`, the designs and the glued genus; equal by `RH.ColourLattice.e8RootsDbl_eq` to
`RH.Thesis.PackingE8.e8RootsDbl` of the theta series) give one such code with 240 points. Its size is the vector count
`e8Count 1`, which is the first coefficient of the E8 theta series and, through `RH.Thesis.PackingE8.E4_coeff`, the first
coefficient `240 σ₃(1)` of `E₄`. So the kissing number in dimension 8 is bounded below by the first coefficient of `E₄`.
The upper bound `kissingNumber 8 ≤ 240` is not stated here.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open ModularForm UpperHalfPlane MatrixGroups EisensteinSeries

namespace RH.PackingJoins

/-! ## The scaling map `x ↦ x / (2√2)` -/

/-- The point `x / (2√2)` of `EuclideanSpace ℝ (Fin 8)` for a vector `x ∈ ℤ⁸` in doubled coordinates. -/
def e8Point (x : Fin 8 → ℤ) : SpherePacking.Euclidean 8 :=
  WithLp.toLp 2 (fun i => (x i : ℝ) / (2 * Real.sqrt 2))

/-- The inner product of `e8Point x` and `e8Point y` is the dot product `∑ xᵢ yᵢ` divided by `8`. -/
theorem e8Point_inner (x y : Fin 8 → ℤ) :
    ⟪e8Point x, e8Point y⟫_ℝ = ((∑ i, x i * y i : ℤ) : ℝ) / 8 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [e8Point, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  rw [h2]
  ring

/-- `e8Point` is injective. -/
theorem e8Point_injective : Function.Injective e8Point := by
  intro x y h
  funext i
  have h' := congrArg (fun v : SpherePacking.Euclidean 8 => v i) h
  have hs : (2 * Real.sqrt 2) ≠ 0 := by positivity
  simp only [e8Point, PiLp.toLp_apply] at h'
  exact_mod_cast (div_left_inj' hs).1 h'

/-- A vector `x ∈ ℤ⁸` with `∑ xᵢ² = 8` is sent to a point of norm `1`. -/
theorem e8Point_norm (x : Fin 8 → ℤ) (hx : ∑ i, x i ^ 2 = 8) : ‖e8Point x‖ = 1 := by
  have h := e8Point_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  have h8 : (∑ i, x i * x i : ℤ) = 8 := by simpa [sq] using hx
  rw [h8] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · exact absurd h (by linarith [norm_nonneg (e8Point x)])

/-! ## The dot products of the roots -/

/-- Every root of `RH.GluedGenus.e8RootsDbl` has squared norm `∑ xᵢ² = 8`. -/
theorem sq_sum_of_mem_e8RootsDbl {x : Fin 8 → ℤ} (hx : x ∈ RH.GluedGenus.e8RootsDbl) :
    ∑ i, x i ^ 2 = 8 := by
  unfold RH.GluedGenus.e8RootsDbl at hx
  rcases Finset.mem_union.mp hx with h | h
  · exact (Finset.mem_filter.mp h).2.2
  · exact (Finset.mem_filter.mp h).2.2

/-- For two roots, the squared norm of `x − y` is `16 − 2 x · y`. -/
theorem e8_dist_sq {x y : Fin 8 → ℤ} (hx : x ∈ RH.GluedGenus.e8RootsDbl)
    (hy : y ∈ RH.GluedGenus.e8RootsDbl) :
    ∑ i, (x i - y i) ^ 2 = 16 - 2 * ∑ i, x i * y i := by
  have h : ∑ i, (x i - y i) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, x i * y i + ∑ i, y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, sq_sum_of_mem_e8RootsDbl hx, sq_sum_of_mem_e8RootsDbl hy]
  ring

/-- Two roots with dot product `8` are equal. -/
theorem e8_eq_of_dot_eq_eight {x y : Fin 8 → ℤ} (hx : x ∈ RH.GluedGenus.e8RootsDbl)
    (hy : y ∈ RH.GluedGenus.e8RootsDbl) (hxy : ∑ i, x i * y i = 8) : x = y := by
  have hsum : ∑ i, (x i - y i) ^ 2 = 0 := by
    rw [e8_dist_sq hx hy, hxy]
    norm_num
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j - y j))).mp hsum i
    (Finset.mem_univ i)
  have hi' : x i - y i = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hi
  linarith

/-- Two distinct roots have dot product at most `4`. -/
theorem e8_dot_le_four {x y : Fin 8 → ℤ} (hx : x ∈ RH.GluedGenus.e8RootsDbl)
    (hy : y ∈ RH.GluedGenus.e8RootsDbl) (hne : x ≠ y) : ∑ i, x i * y i ≤ 4 := by
  have hv := RH.GluedGenus.e8_inner_values_vendored x hx y hy
  have h8 : ∑ i, x i * y i ≠ 8 := fun h => hne (e8_eq_of_dot_eq_eight hx hy h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h | h | h <;> omega

/-- The images of two distinct roots have inner product at most `1/2`. -/
theorem e8Point_inner_le_half {x y : Fin 8 → ℤ} (hx : x ∈ RH.GluedGenus.e8RootsDbl)
    (hy : y ∈ RH.GluedGenus.e8RootsDbl) (hne : x ≠ y) :
    ⟪e8Point x, e8Point y⟫_ℝ ≤ (1 : ℝ) / 2 := by
  rw [e8Point_inner]
  have h : ((∑ i, x i * y i : ℤ) : ℝ) ≤ 4 := by exact_mod_cast e8_dot_le_four hx hy hne
  linarith

/-! ## The spherical code and the kissing number -/

/-- The 240 roots of `E8`, scaled to the unit sphere, as a spherical code at `1/2` in dimension `8` in the sense of
OpenAI's `SpherePacking.SphericalCode`. -/
def e8Code : SpherePacking.SphericalCode 8 ((1 : ℝ) / 2) where
  points := RH.GluedGenus.e8RootsDbl.map ⟨e8Point, e8Point_injective⟩
  unit_norm := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact e8Point_norm x (sq_sum_of_mem_e8RootsDbl hx)
  inner_le := by
    intro v hv w hw hvw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
    exact e8Point_inner_le_half hx hy (fun h => hvw (by rw [h]))

/-- The code `e8Code` has 240 points. -/
theorem e8Code_card : e8Code.points.card = 240 := by
  show (RH.GluedGenus.e8RootsDbl.map ⟨e8Point, e8Point_injective⟩).card = 240
  rw [Finset.card_map, RH.GluedGenus.e8RootsDbl_card_vendored]

/-- **The kissing number in dimension 8 is at least 240**: `240 ≤ SpherePacking.kissingNumber 8`. -/
theorem e8_kissing : (240 : ℕ∞) ≤ SpherePacking.kissingNumber 8 := by
  have h := SpherePacking.sphericalCode_card_le_number e8Code
  rw [e8Code_card] at h
  exact_mod_cast h

/-! ## The first coefficient of the theta series -/

/-- The set counted by `RH.Thesis.PackingE8.e8Count 1`, the vectors of `E8` of norm `2` in doubled coordinates, is the
set of roots `RH.GluedGenus.e8RootsDbl`. -/
theorem e8Count_one_set :
    {x : Fin 8 → ℤ | RH.Thesis.PackingE8.InE8 x ∧ ∑ i, x i ^ 2 = 8 * ((1 : ℕ) : ℤ)} =
      ↑RH.GluedGenus.e8RootsDbl := by
  have hsub : (↑RH.GluedGenus.e8RootsDbl : Set (Fin 8 → ℤ)) ⊆
      {x : Fin 8 → ℤ | RH.Thesis.PackingE8.InE8 x ∧ ∑ i, x i ^ 2 = 8 * ((1 : ℕ) : ℤ)} := by
    intro x hx
    rw [Finset.mem_coe, RH.ColourLattice.e8RootsDbl_eq] at hx
    unfold RH.Thesis.PackingE8.e8RootsDbl at hx
    simp only [Set.mem_ofPred_eq, Nat.cast_one, mul_one]
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp h).2
  have hcard : {x : Fin 8 → ℤ | RH.Thesis.PackingE8.InE8 x ∧
      ∑ i, x i ^ 2 = 8 * ((1 : ℕ) : ℤ)}.ncard = 240 := RH.Thesis.PackingE8.e8Count_one
  have hfin : {x : Fin 8 → ℤ | RH.Thesis.PackingE8.InE8 x ∧
      ∑ i, x i ^ 2 = 8 * ((1 : ℕ) : ℤ)}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hcard]; norm_num)
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ hfin).symm
  rw [hcard, Set.ncard_coe_finset, RH.GluedGenus.e8RootsDbl_card_vendored]

/-- The points of `e8Code` are the images under `e8Point` of the vectors counted by `RH.Thesis.PackingE8.e8Count 1`. -/
theorem e8Code_points_eq :
    (↑e8Code.points : Set (SpherePacking.Euclidean 8)) =
      e8Point '' {x : Fin 8 → ℤ | RH.Thesis.PackingE8.InE8 x ∧ ∑ i, x i ^ 2 = 8 * ((1 : ℕ) : ℤ)} := by
  rw [e8Count_one_set]
  show (↑(RH.GluedGenus.e8RootsDbl.map ⟨e8Point, e8Point_injective⟩) : Set (SpherePacking.Euclidean 8)) = _
  rw [Finset.coe_map]
  rfl

/-- The number of points of `e8Code` is `RH.Thesis.PackingE8.e8Count 1`, the first coefficient of the E8 theta
series. -/
theorem e8Code_card_eq_e8Count : e8Code.points.card = RH.Thesis.PackingE8.e8Count 1 := by
  rw [← Set.ncard_coe_finset, e8Code_points_eq, Set.ncard_image_of_injective _ e8Point_injective]
  rfl

/-- **The first coefficient of the E8 theta series bounds the kissing number in dimension 8 from below**:
`e8Count 1 ≤ SpherePacking.kissingNumber 8`. -/
theorem e8Count_one_le_kissingNumber :
    (RH.Thesis.PackingE8.e8Count 1 : ℕ∞) ≤ SpherePacking.kissingNumber 8 := by
  rw [← e8Code_card_eq_e8Count]
  exact SpherePacking.sphericalCode_card_le_number e8Code

/-- The first `q`-coefficient of Mathlib's `E₄` is `RH.Thesis.PackingE8.e8Count 1`. -/
theorem E4_coeff_one_eq_e8Count :
    PowerSeries.coeff 1 (qExpansion 1 ⇑(E₄ : ModularForm 𝒮ℒ 4)) =
      (RH.Thesis.PackingE8.e8Count 1 : ℂ) := by
  rw [RH.Thesis.PackingE8.E4_coeff, if_neg one_ne_zero, RH.Thesis.PackingE8.e8Count_one_eq_sigma]

/-- **The first coefficient of `E₄` bounds the kissing number in dimension 8 from below**: it is a natural number `m`
with `m ≤ SpherePacking.kissingNumber 8`. -/
theorem E4_coeff_one_le_kissingNumber :
    ∃ m : ℕ, PowerSeries.coeff 1 (qExpansion 1 ⇑(E₄ : ModularForm 𝒮ℒ 4)) = (m : ℂ) ∧
      (m : ℕ∞) ≤ SpherePacking.kissingNumber 8 :=
  ⟨RH.Thesis.PackingE8.e8Count 1, E4_coeff_one_eq_e8Count, e8Count_one_le_kissingNumber⟩

end RH.PackingJoins
