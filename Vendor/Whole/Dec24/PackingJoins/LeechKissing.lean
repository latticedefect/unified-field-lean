import Vendor.Whole.Dec24.MetricCodes.Part10
import Vendor.Whole.Dec14.LeechLattice.LeechLattice
import Vendor.Whole.Dec14.DeltaStep.DeltaStep

/-!
# The 196560 shortest vectors of the Leech lattice are a kissing configuration in dimension 24

What the Lean states:

* `leechMin_finite`: the set `RH.LeechLattice.leechMin` of vectors `x` of `√8 Λ = RH.LeechLattice.leechInt ⊂ ℤ²⁴`
  with `x · x = 32` is finite. `leechShortest` is that set as a `Finset`; `mem_leechShortest`:
  `x ∈ leechShortest ↔ x ∈ leechInt ∧ x · x = 32`; `leechShortest_card`: it has `leechMin.ncard = 196560` elements.
* `leechMin_dot_le`: two distinct vectors of `leechMin` have `x · y ≤ 16`, because `x − y` is a nonzero vector of
  `leechInt` and so `(x − y) · (x − y) = 64 − 2 x · y ≥ 32` (`RH.LeechLattice.leechInt_min`).
* `leechPoint` sends `x ∈ ℤ²⁴` to `x / √32` in `SpherePacking.Euclidean 24 = EuclideanSpace ℝ (Fin 24)`.
  `leechPoint_eq`: `x / √32 = ½ (x / √8)`, half the point `RH.LeechLattice.leechVec x` of the real lattice `Λ`.
  `leechPoint_inner`: `⟪x / √32, y / √32⟫ = x · y / 32`; `leechPoint_injective`; `leechPoint_norm`: a vector of
  `leechMin` goes to a unit vector; `leechPoint_inner_le_half`: two distinct ones go to points with inner product
  at most `1/2`.
* `leechKissingCode`: the images of the vectors of `leechMin`, an element of OpenAI's
  `SpherePacking.SphericalCode 24 (1/2)`. `leechKissingCode_points`: its points are the halves `½ v` of the vectors
  `v ∈ Λ` with `‖v‖² = 4`. `leechKissingCode_card`: it has `leechMin.ncard` points, which is `196560`.
* **`leech_kissing`**: `196560 ≤ SpherePacking.kissingNumber 24`; `leechMin_ncard_le_kissingNumber`: the same bound
  read as `leechMin.ncard ≤ kissingNumber 24`.
* `leechMin_ncard_eq_theta_coeff`: `leechMin.ncard` is the `q²` coefficient of the tree's Leech theta series
  `RH.LeechLock.ThetaLeech = E₁₂ − (65520/691)Δ`; `leechMin_ncard_eq_E4_cube_coeff`: it is the `q²` coefficient of
  `E₄³ − 720 Δ`, the product of Mathlib's `q`-expansions of `E₄` and `Δ` (`RH.DeltaStep.latExt_one_eq_leech`).
  **`theta_coeff_two_le_kissingNumber`**: that coefficient is a natural number at most `kissingNumber 24`.

What it joins. The count is the tree's: `RH.LeechLattice.leechMin_ncard` sorts the norm-32 vectors of `√8 Λ` by
shape, `(∓3, ±1²³)`, `(±4², 0²²)` and `(±2⁸, 0¹⁶)`, through the tree's Golay code `golayGen` moved by `golaySigma`
(`RH.LeechLattice.leechMin_cases`, with the 759 octads of `golayLeech_wcount`), and finds `98304 + 1104 + 97152`.
Those shortest vectors, scaled to the unit sphere, are a spherical code at angle `1/2`, so they bound OpenAI's
kissing number `SpherePacking.kissingNumber 24` (openai/ten-proofs `MetricCodes.lean`, a supremum over such codes)
from below. The same number is the `q²` coefficient of the Leech theta series, through
`RH.LeechLattice.theta_coeff_two` and the identity `ThetaLeech = E₄³ − 720 Δ` of `RH.DeltaStep`. So the shortest
vectors counted by the code are both the kissing configuration and the `q²` coefficient. The upper bound
`kissingNumber 24 ≤ 196560` is not stated here.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open ModularForm UpperHalfPlane MatrixGroups EisensteinSeries
open RH.LeechLattice

namespace RH.PackingJoins

/-! ## The shortest vectors as a finset -/

/-- The vectors of `√8 Λ` with `x · x = 32` form a finite set: there are `196560` of them. -/
theorem leechMin_finite : leechMin.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [leechMin_ncard]; norm_num)

/-- The shortest vectors of `√8 Λ`, the set `RH.LeechLattice.leechMin`, as a `Finset`. -/
def leechShortest : Finset (Fin 24 → ℤ) := leechMin_finite.toFinset

/-- A vector is in `leechShortest` exactly when it lies in `√8 Λ` and has `x · x = 32`. -/
theorem mem_leechShortest (x : Fin 24 → ℤ) : x ∈ leechShortest ↔ x ∈ leechInt ∧ x ⬝ᵥ x = 32 :=
  leechMin_finite.mem_toFinset

/-- `leechShortest` has `leechMin.ncard` elements. -/
theorem leechShortest_card_eq_ncard : leechShortest.card = leechMin.ncard :=
  (Set.ncard_eq_toFinset_card leechMin leechMin_finite).symm

/-- `leechShortest` has `196560` elements. -/
theorem leechShortest_card : leechShortest.card = 196560 := by
  rw [leechShortest_card_eq_ncard, leechMin_ncard]

/-! ## The dot products of the shortest vectors -/

/-- Two distinct shortest vectors of `√8 Λ` have dot product at most `16`. -/
theorem leechMin_dot_le {x y : Fin 24 → ℤ} (hx : x ∈ leechMin) (hy : y ∈ leechMin) (hne : x ≠ y) :
    x ⬝ᵥ y ≤ 16 := by
  obtain ⟨hxL, hx32⟩ := hx
  obtain ⟨hyL, hy32⟩ := hy
  have hd := leechInt_min (x - y) (sub_mem hxL hyL) (sub_ne_zero.2 hne)
  have e : (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm y x]
    ring
  rw [e, hx32, hy32] at hd
  linarith

/-! ## The scaling map `x ↦ x / √32` -/

/-- The point `x / √32` of `EuclideanSpace ℝ (Fin 24)` for a vector `x ∈ ℤ²⁴`. -/
def leechPoint (x : Fin 24 → ℤ) : SpherePacking.Euclidean 24 :=
  (Real.sqrt 32)⁻¹ • WithLp.toLp 2 (fun j => (x j : ℝ))

/-- `√32 = 2√8`. -/
theorem sqrt_thirtyTwo : Real.sqrt 32 = 2 * Real.sqrt 8 := by
  rw [show (32 : ℝ) = 2 ^ 2 * 8 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) 8,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- `x / √32` is half of the point `x / √8` of the real Leech lattice `Λ`. -/
theorem leechPoint_eq (x : Fin 24 → ℤ) : leechPoint x = (2 : ℝ)⁻¹ • leechVec x := by
  unfold leechPoint leechVec
  rw [smul_smul, sqrt_thirtyTwo, mul_inv]

/-- The inner product of `leechPoint x` and `leechPoint y` is `x · y / 32`. -/
theorem leechPoint_inner (x y : Fin 24 → ℤ) :
    ⟪leechPoint x, leechPoint y⟫_ℝ = ((x ⬝ᵥ y : ℤ) : ℝ) / 32 := by
  rw [leechPoint_eq, leechPoint_eq, real_inner_smul_left, real_inner_smul_right, inner_leechVec]
  ring

/-- `leechPoint` is injective. -/
theorem leechPoint_injective : Function.Injective leechPoint := by
  intro x y h
  rw [leechPoint_eq, leechPoint_eq] at h
  exact leechVec_injective (smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h)

/-- A vector `x ∈ ℤ²⁴` with `x · x = 32` is sent to a point of norm `1`. -/
theorem leechPoint_norm {x : Fin 24 → ℤ} (hx : x ⬝ᵥ x = 32) : ‖leechPoint x‖ = 1 := by
  have h1 : ‖leechPoint x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, leechPoint_inner, hx]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- The images of two distinct shortest vectors have inner product at most `1/2`. -/
theorem leechPoint_inner_le_half {x y : Fin 24 → ℤ} (hx : x ∈ leechMin) (hy : y ∈ leechMin) (hne : x ≠ y) :
    ⟪leechPoint x, leechPoint y⟫_ℝ ≤ (1 : ℝ) / 2 := by
  rw [leechPoint_inner]
  have h : ((x ⬝ᵥ y : ℤ) : ℝ) ≤ 16 := by exact_mod_cast leechMin_dot_le hx hy hne
  linarith

/-! ## The spherical code and the kissing number -/

/-- The 196560 shortest vectors of the Leech lattice, scaled to the unit sphere, as a spherical code at `1/2` in
dimension `24` in the sense of OpenAI's `SpherePacking.SphericalCode`. -/
def leechKissingCode : SpherePacking.SphericalCode 24 ((1 : ℝ) / 2) where
  points := leechShortest.map ⟨leechPoint, leechPoint_injective⟩
  unit_norm := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact leechPoint_norm ((mem_leechShortest x).1 hx).2
  inner_le := by
    intro v hv w hw hvw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
    exact leechPoint_inner_le_half ((mem_leechShortest x).1 hx) ((mem_leechShortest y).1 hy)
      (fun h => hvw (by rw [h]))

/-- The points of `leechKissingCode` are the halves `½ v` of the vectors `v` of the real Leech lattice `Λ` with
`‖v‖² = 4`. -/
theorem leechKissingCode_points :
    (↑leechKissingCode.points : Set (SpherePacking.Euclidean 24)) =
      (fun v => (2 : ℝ)⁻¹ • v) '' {v : EuclideanSpace ℝ (Fin 24) | v ∈ Λ ∧ ‖v‖ ^ 2 = 4} := by
  have hshell : {v : EuclideanSpace ℝ (Fin 24) | v ∈ Λ ∧ ‖v‖ ^ 2 = 4} = leechVec '' leechMin := by
    ext v
    constructor
    · rintro ⟨hv, h4⟩
      obtain ⟨x, hx, rfl⟩ := (mem_Λ_iff v).1 hv
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      rw [norm_sq_leechVec] at h4
      have : ((x ⬝ᵥ x : ℤ) : ℝ) = 32 := by linarith
      exact_mod_cast this
    · rintro ⟨x, ⟨hx, h32⟩, rfl⟩
      refine ⟨(mem_Λ_iff _).2 ⟨x, hx, rfl⟩, ?_⟩
      rw [norm_sq_leechVec, h32]
      norm_num
  have hpts : (↑leechKissingCode.points : Set (SpherePacking.Euclidean 24)) = leechPoint '' leechMin := by
    show (↑(leechShortest.map ⟨leechPoint, leechPoint_injective⟩) : Set (SpherePacking.Euclidean 24)) = _
    rw [Finset.coe_map]
    show leechPoint '' ↑leechShortest = _
    rw [leechShortest, Set.Finite.coe_toFinset]
  rw [hpts, hshell, Set.image_image]
  exact Set.image_congr fun x _ => leechPoint_eq x

/-- **The kissing configuration has `leechMin.ncard` points**: the code `leechKissingCode` has as many points as
`√8 Λ` has vectors with `x · x = 32`. -/
theorem leechKissingCode_card_eq_ncard : leechKissingCode.points.card = leechMin.ncard := by
  show (leechShortest.map ⟨leechPoint, leechPoint_injective⟩).card = _
  rw [Finset.card_map, leechShortest_card_eq_ncard]

/-- The code `leechKissingCode` has `196560` points. -/
theorem leechKissingCode_card : leechKissingCode.points.card = 196560 := by
  rw [leechKissingCode_card_eq_ncard, leechMin_ncard]

/-- **The number of shortest vectors of the Leech lattice bounds the kissing number in dimension 24 from below**:
`leechMin.ncard ≤ SpherePacking.kissingNumber 24`. -/
theorem leechMin_ncard_le_kissingNumber : (leechMin.ncard : ℕ∞) ≤ SpherePacking.kissingNumber 24 := by
  rw [← leechKissingCode_card_eq_ncard]
  exact SpherePacking.sphericalCode_card_le_number leechKissingCode

/-- **The kissing number in dimension 24 is at least 196560**: `196560 ≤ SpherePacking.kissingNumber 24`. -/
theorem leech_kissing : (196560 : ℕ∞) ≤ SpherePacking.kissingNumber 24 := by
  have h := leechMin_ncard_le_kissingNumber
  rw [leechMin_ncard] at h
  exact_mod_cast h

/-! ## The `q²` coefficient of the Leech theta series -/

/-- The number of shortest vectors of `√8 Λ` is the `q²` coefficient of the tree's Leech theta series
`RH.LeechLock.ThetaLeech = E₁₂ − (65520/691)Δ`. -/
theorem leechMin_ncard_eq_theta_coeff :
    (leechMin.ncard : ℂ) = (qExpansion 1 RH.LeechLock.ThetaLeech).coeff 2 := by
  rw [theta_coeff_two, leech_shell_two, leechMin_ncard]

/-- The number of shortest vectors of `√8 Λ` is the `q²` coefficient of `E₄³ − 720 Δ`, formed from Mathlib's
`q`-expansions of `E₄` and `Δ`. -/
theorem leechMin_ncard_eq_E4_cube_coeff :
    (leechMin.ncard : ℂ) =
      PowerSeries.coeff 2 ((qExpansion 1 E₄) ^ 3 - 720 * qExpansion 1 CuspForm.discriminant) := by
  rw [leechMin_ncard_eq_theta_coeff, RH.DeltaStep.latExt_one_eq_leech.2.1]

/-- **The `q²` coefficient of the Leech theta series bounds the kissing number in dimension 24 from below**: the
`q²` coefficient of `RH.LeechLock.ThetaLeech`, which is also that of `E₄³ − 720 Δ`, is a natural number `m`, the
number of shortest vectors of `√8 Λ`, with `m ≤ SpherePacking.kissingNumber 24`. -/
theorem theta_coeff_two_le_kissingNumber :
    ∃ m : ℕ, (qExpansion 1 RH.LeechLock.ThetaLeech).coeff 2 = (m : ℂ) ∧
      PowerSeries.coeff 2 ((qExpansion 1 E₄) ^ 3 - 720 * qExpansion 1 CuspForm.discriminant) = (m : ℂ) ∧
      m = leechMin.ncard ∧ (m : ℕ∞) ≤ SpherePacking.kissingNumber 24 :=
  ⟨leechMin.ncard, leechMin_ncard_eq_theta_coeff.symm, leechMin_ncard_eq_E4_cube_coeff.symm, rfl,
    leechMin_ncard_le_kissingNumber⟩

end RH.PackingJoins
