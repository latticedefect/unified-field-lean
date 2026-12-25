import Vendor.Whole.Dec24.PackingJoins.NiemeierOptimal
import Vendor.Whole.Dec24.PackingJoins.KissingTwentyFour
import Vendor.Whole.Dec24.NiemeierClasses.GolayCode

/-!
# The densities of the 24 Niemeier lattices and their kissing numbers

What the Lean states.

* The contact number. `contactNumber S`: the number of centres of a packing of Math Inc's copy at distance `separation` from
  the centre `0`, the balls that touch the ball at `0`. `latPacking_contactNumber`: for the lattice packing of `latR A` at a
  separation `s` with `s² = 2m`, it is `rL A m`, the number of vectors of `A` with `½ x · x = 2m` (`rR_latR`).
* The 24 packings. `niemeierPacking i`: the lattice packing of Niemeier's `latR (classLat i)` at its minimal distance,
  `niemeierSep i` (`2` for the Leech class 23, `√2` for the other 23 classes); `niemeierPacking_twentyThree`: class 23 is Math
  Inc's `LeechPacking`.
* Density and kissing, class by class. **`niemeierPacking_density`**: `SpherePackingConstant 24` for class 23,
  `2⁻¹² · SpherePackingConstant 24` for every other class. **`niemeierPacking_contactNumber`**: `196560` for class 23,
  `24 h` for the class with Coxeter number `h` (its roots, `all_classes_rootSystem`). **`niemeierPacking_contactNumber_le`**:
  for `i ≠ 23` that is at most `24 · 46 = 1104`, below the kissing number.
* The join. **`niemeier_contactNumber_eq_kissingNumber_iff`**: the contact number of class `i` is OpenAI's kissing number
  `SpherePacking.kissingNumber 24` exactly when `i = 23`. **`niemeier_density_optimal_iff_kissing`**: the packing of class
  `i` has the optimal density exactly when its contact number is the kissing number. So in dimension 24, among the
  Niemeier lattices, the densest packing and the largest number of touching balls are the same class.
* The kissing number in every class. **`kissingNumber_eq_shells`**: for every even unimodular `A` of `ℚ²⁴`,
  `kissingNumber 24 = r_A(2) + 24 r_A(1)` (`rL_shell_two24`: the theta series of `A` is `Θ_Λ + r_A(1) Δ`).
  **`kissingNumber_eq_class_shells`**: for a class with roots, `kissingNumber 24` is its number of norm-4 vectors plus 24 times
  its contact number; for class 23 (`kissingNumber_eq_contactNumber_twentyThree`) it is the contact number itself.
  `kissingNumber_eq_lattice_shells`: the same identity for every even unimodular lattice of Math Inc's copy
  (`RH.PlaneJoins.lattice_shell_two`).

What it joins. The tree's Niemeier classification and its root counts (`RH.NiemeierClasses`: `classLat`, the 24 classes,
`rL (classLat i) 1 = 24 h`, the shell identity `r(2) + 24 r(1) = 196560` from the theta series), the packing densities of
`NiemeierOptimal.lean` (Math Inc's density formula), and OpenAI's kissing number in dimension 24
(`kissingNumber_twentyFour`, the Delsarte bound met by the Leech lattice). The kissing number 196560 is not only the contact
number of the Leech class: it is `r(2) + 24 r(1)` in every Niemeier class, the `q²` coefficient that the theta series of
every even unimodular lattice of rank 24 shares with `Θ_Λ` once its roots are counted 24 times. With roots the balls are
smaller (radius `√2/2`, density `2⁻¹²` of the optimum) and touch `24 h ≤ 1104` neighbours; without roots they reach the
optimum and the kissing number together.

Names. Math Inc's names are written with `SPPort.`, the tree's Niemeier names with `RH.NiemeierClasses.`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PackingJoins

open MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

open RH.NiemeierClasses (V24 GoodLatN latR classLat)

variable {A : AddSubgroup V24}

/-! ## The contact number of a packing -/

/-- **The contact number** of a packing of Math Inc's copy at the centre `0`: the centres at distance `separation`. -/
def contactNumber (S : SPPort.PeriodicSpherePacking 24) : ℕ :=
  {v | v ∈ S.centers ∧ dist v 0 = S.separation}.ncard

/-- `‖v‖ = c` exactly when `‖v‖² = c²`, for `c ≥ 0`. -/
theorem norm_eq_iff_sq {v : ℝ²⁴} {c : ℝ} (hc : 0 ≤ c) : ‖v‖ = c ↔ ‖v‖ ^ 2 = c ^ 2 := by
  constructor
  · intro h
    rw [h]
  · intro h
    have h' := congrArg Real.sqrt h
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hc] at h'

/-- **The contact number of a lattice packing** of `latR A` at a separation `s` with `s² = 2m` is `rL A m`. -/
theorem latPacking_contactNumber (hA : GoodLatN A) (s : ℝ) (hs : 0 < s)
    (hmin : ∀ v : ℝ²⁴, v ∈ latR A → v ≠ 0 → s ≤ ‖v‖) (m : ℕ) (hsm : s ^ 2 = 2 * (m : ℝ)) :
    contactNumber (latPacking A hA s hs hmin) = RH.PlaneJoins.rL A m := by
  have hset : {v | v ∈ (latPacking A hA s hs hmin).centers ∧ dist v 0 = (latPacking A hA s hs hmin).separation} =
      {v : ℝ²⁴ | v ∈ latR A ∧ ‖v‖ ^ 2 = (2 : ℝ) * m} := by
    ext v
    simp only [Set.mem_ofPred_eq, dist_zero_right]
    change v ∈ latR A ∧ ‖v‖ = s ↔ v ∈ latR A ∧ ‖v‖ ^ 2 = 2 * (m : ℝ)
    rw [← hsm]
    exact and_congr_right fun _ => norm_eq_iff_sq hs.le
  unfold contactNumber
  rw [hset]
  exact RH.NiemeierClasses.rR_latR (A := A) m

/-! ## The 24 packings -/

/-- **The minimal distance of class `i`**: `2` for the Leech class 23, `√2` for the other 23 (their roots). -/
def niemeierSep (i : Fin 24) : ℝ := if i = 23 then 2 else Real.sqrt 2

theorem niemeierSep_pos (i : Fin 24) : 0 < niemeierSep i := by
  unfold niemeierSep
  split_ifs
  · norm_num
  · positivity

theorem niemeierSep_le (i : Fin 24) :
    ∀ v : ℝ²⁴, v ∈ latR (classLat i) → v ≠ 0 → niemeierSep i ≤ ‖v‖ := by
  unfold niemeierSep
  split_ifs with h
  · subst h
    exact two_le_norm_latR (RH.NiemeierClasses.classLat_goodLatN 23) rL_classLat23
  · exact sqrt_two_le_norm_latR (RH.NiemeierClasses.classLat_goodLatN i)

/-- **The lattice packing of Niemeier's class `i`** at its minimal distance. -/
def niemeierPacking (i : Fin 24) : SPPort.PeriodicSpherePacking 24 :=
  latPacking (classLat i) (RH.NiemeierClasses.classLat_goodLatN i) (niemeierSep i) (niemeierSep_pos i)
    (niemeierSep_le i)

/-- The packing of class 23 is Math Inc's `LeechPacking`. -/
theorem niemeierPacking_twentyThree : niemeierPacking 23 = SPPort.SpherePacking.Dim24.LeechPacking := by
  rw [← class23Packing_eq_leechPacking]
  exact periodicSpherePacking_ext rfl (if_pos rfl) rfl

/-! ## Density and kissing, class by class -/

/-- **The density of class `i`**: `SpherePackingConstant 24` for the Leech class, `2⁻¹²` of it for every other class. -/
theorem niemeierPacking_density (i : Fin 24) :
    (niemeierPacking i).density = if i = 23 then SPPort.SpherePackingConstant 24
      else ENNReal.ofReal (1 / 4096) * SPPort.SpherePackingConstant 24 := by
  unfold niemeierPacking
  rw [latPacking_density]
  by_cases hi : i = 23
  · rw [if_pos hi, niemeierSep, if_pos hi, show (2 : ℝ) / 2 = 1 by norm_num, volume_ball_one_eq]
  · rw [if_neg hi, niemeierSep, if_neg hi, volume_ball_sqrt_two_half]

/-- The contact number of class `i` counts its vectors of norm `niemeierSep i`: norm 4 for class 23, the roots otherwise. -/
theorem niemeierPacking_contactNumber_rL (i : Fin 24) :
    contactNumber (niemeierPacking i) = RH.PlaneJoins.rL (classLat i) (if i = 23 then 2 else 1) := by
  unfold niemeierPacking
  by_cases hi : i = 23
  · rw [if_pos hi]
    refine latPacking_contactNumber _ _ _ _ 2 ?_
    rw [niemeierSep, if_pos hi]
    norm_num
  · rw [if_neg hi]
    refine latPacking_contactNumber _ _ _ _ 1 ?_
    rw [niemeierSep, if_neg hi, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- **The contact number of class `i`**: `196560` for the Leech class, `24 h` for the class with Coxeter number `h`. -/
theorem niemeierPacking_contactNumber (i : Fin 24) :
    contactNumber (niemeierPacking i) =
      if i = 23 then 196560 else 24 * (RH.Rank24Ladder.niemeier.get i).coxeter := by
  rw [niemeierPacking_contactNumber_rL]
  by_cases hi : i = 23
  · rw [if_pos hi, if_pos hi]
    subst hi
    have h := RH.NiemeierClasses.rL_shell_two24 (RH.NiemeierClasses.classLat_goodLatN 23)
    rw [rL_classLat23] at h
    omega
  · rw [if_neg hi, if_neg hi]
    exact (RH.NiemeierClasses.all_classes_rootSystem i).2.2.1

/-- The Coxeter numbers of the 24 classes are at most 46 (`D₂₄`). -/
theorem coxeter_le_fortySix : ∀ i : Fin 24, (RH.Rank24Ladder.niemeier.get i).coxeter ≤ 46 := by decide

/-- For a class with roots the contact number is at most `24 · 46 = 1104`. -/
theorem niemeierPacking_contactNumber_le (i : Fin 24) (hi : i ≠ 23) :
    contactNumber (niemeierPacking i) ≤ 1104 := by
  rw [niemeierPacking_contactNumber, if_neg hi]
  have := coxeter_le_fortySix i
  omega

/-! ## The join: the densest class is the class of the kissing number -/

/-- **The contact number of class `i` is OpenAI's kissing number in dimension 24 exactly for the Leech class.** -/
theorem niemeier_contactNumber_eq_kissingNumber_iff (i : Fin 24) :
    (contactNumber (niemeierPacking i) : ℕ∞) = SpherePacking.kissingNumber 24 ↔ i = 23 := by
  rw [kissingNumber_twentyFour]
  constructor
  · intro h
    by_contra hi
    have hle := niemeierPacking_contactNumber_le i hi
    have h' : contactNumber (niemeierPacking i) = 196560 := by exact_mod_cast h
    omega
  · rintro rfl
    rw [niemeierPacking_contactNumber, if_pos rfl]
    rfl

/-- **The densest Niemeier packing is the one whose contact number is the kissing number**: the packing of class `i` has
density `SpherePackingConstant 24` exactly when its contact number is `SpherePacking.kissingNumber 24`. -/
theorem niemeier_density_optimal_iff_kissing (i : Fin 24) :
    (niemeierPacking i).density = SPPort.SpherePackingConstant 24 ↔
      (contactNumber (niemeierPacking i) : ℕ∞) = SpherePacking.kissingNumber 24 := by
  rw [niemeier_contactNumber_eq_kissingNumber_iff, niemeierPacking_density]
  by_cases hi : i = 23
  · simp [hi]
  · rw [if_neg hi]
    simp only [hi, iff_false]
    intro h
    obtain ⟨h0, htop⟩ := spherePackingConstant_ne_zero_ne_top
    have hlt : ENNReal.ofReal (1 / 4096) * SPPort.SpherePackingConstant 24 < 1 * SPPort.SpherePackingConstant 24 :=
      ENNReal.mul_lt_mul_left h0 htop (ENNReal.ofReal_lt_one.2 (by norm_num))
    rw [one_mul, h] at hlt
    exact lt_irrefl _ hlt

/-! ## The kissing number in every class -/

/-- **The kissing number of dimension 24 in every even unimodular lattice of `ℚ²⁴`**: `r_A(2) + 24 r_A(1)`. -/
theorem kissingNumber_eq_shells (hA : GoodLatN A) :
    SpherePacking.kissingNumber 24 = ((RH.PlaneJoins.rL A 2 + 24 * RH.PlaneJoins.rL A 1 : ℕ) : ℕ∞) := by
  rw [kissingNumber_twentyFour, RH.NiemeierClasses.rL_shell_two24 hA]
  rfl

/-- **For a class with roots**, the kissing number of dimension 24 is its number of norm-4 vectors plus 24 times its
contact number. -/
theorem kissingNumber_eq_class_shells (i : Fin 24) (hi : i ≠ 23) :
    SpherePacking.kissingNumber 24 =
      ((RH.PlaneJoins.rL (classLat i) 2 + 24 * contactNumber (niemeierPacking i) : ℕ) : ℕ∞) := by
  rw [niemeierPacking_contactNumber_rL, if_neg hi]
  exact kissingNumber_eq_shells (RH.NiemeierClasses.classLat_goodLatN i)

/-- **For the Leech class**, the kissing number is the contact number. -/
theorem kissingNumber_eq_contactNumber_twentyThree :
    SpherePacking.kissingNumber 24 = (contactNumber (niemeierPacking 23) : ℕ∞) :=
  ((niemeier_contactNumber_eq_kissingNumber_iff 23).2 rfl).symm

/-- The same identity for every even unimodular lattice of Math Inc's copy: `kissingNumber 24 = r(2) + 24 r(1)`. -/
theorem kissingNumber_eq_lattice_shells {L : Submodule ℤ ℝ²⁴} [DiscreteTopology L]
    (hE : SPPort.SpherePacking.Dim24.EvenNormSq L) (hU : SPPort.SpherePacking.Dim24.Unimodular L) :
    SpherePacking.kissingNumber 24 = ((RH.PlaneJoins.rR L 2 + 24 * RH.PlaneJoins.rR L 1 : ℕ) : ℕ∞) := by
  rw [kissingNumber_twentyFour, RH.PlaneJoins.lattice_shell_two hE hU]
  rfl

end RH.PackingJoins
