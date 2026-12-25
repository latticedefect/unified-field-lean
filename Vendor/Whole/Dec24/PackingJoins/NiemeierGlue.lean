import Vendor.Whole.Dec24.PackingJoins.NiemeierTheta
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair
import Vendor.Whole.Dec24.PlaneJoins.LeechTheta
import Vendor.Whole.Dec24.NiemeierClasses.Good24

/-!
# The binary glue codes of the Niemeier lattices and the kissing number

What the Lean states.

* Every doubly-even self-dual binary code of length 24 (`RH.PlaneJoins.TypeII gen 3`), with `A₄`, `A₈` its numbers of
  words of weight 4 and 8 (`RH.CodeLadder.wcount`). `code_shell_one`, `code_shell_two`: Construction A of the code has
  `48 + 16 A₄` roots and `1104 + 640 A₄ + 256 A₈` vectors of norm 4 (`rA_one`, `rA_two`). **`kissingNumber_eq_code`**:
  OpenAI's kissing number is `kissingNumber 24 = 2256 + 1024 A₄ + 256 A₈`, the theta identity `r(2) + 24 r(1) = 196560`
  of the even unimodular lattice `latA gen` (`goodLatN_latA`, `rL_shell_two24`). **`octads_add_four_tetrads`**: so
  `A₈ + 4 A₄ = 759` for every such code.
* The packings. `latA_contactNumber`: the lattice packing of Construction A at its minimal distance `√2` has contact number
  `48 + 16 A₄`: the 48 frame vectors `±2eᵢ` and 16 for each word of weight 4. **`latA_not_optimal`**: no packing with those
  centres reaches `SpherePackingConstant 24` (the frame vectors are roots, `optimal_iff_rootless`).
* The nine Niemeier classes with a binary glue code: the eight codes `RH.PlaneJoins.codeG c` (classes `codeIdx c` =
  0, 1, 2, 4, 6, 8, 13, 18: `D₂₄`, `D₁₆E₈`, `E₈³`, `D₁₂²`, `D₁₀E₇²`, `D₈³`, `D₆⁴`, `D₄⁶`) and the Golay code (class 22,
  `A₁²⁴`). `classLat_codeIdx`, `classLat_twentyTwo`: those classes are Construction A of their codes.
  **`contactNumber_codeG`**, `contactNumber_twentyTwo_code`: the contact number of each class is `48 + 16 A₄` of its code.
  **`codeG_tetrads`**, **`codeG_octads`**: the codes have `A₄ = 66, 42, 42, 30, 24, 18, 12, 6` and
  `A₈ = 495, 591, 591, 639, 663, 687, 711, 735`, read off the contact numbers and the kissing number.
  **`golay_tetrads`**, **`golay_octads`**: the Golay code of class 22 has no word of weight 4 and 759 of weight 8, from its
  contact number 48 and the kissing number 196560 alone. `codeG_shell_two`: the norm-4 vectors of each code class.

What it joins. The binary glue codes of the Niemeier classification (the tree's Construction A `RH.D16Rung.latA`, the
Type II codes `RH.PlaneJoins.codeG` and `RH.LeechLattice.golayLeech`, their weight counts `RH.CodeLadder.wcount`, the
shell counts `rA_one`, `rA_two` from the weight enumerator), the contact numbers of the class packings
(`NiemeierKissing.lean`) and OpenAI's kissing number in dimension 24 (`kissingNumber_twentyFour`). The kissing number is a
linear form in the code's weight enumerator: every word of weight 4 is worth 1024 and every octad 256 above the 2256 of the
frame, so a code with `A₄` tetrads has `759 − 4 A₄` octads, and Golay's 759 octads are the case without tetrads. The
frame `±2eᵢ` always gives roots, so these nine classes touch `48 + 16 A₄ < 196560` neighbours and are never the densest.

Names. Math Inc's names are written with `SPPort.`, the tree's with `RH.`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PackingJoins

open RH.NiemeierClasses (latR classLat)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-! ## Every doubly-even self-dual code of length 24 -/

section Code

variable {k : ℕ} {gen : Matrix (Fin k) (Fin 24) (ZMod 2)}

/-- Construction A of a Type II code of length 24 has `48 + 16 A₄` roots. -/
theorem code_shell_one (h : RH.PlaneJoins.TypeII gen 3) :
    RH.PlaneJoins.rA gen 1 = 48 + 16 * RH.CodeLadder.wcount gen 4 := by
  rw [RH.PlaneJoins.rA_one h.inj h.dbl]

/-- Construction A of a Type II code of length 24 has `1104 + 640 A₄ + 256 A₈` vectors of norm 4. -/
theorem code_shell_two (h : RH.PlaneJoins.TypeII gen 3) :
    RH.PlaneJoins.rA gen 2 = 1104 + 640 * RH.CodeLadder.wcount gen 4 + 256 * RH.CodeLadder.wcount gen 8 := by
  rw [RH.PlaneJoins.rA_two h.inj h.dbl]

/-- `2256 + 1024 A₄ + 256 A₈ = 196560` for every Type II code of length 24. -/
theorem code_identity (h : RH.PlaneJoins.TypeII gen 3) :
    2256 + 1024 * RH.CodeLadder.wcount gen 4 + 256 * RH.CodeLadder.wcount gen 8 = 196560 := by
  have hs := RH.NiemeierClasses.rL_shell_two24 (RH.NiemeierClasses.goodLatN_latA h)
  have h1 := code_shell_one h
  have h2 := code_shell_two h
  unfold RH.PlaneJoins.rA at h1 h2
  omega

/-- **The kissing number in the weight enumerator**: `kissingNumber 24 = 2256 + 1024 A₄ + 256 A₈` for every doubly-even
self-dual binary code of length 24. -/
theorem kissingNumber_eq_code (h : RH.PlaneJoins.TypeII gen 3) :
    SpherePacking.kissingNumber 24 =
      ((2256 + 1024 * RH.CodeLadder.wcount gen 4 + 256 * RH.CodeLadder.wcount gen 8 : ℕ) : ℕ∞) := by
  rw [kissingNumber_twentyFour, code_identity h]
  rfl

/-- **`A₈ + 4 A₄ = 759`** for every doubly-even self-dual binary code of length 24. -/
theorem octads_add_four_tetrads (h : RH.PlaneJoins.TypeII gen 3) :
    RH.CodeLadder.wcount gen 8 + 4 * RH.CodeLadder.wcount gen 4 = 759 := by
  have := code_identity h
  omega

/-- **The contact number of Construction A**: its lattice packing at separation `√2` touches `48 + 16 A₄` balls. -/
theorem latA_contactNumber (h : RH.PlaneJoins.TypeII gen 3) :
    contactNumber (latPacking (RH.D16Rung.latA gen) (RH.NiemeierClasses.goodLatN_latA h) (Real.sqrt 2)
      (by positivity) (sqrt_two_le_norm_latR (RH.NiemeierClasses.goodLatN_latA h))) =
      48 + 16 * RH.CodeLadder.wcount gen 4 := by
  rw [latPacking_contactNumber _ _ _ _ 1 (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)]
  exact code_shell_one h

/-- **Construction A of a glue code is never optimal**: its 48 frame vectors are roots. -/
theorem latA_not_optimal (h : RH.PlaneJoins.TypeII gen 3) :
    ¬ ∃ S : SPPort.PeriodicSpherePacking 24, S.centers = (latR (RH.D16Rung.latA gen) : Set ℝ²⁴) ∧
      S.density = SPPort.SpherePackingConstant 24 := by
  rw [optimal_iff_rootless (RH.NiemeierClasses.goodLatN_latA h)]
  have h1 := code_shell_one h
  unfold RH.PlaneJoins.rA at h1
  omega

end Code

/-! ## The nine Niemeier classes with a binary glue code -/

/-- The classes `codeIdx c` are Construction A of the codes `codeG c`. -/
theorem classLat_codeIdx (c : Fin 8) :
    classLat (RH.PlaneJoins.codeIdx c) = RH.D16Rung.latA (RH.PlaneJoins.codeG c) := by
  fin_cases c <;> rfl

/-- Class 22 is Construction A of the Golay code. -/
theorem classLat_twentyTwo : classLat 22 = RH.D16Rung.latA RH.LeechLattice.golayLeech := rfl

theorem codeIdx_ne : ∀ c : Fin 8, RH.PlaneJoins.codeIdx c ≠ 23 := by
  intro c
  fin_cases c <;> exact Fin.ne_of_val_ne (by decide)

/-- **The contact number of each code class is `48 + 16 A₄` of its code.** -/
theorem contactNumber_codeG (c : Fin 8) :
    contactNumber (niemeierPacking (RH.PlaneJoins.codeIdx c)) = 48 + 16 * RH.CodeLadder.wcount (RH.PlaneJoins.codeG c) 4 := by
  rw [niemeierPacking_contactNumber_rL, if_neg (codeIdx_ne c), classLat_codeIdx]
  exact code_shell_one (RH.PlaneJoins.typeII_codeG c)

/-- The contact number of class 22 is `48 + 16 A₄` of the Golay code. -/
theorem contactNumber_twentyTwo_code :
    contactNumber (niemeierPacking 22) = 48 + 16 * RH.CodeLadder.wcount RH.LeechLattice.golayLeech 4 := by
  rw [niemeierPacking_contactNumber_rL, if_neg (Fin.ne_of_val_ne (by decide)), classLat_twentyTwo]
  exact code_shell_one RH.PlaneJoins.typeII_golay

/-- The root counts of the eight code classes: `48 + 16 A₄` with `A₄ = 66, 42, 42, 30, 24, 18, 12, 6`. -/
theorem roots24_codeIdx : ∀ c : Fin 8, RH.ShtukaThree.roots24 (RH.PlaneJoins.codeIdx c) =
    48 + 16 * (![66, 42, 42, 30, 24, 18, 12, 6] : Fin 8 → ℕ) c := by decide +kernel

/-- **The words of weight 4 of the eight codes**, read off their contact numbers. -/
theorem codeG_tetrads (c : Fin 8) :
    RH.CodeLadder.wcount (RH.PlaneJoins.codeG c) 4 = (![66, 42, 42, 30, 24, 18, 12, 6] : Fin 8 → ℕ) c := by
  have h1 := code_shell_one (RH.PlaneJoins.typeII_codeG c)
  have h2 := RH.PlaneJoins.codeG_roots c
  have h3 := roots24_codeIdx c
  omega

theorem octad_values : ∀ c : Fin 8, (![495, 591, 591, 639, 663, 687, 711, 735] : Fin 8 → ℕ) c +
    4 * (![66, 42, 42, 30, 24, 18, 12, 6] : Fin 8 → ℕ) c = 759 := by decide +kernel

/-- **The words of weight 8 of the eight codes**, `759 − 4 A₄`: read off the kissing number. -/
theorem codeG_octads (c : Fin 8) :
    RH.CodeLadder.wcount (RH.PlaneJoins.codeG c) 8 = (![495, 591, 591, 639, 663, 687, 711, 735] : Fin 8 → ℕ) c := by
  have h1 := octads_add_four_tetrads (RH.PlaneJoins.typeII_codeG c)
  have h2 := codeG_tetrads c
  have h3 := octad_values c
  omega

/-- **The Golay code has no word of weight 4**: class 22 has 48 roots (`RH.PlaneJoins.roots_twentyfour`), its contact
number. -/
theorem golay_tetrads : RH.CodeLadder.wcount RH.LeechLattice.golayLeech 4 = 0 := by
  have h1 := code_shell_one RH.PlaneJoins.typeII_golay
  have h2 := RH.PlaneJoins.roots_twentyfour.1
  omega

/-- **The Golay code has 759 octads**, from its contact number and the kissing number alone. -/
theorem golay_octads : RH.CodeLadder.wcount RH.LeechLattice.golayLeech 8 = 759 := by
  have h1 := octads_add_four_tetrads RH.PlaneJoins.typeII_golay
  have h2 := golay_tetrads
  omega

/-- The norm-4 vectors of each code class: `1104 + 640 A₄ + 256 A₈`, the kissing number less 24 times its contact number. -/
theorem codeG_shell_two (c : Fin 8) :
    RH.PlaneJoins.rL (classLat (RH.PlaneJoins.codeIdx c)) 2 =
      1104 + 640 * RH.CodeLadder.wcount (RH.PlaneJoins.codeG c) 4 + 256 * RH.CodeLadder.wcount (RH.PlaneJoins.codeG c) 8 := by
  rw [classLat_codeIdx]
  exact code_shell_two (RH.PlaneJoins.typeII_codeG c)

end RH.PackingJoins
