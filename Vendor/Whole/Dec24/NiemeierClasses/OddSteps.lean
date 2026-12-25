import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.CodeRoots

/-!
# Neighbours of the code lattices along `(−3, 1, …, 1)`: the classes `A₇²D₅²` and `A₃⁸`

Tom, 2026-12-24 (the Niemeier job). For each of the eight Type II codes `RH.PlaneJoins.codeG c` of `ten_classes`, the
all-ones word is a codeword, so `v = (−3, 1, …, 1)` (24 odd coordinates, `v · v = 32`) gives a 2-step of
`latA (codeG c)`. By `RH.NiemeierClasses.nbr_roots` its roots are the roots `y` of the code lattice with `4 ∣ y · v`.

* `codeW`, `codeWC`: the weight-4 words of the eight codes as bit masks, each with its coefficient mask (from the kernel's
  count `RH.PlaneJoins.codeG_count`, listed here).
* `codeRoots_eq`: the roots of `latA (codeG c)` are `rootList (codeW c)`.
* `oddNbr c`: the neighbour; `oddNbr_goodLat`, `oddNbr_plane` (one lattice with `latA (codeG c)` at rank 26).
* `oddNbr_roots`: its `r(1)` is the filtered list; `192` for `D₁₀E₇²` and `96` for `D₆⁴` (`oddNbr_count_4`, `_6`; in Sage
  the eight codes give `8 A₄` = `528, 336, 336, 240, 192, 144, 96, 48`).
* **`class_A7A7D5D5`** (class 15, `24 · 8 = 192` roots, from `D₁₀E₇²`) and **`class_A3_8`** (class 20, `24 · 4 = 96`, from
  `D₆⁴`), in the form of `RH.PlaneJoins.ten_classes`, with the step to the code class (`nbr24Two 6 15 = 653184`,
  `nbr24Two 13 20 = 160000`).

The root systems of the neighbours (`A₇² D₅²` and `A₃⁸`, and `D₁₂²`, `D₈³`, `D₈³`, `D₆⁴`, `D₄⁶`, `A₁²⁴` for the others) were
read off in Sage from the root graphs; in Lean the class is matched by the number of roots, as in `ten_classes`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.PlaneJoins

/-- The weight-4 words of `codeG c` with their coefficient masks. -/
def codeWC : Fin 8 → List (ℕ × ℕ) := ![
  [(12582915, 3), (12582924, 4), (15, 7), (12582960, 8), (51, 11), (60, 12), (12583104, 16), (195, 19), (204, 20),
    (240, 24), (12583680, 32), (771, 35), (780, 36), (816, 40), (960, 48), (12585984, 64), (3075, 67), (3084, 68),
    (3120, 72), (3264, 80), (3840, 96), (12595200, 128), (12291, 131), (12300, 132), (12336, 136), (12480, 144),
    (13056, 160), (15360, 192), (12632064, 256), (49155, 259), (49164, 260), (49200, 264), (49344, 272), (49920, 288),
    (52224, 320), (61440, 384), (12779520, 512), (196611, 515), (196620, 516), (196656, 520), (196800, 528),
    (197376, 544), (199680, 576), (208896, 640), (245760, 768), (13369344, 1024), (786435, 1027), (786444, 1028),
    (786480, 1032), (786624, 1040), (787200, 1056), (789504, 1088), (798720, 1152), (835584, 1280), (983040, 1536),
    (15728640, 2048), (3145731, 2051), (3145740, 2052), (3145776, 2056), (3145920, 2064), (3146496, 2080),
    (3148800, 2112), (3158016, 2176), (3194880, 2304), (3342336, 2560), (3932160, 3072)],
  [(49155, 3), (49164, 4), (15, 7), (49200, 8), (51, 11), (60, 12), (49344, 16), (195, 19), (204, 20), (240, 24),
    (49920, 32), (771, 35), (780, 36), (816, 40), (960, 48), (52224, 64), (3075, 67), (3084, 68), (3120, 72),
    (3264, 80), (3840, 96), (61440, 128), (12291, 131), (12300, 132), (12336, 136), (12480, 144), (13056, 160),
    (15360, 192), (6881280, 256), (11141120, 512), (12779520, 768), (13369344, 1024), (10813440, 1280),
    (6684672, 1536), (983040, 1792), (15728640, 2048), (10027008, 2304), (5898240, 2560), (3342336, 2816),
    (3932160, 3072), (5570560, 3328), (9830400, 3584)],
  [(105, 1), (170, 2), (195, 3), (204, 4), (165, 5), (102, 6), (15, 7), (240, 8), (153, 9), (90, 10), (51, 11),
    (60, 12), (85, 13), (150, 14), (26880, 16), (43520, 32), (49920, 48), (52224, 64), (42240, 80), (26112, 96),
    (3840, 112), (61440, 128), (39168, 144), (23040, 160), (13056, 176), (15360, 192), (21760, 208), (38400, 224),
    (6881280, 256), (11141120, 512), (12779520, 768), (13369344, 1024), (10813440, 1280), (6684672, 1536),
    (983040, 1792), (15728640, 2048), (10027008, 2304), (5898240, 2560), (3342336, 2816), (3932160, 3072),
    (5570560, 3328), (9830400, 3584)],
  [(15, 7), (51, 11), (60, 12), (195, 19), (204, 20), (240, 24), (771, 35), (780, 36), (816, 40), (960, 48),
    (3075, 67), (3084, 68), (3120, 72), (3264, 80), (3840, 96), (12595200, 128), (12632064, 256), (61440, 384),
    (12779520, 512), (208896, 640), (245760, 768), (13369344, 1024), (798720, 1152), (835584, 1280), (983040, 1536),
    (15728640, 2048), (3158016, 2176), (3194880, 2304), (3342336, 2560), (3932160, 3072)],
  [(15, 7), (51, 11), (60, 12), (195, 19), (204, 20), (240, 24), (771, 35), (780, 36), (816, 40), (960, 48),
    (87040, 64), (104448, 128), (52224, 192), (122880, 256), (46080, 320), (30720, 384), (76800, 448),
    (11141120, 512), (13369344, 1024), (6684672, 1536), (15728640, 2048), (5898240, 2560), (3932160, 3072),
    (9830400, 3584)],
  [(15, 7), (51, 11), (60, 12), (195, 19), (204, 20), (240, 24), (49920, 96), (52224, 128), (3840, 224),
    (61440, 256), (13056, 352), (15360, 384), (12779520, 512), (13369344, 1024), (983040, 1536), (15728640, 2048),
    (3342336, 2560), (3932160, 3072)],
  [(15, 7), (51, 11), (60, 12), (960, 112), (3264, 176), (3840, 192), (208896, 256), (245760, 512), (61440, 768),
    (13369344, 1024), (15728640, 2048), (3932160, 3072)],
  [(15, 7), (240, 56), (3840, 448), (61440, 512), (983040, 1024), (15728640, 2048)]]

/-- The weight-4 masks. -/
def codeW (c : Fin 8) : List ℕ := (codeWC c).map Prod.fst

theorem codeWC_span : ∀ c, ∀ p ∈ codeWC c, spanMask 12 (codeM c) p.2 = p.1 := by decide +kernel

theorem codeW_masksIn (c : Fin 8) : MasksIn 12 (codeM c) (codeW c) := by
  intro m hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
  exact ⟨p.2, codeWC_span c p hp⟩

theorem codeW_norm : ∀ c, ∀ m ∈ codeW c, ∀ s ∈ List.range 16, signVec m s ⬝ᵥ signVec m s = 4 := by decide +kernel

theorem codeW_length : ∀ c, (codeW c).length = (![66, 42, 42, 30, 24, 18, 12, 6] : Fin 8 → ℕ) c := by decide +kernel

theorem codeRoots_nodup_4 : (rootList (codeW 4)).Nodup :=
  List.Nodup.of_map (fun y : Fin 24 → ℤ => List.ofFn y) (by decide +kernel)

theorem codeRoots_nodup_6 : (rootList (codeW 6)).Nodup :=
  List.Nodup.of_map (fun y : Fin 24 → ℤ => List.ofFn y) (by decide +kernel)

theorem codeG_doublyEven (c : Fin 8) : ∀ w ∈ rowCode (codeG c), 4 ∣ wt w :=
  fun _ hw => doublyEven_of_rows _ (typeII_codeG c).orth (typeII_codeG c).rows hw

theorem codeG_wcount4 (c : Fin 8) : wcount (codeG c) 4 = (codeW c).length := by
  rw [codeG, wcount_maskGen, codeG_count, codeW_length]

/-- **The roots of the eight code lattices**, as lists. -/
theorem codeRoots_eq (c : Fin 8) (hnd : (rootList (codeW c)).Nodup) :
    {y : Fin 24 → ℤ | y ∈ constrA (codeG c) ∧ y ⬝ᵥ y = 4} = {y | y ∈ rootList (codeW c)} :=
  constrA_roots_eq (typeII_codeG c).inj (codeG_doublyEven c) _ (rootList_mem (codeW_masksIn c) (codeW_norm c))
    hnd (by rw [length_rootList, codeG_wcount4])

/-! ## The step along `(−3, 1, …, 1)` -/

/-- `(−3, 1, …, 1)`. -/
def vOdd : Fin 24 → ℤ := fun i => if (i : ℕ) = 0 then -3 else 1

theorem vOdd_red : ∀ c : Fin 8, redN 24 vOdd = maskWord 24 (spanMask 12 (codeM c) 4095) := by decide +kernel

theorem vOdd_mem (c : Fin 8) : vOdd ∈ constrA (codeG c) := by
  show redN 24 vOdd ∈ rowCode (maskGen 24 (codeM c))
  rw [vOdd_red c, maskWord_spanMask]
  exact LinearMap.mem_range.2 ⟨_, rfl⟩

theorem vOdd_dot : ∃ t : ℤ, vOdd ⬝ᵥ vOdd = 16 * t := ⟨2, by decide +kernel⟩

theorem vOdd_odd : 17 ≤ (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ vOdd i).card := by decide +kernel

theorem vOdd_zero : ¬ (2 : ℤ) ∣ vOdd 0 := by decide +kernel

/-- The neighbour of `latA (codeG c)` along `(−3, 1, …, 1)`. -/
noncomputable def oddNbr (c : Fin 8) : AddSubgroup (Fin 24 → ℚ) := nbVN (latA (codeG c)) 2 (toQ 24 vOdd)

theorem oddNbr_goodLat (c : Fin 8) : GoodLatN (oddNbr c) :=
  nbr_goodLat (goodLatN_latA (typeII_codeG c)) (vOdd_mem c) vOdd_dot vOdd_zero

theorem oddNbr_plane (c : Fin 8) :
    (plusU (oddNbr c)).map (nbrIso (halfDot 24) 2 (toQ 24 vOdd) (toQ 24 (twoVec 0 true))).toAddMonoidHom =
        plusU (latA (codeG c)) ∧ IsIsomU (halfDot 24) (oddNbr c) (latA (codeG c)) :=
  nbr_plane (goodLatN_latA (typeII_codeG c)) (vOdd_mem c) vOdd_dot vOdd_zero

theorem oddNbr_count_4 :
    ((rootList (codeW 4)).filter fun y => decide ((4 : ℤ) ∣ y ⬝ᵥ vOdd)).length = 192 := by decide +kernel

theorem oddNbr_count_6 :
    ((rootList (codeW 6)).filter fun y => decide ((4 : ℤ) ∣ y ⬝ᵥ vOdd)).length = 96 := by decide +kernel

/-- **`r(1)` of the neighbour**, from the filtered list of the code roots. -/
theorem oddNbr_roots (c : Fin 8) (hnd : (rootList (codeW c)).Nodup) :
    rL (oddNbr c) 1 = ((rootList (codeW c)).filter fun y => decide ((4 : ℤ) ∣ y ⬝ᵥ vOdd)).length := by
  rw [oddNbr, nbr_roots (vOdd_mem c) vOdd_dot vOdd_odd _ hnd (codeRoots_eq c hnd)]

/-- **Class 15, `A₇² D₅²`**: `192` roots, the neighbour of `D₁₀E₇²` (`codeG 4`). -/
theorem class_A7A7D5D5 :
    ∃ L : AddSubgroup (Fin 24 → ℚ), IsIntegral (halfDot 24) L ∧ IsEven (halfDot 24) L ∧
      rL L 1 = 24 * (RH.Rank24Ladder.niemeier.get 15).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 15 m = rL L m :=
  ⟨oddNbr 4, matches_of_roots (oddNbr_goodLat 4) 15 (by rw [oddNbr_roots 4 codeRoots_nodup_4, oddNbr_count_4]; decide)⟩

/-- **Class 20, `A₃⁸`**: `96` roots, the neighbour of `D₆⁴` (`codeG 6`). -/
theorem class_A3_8 :
    ∃ L : AddSubgroup (Fin 24 → ℚ), IsIntegral (halfDot 24) L ∧ IsEven (halfDot 24) L ∧
      rL L 1 = 24 * (RH.Rank24Ladder.niemeier.get 20).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 20 m = rL L m :=
  ⟨oddNbr 6, matches_of_roots (oddNbr_goodLat 6) 20 (by rw [oddNbr_roots 6 codeRoots_nodup_6, oddNbr_count_6]; decide)⟩

/-- The two steps are entries of the table: `nbr24Two 6 15 = 653184`, `nbr24Two 13 20 = 160000`. -/
theorem oddNbr_table : RH.ShtukaThree.nbr24Two 6 15 = 653184 ∧ RH.ShtukaThree.nbr24Two 13 20 = 160000 := by
  decide +kernel

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.codeWC_span
#print axioms RH.NiemeierClasses.codeW_norm
#print axioms RH.NiemeierClasses.codeRoots_nodup_4
#print axioms RH.NiemeierClasses.codeRoots_nodup_6
#print axioms RH.NiemeierClasses.codeRoots_eq
#print axioms RH.NiemeierClasses.vOdd_mem
#print axioms RH.NiemeierClasses.oddNbr_goodLat
#print axioms RH.NiemeierClasses.oddNbr_plane
#print axioms RH.NiemeierClasses.oddNbr_count_4
#print axioms RH.NiemeierClasses.oddNbr_count_6
#print axioms RH.NiemeierClasses.oddNbr_roots
#print axioms RH.NiemeierClasses.class_A7A7D5D5
#print axioms RH.NiemeierClasses.class_A3_8
#print axioms RH.NiemeierClasses.oddNbr_table
