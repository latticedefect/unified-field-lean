import Vendor.Whole.Dec24.NiemeierClasses.GlueWords

/-!
# The glue codes of `A₅⁴D₄`, `D₄⁶` (the hexacode) and `A₄⁶` are unique

Tom, 2026-12-25 (the Niemeier job, item 4, step 3). Certificates for `uniq_of` (`GlueWords.lean`), found outside Lean and checked
here by the kernel. Each `step` fixes the values of a word on some components (`true` in the list) and lists, for every
candidate, the diagram automorphisms that carry the code to the next state.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.NiemeierClasses.Glue

/-- The components of class 17. -/
def cs17 : List GT := [.A 5, .A 5, .A 5, .A 5, .D 4]

def gens17 : List (List ℕ) := [[1, 0, 1, 2, 1], [2, 0, 2, 4, 0], [3, 0, 3, 0, 1], [4, 0, 4, 2, 0], [5, 0, 5, 4, 1],
  [0, 1, 5, 2, 3], [0, 2, 1, 1, 2], [0, 3, 3, 0, 3], [0, 4, 2, 2, 0], [0, 5, 1, 4, 3], [0, 0, 3, 3, 2], [0, 4, 5, 5,
  2], [0, 2, 4, 4, 0]]

/-- **The glue code of class 17, `[A5, A5, A5, A5, D4]`, is unique.** -/
theorem uniq17 : Uniq 12 cs17 := by
  refine uniq_of (gens := gens17) (js := [0, 1]) (by decide +kernel) fun K hK => ?_
  have h3 : Forced cs17 K gens17 [[1, 0, 1, 2, 1], [1, 1, 0, 4, 2], [0, 2, 1, 1, 2]] :=
    close hK [] [[1, 0, 0],
  [2, 0, 0], [3, 0, 0], [4, 0, 0], [5, 0, 0], [5, 1, 0], [0, 0, 1], [3, 3, 0], [0, 0, 2], [1, 5, 0], [0, 0, 3], [0,
  0, 5], [0, 0, 4]] (by decide +kernel)
  have h2 : Forced cs17 K gens17 [[1, 0, 1, 2, 1], [1, 1, 0, 4, 2]] :=
    step hK [true, false, false, true,
  false] [0, 0, 0, 1, 0]
      (.node 167969 ([3, 6, 8, 2], 0, [[1, 0, 0], [2, 0, 1], [1, 1, 1]]) (.node 66594 ([],
  0, [[0, 1, 0], [0, 0, 1], [1, 0, 0]]) .nil .nil) .nil)
      [[[1, 0, 1, 2, 1], [1, 1, 0, 4, 2], [0, 2, 1, 1,
  2]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h3)
  have h1 : Forced cs17 K gens17 [[1, 0, 1, 2, 1]] :=
    step hK [true, false, true, false, false] [1, 0, 0, 0,
  0]
      (.node 1179682 ([3, 13, 12, 8, 5, 8, 2, 5], 0, [[1, 0], [5, 1]]) (.node 1114146 ([13, 12, 8, 5, 8, 2, 5],
  0, [[1, 0], [5, 1]]) (.node 1081475 ([9, 12, 13, 5], 0, [[1, 0], [0, 1]]) (.node 1081474 ([], 0, [[0, 1], [1,
  0]]) .nil .nil) .nil) (.node 1114147 ([13, 8, 5, 8, 2, 5], 0, [[1, 0], [5, 1]]) .nil .nil)) (.node 1212546 ([3, 9,
  12, 5], 0, [[1, 0], [0, 1]]) (.node 1179683 ([3, 13, 8, 5, 8, 2, 5], 0, [[1, 0], [5,
  1]]) .nil .nil) (.node 1212547 ([3, 9, 12, 13, 5], 0, [[1, 0], [0, 1]]) .nil .nil)))
      [[[1, 0, 1, 2, 1], [1,
  1, 0, 4, 2]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs17 K gens17 [] :=
    step hK [true, true, false, false, false] [1, 0, 0, 0,
  0]
      (.node 1052705 ([6, 8], 0, [[1]]) (.node 1050657 ([8], 0, [[1]]) (.node 1049729 ([9], 0,
  [[1]]) (.node 1049666 ([12], 0, [[1]]) (.node 1049665 ([], 0, [[1]]) .nil .nil) (.node 1049667 ([13], 0,
  [[1]]) .nil .nil)) (.node 1049731 ([9, 13], 0, [[1]]) (.node 1049730 ([9, 12], 0,
  [[1]]) .nil .nil) .nil)) (.node 1050785 ([9, 8], 0, [[1]]) (.node 1050659 ([13, 8], 0, [[1]]) (.node 1050658 ([12,
  8], 0, [[1]]) .nil .nil) .nil) (.node 1050787 ([9, 13, 8], 0, [[1]]) (.node 1050786 ([9, 12, 8], 0,
  [[1]]) .nil .nil) .nil))) (.node 1053761 ([6], 0, [[1]]) (.node 1052833 ([6, 9, 8], 0, [[1]]) (.node 1052707 ([6,
  13, 8], 0, [[1]]) (.node 1052706 ([6, 12, 8], 0, [[1]]) .nil .nil) .nil) (.node 1052835 ([6, 9, 13, 8], 0,
  [[1]]) (.node 1052834 ([6, 9, 12, 8], 0, [[1]]) .nil .nil) .nil)) (.node 1053825 ([6, 9], 0,
  [[1]]) (.node 1053763 ([6, 13], 0, [[1]]) (.node 1053762 ([6, 12], 0, [[1]]) .nil .nil) .nil) (.node 1053827 ([6,
  9, 13], 0, [[1]]) (.node 1053826 ([6, 9, 12], 0, [[1]]) .nil .nil) .nil))))
      [[[1, 0, 1, 2,
  1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 18. -/
def cs18 : List GT := [.D 4, .D 4, .D 4, .D 4, .D 4, .D 4]

def gens18 : List (List ℕ) := [[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2], [3, 0, 0, 3, 3, 3], [0, 1, 0, 1, 2, 3], [0,
  2, 0, 2, 3, 1], [0, 3, 0, 3, 1, 2], [0, 0, 1, 1, 3, 2], [0, 0, 2, 2, 1, 3], [0, 0, 3, 3, 2, 1]]

/-- **The glue code of class 18, `[D4, D4, D4, D4, D4, D4]`, is unique.** -/
theorem uniq18 : Uniq 4 cs18 := by
  refine uniq_of (gens := gens18) (js := [0, 1, 2]) (by decide +kernel) fun K hK => ?_
  have h6 : Forced cs18 K gens18 [[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2], [0, 1, 0, 1, 2, 3], [0, 2, 0, 2, 3, 1],
  [0, 0, 1, 1, 3, 2], [0, 0, 2, 2, 1, 3]] :=
    close hK [] [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 1, 0, 0,
  0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, 0,
  0, 0, 1, 1]] (by decide +kernel)
  have h5 : Forced cs18 K gens18 [[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2], [0, 1, 0, 1, 2, 3], [0, 2, 0, 2, 3, 1],
  [0, 0, 1, 1, 3, 2]] :=
    step hK [true, true, true, false, false, false] [0, 0, 2, 0, 0,
  0]
      (.node 68673 ([4, 3, 6, 9, 10, 13, 12, 14, 11, 5, 2], 0, [[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 1,
  0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 1, 0]]) (.node 67619 ([], 0, [[0, 1, 0, 0, 0,
  0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0,
  0]]) .nil .nil) .nil)
      [[[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2], [0, 1, 0, 1, 2, 3], [0, 2, 0, 2, 3, 1], [0,
  0, 1, 1, 3, 2], [0, 0, 2, 2, 1, 3]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h6)
  have h4 : Forced cs18 K gens18 [[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2], [0, 1, 0, 1, 2, 3], [0, 2, 0, 2, 3,
  1]] :=
    step hK [true, true, true, false, false, false] [0, 0, 1, 0, 0, 0]
      (.node 34851 ([3, 4, 11, 14],
  0, [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 1], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0]]) (.node 33890 ([], 0,
  [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0,
  0]]) .nil .nil) (.node 35905 ([4, 3, 14, 11], 0, [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1,
  1], [1, 0, 0, 0, 0]]) .nil .nil))
      [[[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2], [0, 1, 0, 1, 2, 3], [0, 2, 0, 2,
  3, 1], [0, 0, 1, 1, 3, 2]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h5)
  have h3 : Forced cs18 K gens18 [[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2], [0, 1, 0, 1, 2, 3]] :=
    step hK [true,
  true, true, false, false, false] [0, 2, 0, 0, 0, 0]
      (.node 2100258 ([3, 9, 10, 16, 15, 11, 2], 0, [[1, 0, 0,
  0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]]) (.node 2099297 ([], 0, [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1],
  [1, 0, 0, 0]]) .nil .nil) .nil)
      [[[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2], [0, 1, 0, 1, 2, 3], [0, 2, 0, 2,
  3, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h4)
  have h2 : Forced cs18 K gens18 [[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2]] :=
    step hK [true, true, true, false,
  false, false] [0, 1, 0, 0, 0, 0]
      (.node 1050721 ([14, 11], 0, [[0, 1, 0], [0, 0, 1], [1, 0,
  0]]) (.node 1049698 ([14], 0, [[0, 1, 0], [0, 0, 1], [1, 0, 0]]) (.node 1049667 ([], 0, [[0, 1, 0], [0, 0, 1], [1,
  0, 0]]) .nil .nil) (.node 1050659 ([11], 0, [[0, 1, 0], [0, 0, 1], [1, 0, 0]]) .nil .nil)) (.node 1051713 ([14,
  11, 14], 0, [[0, 1, 0], [0, 0, 1], [1, 0, 0]]) (.node 1051682 ([11, 14], 0, [[0, 1, 0], [0, 0, 1], [1, 0,
  0]]) .nil .nil) .nil))
      [[[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2], [0, 1, 0, 1, 2,
  3]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h3)
  have h1 : Forced cs18 K gens18 [[1, 0, 0, 1, 1, 1]] :=
    step hK [true, true, true, false, false, false] [2, 0,
  0, 0, 0, 0]
      (.node 67112002 ([0, 9, 10, 12, 15], 0, [[1, 0], [0, 1]]) (.node 67111010 ([0, 9, 12, 13, 15],
  0, [[1, 0], [0, 1]]) (.node 67110979 ([0, 9, 12, 15, 16], 0, [[1, 0], [0, 1]]) (.node 67110978 ([], 0, [[0, 1],
  [1, 0]]) .nil .nil) .nil) (.node 67111011 ([0, 9, 12, 13, 15, 16], 0, [[1, 0], [0,
  1]]) .nil .nil)) (.node 67112034 ([0, 9, 10, 12, 13, 15], 0, [[1, 0], [0, 1]]) (.node 67112003 ([0, 9, 10, 12, 15,
  16], 0, [[1, 0], [0, 1]]) .nil .nil) (.node 67112035 ([0, 9, 10, 12, 13, 15, 16], 0, [[1, 0], [0,
  1]]) .nil .nil)))
      [[[1, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2,
  2]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs18 K gens18 [] :=
    step hK [true, true, true, false, false, false] [1, 0, 0, 0, 0,
  0]
      (.node 33556546 ([9, 12, 15], 0, [[1]]) (.node 33555553 ([13], 0, [[1]]) (.node 33555521 ([12], 0,
  [[1]]) (.node 33555490 ([15], 0, [[1]]) (.node 33555489 ([], 0, [[1]]) .nil .nil) (.node 33555491 ([16], 0,
  [[1]]) .nil .nil)) (.node 33555523 ([12, 16], 0, [[1]]) (.node 33555522 ([12, 15], 0,
  [[1]]) .nil .nil) .nil)) (.node 33556514 ([9, 15], 0, [[1]]) (.node 33555555 ([13, 16], 0,
  [[1]]) (.node 33555554 ([13, 15], 0, [[1]]) .nil .nil) (.node 33556513 ([9], 0,
  [[1]]) .nil .nil)) (.node 33556545 ([9, 12], 0, [[1]]) (.node 33556515 ([9, 16], 0,
  [[1]]) .nil .nil) .nil))) (.node 33557539 ([10, 16], 0, [[1]]) (.node 33556579 ([9, 13, 16], 0,
  [[1]]) (.node 33556577 ([9, 13], 0, [[1]]) (.node 33556547 ([9, 12, 16], 0, [[1]]) .nil .nil) (.node 33556578 ([9,
  13, 15], 0, [[1]]) .nil .nil)) (.node 33557538 ([10, 15], 0, [[1]]) (.node 33557537 ([10], 0,
  [[1]]) .nil .nil) .nil)) (.node 33557601 ([10, 13], 0, [[1]]) (.node 33557570 ([10, 12, 15], 0,
  [[1]]) (.node 33557569 ([10, 12], 0, [[1]]) .nil .nil) (.node 33557571 ([10, 12, 16], 0,
  [[1]]) .nil .nil)) (.node 33557603 ([10, 13, 16], 0, [[1]]) (.node 33557602 ([10, 13, 15], 0,
  [[1]]) .nil .nil) .nil))))
      [[[1, 0, 0, 1, 1, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 19. -/
def cs19 : List GT := [.A 4, .A 4, .A 4, .A 4, .A 4, .A 4]

def gens19 : List (List ℕ) := [[1, 0, 0, 1, 2, 2], [2, 0, 0, 2, 4, 4], [3, 0, 0, 3, 1, 1], [4, 0, 0, 4, 3, 3], [0,
  1, 0, 2, 1, 3], [0, 2, 0, 4, 2, 1], [0, 3, 0, 1, 3, 4], [0, 4, 0, 3, 4, 2], [0, 0, 1, 2, 3, 1], [0, 0, 2, 4, 1,
  2], [0, 0, 3, 1, 4, 3], [0, 0, 4, 3, 2, 4]]

/-- **The glue code of class 19, `[A4, A4, A4, A4, A4, A4]`, is unique.** -/
theorem uniq19 : Uniq 5 cs19 := by
  refine uniq_of (gens := gens19) (js := [0, 1, 2]) (by decide +kernel) fun K hK => ?_
  have h3 : Forced cs19 K gens19 [[1, 0, 0, 1, 2, 2], [0, 1, 0, 2, 1, 3], [0, 0, 1, 2, 3,
  1]] :=
    close hK [] [[1, 0, 0], [2, 0, 0], [3, 0, 0], [4, 0, 0], [0, 1, 0], [0, 2, 0], [0, 3, 0], [0, 4, 0],
  [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4]] (by decide +kernel)
  have h2 : Forced cs19 K gens19 [[1, 0, 0, 1, 2, 2], [0, 1, 0, 2, 1, 3]] :=
    step hK [true, true, true, false,
  false, false] [0, 0, 1, 0, 0, 0]
      (.node 35908 ([0, 9, 15, 14, 11, 14, 5, 2, 5], 0, [[1, 0, 0], [0, 0, 1],
  [0, 4, 0]]) (.node 34913 ([], 0, [[0, 1, 0], [0, 0, 1], [1, 0, 0]]) .nil .nil) .nil)
      [[[1, 0, 0, 1, 2, 2],
  [0, 1, 0, 2, 1, 3], [0, 0, 1, 2, 3, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h3)
  have h1 : Forced cs19 K gens19 [[1, 0, 0, 1, 2, 2]] :=
    step hK [true, true, true, false, false, false] [0, 1,
  0, 0, 0, 0]
      (.node 1051716 ([9, 15, 14, 11, 14, 8, 5, 8, 2], 0, [[1, 0], [2, 1]]) (.node 1050721 ([12, 14,
  11, 2], 0, [[1, 0], [0, 1]]) (.node 1050659 ([], 0, [[0, 1], [1, 0]]) .nil .nil) .nil) (.node 1051778 ([9, 12, 11,
  14, 8, 5, 8, 2], 0, [[1, 0], [2, 1]]) .nil .nil))
      [[[1, 0, 0, 1, 2, 2], [0, 1, 0, 2, 1,
  3]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs19 K gens19 [] :=
    step hK [true, true, true, false, false, false] [1, 0, 0, 0, 0,
  0]
      (.node 33557538 ([9, 11], 0, [[1]]) (.node 33556545 ([14, 11], 0, [[1]]) (.node 33555555 ([12, 15], 0,
  [[1]]) (.node 33555523 ([15], 0, [[1]]) (.node 33555522 ([], 0, [[1]]) .nil .nil) (.node 33555554 ([12], 0,
  [[1]]) .nil .nil)) (.node 33556515 ([15, 11], 0, [[1]]) (.node 33556514 ([11], 0,
  [[1]]) .nil .nil) .nil)) (.node 33556580 ([12, 15, 14, 11], 0, [[1]]) (.node 33556577 ([12, 14, 11], 0,
  [[1]]) (.node 33556548 ([15, 14, 11], 0, [[1]]) .nil .nil) .nil) (.node 33556611 ([12, 15, 11], 0,
  [[1]]) (.node 33556610 ([12, 11], 0, [[1]]) .nil .nil) .nil))) (.node 33557634 ([9, 12, 11], 0,
  [[1]]) (.node 33557572 ([9, 15, 14, 11], 0, [[1]]) (.node 33557569 ([9, 14, 11], 0, [[1]]) (.node 33557539 ([9,
  15, 11], 0, [[1]]) .nil .nil) .nil) (.node 33557604 ([9, 12, 15, 14, 11], 0, [[1]]) (.node 33557601 ([9, 12, 14,
  11], 0, [[1]]) .nil .nil) .nil)) (.node 33558595 ([9, 15], 0, [[1]]) (.node 33558594 ([9], 0,
  [[1]]) (.node 33557635 ([9, 12, 15, 11], 0, [[1]]) .nil .nil) .nil) (.node 33558627 ([9, 12, 15], 0,
  [[1]]) (.node 33558626 ([9, 12], 0, [[1]]) .nil .nil) .nil))))
      [[[1, 0, 0, 1, 2,
  2]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

end RH.NiemeierClasses.Glue

#print axioms RH.NiemeierClasses.Glue.uniq17
#print axioms RH.NiemeierClasses.Glue.uniq18
#print axioms RH.NiemeierClasses.Glue.uniq19
