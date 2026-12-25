import Vendor.Whole.Dec24.NiemeierClasses.GlueWords

/-!
# The glue codes of classes 0, 1, 3 – 16 are unique

Tom, 2026-12-25 (the Niemeier job, item 4, step 3). Certificates for `uniq_of` (`GlueWords.lean`), found outside Lean and checked
here by the kernel. Each `step` fixes the values of a word on some components (`true` in the list) and lists, for every
candidate, the diagram automorphisms that carry the code to the next state.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.NiemeierClasses.Glue

/-- The components of class 0. -/
def cs0 : List GT := [.D 24]

def gens0 : List (List ℕ) := [[1]]

/-- **The glue code of class 0, `[D24]`, is unique.** -/
theorem uniq0 : Uniq 4 cs0 := by
  refine uniq_of (gens := gens0) (js := []) (by decide +kernel) fun K hK => ?_
  have h1 : Forced cs0 K gens0 [[1]] :=
    close hK [] [[1]] (by decide +kernel)
  have h0 : Forced cs0 K gens0 [] :=
    dualStep hK [1]
      (.node 2 ([0], 0, [[1]]) (.node 1 ([], 0,
  [[1]]) .nil .nil) .nil)
      [[[1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 1. -/
def cs1 : List GT := [.D 16, .E8]

def gens1 : List (List ℕ) := [[1, 0]]

/-- **The glue code of class 1, `[D16, E8]`, is unique.** -/
theorem uniq1 : Uniq 4 cs1 := by
  refine uniq_of (gens := gens1) (js := []) (by decide +kernel) fun K hK => ?_
  have h1 : Forced cs1 K gens1 [[1, 0]] :=
    close hK [] [[1]] (by decide +kernel)
  have h0 : Forced cs1 K gens1 [] :=
    dualStep hK [1, 0]
      (.node 64 ([0], 0, [[1]]) (.node 32 ([], 0,
  [[1]]) .nil .nil) .nil)
      [[[1, 0]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 3. -/
def cs3 : List GT := [.A 24]

def gens3 : List (List ℕ) := [[5], [10], [15], [20]]

/-- **The glue code of class 3, `[A24]`, is unique.** -/
theorem uniq3 : Uniq 25 cs3 := by
  refine uniq_of (gens := gens3) (js := []) (by decide +kernel) fun K hK => ?_
  have h1 : Forced cs3 K gens3 [[5]] :=
    close hK [] [[1], [2], [3], [4]] (by decide +kernel)
  have h0 : Forced cs3 K gens3 [] :=
    dualStep hK [5]
      (.node 5 ([], 0,
  [[1]]) .nil .nil)
      [[[5]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 4. -/
def cs4 : List GT := [.D 12, .D 12]

def gens4 : List (List ℕ) := [[1, 2], [2, 3], [3, 1]]

/-- **The glue code of class 4, `[D12, D12]`, is unique.** -/
theorem uniq4 : Uniq 4 cs4 := by
  refine uniq_of (gens := gens4) (js := [0]) (by decide +kernel) fun K hK => ?_
  have h2 : Forced cs4 K gens4 [[3, 1], [1, 2]] :=
    close hK [] [[0, 1], [1, 1], [1, 0]] (by decide +kernel)
  have h1 : Forced cs4 K gens4 [[3, 1]] :=
    step hK [true, false] [1, 0]
      (.node 35 ([3, 2], 0, [[1, 0], [1,
  1]]) (.node 34 ([], 0, [[0, 1], [1, 0]]) .nil .nil) .nil)
      [[[3, 1], [1,
  2]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs4 K gens4 [] :=
    step hK [true, false] [3, 0]
      (.node 98 ([3], 0, [[1]]) (.node 97 ([],
  0, [[1]]) .nil .nil) .nil)
      [[[3, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 5. -/
def cs5 : List GT := [.A 17, .E7]

def gens5 : List (List ℕ) := [[3, 1], [6, 0], [12, 0], [15, 1]]

/-- **The glue code of class 5, `[A17, E7]`, is unique.** -/
theorem uniq5 : Uniq 18 cs5 := by
  refine uniq_of (gens := gens5) (js := [1]) (by decide +kernel) fun K hK => ?_
  have h3 : Forced cs5 K gens5 [[9, 1], [3, 1]] :=
    close hK [] [[0, 1], [0, 2], [1, 1], [1,
  2]] (by decide +kernel)
  have h2 : Forced cs5 K gens5 [[9, 1]] :=
    dualStep hK [3, 1]
      (.node 97 ([], 0, [[0, 1], [1,
  0]]) .nil .nil)
      [[[9, 1], [3, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h3)
  have h1 : Forced cs5 K gens5 [[3, 1]] :=
    close hK [] [[1], [2], [4], [5]] (by decide +kernel)
  have h0 : Forced cs5 K gens5 [] :=
    step hK [false, true] [0, 1]
      (.node 289 ([], 1, [[1]]) (.node 97 ([],
  0, [[1]]) .nil .nil) (.node 481 ([0], 0, [[1]]) .nil .nil))
      [[[3, 1]], [[9,
  1]]]
      (by decide +kernel) (List.forall_mem_cons.2 ⟨h1, List.forall_mem_singleton.2 h2⟩)
  exact h0

/-- The components of class 6. -/
def cs6 : List GT := [.D 10, .E7, .E7]

def gens6 : List (List ℕ) := [[1, 0, 1], [2, 1, 0], [3, 1, 1]]

/-- **The glue code of class 6, `[D10, E7, E7]`, is unique.** -/
theorem uniq6 : Uniq 4 cs6 := by
  refine uniq_of (gens := gens6) (js := [0]) (by decide +kernel) fun K hK => ?_
  have h2 : Forced cs6 K gens6 [[1, 0, 1], [2, 1, 0]] :=
    close hK [] [[1, 0], [0, 1], [1, 1]] (by decide +kernel)
  have h1 : Forced cs6 K gens6 [[1, 0, 1]] :=
    step hK [true, false, false] [2, 0, 0]
      (.node 2080 ([], 0,
  [[0, 1], [1, 0]]) .nil .nil)
      [[[1, 0, 1], [2, 1,
  0]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs6 K gens6 [] :=
    step hK [true, false, false] [1, 0, 0]
      (.node 1056 ([5], 0,
  [[1]]) (.node 1025 ([], 0, [[1]]) .nil .nil) .nil)
      [[[1, 0,
  1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 7. -/
def cs7 : List GT := [.A 15, .D 9]

def gens7 : List (List ℕ) := [[2, 1], [4, 2], [6, 3], [8, 0], [14, 3], [12, 2], [10, 1]]

/-- **The glue code of class 7, `[A15, D9]`, is unique.** -/
theorem uniq7 : Uniq 16 cs7 := by
  refine uniq_of (gens := gens7) (js := [1]) (by decide +kernel) fun K hK => ?_
  have h1 : Forced cs7 K gens7 [[2, 1]] :=
    close hK [] [[1], [2], [3], [4], [7], [6], [5]] (by decide +kernel)
  have h0 : Forced cs7 K gens7 [] :=
    step hK [false, true] [0, 1]
      (.node 321 ([0, 3], 0,
  [[3]]) (.node 193 ([3], 0, [[3]]) (.node 65 ([], 0, [[1]]) .nil .nil) .nil) (.node 449 ([0], 0,
  [[1]]) .nil .nil))
      [[[2, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 8. -/
def cs8 : List GT := [.D 8, .D 8, .D 8]

def gens8 : List (List ℕ) := [[1, 0, 1], [2, 1, 2], [3, 1, 3], [0, 2, 1]]

/-- **The glue code of class 8, `[D8, D8, D8]`, is unique.** -/
theorem uniq8 : Uniq 4 cs8 := by
  refine uniq_of (gens := gens8) (js := [0]) (by decide +kernel) fun K hK => ?_
  have h3 : Forced cs8 K gens8 [[3, 1, 3], [0, 2, 1], [1, 0, 1]] :=
    close hK [] [[0, 0, 1], [1, 0, 1], [1, 0,
  0], [0, 1, 0]] (by decide +kernel)
  have h2 : Forced cs8 K gens8 [[3, 1, 3], [0, 2, 1]] :=
    step hK [true, false, false] [1, 0,
  0]
      (.node 1088 ([5, 2, 5], 0, [[0, 1, 0], [1, 0, 0], [1, 0, 1]]) (.node 1058 ([0], 0, [[0, 1, 0], [0, 0, 1],
  [1, 1, 0]]) (.node 1025 ([], 0, [[0, 1, 0], [0, 0, 1], [1, 0, 0]]) .nil .nil) .nil) (.node 1123 ([3, 5, 2], 0,
  [[1, 0, 0], [1, 1, 0], [0, 0, 1]]) .nil .nil))
      [[[3, 1, 3], [0, 2, 1], [1, 0,
  1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h3)
  have h1 : Forced cs8 K gens8 [[3, 1, 3]] :=
    step hK [false, true, false] [0, 2, 0]
      (.node 1088 ([5, 2,
  5], 0, [[0, 1], [1, 0]]) (.node 66 ([6], 0, [[0, 1], [1, 0]]) (.node 65 ([], 0, [[0, 1], [1,
  0]]) .nil .nil) .nil) (.node 2112 ([0, 5, 2, 5], 0, [[0, 1], [1, 0]]) .nil .nil))
      [[[3, 1, 3], [0, 2,
  1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs8 K gens8 [] :=
    step hK [true, false, false] [3, 0, 0]
      (.node 3169 ([5], 0,
  [[1]]) (.node 3139 ([3], 0, [[1]]) (.node 3107 ([], 0, [[1]]) .nil .nil) .nil) (.node 3170 ([6, 5], 0,
  [[1]]) .nil .nil))
      [[[3, 1, 3]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 9. -/
def cs9 : List GT := [.A 12, .A 12]

def gens9 : List (List ℕ) := [[1, 5], [2, 10], [3, 2], [4, 7], [5, 12], [6, 4], [7, 9], [8, 1], [9, 6], [10, 11],
  [11, 3], [12, 8]]

/-- **The glue code of class 9, `[A12, A12]`, is unique.** -/
theorem uniq9 : Uniq 13 cs9 := by
  refine uniq_of (gens := gens9) (js := [0]) (by decide +kernel) fun K hK => ?_
  have h1 : Forced cs9 K gens9 [[1, 5]] :=
    close hK [] [[1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11],
  [12]] (by decide +kernel)
  have h0 : Forced cs9 K gens9 [] :=
    step hK [true, false] [1, 0]
      (.node 40 ([3], 0, [[1]]) (.node 37 ([],
  0, [[1]]) .nil .nil) .nil)
      [[[1, 5]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 10. -/
def cs10 : List GT := [.A 11, .D 7, .E6]

def gens10 : List (List ℕ) := [[1, 1, 1], [2, 2, 2], [3, 3, 0], [4, 0, 1], [5, 1, 2], [6, 2, 0], [7, 3, 1], [8, 0,
  2], [9, 1, 0], [10, 2, 1], [11, 3, 2]]

/-- **The glue code of class 10, `[A11, D7, E6]`, is unique.** -/
theorem uniq10 : Uniq 12 cs10 := by
  refine uniq_of (gens := gens10) (js := [0]) (by decide +kernel) fun K hK => ?_
  have h1 : Forced cs10 K gens10 [[1, 1, 1]] :=
    close hK [] [[1], [2], [3], [4], [5], [6], [7], [8], [9], [10],
  [11]] (by decide +kernel)
  have h0 : Forced cs10 K gens10 [] :=
    step hK [true, false, false] [1, 0, 0]
      (.node 1121 ([3], 0,
  [[1]]) (.node 1058 ([6], 0, [[1]]) (.node 1057 ([], 0, [[1]]) .nil .nil) .nil) (.node 1122 ([3, 6], 0,
  [[1]]) .nil .nil))
      [[[1, 1, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 11. -/
def cs11 : List GT := [.E6, .E6, .E6, .E6]

def gens11 : List (List ℕ) := [[1, 0, 1, 1], [2, 0, 2, 2], [0, 1, 1, 2], [0, 2, 2, 1]]

/-- **The glue code of class 11, `[E6, E6, E6, E6]`, is unique.** -/
theorem uniq11 : Uniq 3 cs11 := by
  refine uniq_of (gens := gens11) (js := [0, 1]) (by decide +kernel) fun K hK => ?_
  have h2 : Forced cs11 K gens11 [[1, 0, 1, 1], [0, 1, 1, 2]] :=
    close hK [] [[1, 0], [2, 0], [0, 1], [0,
  2]] (by decide +kernel)
  have h1 : Forced cs11 K gens11 [[1, 0, 1, 1]] :=
    step hK [true, true, false, false] [0, 1, 0,
  0]
      (.node 1089 ([6, 8, 2], 0, [[1, 0], [0, 1]]) (.node 1058 ([], 0, [[0, 1], [1,
  0]]) .nil .nil) .nil)
      [[[1, 0, 1, 1], [0, 1, 1,
  2]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs11 K gens11 [] :=
    step hK [true, true, false, false] [1, 0, 0, 0]
      (.node 32833 ([6],
  0, [[1]]) (.node 32802 ([9], 0, [[1]]) (.node 32801 ([], 0, [[1]]) .nil .nil) .nil) (.node 32834 ([6, 9], 0,
  [[1]]) .nil .nil))
      [[[1, 0, 1, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 12. -/
def cs12 : List GT := [.A 9, .A 9, .D 6]

def gens12 : List (List ℕ) := [[1, 2, 1], [2, 4, 0], [3, 1, 3], [4, 3, 2], [5, 5, 3], [6, 2, 0], [7, 4, 1], [8, 6,
  0], [9, 3, 3], [0, 5, 2], [9, 8, 1], [7, 9, 3], [6, 7, 2], [4, 8, 0], [3, 6, 1], [1, 7, 3]]

/-- **The glue code of class 12, `[A9, A9, D6]`, is unique.** -/
theorem uniq12 : Uniq 20 cs12 := by
  refine uniq_of (gens := gens12) (js := [0]) (by decide +kernel) fun K hK => ?_
  have h4 : Forced cs12 K gens12 [[1, 3, 3], [0, 5, 1]] :=
    close hK [3, 6] [[1, 1], [2, 0], [3, 0], [4, 1], [5,
  0], [6, 0], [7, 1], [8, 0], [9, 0], [0, 1], [9, 1], [7, 0], [6, 1], [4, 0], [3, 1], [1, 0]] (by decide +kernel)
  have h3 : Forced cs12 K gens12 [[1, 2, 1], [3, 1, 3]] :=
    close hK [] [[1, 0], [2, 0], [0, 1], [1, 1], [2, 1],
  [0, 2], [1, 2], [2, 2], [0, 3], [1, 3], [3, 2], [4, 1], [3, 1], [4, 0], [3, 0], [2, 3]] (by decide +kernel)
  have h2 : Forced cs12 K gens12 [[1, 3, 3]] :=
    step hK [false, false, true] [0, 0, 1]
      (.node 5121 ([6],
  0, [[0, 1], [1, 5]]) (.node 2081 ([], 0, [[0, 1], [5, 0]]) (.node 1281 ([6], 0, [[0, 1], [9, 1]]) (.node 161 ([],
  0, [[0, 1], [1, 0]]) .nil .nil) .nil) (.node 4321 ([], 0, [[0, 1], [5, 0]]) (.node 3201 ([6], 0, [[0, 1], [3,
  1]]) .nil .nil) .nil)) (.node 8481 ([], 0, [[0, 1], [1, 2]]) (.node 7361 ([6], 0, [[0, 1], [1,
  3]]) (.node 6241 ([], 0, [[0, 1], [5, 0]]) .nil .nil) .nil) (.node 9281 ([6], 0, [[0, 1], [1,
  1]]) .nil .nil)))
      [[[1, 3, 3], [0, 5, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h4)
  have h1 : Forced cs12 K gens12 [[1, 2, 1]] :=
    step hK [false, true, false] [0, 1, 0]
      (.node 8226 ([0, 6,
  2], 0, [[1, 0], [1, 1]]) (.node 3107 ([], 0, [[0, 1], [1, 0]]) .nil .nil) .nil)
      [[[1, 2, 1], [3, 1,
  3]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h3)
  have h0 : Forced cs12 K gens12 [] :=
    step hK [true, false, false] [1, 0, 0]
      (.node 1251 ([3], 1,
  [[1]]) (.node 1090 ([6], 0, [[1]]) (.node 1089 ([], 0, [[1]]) .nil .nil) (.node 1123 ([], 1,
  [[1]]) .nil .nil)) (.node 1282 ([3, 6], 0, [[1]]) (.node 1281 ([3], 0, [[1]]) .nil .nil) .nil))
      [[[1, 2,
  1]], [[1, 3, 3]]]
      (by decide +kernel) (List.forall_mem_cons.2 ⟨h1, List.forall_mem_singleton.2 h2⟩)
  exact h0

/-- The components of class 13. -/
def cs13 : List GT := [.D 6, .D 6, .D 6, .D 6]

def gens13 : List (List ℕ) := [[1, 0, 1, 3], [2, 0, 3, 1], [3, 0, 2, 2], [0, 1, 2, 3], [0, 2, 3, 2], [0, 3, 1, 1]]

/-- **The glue code of class 13, `[D6, D6, D6, D6]`, is unique.** -/
theorem uniq13 : Uniq 4 cs13 := by
  refine uniq_of (gens := gens13) (js := [0, 1]) (by decide +kernel) fun K hK => ?_
  have h4 : Forced cs13 K gens13 [[1, 0, 1, 3], [2, 0, 3, 1], [0, 1, 2, 3], [0, 2, 3, 2]] :=
    close hK [] [[1, 0,
  0, 0], [0, 1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 1]] (by decide +kernel)
  have h3 : Forced cs13 K gens13 [[1, 0, 1, 3], [2, 0, 3, 1], [0, 1, 2, 3]] :=
    step hK [true, true, false,
  false] [0, 2, 0, 0]
      (.node 2146 ([], 0, [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0,
  0]]) .nil .nil)
      [[[1, 0, 1, 3], [2, 0, 3, 1], [0, 1, 2, 3], [0, 2, 3,
  2]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h4)
  have h2 : Forced cs13 K gens13 [[1, 0, 1, 3], [2, 0, 3, 1]] :=
    step hK [true, true, false, false] [0, 1, 0,
  0]
      (.node 1122 ([9, 5, 2, 5], 0, [[0, 1, 0], [0, 1, 1], [1, 0, 1]]) (.node 1091 ([], 0, [[0, 1, 0], [0, 0,
  1], [1, 0, 0]]) .nil .nil) .nil)
      [[[1, 0, 1, 3], [2, 0, 3, 1], [0, 1, 2,
  3]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h3)
  have h1 : Forced cs13 K gens13 [[1, 0, 1, 3]] :=
    step hK [true, true, false, false] [2, 0, 0,
  0]
      (.node 65634 ([0, 9, 8], 0, [[1, 0], [0, 1]]) (.node 65633 ([], 0, [[0, 1], [1,
  0]]) .nil .nil) .nil)
      [[[1, 0, 1, 3], [2, 0, 3,
  1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs13 K gens13 [] :=
    step hK [true, true, false, false] [1, 0, 0, 0]
      (.node 32865 ([8],
  0, [[1]]) (.node 32835 ([6], 0, [[1]]) (.node 32803 ([], 0, [[1]]) .nil .nil) .nil) (.node 32866 ([9, 8], 0,
  [[1]]) .nil .nil))
      [[[1, 0, 1, 3]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 14. -/
def cs14 : List GT := [.A 8, .A 8, .A 8]

def gens14 : List (List ℕ) := [[1, 8, 5], [2, 7, 1], [3, 6, 6], [4, 5, 2], [5, 4, 7], [6, 3, 3], [7, 2, 8], [8, 1,
  4], [0, 3, 6], [0, 6, 3]]

/-- **The glue code of class 14, `[A8, A8, A8]`, is unique.** -/
theorem uniq14 : Uniq 9 cs14 := by
  refine uniq_of (gens := gens14) (js := [0]) (by decide +kernel) fun K hK => ?_
  have h2 : Forced cs14 K gens14 [[8, 1, 4], [0, 3, 6]] :=
    close hK [] [[8, 0], [7, 0], [6, 0], [5, 0], [4, 0],
  [3, 0], [2, 0], [1, 0], [0, 1], [0, 2]] (by decide +kernel)
  have h1 : Forced cs14 K gens14 [[8, 1, 4]] :=
    dualStep hK [0, 3, 6]
      (.node 102 ([], 0, [[0, 1], [1,
  0]]) .nil .nil)
      [[[8, 1, 4], [0, 3, 6]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs14 K gens14 [] :=
    step hK [true, false, false] [8, 0, 0]
      (.node 8353 ([3, 5], 0,
  [[1]]) (.node 8263 ([0, 3, 6, 5, 2, 5], 0, [[4]]) (.node 8229 ([6], 0, [[1]]) (.node 8228 ([], 0,
  [[1]]) .nil .nil) (.node 8258 ([0, 3, 5, 2, 5], 0, [[4]]) .nil .nil)) (.node 8328 ([6, 5], 0,
  [[1]]) (.node 8321 ([5], 0, [[1]]) .nil .nil) .nil)) (.node 8423 ([0, 6, 5, 2, 5], 0, [[4]]) (.node 8418 ([0, 5,
  2, 5], 0, [[4]]) (.node 8360 ([3, 6, 5], 0, [[1]]) .nil .nil) .nil) (.node 8453 ([3, 6], 0,
  [[1]]) (.node 8452 ([3], 0, [[1]]) .nil .nil) .nil)))
      [[[8, 1,
  4]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 15. -/
def cs15 : List GT := [.A 7, .A 7, .D 5, .D 5]

def gens15 : List (List ℕ) := [[1, 3, 0, 1], [2, 6, 0, 2], [3, 1, 0, 3], [4, 4, 0, 0], [5, 7, 0, 1], [6, 2, 0, 2],
  [7, 5, 0, 3], [0, 2, 1, 3], [0, 4, 2, 2], [0, 6, 3, 1]]

/-- **The glue code of class 15, `[A7, A7, D5, D5]`, is unique.** -/
theorem uniq15 : Uniq 8 cs15 := by
  refine uniq_of (gens := gens15) (js := [0, 2]) (by decide +kernel) fun K hK => ?_
  have h2 : Forced cs15 K gens15 [[1, 3, 0, 1], [0, 2, 1, 3]] :=
    close hK [] [[1, 0], [2, 0], [3, 0], [4, 0],
  [5, 0], [6, 0], [7, 0], [0, 1], [0, 2], [0, 3]] (by decide +kernel)
  have h1 : Forced cs15 K gens15 [[1, 3, 0, 1]] :=
    step hK [true, false, true, false] [0, 0, 1,
  0]
      (.node 6177 ([6], 0, [[0, 1], [3, 0]]) (.node 2083 ([], 0, [[0, 1], [1, 0]]) .nil .nil) .nil)
      [[[1,
  3, 0, 1], [0, 2, 1, 3]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs15 K gens15 [] :=
    step hK [true, false, true, false] [1, 0, 0, 0]
      (.node 37889 ([3],
  0, [[1]]) (.node 35843 ([9], 0, [[1]]) (.node 35841 ([], 0, [[1]]) .nil .nil) .nil) (.node 37891 ([3, 9], 0,
  [[1]]) .nil .nil))
      [[[1, 3, 0, 1]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

/-- The components of class 16. -/
def cs16 : List GT := [.A 6, .A 6, .A 6, .A 6]

def gens16 : List (List ℕ) := [[1, 0, 2, 3], [2, 0, 4, 6], [3, 0, 6, 2], [4, 0, 1, 5], [5, 0, 3, 1], [6, 0, 5, 4],
  [0, 1, 3, 5], [0, 2, 6, 3], [0, 3, 2, 1], [0, 4, 5, 6], [0, 5, 1, 4], [0, 6, 4, 2]]

/-- **The glue code of class 16, `[A6, A6, A6, A6]`, is unique.** -/
theorem uniq16 : Uniq 7 cs16 := by
  refine uniq_of (gens := gens16) (js := [0, 1]) (by decide +kernel) fun K hK => ?_
  have h2 : Forced cs16 K gens16 [[1, 0, 2, 3], [0, 1, 3, 5]] :=
    close hK [] [[1, 0], [2, 0], [3, 0], [4, 0],
  [5, 0], [6, 0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6]] (by decide +kernel)
  have h1 : Forced cs16 K gens16 [[1, 0, 2, 3]] :=
    step hK [true, true, false, false] [0, 1, 0,
  0]
      (.node 1154 ([6, 8, 2], 0, [[1, 0], [0, 1]]) (.node 1125 ([], 0, [[0, 1], [1,
  0]]) .nil .nil) .nil)
      [[[1, 0, 2, 3], [0, 1, 3,
  5]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h2)
  have h0 : Forced cs16 K gens16 [] :=
    step hK [true, true, false, false] [1, 0, 0, 0]
      (.node 32898 ([6,
  8], 0, [[1]]) (.node 32866 ([8], 0, [[1]]) (.node 32836 ([9], 0, [[1]]) (.node 32835 ([], 0,
  [[1]]) .nil .nil) .nil) (.node 32869 ([9, 8], 0, [[1]]) .nil .nil)) (.node 32931 ([6], 0, [[1]]) (.node 32901 ([6,
  9, 8], 0, [[1]]) .nil .nil) (.node 32932 ([6, 9], 0, [[1]]) .nil .nil)))
      [[[1, 0, 2,
  3]]]
      (by decide +kernel) (List.forall_mem_singleton.2 h1)
  exact h0

end RH.NiemeierClasses.Glue

#print axioms RH.NiemeierClasses.Glue.uniq0
#print axioms RH.NiemeierClasses.Glue.uniq1
#print axioms RH.NiemeierClasses.Glue.uniq3
#print axioms RH.NiemeierClasses.Glue.uniq4
#print axioms RH.NiemeierClasses.Glue.uniq5
#print axioms RH.NiemeierClasses.Glue.uniq6
#print axioms RH.NiemeierClasses.Glue.uniq7
#print axioms RH.NiemeierClasses.Glue.uniq8
#print axioms RH.NiemeierClasses.Glue.uniq9
#print axioms RH.NiemeierClasses.Glue.uniq10
#print axioms RH.NiemeierClasses.Glue.uniq11
#print axioms RH.NiemeierClasses.Glue.uniq12
#print axioms RH.NiemeierClasses.Glue.uniq13
#print axioms RH.NiemeierClasses.Glue.uniq14
#print axioms RH.NiemeierClasses.Glue.uniq15
#print axioms RH.NiemeierClasses.Glue.uniq16
