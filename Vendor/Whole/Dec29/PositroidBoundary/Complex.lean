import Mathlib
import Vendor.Whole.Dec25.AmplituhedronABL.CellularHomotopy

/-!
# A table of signed boundaries with `∂² = 0` is the tree's `RegularCWComplex`

Kias Henry's library (`Vendor/Whole/Dec25/AmplituhedronABL/CellularHomotopy.lean`, compiled in the tree) has the structure
`AmplituhedronABL.RegularCWComplex Cell`: a finite list of cells, incidence numbers `bdry a b ∈ {−1, 0, 1}` and the chain identity
`Σ_x bdry a x · bdry x d = 0`. His Lemma 4.2 (`BruhatLifting.lemma_4_2_coxeter_positroid_homotopy`) takes such a complex for
`Gr≥0(k, n)` as an input; the library itself never builds one (`WhatItStates.lean`). Here is the bridge from a finite computation to that
structure, for every table, with no case analysis:

* `Table`: a list of cells (natural-number codes), each with its signed boundary `[(D, ε)]`.
* `IsComplex T`: a Boolean check, that the codes are distinct, that each boundary lists distinct cells of the table with signs `±1`,
  and that every coefficient of `∂(∂C)` is zero (`allZero (ddRow T row)`), computed row by row.
* **`toCW T h`**: from `IsComplex T = true`, the tree's `RegularCWComplex` on the cells of `T`, with `bdry a b` the coefficient of `b` in
  the boundary of `a`. The chain identity over all cells is derived from the row-by-row check (`sum_exchange`, `coeffC_ddRow`): the sum
  over every cell `x` of `bdry a x · bdry x d` is the coefficient of `d` in `∂(∂a)`.
* `rowOf_of_mem`, `coeffC_of_mem`: the incidence number of `a` and `b` is the sign written in the table.

**Triviality check.** `toCW` asks nothing of `T` beyond the check, so its content is in the instances: a table that fails `∂² = 0` at one
coefficient is not accepted (`IsComplex` is false), and a table with all signs `+1` fails at every diamond.
-/

set_option autoImplicit false

namespace RH.PositroidBoundary

/-- A signed boundary: a list of (cell, sign). -/
abbrev Row := List (Nat × Int)

/-- A table of cells with their signed boundaries. -/
abbrev Table := List (Nat × Row)

/-- The coefficient of `h` in a formal sum. -/
def coeffC (L : Row) (h : Nat) : Int := ((L.filter fun p => p.1 == h).map Prod.snd).sum

/-- The boundary of the cell `c` in the table (the first row with key `c`). -/
def rowOf : Table → Nat → Row
  | [], _ => []
  | e :: T, c => if e.1 == c then e.2 else rowOf T c

/-- `∂` applied to a formal sum, as a formal sum with repetitions. -/
def ddRow (T : Table) (L : Row) : Row := L.flatMap fun p => (rowOf T p.1).map fun q => (q.1, p.2 * q.2)

/-- Every coefficient is zero. -/
def allZero (L : Row) : Bool := L.all fun p => coeffC L p.1 == 0

/-- The cells of the table. -/
def keys (T : Table) : List Nat := T.map Prod.fst

/-- Every cell of `∂(∂C)` occurs exactly twice (the diamond property, `∂² = 0 mod 2`), read on a table. -/
def twoPathsT (T : Table) : Bool :=
  T.all fun e => (ddRow T e.2).all fun p => ((ddRow T e.2).filter fun q => q.1 == p.1).length == 2

/-- **The check**: distinct cells, boundaries of distinct cells of the table with signs `±1`, and `∂² = 0` row by row. -/
def IsComplex (T : Table) : Bool :=
  decide (keys T).Nodup && T.all fun e =>
    decide (e.2.map Prod.fst).Nodup && e.2.all (fun p => (keys T).contains p.1 && p.2 * p.2 == 1) &&
      allZero (ddRow T e.2)

/-! ## Writing a table with natural numbers only -/

/-- A sign as a natural number: `2|s|`, plus one if `s < 0`. -/
def encS (s : Int) : Nat := if s < 0 then 2 * s.natAbs + 1 else 2 * s.natAbs

/-- Back to the sign. -/
def decS (e : Nat) : Int := if e % 2 = 1 then -((e / 2 : Nat) : Int) else ((e / 2 : Nat) : Int)

theorem decS_encS (s : Int) : decS (encS s) = s := by
  unfold encS decS
  by_cases hs : s < 0
  · rw [if_pos hs, if_pos (by omega)]
    have : (2 * s.natAbs + 1) / 2 = s.natAbs := by omega
    rw [this]
    omega
  · rw [if_neg hs, if_neg (by omega)]
    have : 2 * s.natAbs / 2 = s.natAbs := by omega
    rw [this]
    omega

/-- A row as `[D₁, e₁, D₂, e₂, …]`. -/
def encRow : Row → List Nat
  | [] => []
  | p :: r => p.1 :: encS p.2 :: encRow r

/-- Back to the row. -/
def decRow : List Nat → Row
  | d :: e :: r => (d, decS e) :: decRow r
  | _ => []

theorem decRow_encRow (r : Row) : decRow (encRow r) = r := by
  induction r with
  | nil => rfl
  | cons p r ih => simp [encRow, decRow, decS_encS, ih]

/-- A table as rows `[C, D₁, e₁, D₂, e₂, …]` of natural numbers. -/
def enc (T : Table) : List (List Nat) := T.map fun e => e.1 :: encRow e.2

/-- Back to the table. -/
def dec (L : List (List Nat)) : Table :=
  L.map fun l => match l with
    | [] => (0, [])
    | c :: r => (c, decRow r)

theorem dec_enc (T : Table) : dec (enc T) = T := by
  induction T with
  | nil => rfl
  | cons e T ih => simp [enc, dec, decRow_encRow] at ih ⊢; exact ih

/-- **A table is the decoding of its written-out encoding.** -/
theorem eq_dec_of_enc {T : Table} {L : List (List Nat)} (h : enc T = L) : T = dec L := by
  rw [← h, dec_enc]

/-! ## Formal sums -/

theorem coeffC_nil (h : Nat) : coeffC [] h = 0 := rfl

theorem coeffC_cons (p : Nat × Int) (L : Row) (h : Nat) :
    coeffC (p :: L) h = (if p.1 = h then p.2 else 0) + coeffC L h := by
  unfold coeffC
  by_cases hp : p.1 = h <;> simp [hp]

theorem coeffC_append (L M : Row) (h : Nat) : coeffC (L ++ M) h = coeffC L h + coeffC M h := by
  simp [coeffC, List.filter_append, List.sum_append]

theorem coeffC_scale (s : Int) (R : Row) (h : Nat) :
    coeffC (R.map fun q => (q.1, s * q.2)) h = s * coeffC R h := by
  induction R with
  | nil => simp [coeffC]
  | cons q R ih =>
    simp only [List.map_cons, coeffC_cons, ih]
    split <;> ring

/-- The coefficient of `h` in `∂(Σ ε_p p)` is `Σ ε_p · (coefficient of h in ∂p)`. -/
theorem coeffC_ddRow (T : Table) (L : Row) (h : Nat) :
    coeffC (ddRow T L) h = (L.map fun p => p.2 * coeffC (rowOf T p.1) h).sum := by
  induction L with
  | nil => simp [ddRow, coeffC]
  | cons p L ih =>
    have : ddRow T (p :: L) = (rowOf T p.1).map (fun q => (q.1, p.2 * q.2)) ++ ddRow T L := by
      simp [ddRow, List.flatMap_cons]
    rw [this, coeffC_append, coeffC_scale, ih, List.map_cons, List.sum_cons]

theorem coeffC_eq_zero_of_not_mem (L : Row) (h : Nat) (hh : h ∉ L.map Prod.fst) : coeffC L h = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hh
    rw [coeffC_cons, if_neg (Ne.symm hh.1), ih hh.2, add_zero]

/-- With distinct cells and unit signs, a coefficient is `0` or a unit. -/
theorem coeffC_unit (L : Row) (hn : (L.map Prod.fst).Nodup) (hu : ∀ p ∈ L, p.2 * p.2 = 1) (h : Nat) :
    coeffC L h = 0 ∨ coeffC L h * coeffC L h = 1 := by
  induction L with
  | nil => left; rfl
  | cons p L ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [coeffC_cons]
    by_cases hp : p.1 = h
    · right
      rw [if_pos hp, coeffC_eq_zero_of_not_mem L h (hp ▸ hn.1), add_zero]
      exact hu p (List.mem_cons_self ..)
    · rw [if_neg hp, zero_add]
      exact ih hn.2 (fun q hq => hu q (List.mem_cons_of_mem _ hq))

/-- With distinct cells, the coefficient of a listed cell is its sign. -/
theorem coeffC_of_mem (L : Row) (hn : (L.map Prod.fst).Nodup) {p : Nat × Int} (hp : p ∈ L) : coeffC L p.1 = p.2 := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [coeffC_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [if_pos rfl, coeffC_eq_zero_of_not_mem L _ hn.1, add_zero]
    · have hq : q.1 ≠ p.1 := fun he => hn.1 (he ▸ List.mem_map_of_mem hp')
      rw [if_neg hq, zero_add, ih hn.2 hp']

theorem sum_ite_zero (K : List Nat) (c : Nat) (hc : c ∉ K) (s : Int) (g : Nat → Int) :
    (K.map fun x => (if c = x then s else 0) * g x).sum = 0 := by
  induction K with
  | nil => rfl
  | cons y K ih =>
    simp only [List.mem_cons, not_or] at hc
    rw [List.map_cons, List.sum_cons, if_neg hc.1, zero_mul, zero_add, ih hc.2]

theorem sum_ite (K : List Nat) (hK : K.Nodup) (c : Nat) (hc : c ∈ K) (s : Int) (g : Nat → Int) :
    (K.map fun x => (if c = x then s else 0) * g x).sum = s * g c := by
  induction K with
  | nil => simp at hc
  | cons y K ih =>
    rw [List.nodup_cons] at hK
    rw [List.map_cons, List.sum_cons]
    by_cases hcy : c = y
    · subst hcy
      rw [if_pos rfl, sum_ite_zero K c hK.1, add_zero]
    · rw [if_neg hcy, zero_mul, zero_add]
      exact ih hK.2 ((List.mem_cons.mp hc).resolve_left hcy)

/-- **Exchange of the sums**: over distinct cells `K` containing every cell of `L`,
`Σ_{x ∈ K} (coefficient of x in L) · g x = Σ_{(p, ε) ∈ L} ε · g p`. -/
theorem sum_exchange (K : List Nat) (hK : K.Nodup) (L : Row) (hL : ∀ p ∈ L, p.1 ∈ K) (g : Nat → Int) :
    (K.map fun x => coeffC L x * g x).sum = (L.map fun p => p.2 * g p.1).sum := by
  induction L with
  | nil => simp [coeffC]
  | cons p L ih =>
    have hsplit : (K.map fun x => coeffC (p :: L) x * g x) =
        (K.map fun x => (if p.1 = x then p.2 else 0) * g x + coeffC L x * g x) := by
      apply List.map_congr_left
      intro x _
      rw [coeffC_cons, add_mul]
    rw [hsplit, List.sum_map_add, sum_ite K hK p.1 (hL p (List.mem_cons_self ..)),
      ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)), List.map_cons, List.sum_cons]

/-- A formal sum whose coefficients at its own terms vanish is zero. -/
theorem coeffC_zero_of_allZero {L : Row} (h : allZero L = true) (e : Nat) : coeffC L e = 0 := by
  by_cases he : ∃ p ∈ L, p.1 = e
  · obtain ⟨p, hp, rfl⟩ := he
    have := List.all_eq_true.mp h p hp
    simpa using this
  · apply coeffC_eq_zero_of_not_mem
    intro hm
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
    exact he ⟨p, hp, hpe⟩

/-! ## Rows -/

theorem rowOf_spec (T : Table) (c : Nat) (hc : c ∈ keys T) : ∃ e ∈ T, e.1 = c ∧ rowOf T c = e.2 := by
  induction T with
  | nil => simp [keys] at hc
  | cons e T ih =>
    by_cases hec : e.1 = c
    · exact ⟨e, List.mem_cons_self .., hec, by simp [rowOf, hec]⟩
    · have hc' : c ∈ keys T := by
        simp only [keys, List.map_cons, List.mem_cons] at hc
        exact hc.resolve_left (Ne.symm hec)
      obtain ⟨e', he', h1, h2⟩ := ih hc'
      exact ⟨e', List.mem_cons_of_mem _ he', h1, by simp [rowOf, hec, h2]⟩

/-- With distinct cells, the row of a listed cell is its own. -/
theorem rowOf_of_mem (T : Table) (hn : (keys T).Nodup) {e : Nat × Row} (he : e ∈ T) : rowOf T e.1 = e.2 := by
  induction T with
  | nil => simp at he
  | cons e' T ih =>
    simp only [keys, List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp he with rfl | he'
    · simp [rowOf]
    · have hne : e'.1 ≠ e.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem he')
      simp only [rowOf, beq_iff_eq, hne, if_false]
      exact ih hn.2 he'

theorem IsComplex.nodup {T : Table} (h : IsComplex T = true) : (keys T).Nodup := by
  simp only [IsComplex, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem IsComplex.row {T : Table} (h : IsComplex T = true) {e : Nat × Row} (he : e ∈ T) :
    (e.2.map Prod.fst).Nodup ∧ (∀ p ∈ e.2, p.1 ∈ keys T ∧ p.2 * p.2 = 1) ∧ allZero (ddRow T e.2) = true := by
  unfold IsComplex at h
  rw [Bool.and_eq_true] at h
  have he' := List.all_eq_true.mp h.2 e he
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he'
  refine ⟨he'.1.1, fun p hp => ?_, he'.2⟩
  have := List.all_eq_true.mp he'.1.2 p hp
  simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at this
  exact this

/-! ## The complex -/

/-- **A checked table is a `RegularCWComplex`** in the sense of the tree's `AmplituhedronABL`. -/
def toCW (T : Table) (hT : IsComplex T = true) : AmplituhedronABL.RegularCWComplex {c : Nat // c ∈ keys T} where
  cells := (keys T).attach
  mem_cells c := List.mem_attach _ c
  nodup_cells := (IsComplex.nodup hT).attach
  bdry a b := coeffC (rowOf T a.1) b.1
  bdry_sq a b hab := by
    obtain ⟨e, he, -, hr⟩ := rowOf_spec T a.1 a.2
    obtain ⟨hn, hu, -⟩ := IsComplex.row hT he
    rw [hr] at hab ⊢
    rcases coeffC_unit e.2 hn (fun p hp => (hu p hp).2) b.1 with h0 | h1
    · exact absurd h0 hab
    · exact h1
  bdry_sq_zero a d := by
    obtain ⟨e, he, -, hr⟩ := rowOf_spec T a.1 a.2
    obtain ⟨-, hu, hz⟩ := IsComplex.row hT he
    show ((keys T).attach.map fun x => coeffC (rowOf T a.1) x.1 * coeffC (rowOf T x.1) d.1).sum = 0
    rw [List.attach_map_val (f := fun y => coeffC (rowOf T a.1) y * coeffC (rowOf T y) d.1), hr,
      sum_exchange (keys T) (IsComplex.nodup hT) e.2 (fun p hp => (hu p hp).1), ← coeffC_ddRow]
    exact coeffC_zero_of_allZero hz d.1

/-- The incidence number of `toCW` between a listed cell and a cell of its row is the sign in the table. -/
theorem toCW_bdry (T : Table) (hT : IsComplex T = true) {e : Nat × Row} (he : e ∈ T) {p : Nat × Int} (hp : p ∈ e.2)
    (ha : e.1 ∈ keys T) (hb : p.1 ∈ keys T) : (toCW T hT).bdry ⟨e.1, ha⟩ ⟨p.1, hb⟩ = p.2 := by
  show coeffC (rowOf T e.1) p.1 = p.2
  rw [rowOf_of_mem T (IsComplex.nodup hT) he]
  exact coeffC_of_mem e.2 (IsComplex.row hT he).1 hp

end RH.PositroidBoundary
