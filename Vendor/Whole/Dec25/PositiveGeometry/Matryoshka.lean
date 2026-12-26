import Mathlib

/-!
# Matryoshkas: nested polygons

Tom, 2026-12-25: "now prove the cosmohedron as a polytope".

The combinatorics of Ardila-Mantilla, Arkani-Hamed, Figueiredo, Vazão, "Combinatorics of the cosmohedron", arXiv:2603.03425, §2.1. The
`(n + 2)`-gon has the vertices `0, 1, …, n + 1`, with the base side from `0` to `n + 1`. A polygon is its set of vertices.

* `Chord`: a pair `(r, s)`; `In c v`: the vertex `v` is strictly under `c`; `Crosses`, `NonCrossing`, `diagonals n`.
* `cell X A c`: the polygon just under the chord `c` when `X` is cut along the chords of `A`; `cells n A`: the polygons of the subdivision of the
  `(n + 2)`-gon by `A`.
* `Subdivides S X`: `S` is the set of polygons of a subdivision of `X` by non-crossing diagonals of `X`.
* **`IsMatryoshka n M`**, the paper's definition: a set of sub-polygons, with the whole polygon, such that for every polygon `X` of `M` that is not
  minimal the maximal polygons of `M` strictly inside `X` subdivide `X`.
* `nest n N y`: the Matryoshka of a weight. `N` is a set of non-crossing diagonals with a weight `y` on each; the polygons are those of all the
  subdivisions by the chords of weight at least `m`. **`isMatryoshka_nest`**: it is a Matryoshka. **`exists_nest`**: every Matryoshka is one.
* `Fam N y A`: the chords of `A` are in `N`, and whenever a chord of `A` separates two vertices, `A` has all the heaviest chords of `N` that separate
  them. **`cells_mem_nest`**, **`fam_of_cells`**: `Fam N y A` exactly when every polygon of the subdivision by `A` is in `nest n N y`.
* `exists_direct`, `exists_path`: a set of non-crossing chords leaves a vertex directly under each of its chords, and between two chords there is
  a pair of vertices that they both separate, separated otherwise only by the chords between them.
-/

set_option autoImplicit false

namespace RH.PositiveGeometry.Cosmo

open Finset

/-! ## 1. Chords -/

/-- A chord from the vertex `c.1` to the vertex `c.2`. -/
abbrev Chord : Type := ℕ × ℕ

/-- The vertex `v` is strictly under the chord. -/
def In (c : Chord) (v : ℕ) : Prop := c.1 < v ∧ v < c.2

/-- `c` is under `d`, or equal to it. -/
def Sub (c d : Chord) : Prop := d.1 ≤ c.1 ∧ c.2 ≤ d.2

/-- `c` and `d` cross, `c` starting first. -/
def Crosses (c d : Chord) : Prop := c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2

instance (c : Chord) (v : ℕ) : Decidable (In c v) := by unfold In; infer_instance
instance (c d : Chord) : Decidable (Sub c d) := by unfold Sub; infer_instance
instance (c d : Chord) : Decidable (Crosses c d) := by unfold Crosses; infer_instance

/-- No two chords of `A` cross. -/
def NonCrossing (A : Finset Chord) : Prop := ∀ c ∈ A, ∀ d ∈ A, ¬ Crosses c d

/-- The base side of the `(n + 2)`-gon. -/
def base (n : ℕ) : Chord := (0, n + 1)

/-- The diagonals of the `(n + 2)`-gon. -/
def diagonals (n : ℕ) : Finset Chord :=
  (range (n + 2) ×ˢ range (n + 2)).filter fun c => c.1 + 2 ≤ c.2 ∧ c ≠ base n

theorem mem_diagonals {n : ℕ} {c : Chord} : c ∈ diagonals n ↔ c.2 ≤ n + 1 ∧ c.1 + 2 ≤ c.2 ∧ c ≠ base n := by
  simp only [diagonals, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, h1, h2⟩; exact ⟨by omega, h1, h2⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨⟨by omega, by omega⟩, h1, h2⟩

/-- The chord `c` separates the vertices `u` and `v`. -/
def Sep (c : Chord) (u v : ℕ) : Prop := ¬ (In c u ↔ In c v)

instance (c : Chord) (u v : ℕ) : Decidable (Sep c u v) := by unfold Sep; infer_instance

theorem Sub.refl (c : Chord) : Sub c c := ⟨le_rfl, le_rfl⟩

theorem Sub.trans {c d e : Chord} (h : Sub c d) (h' : Sub d e) : Sub c e := ⟨h'.1.trans h.1, h.2.trans h'.2⟩

theorem Sub.antisymm {c d : Chord} (h : Sub c d) (h' : Sub d c) : c = d :=
  Prod.ext (le_antisymm h'.1 h.1) (le_antisymm h.2 h'.2)

theorem In.of_sub {c d : Chord} {v : ℕ} (h : In c v) (h' : Sub c d) : In d v :=
  ⟨lt_of_le_of_lt h'.1 h.1, lt_of_lt_of_le h.2 h'.2⟩

theorem sub_base {n : ℕ} {c : Chord} (h : c.2 ≤ n + 1) : Sub c (base n) := ⟨Nat.zero_le _, h⟩

/-- Two chords over one vertex that do not cross are nested. -/
theorem sub_or_sub {c d : Chord} {v : ℕ} (h : ¬ Crosses c d) (h' : ¬ Crosses d c) (hc : In c v) (hd : In d v) :
    Sub c d ∨ Sub d c := by
  unfold Crosses at h h'
  unfold In at hc hd
  unfold Sub
  omega

/-- A chord over a vertex of the closed range of `e` that does not cross `e` is nested with `e`. -/
theorem sub_or_sub' {d e : Chord} {v : ℕ} (h : ¬ Crosses d e) (h' : ¬ Crosses e d) (hd : In d v) (he : e.1 ≤ v ∧ v ≤ e.2) :
    Sub e d ∨ (Sub d e ∧ In e v) := by
  unfold Crosses at h h'
  unfold In at hd ⊢
  unfold Sub
  omega

theorem NonCrossing.mono {A B : Finset Chord} (h : NonCrossing B) (hAB : A ⊆ B) : NonCrossing A :=
  fun c hc d hd => h c (hAB hc) d (hAB hd)

/-- The base crosses no chord of the polygon. -/
theorem nonCrossing_insert_base {n : ℕ} {A : Finset Chord} (hA : A ⊆ diagonals n) (h : NonCrossing A) :
    NonCrossing (insert (base n) A) := by
  intro c hc d hd
  rcases mem_insert.1 hc with rfl | hc <;> rcases mem_insert.1 hd with rfl | hd
  · simp [Crosses, base]
  · have := (mem_diagonals.1 (hA hd)).1
    simp only [Crosses, base]
    omega
  · simp [Crosses, base]
  · exact h c hc d hd

theorem wide_of_mem {n : ℕ} {A : Finset Chord} (hA : A ⊆ diagonals n) {c : Chord} (hn : 1 ≤ n) (hc : c ∈ insert (base n) A) :
    c.1 + 2 ≤ c.2 ∧ c.2 ≤ n + 1 := by
  rcases mem_insert.1 hc with rfl | hc
  · simp only [base]; omega
  · have := mem_diagonals.1 (hA hc); exact ⟨this.2.1, this.1⟩

/-! ## 2. A vertex directly under a chord -/

/-- **A vertex that no chord covers.** If no chord of `A` goes over the whole range from `p` to `q`, some vertex strictly between is strictly
under none of them. -/
theorem exists_uncovered {A : Finset Chord} (hA : NonCrossing A) {p q : ℕ} (hpq : p + 2 ≤ q)
    (h : ∀ d ∈ A, ¬ (d.1 ≤ p ∧ q ≤ d.2)) : ∃ v, p < v ∧ v < q ∧ ∀ d ∈ A, ¬ In d v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d0, hd0, hd0'⟩ := hcon (p + 1) (by omega) (by omega)
  obtain ⟨d, hd, hmax⟩ := exists_max_image (A.filter fun d => In d (p + 1)) (fun d => d.2) ⟨d0, mem_filter.2 ⟨hd0, hd0'⟩⟩
  obtain ⟨hdA, hdp⟩ := mem_filter.1 hd
  have h1 := h d hdA
  unfold In at hdp
  obtain ⟨d', hd'A, hd'⟩ := hcon d.2 (by omega) (by omega)
  have h2 := hA d hdA d' hd'A
  unfold Crosses at h2
  unfold In at hd'
  have h3 := hmax d' (mem_filter.2 ⟨hd'A, by unfold In; omega⟩)
  omega

/-- A vertex directly under `e`: every chord of `A` over it goes over all of `e`. -/
theorem exists_direct {A : Finset Chord} (hA : NonCrossing A) {e : Chord} (he : e.1 + 2 ≤ e.2) :
    ∃ w, In e w ∧ ∀ d ∈ A, In d w → Sub e d := by
  obtain ⟨w, h1, h2, h3⟩ := exists_uncovered (hA.mono (filter_subset (fun d => ¬ Sub e d) A)) he fun d hd h =>
    (mem_filter.1 hd).2 h
  exact ⟨w, ⟨h1, h2⟩, fun d hd hw => by_contra fun h => h3 d (mem_filter.2 ⟨hd, h⟩) hw⟩

/-- A vertex directly outside `D`: the chords of `N` over it are the chords strictly above `D`. -/
theorem exists_outside {n : ℕ} {N : Finset Chord} (hN : N ⊆ diagonals n) (hnc : NonCrossing N) {D : Chord} (hD : D ∈ N) :
    ∃ v, 1 ≤ v ∧ v ≤ n ∧ ¬ In D v ∧ ∀ E ∈ N, In E v ↔ (Sub D E ∧ E ≠ D) := by
  have hDd := mem_diagonals.1 (hN hD)
  have hn : 1 ≤ n := by omega
  have hnc' := nonCrossing_insert_base hN hnc
  obtain ⟨G, hG, hmin⟩ := exists_min_image ((insert (base n) N).filter fun E => Sub D E ∧ E ≠ D) (fun E => E.2 - E.1)
    ⟨base n, mem_filter.2 ⟨mem_insert_self _ _, sub_base hDd.1, fun h => hDd.2.2 h.symm⟩⟩
  obtain ⟨hGN, hDG, hGD⟩ := mem_filter.1 hG
  have hGw := wide_of_mem hN hn hGN
  obtain ⟨v, h1, h2, h3⟩ := exists_uncovered (hnc.mono (filter_subset (fun d => ¬ (Sub D d ∧ d ≠ D)) N)) hGw.1 (by
    intro d hd h
    obtain ⟨hdN, hd'⟩ := mem_filter.1 hd
    refine hd' ⟨hDG.trans h, ?_⟩
    rintro rfl
    exact hGD (Sub.antisymm h hDG))
  have h4 : ∀ E ∈ N, In E v → Sub D E ∧ E ≠ D := fun E hE hv => by_contra fun h => h3 E (mem_filter.2 ⟨hE, h⟩) hv
  refine ⟨v, by omega, by omega, fun h => (h4 D hD h).2 rfl, fun E hE => ⟨h4 E hE, ?_⟩⟩
  rintro ⟨h5, h6⟩
  have h7 : Sub G E := by
    have hEw := mem_diagonals.1 (hN hE)
    have hD1 : In D (D.1 + 1) := ⟨Nat.lt_succ_self _, by omega⟩
    rcases sub_or_sub (hnc' G hGN E (mem_insert_of_mem hE)) (hnc' E (mem_insert_of_mem hE) G hGN) (hD1.of_sub hDG)
      (hD1.of_sub h5) with h | h
    · exact h
    · have h8 := hmin E (mem_filter.2 ⟨mem_insert_of_mem hE, h5, h6⟩)
      unfold Sub at h ⊢
      omega
  exact In.of_sub ⟨h1, h2⟩ h7

/-! ## 3. Between two chords -/

/-- `E` has `C` and `D` on different sides. -/
def Opp (E C D : Chord) : Prop := (Sub C E ∧ ¬ Sub D E) ∨ (Sub D E ∧ ¬ Sub C E)

theorem Opp.symm {E C D : Chord} (h : Opp E C D) : Opp E D C := Or.symm h

theorem Sep.symm {c : Chord} {u v : ℕ} (h : Sep c u v) : Sep c v u := fun h' => h h'.symm

/-- **The path between two chords.** Two chords of a non-crossing set both separate some pair of vertices, and any other chord of the set that
separates that pair has the two chords on different sides. -/
theorem exists_path {n : ℕ} {N : Finset Chord} (hN : N ⊆ diagonals n) (hnc : NonCrossing N) {C D : Chord} (hC : C ∈ N) (hD : D ∈ N)
    (hne : C ≠ D) : ∃ u v, (1 ≤ u ∧ u ≤ n) ∧ (1 ≤ v ∧ v ≤ n) ∧ Sep C u v ∧ Sep D u v ∧
      ∀ E ∈ N, Sep E u v → E = C ∨ E = D ∨ Opp E C D := by
  have key : ∀ {C D : Chord}, C ∈ N → D ∈ N → C ≠ D → Sub C D → ∃ u v, (1 ≤ u ∧ u ≤ n) ∧ (1 ≤ v ∧ v ≤ n) ∧ Sep C u v ∧ Sep D u v ∧
      ∀ E ∈ N, Sep E u v → E = C ∨ E = D ∨ Opp E C D := by
    intro C D hC hD hne hCD
    have hCw := mem_diagonals.1 (hN hC)
    obtain ⟨u, hu, hu'⟩ := exists_direct hnc (e := C) hCw.2.1
    obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_outside hN hnc hD
    have huD := hu.of_sub hCD
    refine ⟨u, v, ?_, ⟨hv1, hv2⟩, fun h => hv3 ((h.1 hu).of_sub hCD), fun h => hv3 (h.1 huD), fun E hE hs => ?_⟩
    · have h1 := hu.1; have h2 := hu.2; omega
    · by_cases hEu : In E u
      · have hEv : ¬ In E v := fun h => hs ⟨fun _ => h, fun _ => hEu⟩
        have h1 := hu' E hE hEu
        by_cases h2 : Sub D E
        · by_cases h3 : E = D
          · exact Or.inr (Or.inl h3)
          · exact absurd ((hv4 E hE).2 ⟨h2, h3⟩) hEv
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · have hEv : In E v := by
          by_contra h
          exact hs ⟨fun h' => absurd h' hEu, fun h' => absurd h' h⟩
        exact absurd (huD.of_sub ((hv4 E hE).1 hEv).1) hEu
  by_cases h1 : Sub C D
  · exact key hC hD hne h1
  by_cases h2 : Sub D C
  · obtain ⟨u, v, hu, hv, h3, h4, h5⟩ := key hD hC hne.symm h2
    refine ⟨u, v, hu, hv, h4, h3, fun E hE hs => ?_⟩
    rcases h5 E hE hs with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  have hCw := mem_diagonals.1 (hN hC)
  have hDw := mem_diagonals.1 (hN hD)
  obtain ⟨u, hu, hu'⟩ := exists_direct hnc (e := C) hCw.2.1
  obtain ⟨v, hv, hv'⟩ := exists_direct hnc (e := D) hDw.2.1
  have hCv : ¬ In C v := fun h => h2 (hv' C hC h)
  have hDu : ¬ In D u := fun h => h1 (hu' D hD h)
  refine ⟨u, v, ?_, ?_, fun h => hCv (h.1 hu), fun h => hDu (h.2 hv), fun E hE hs => ?_⟩
  · have h1 := hu.1; have h2 := hu.2; omega
  · have h1 := hv.1; have h2 := hv.2; omega
  · by_cases hEu : In E u
    · have hEv : ¬ In E v := fun h => hs ⟨fun _ => h, fun _ => hEu⟩
      exact Or.inr (Or.inr (Or.inl ⟨hu' E hE hEu, fun h => hEv (hv.of_sub h)⟩))
    · have hEv : In E v := by
        by_contra h
        exact hs ⟨fun h' => absurd h' hEu, fun h' => absurd h' h⟩
      exact Or.inr (Or.inr (Or.inr ⟨hv' E hE hEv, fun h => hEu (hu.of_sub h)⟩))

/-! ## 4. Cells -/

/-- The vertices of the `(n + 2)`-gon. -/
def polygon (n : ℕ) : Finset ℕ := range (n + 2)

/-- The polygon just under the chord `c`, when the polygon `X` is cut along the chords of `A`. -/
def cell (X : Finset ℕ) (A : Finset Chord) (c : Chord) : Finset ℕ :=
  X.filter fun v => (c.1 ≤ v ∧ v ≤ c.2) ∧ ∀ d ∈ A, Sub d c → d ≠ c → ¬ In d v

/-- The polygons of the subdivision of the `(n + 2)`-gon along the chords of `A`: one under the base and one under each chord. -/
def cells (n : ℕ) (A : Finset Chord) : Finset (Finset ℕ) := (insert (base n) A).image (cell (polygon n) A)

theorem mem_cell {n : ℕ} {A : Finset Chord} {c : Chord} (hc : c.2 ≤ n + 1) {v : ℕ} : v ∈ cell (polygon n) A c ↔
    (c.1 ≤ v ∧ v ≤ c.2) ∧ ∀ d ∈ A, Sub d c → d ≠ c → ¬ In d v := by
  simp only [cell, polygon, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨h, _⟩
  omega

/-- `c` is the base side of the polygon `X`: its first and last vertices. -/
def IsBase (c : Chord) (X : Finset ℕ) : Prop := c.1 ∈ X ∧ c.2 ∈ X ∧ ∀ v ∈ X, c.1 ≤ v ∧ v ≤ c.2

theorem IsBase.unique {c c' : Chord} {X : Finset ℕ} (h : IsBase c X) (h' : IsBase c' X) : c = c' :=
  Prod.ext (le_antisymm (h.2.2 _ h'.1).1 (h'.2.2 _ h.1).1) (le_antisymm (h'.2.2 _ h.2.1).2 (h.2.2 _ h'.2.1).2)

theorem isBase_cell {n : ℕ} {A : Finset Chord} {c : Chord} (hw : c.1 + 2 ≤ c.2 ∧ c.2 ≤ n + 1) :
    IsBase c (cell (polygon n) A c) := by
  refine ⟨(mem_cell hw.2).2 ⟨⟨le_rfl, by omega⟩, fun d _ h _ hv => ?_⟩, (mem_cell hw.2).2 ⟨⟨by omega, le_rfl⟩, fun d _ h _ hv => ?_⟩,
    fun v hv => ((mem_cell hw.2).1 hv).1⟩
  · unfold Sub at h; unfold In at hv; omega
  · unfold Sub at h; unfold In at hv; omega

/-- A vertex directly under a chord is in the cell under any chord above it with nothing between. -/
theorem mem_cell_of_direct {n : ℕ} {A : Finset Chord} {c e : Chord} (hc : c.2 ≤ n + 1) {w : ℕ} (hw : In e w)
    (hd : ∀ d ∈ A, In d w → Sub e d) (hec : Sub e c) (hb : ∀ d ∈ A, Sub d c → d ≠ c → ¬ Sub e d) :
    w ∈ cell (polygon n) A c := by
  refine (mem_cell hc).2 ⟨?_, fun d hdA h1 h2 h3 => hb d hdA h1 h2 (hd d hdA h3)⟩
  have h1 := hw.of_sub hec
  exact ⟨h1.1.le, h1.2.le⟩

/-! ## 5. Matryoshkas -/

/-- `d` is a diagonal of the polygon `X` with base `c`: it joins two vertices of `X`, is not the base, and has a vertex of `X` strictly under it. -/
def IsDiagonal (c : Chord) (X : Finset ℕ) (d : Chord) : Prop := d.1 ∈ X ∧ d.2 ∈ X ∧ d ≠ c ∧ ∃ v ∈ X, In d v

/-- `S` is the set of polygons of a subdivision of `X` along non-crossing diagonals. -/
def Subdivides (S : Finset (Finset ℕ)) (X : Finset ℕ) : Prop :=
  ∃ (c : Chord) (A : Finset Chord), IsBase c X ∧ NonCrossing A ∧ (∀ d ∈ A, IsDiagonal c X d) ∧ S = (insert c A).image (cell X A)

/-- The maximal polygons of `M` strictly inside `X`. -/
def children (M : Finset (Finset ℕ)) (X : Finset ℕ) : Finset (Finset ℕ) :=
  M.filter fun Y => Y ⊂ X ∧ ∀ Z ∈ M, Z ⊂ X → Y ⊆ Z → Z = Y

/-- **A Matryoshka of the `(n + 2)`-gon** (arXiv:2603.03425, §2.1): a set of sub-polygons, the whole polygon among them, such that for every
polygon `X` of `M` that is not minimal the maximal polygons of `M` strictly inside `X` subdivide `X`. -/
structure IsMatryoshka (n : ℕ) (M : Finset (Finset ℕ)) : Prop where
  full : polygon n ∈ M
  sub : ∀ X ∈ M, X ⊆ polygon n ∧ 3 ≤ X.card
  nest : ∀ X ∈ M, (∃ Y ∈ M, Y ⊂ X) → Subdivides (children M X) X

theorem mem_children {M : Finset (Finset ℕ)} {X Y : Finset ℕ} :
    Y ∈ children M X ↔ Y ∈ M ∧ Y ⊂ X ∧ ∀ Z ∈ M, Z ⊂ X → Y ⊆ Z → Z = Y := by simp [children]

/-- Below a polygon of `M` strictly inside `X` … every such polygon is inside a child. -/
theorem exists_child {M : Finset (Finset ℕ)} {X Y : Finset ℕ} (hY : Y ∈ M) (h : Y ⊂ X) : ∃ Z ∈ children M X, Y ⊆ Z := by
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image (M.filter fun Z => Z ⊂ X ∧ Y ⊆ Z) card ⟨Y, mem_filter.2 ⟨hY, h, subset_rfl⟩⟩
  obtain ⟨hZM, hZX, hYZ⟩ := mem_filter.1 hZ
  refine ⟨Z, mem_children.2 ⟨hZM, hZX, fun W hW hWX hZW => ?_⟩, hYZ⟩
  exact (eq_of_subset_of_card_le hZW (hmax W (mem_filter.2 ⟨hW, hWX, hYZ.trans hZW⟩))).symm

/-- A family that dominates everything strictly inside `X` and has no inclusions is the set of children. -/
theorem children_eq {M S : Finset (Finset ℕ)} {X : Finset ℕ} (h1 : S ⊆ M) (h2 : ∀ Y ∈ S, Y ⊂ X) (h3 : ∀ Z ∈ M, Z ⊂ X → ∃ Y ∈ S, Z ⊆ Y)
    (h4 : ∀ Y ∈ S, ∀ Y' ∈ S, Y ⊆ Y' → Y = Y') : children M X = S := by
  ext Y
  rw [mem_children]
  constructor
  · rintro ⟨hY, hYX, hmax⟩
    obtain ⟨Y', hY', hYY'⟩ := h3 Y hY hYX
    rw [← hmax Y' (h1 hY') (h2 Y' hY') hYY']
    exact hY'
  · intro hY
    refine ⟨h1 hY, h2 Y hY, fun Z hZ hZX hYZ => ?_⟩
    obtain ⟨Y', hY', hZY'⟩ := h3 Z hZ hZX
    have h5 := h4 Y hY Y' hY' (hYZ.trans hZY')
    exact subset_antisymm (hZY'.trans (h5 ▸ subset_rfl)) hYZ

/-! ## 6. The Matryoshka of a weight -/

/-- The chords of `N` of weight at least `m`. -/
def level (N : Finset Chord) (y : Chord → ℕ) (m : ℕ) : Finset Chord := N.filter fun c => m ≤ y c

/-- **The Matryoshka of a weight**: all the polygons of all the subdivisions by the chords of weight at least `m`. -/
def nest (n : ℕ) (N : Finset Chord) (y : Chord → ℕ) : Finset (Finset ℕ) :=
  (range (N.sup y + 2)).biUnion fun m => cells n (level N y m)

theorem level_subset (N : Finset Chord) (y : Chord → ℕ) (m : ℕ) : level N y m ⊆ N := filter_subset _ _

theorem mem_level {N : Finset Chord} {y : Chord → ℕ} {m : ℕ} {c : Chord} : c ∈ level N y m ↔ c ∈ N ∧ m ≤ y c := mem_filter

theorem level_mono (N : Finset Chord) (y : Chord → ℕ) {m m' : ℕ} (h : m ≤ m') : level N y m' ⊆ level N y m := fun _ hc =>
  mem_level.2 ⟨(mem_level.1 hc).1, h.trans (mem_level.1 hc).2⟩

theorem level_eq_empty {N : Finset Chord} {y : Chord → ℕ} {m : ℕ} (h : N.sup y < m) : level N y m = ∅ := by
  rw [level, filter_eq_empty_iff]
  intro c hc h'
  exact absurd (h'.trans (le_sup (f := y) hc)) (not_le.2 h)

theorem mem_nest {n : ℕ} {N : Finset Chord} {y : Chord → ℕ} {X : Finset ℕ} :
    X ∈ nest n N y ↔ ∃ m, X ∈ cells n (level N y m) := by
  simp only [nest, mem_biUnion, mem_range]
  constructor
  · rintro ⟨m, _, h⟩; exact ⟨m, h⟩
  · rintro ⟨m, h⟩
    by_cases hm : m < N.sup y + 2
    · exact ⟨m, hm, h⟩
    · refine ⟨N.sup y + 1, by omega, ?_⟩
      rw [level_eq_empty (Nat.lt_succ_self _)]
      rwa [level_eq_empty (by omega)] at h

theorem mem_cells {n : ℕ} {A : Finset Chord} {X : Finset ℕ} :
    X ∈ cells n A ↔ ∃ c ∈ insert (base n) A, cell (polygon n) A c = X := by simp only [cells, mem_image]

/-- The chords of `A` are in `N`, and whenever a chord of `A` separates two vertices `A` has all the heaviest chords of `N` that do. -/
def Fam (n : ℕ) (N : Finset Chord) (y : Chord → ℕ) (A : Finset Chord) : Prop :=
  A ⊆ N ∧ ∀ u v, (1 ≤ u ∧ u ≤ n) → (1 ≤ v ∧ v ≤ n) → ∀ C ∈ A, Sep C u v → ∀ D ∈ N, Sep D u v →
    (∀ E ∈ N, Sep E u v → y E ≤ y D) → D ∈ A

theorem fam_level (n : ℕ) (N : Finset Chord) (y : Chord → ℕ) (m : ℕ) : Fam n N y (level N y m) :=
  ⟨level_subset _ _ _, fun _ _ _ _ C hC hs _ hD _ hmax =>
    mem_level.2 ⟨hD, (mem_level.1 hC).2.trans (hmax C (mem_level.1 hC).1 hs)⟩⟩

section Nest

variable {n : ℕ} {N : Finset Chord} {y : Chord → ℕ}

/-- **The polygons of a subdivision of the family are in the Matryoshka.** -/
theorem cells_mem_nest (hn : 1 ≤ n) (hN : N ⊆ diagonals n) (hnc : NonCrossing N) {A : Finset Chord} (hA : Fam n N y A) :
    cells n A ⊆ nest n N y := by
  intro X hX
  obtain ⟨c, hc, rfl⟩ := mem_cells.1 hX
  have hAd := hA.1.trans hN
  have hAnc := hnc.mono hA.1
  have hAnc' := nonCrossing_insert_base hAd hAnc
  have hcw := wide_of_mem hAd hn hc
  let S := (insert c A).filter fun d => d ≠ base n ∧ (d = c ∨ (Sub d c ∧ d ≠ c ∧ ∀ e ∈ A, Sub e c → e ≠ c → Sub d e → e = d))
  have hS : ∀ d, d ∈ S ↔ (d = c ∨ d ∈ A) ∧ d ≠ base n ∧
      (d = c ∨ (Sub d c ∧ d ≠ c ∧ ∀ e ∈ A, Sub e c → e ≠ c → Sub d e → e = d)) := by
    intro d; simp only [S, mem_filter, mem_insert]
  have hSA : ∀ d ∈ S, d ∈ A := by
    intro d hd
    obtain ⟨h1, h2, _⟩ := (hS d).1 hd
    rcases h1 with rfl | h1
    · exact (mem_insert.1 hc).resolve_left h2
    · exact h1
  have hmax : ∀ d ∈ A, Sub d c → d ≠ c → ∃ d' ∈ S, Sub d d' ∧ d' ≠ c ∧ Sub d' c := by
    intro d hd h1 h2
    obtain ⟨d', hd', hm⟩ := exists_max_image (A.filter fun e => (Sub e c ∧ e ≠ c) ∧ Sub d e) (fun e => e.2 - e.1)
      ⟨d, mem_filter.2 ⟨hd, ⟨h1, h2⟩, Sub.refl d⟩⟩
    obtain ⟨hd'A, ⟨h3, h4⟩, h5⟩ := mem_filter.1 hd'
    have hd'w := mem_diagonals.1 (hAd hd'A)
    refine ⟨d', (hS d').2 ⟨Or.inr hd'A, hd'w.2.2, Or.inr ⟨h3, h4, fun e he h6 h7 h8 => ?_⟩⟩, h5, h4, h3⟩
    have h9 := hm e (mem_filter.2 ⟨he, ⟨h6, h7⟩, h5.trans h8⟩)
    unfold Sub at h8
    exact Prod.ext (by omega) (by omega)
  rw [mem_nest]
  rcases S.eq_empty_or_nonempty with hSe | hSn
  · refine ⟨N.sup y + 1, mem_cells.2 ⟨c, ?_, ?_⟩⟩
    · rw [level_eq_empty (Nat.lt_succ_self _)]
      by_contra h
      have hcb : c ≠ base n := fun h' => h (mem_insert.2 (Or.inl h'))
      have : c ∈ S := (hS c).2 ⟨Or.inl rfl, hcb, Or.inl rfl⟩
      rw [hSe] at this
      exact absurd this (notMem_empty _)
    · rw [level_eq_empty (Nat.lt_succ_self _)]
      ext v
      rw [mem_cell hcw.2, mem_cell hcw.2]
      refine and_congr_right fun _ => ⟨fun _ d hd h1 h2 _ => ?_, fun _ d hd => absurd hd (notMem_empty _)⟩
      obtain ⟨d', hd', _⟩ := hmax d hd h1 h2
      rw [hSe] at hd'
      exact absurd hd' (notMem_empty _)
  · obtain ⟨E, hE, hmin⟩ := exists_min_image S y hSn
    have hEA := hSA E hE
    refine ⟨y E, mem_cells.2 ⟨c, ?_, ?_⟩⟩
    · rcases mem_insert.1 hc with h | h
      · exact mem_insert.2 (Or.inl h)
      · have hcS : c ∈ S := (hS c).2 ⟨Or.inl rfl, (mem_diagonals.1 (hAd h)).2.2, Or.inl rfl⟩
        exact mem_insert_of_mem (mem_level.2 ⟨hA.1 h, hmin c hcS⟩)
    · ext v
      rw [mem_cell hcw.2, mem_cell hcw.2]
      refine and_congr_right fun _ => ⟨fun h d hd h1 h2 h3 => ?_, fun h e he h1 h2 h3 => ?_⟩
      · obtain ⟨d', hd', h4, h5, h6⟩ := hmax d hd h1 h2
        exact h d' (mem_level.2 ⟨hA.1 (hSA d' hd'), hmin d' hd'⟩) h6 h5 (h3.of_sub h4)
      · have heN := (mem_level.1 he).1
        have hye := (mem_level.1 he).2
        have heA : e ∉ A := fun heA => h e heA h1 h2 h3
        have hEe : E ≠ e := fun h' => heA (h' ▸ hEA)
        obtain ⟨u, v', hu, hv', hs1, hs2, hbet⟩ := exists_path hN hnc (hA.1 hEA) heN hEe
        obtain ⟨D, hD, hDmax⟩ := exists_max_image (N.filter fun D => Sep D u v') y ⟨E, mem_filter.2 ⟨hA.1 hEA, hs1⟩⟩
        obtain ⟨hDN, hDs⟩ := mem_filter.1 hD
        have hDmax' : ∀ F ∈ N, Sep F u v' → y F ≤ y D := fun F hF hFs => hDmax F (mem_filter.2 ⟨hF, hFs⟩)
        have hDA : D ∈ A := hA.2 u v' hu hv' E hEA hs1 D hDN hDs hDmax'
        by_cases hDE : D = E
        · have h7 : y e = y E := le_antisymm (hDE ▸ hDmax' e heN hs2) hye
          exact heA (hA.2 u v' hu hv' E hEA hs1 e heN hs2 fun F hF hFs => by rw [h7, ← hDE]; exact hDmax' F hF hFs)
        · rcases hbet D hDN hDs with h4 | h4 | h4
          · exact hDE h4
          · exact heA (h4 ▸ hDA)
          · have hew := mem_diagonals.1 (hN heN)
            have hEw := mem_diagonals.1 (hN (hA.1 hEA))
            have hElab : In E (E.1 + 1) := ⟨Nat.lt_succ_self _, by omega⟩
            have hEc : Sub E c := by
              rcases ((hS E).1 hE).2.2 with h5 | h5
              · rw [h5]; exact Sub.refl c
              · exact h5.1
            have hDc := hAnc' D (mem_insert_of_mem hDA) c hc
            have hcD := hAnc' c hc D (mem_insert_of_mem hDA)
            rcases h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
            · rcases sub_or_sub hDc hcD (hElab.of_sub h5) (hElab.of_sub hEc) with h7 | h7
              · by_cases h8 : D = c
                · exact h6 (h8 ▸ h1)
                · rcases ((hS E).1 hE).2.2 with h9 | h9
                  · exact h8 (Sub.antisymm h7 (h9 ▸ h5))
                  · exact hDE (h9.2.2 D hDA h7 h8 h5)
              · exact h6 (h1.trans h7)
            · rcases sub_or_sub hDc hcD (h3.of_sub h5) (h3.of_sub h1) with h7 | h7
              · by_cases h8 : D = c
                · exact h6 (h8 ▸ hEc)
                · exact h D hDA h7 h8 (h3.of_sub h5)
              · exact h6 (hEc.trans h7)

/-- **The family is recognised by its polygons**: a subdivision all of whose polygons are in the Matryoshka of a weight is in its family. -/
theorem fam_of_cells (hn : 1 ≤ n) (hN : N ⊆ diagonals n) (hnc : NonCrossing N) {A : Finset Chord} (hAd : A ⊆ diagonals n)
    (hAnc : NonCrossing A) (h : cells n A ⊆ nest n N y) : Fam n N y A := by
  have hAnc' := nonCrossing_insert_base hAd hAnc
  have hNnc' := nonCrossing_insert_base hN hnc
  have step : ∀ c ∈ insert (base n) A, ∃ m, c ∈ insert (base n) (level N y m) ∧
      cell (polygon n) A c = cell (polygon n) (level N y m) c := by
    intro c hc
    obtain ⟨m, hm⟩ := mem_nest.1 (h (mem_cells.2 ⟨c, hc, rfl⟩))
    obtain ⟨c', hc', he⟩ := mem_cells.1 hm
    have h1 : IsBase c (cell (polygon n) A c) := isBase_cell (wide_of_mem hAd hn hc)
    have h2 : IsBase c' (cell (polygon n) (level N y m) c') :=
      isBase_cell (wide_of_mem ((level_subset _ _ _).trans hN) hn hc')
    rw [he] at h2
    obtain rfl := h1.unique h2
    exact ⟨m, hc', he.symm⟩
  have hAN : A ⊆ N := by
    intro c hc
    obtain ⟨m, hm, _⟩ := step c (mem_insert_of_mem hc)
    exact (mem_level.1 ((mem_insert.1 hm).resolve_left (mem_diagonals.1 (hAd hc)).2.2)).1
  refine ⟨hAN, fun u v hu hv C hC hCs D hD hDs hmax => ?_⟩
  by_contra hDA
  have hDd := mem_diagonals.1 (hN hD)
  obtain ⟨c, hc, hmin⟩ := exists_min_image ((insert (base n) A).filter fun c => Sub D c) (fun c => c.2 - c.1)
    ⟨base n, mem_filter.2 ⟨mem_insert_self _ _, sub_base hDd.1⟩⟩
  obtain ⟨hcA, hDc⟩ := mem_filter.1 hc
  have hcw := wide_of_mem hAd hn hcA
  have hDne : D ≠ c := by
    rintro rfl
    exact hDA ((mem_insert.1 hcA).resolve_left hDd.2.2)
  obtain ⟨m, hcm, hcell⟩ := step c hcA
  obtain ⟨w, hw, hw'⟩ := exists_direct hAnc (e := D) hDd.2.1
  have hwc : w ∈ cell (polygon n) A c := mem_cell_of_direct hcw.2 hw hw' hDc fun d hd h1 h2 h3 => by
    have h4 := hmin d (mem_filter.2 ⟨mem_insert_of_mem hd, h3⟩)
    have h5 := mem_diagonals.1 (hAd hd)
    unfold Sub at h1
    exact h2 (Prod.ext (by omega) (by omega))
  have hwm := (mem_cell hcw.2).1 (hcell ▸ hwc)
  have hDm : D ∉ level N y m := fun h' => hwm.2 D h' hDc hDne hw
  have hyD : y D < m := by
    by_contra h'
    exact hDm (mem_level.2 ⟨hD, not_lt.1 h'⟩)
  have hno : ∀ E ∈ level N y m, ¬ Sep E u v := fun E hE hEs =>
    absurd ((mem_level.1 hE).2.trans (hmax E (mem_level.1 hE).1 hEs)) (not_le.2 hyD)
  have key : ∀ u v, (1 ≤ u ∧ u ≤ n) → (1 ≤ v ∧ v ≤ n) → In D u → ¬ In D v → Sep C u v → (∀ E ∈ level N y m, ¬ Sep E u v) → False := by
    intro u v hu hv hDu hDv hCs hno
    have hcu := hDu.of_sub hDc
    have hcv : In c v := by
      rcases mem_insert.1 hcm with h1 | h1
      · rw [h1]; exact ⟨by simp only [base]; omega, by simp only [base]; omega⟩
      · exact (not_not.1 (hno c h1)).1 hcu
    have hcover : ∀ z z', In c z → In c z' → In C z → ¬ In C z' → (∀ d, In d z → ¬ Sep d u v → In d u ∧ In d v) → False := by
      intro z z' hz hz' hCz hCz' hz2
      have hCc : Sub C c := by
        rcases sub_or_sub (hAnc' C (mem_insert_of_mem hC) c hcA) (hAnc' c hcA C (mem_insert_of_mem hC)) hCz hz with h1 | h1
        · exact h1
        · exact absurd (hz'.of_sub h1) hCz'
      have hCne : C ≠ c := fun h1 => hCz' (h1 ▸ hz')
      have hzn : z ∉ cell (polygon n) A c := fun h1 => ((mem_cell hcw.2).1 h1).2 C hC hCc hCne hCz
      rw [hcell, mem_cell hcw.2] at hzn
      have hzr : c.1 ≤ z ∧ z ≤ c.2 := ⟨hz.1.le, hz.2.le⟩
      push Not at hzn
      obtain ⟨d, hd, h1, h2, h3⟩ := hzn hzr
      obtain ⟨h4, h5⟩ := hz2 d h3 (hno d hd)
      rcases sub_or_sub (hnc d (mem_level.1 hd).1 D hD) (hnc D hD d (mem_level.1 hd).1) h4 hDu with h6 | h6
      · exact hDv (h5.of_sub h6)
      · exact hwm.2 d hd h1 h2 (hw.of_sub h6)
    by_cases hCu : In C u
    · have hCv : ¬ In C v := fun h1 => hCs ⟨fun _ => h1, fun _ => hCu⟩
      exact hcover u v hcu hcv hCu hCv fun d h1 h2 => ⟨h1, (not_not.1 h2).1 h1⟩
    · have hCv : In C v := by
        by_contra h1
        exact hCs ⟨fun h2 => absurd h2 hCu, fun h2 => absurd h2 h1⟩
      exact hcover v u hcv hcu hCv hCu fun d h1 h2 => ⟨(not_not.1 h2).2 h1, h1⟩
  by_cases hDu : In D u
  · exact key u v hu hv hDu (fun h1 => hDs ⟨fun _ => h1, fun _ => hDu⟩) hCs hno
  · have hDv : In D v := by
      by_contra h1
      exact hDs ⟨fun h2 => absurd h2 hDu, fun h2 => absurd h2 h1⟩
    exact key v u hv hu hDv hDu hCs.symm fun E hE hEs => hno E hE hEs.symm

/-! ## 7. It is a Matryoshka -/

/-- The chords of `N` that cut the cell under `c` of the level `m`. -/
def cut (N : Finset Chord) (y : Chord → ℕ) (m : ℕ) (c : Chord) : Finset Chord :=
  N.filter fun e => Sub e c ∧ e ≠ c ∧ ∀ d ∈ level N y m, Sub d c → d ≠ c → ¬ Sub e d

theorem mem_cut {m : ℕ} {c e : Chord} : e ∈ cut N y m c ↔
    e ∈ N ∧ Sub e c ∧ e ≠ c ∧ ∀ d ∈ level N y m, Sub d c → d ≠ c → ¬ Sub e d := by simp [cut]

theorem cut_lt {m : ℕ} {c e : Chord} (h : e ∈ cut N y m c) : y e < m := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_cut.1 h
  by_contra h'
  exact h4 e (mem_level.2 ⟨h1, not_lt.1 h'⟩) h2 h3 (Sub.refl e)

theorem insert_level_subset (n : ℕ) (N : Finset Chord) (y : Chord → ℕ) (m : ℕ) :
    insert (base n) (level N y m) ⊆ insert (base n) N := insert_subset_insert _ (level_subset _ _ _)

/-- A polygon of the Matryoshka strictly inside the cell comes from a level at which the cell is cut. -/
theorem exists_cut_of_ssubset (hn : 1 ≤ n) (hN : N ⊆ diagonals n) (hnc : NonCrossing N) {m j : ℕ} {c e : Chord}
    (hc : c ∈ insert (base n) (level N y m)) (he : e ∈ insert (base n) (level N y j))
    (h : cell (polygon n) (level N y j) e ⊂ cell (polygon n) (level N y m) c) :
    Sub e c ∧ ∃ f ∈ cut N y m c, j ≤ y f := by
  have hcw := wide_of_mem ((level_subset _ _ _).trans hN) hn hc
  have hew := wide_of_mem ((level_subset _ _ _).trans hN) hn he
  have hXb := isBase_cell (n := n) (A := level N y m) hcw
  have hZb := isBase_cell (n := n) (A := level N y j) hew
  have hec : Sub e c := ⟨(hXb.2.2 _ (h.subset hZb.1)).1, (hXb.2.2 _ (h.subset hZb.2.1)).2⟩
  refine ⟨hec, ?_⟩
  by_cases h1 : e = c
  · subst h1
    obtain ⟨v, hvX, hvZ⟩ := exists_of_ssubset h
    have hv := (mem_cell hcw.2).1 hvX
    rw [mem_cell hcw.2] at hvZ
    push Not at hvZ
    obtain ⟨d, hd, h2, h3, h4⟩ := hvZ hv.1
    exact ⟨d, mem_cut.2 ⟨(mem_level.1 hd).1, h2, h3, fun d' hd' h5 h6 h7 => hv.2 d' hd' h5 h6 (h4.of_sub h7)⟩, (mem_level.1 hd).2⟩
  · have heb : e ≠ base n := by
      rintro rfl
      exact h1 (Sub.antisymm hec (sub_base hcw.2))
    have hel := (mem_insert.1 he).resolve_left heb
    obtain ⟨w, hw, hw'⟩ := exists_direct (hnc.mono (level_subset N y j)) hew.1
    have hwZ : w ∈ cell (polygon n) (level N y j) e :=
      mem_cell_of_direct hew.2 hw hw' (Sub.refl e) fun d _ h2 h3 h4 => h3 (Sub.antisymm h2 h4)
    have hwX := (mem_cell hcw.2).1 (h.subset hwZ)
    exact ⟨e, mem_cut.2 ⟨(mem_level.1 hel).1, hec, h1, fun d hd h2 h3 h4 => hwX.2 d hd h2 h3 (hw.of_sub h4)⟩, (mem_level.1 hel).2⟩

/-- A chord that cuts the cell gives a polygon of the Matryoshka strictly inside it. -/
theorem exists_ssubset_of_cut (hn : 1 ≤ n) (hN : N ⊆ diagonals n) (hnc : NonCrossing N) {m : ℕ} {c f : Chord}
    (hc : c ∈ insert (base n) (level N y m)) (hf : f ∈ cut N y m c) :
    ∃ Z ∈ nest n N y, Z ⊂ cell (polygon n) (level N y m) c := by
  have hcw := wide_of_mem ((level_subset _ _ _).trans hN) hn hc
  have hfm := cut_lt hf
  obtain ⟨hfN, hfc, hfne, hfd⟩ := mem_cut.1 hf
  have hfl : f ∈ level N y (y f) := mem_level.2 ⟨hfN, le_rfl⟩
  have hfw := wide_of_mem ((level_subset N y (y f)).trans hN) hn (mem_insert_of_mem hfl)
  refine ⟨cell (polygon n) (level N y (y f)) f, mem_nest.2 ⟨_, mem_cells.2 ⟨f, mem_insert_of_mem hfl, rfl⟩⟩, ?_⟩
  rw [ssubset_iff_subset_ne]
  constructor
  · intro v hv
    have hv' := (mem_cell hfw.2).1 hv
    refine (mem_cell hcw.2).2 ⟨⟨hfc.1.trans hv'.1.1, hv'.1.2.trans hfc.2⟩, fun d hd h1 h2 h3 => ?_⟩
    have hdN := (mem_level.1 hd).1
    rcases sub_or_sub' (hnc d hdN f hfN) (hnc f hfN d hdN) h3 hv'.1 with h4 | h4
    · exact hfd d hd h1 h2 h4
    · refine hv'.2 d (level_mono N y hfm.le hd) h4.1 ?_ h3
      rintro rfl
      exact hfd d hd h1 h2 (Sub.refl d)
  · intro h
    have h1 := isBase_cell (n := n) (A := level N y (y f)) hfw
    rw [h] at h1
    exact hfne (h1.unique (isBase_cell hcw))

/-- **The Matryoshka of a weight is a Matryoshka.** -/
theorem isMatryoshka_nest (hn : 1 ≤ n) (hN : N ⊆ diagonals n) (hnc : NonCrossing N) : IsMatryoshka n (nest n N y) := by
  have hnc' := nonCrossing_insert_base hN hnc
  refine ⟨?_, ?_, ?_⟩
  · refine mem_nest.2 ⟨N.sup y + 1, mem_cells.2 ⟨base n, mem_insert_self _ _, ?_⟩⟩
    rw [level_eq_empty (Nat.lt_succ_self _)]
    ext v
    rw [mem_cell (by simp [base])]
    simp only [base, polygon, mem_range]
    constructor
    · rintro ⟨h, _⟩; omega
    · intro h; exact ⟨by omega, fun d hd => absurd hd (notMem_empty _)⟩
  · intro X hX
    obtain ⟨m, hm⟩ := mem_nest.1 hX
    obtain ⟨c, hc, rfl⟩ := mem_cells.1 hm
    have hcw := wide_of_mem ((level_subset _ _ _).trans hN) hn hc
    refine ⟨filter_subset _ _, ?_⟩
    obtain ⟨w, hw, hw'⟩ := exists_direct (hnc.mono (level_subset N y m)) hcw.1
    have hwX : w ∈ cell (polygon n) (level N y m) c :=
      mem_cell_of_direct hcw.2 hw hw' (Sub.refl c) fun d _ h2 h3 h4 => h3 (Sub.antisymm h2 h4)
    have hb := isBase_cell (n := n) (A := level N y m) hcw
    have h1 : ({c.1, w, c.2} : Finset ℕ) ⊆ cell (polygon n) (level N y m) c := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hb.1
      · exact hwX
      · exact hb.2.1
    have h2 : ({c.1, w, c.2} : Finset ℕ).card = 3 :=
      card_eq_three.2 ⟨_, _, _, ne_of_lt hw.1, ne_of_lt (hw.1.trans hw.2), ne_of_lt hw.2, rfl⟩
    exact h2 ▸ card_le_card h1
  · intro X hX hY
    obtain ⟨m, hm⟩ := mem_nest.1 hX
    obtain ⟨c, hc, rfl⟩ := mem_cells.1 hm
    obtain ⟨Y, hYn, hYX⟩ := hY
    obtain ⟨j, hj⟩ := mem_nest.1 hYn
    obtain ⟨e, he, rfl⟩ := mem_cells.1 hj
    have hcN := insert_level_subset n N y m hc
    have hcw := wide_of_mem hN hn hcN
    obtain ⟨-, f, hf, -⟩ := exists_cut_of_ssubset hn hN hnc hc he hYX
    obtain ⟨g, hg, hgmax⟩ := exists_max_image (cut N y m c) y ⟨f, hf⟩
    let k := y g
    let A := (cut N y m c).filter fun e => y e = k
    have hA : ∀ e, e ∈ A ↔ e ∈ cut N y m c ∧ y e = k := fun e => by simp [A]
    have hkm : k < m := cut_lt hg
    have hgA : g ∈ A := (hA g).2 ⟨hg, rfl⟩
    have hAN : A ⊆ N := fun e he => (mem_cut.1 ((hA e).1 he).1).1
    have hAk : A ⊆ level N y k := fun e he => mem_level.2 ⟨hAN he, ((hA e).1 he).2.ge⟩
    have hAc : ∀ e ∈ insert c A, Sub e c := by
      intro e he
      rcases mem_insert.1 he with rfl | he
      · exact Sub.refl _
      · exact (mem_cut.1 ((hA e).1 he).1).2.1
    have hck : c ∈ insert (base n) (level N y k) := insert_subset_insert _ (level_mono N y hkm.le) hc
    have hek : ∀ e ∈ insert c A, e ∈ insert (base n) (level N y k) := by
      intro e he
      rcases mem_insert.1 he with rfl | he
      · exact hck
      · exact mem_insert_of_mem (hAk he)
    have hew : ∀ e ∈ insert c A, e.1 + 2 ≤ e.2 ∧ e.2 ≤ n + 1 := fun e he =>
      wide_of_mem hN hn (insert_level_subset n N y k (hek e he))
    have hcell : ∀ e ∈ insert c A, cell (cell (polygon n) (level N y m) c) A e = cell (polygon n) (level N y k) e := by
      intro e he
      have hec := hAc e he
      ext v
      rw [cell, mem_filter, mem_cell hcw.2, mem_cell (hew e he).2]
      constructor
      · rintro ⟨⟨_, h1⟩, h2, h3⟩
        refine ⟨h2, fun d hd h4 h5 h6 => ?_⟩
        have h7 : d ≠ c := by
          rintro rfl
          exact h5 (Sub.antisymm h4 hec)
        by_cases h8 : d ∈ cut N y m c
        · exact h3 d ((hA d).2 ⟨h8, le_antisymm (hgmax d h8) (mem_level.1 hd).2⟩) h4 h5 h6
        · rw [mem_cut] at h8
          push Not at h8
          obtain ⟨d', hd', h9, h10, h11⟩ := h8 (mem_level.1 hd).1 (h4.trans hec) h7
          exact h1 d' hd' h9 h10 (h6.of_sub h11)
      · rintro ⟨h1, h2⟩
        refine ⟨⟨⟨hec.1.trans h1.1, h1.2.trans hec.2⟩, fun d hd h3 h4 h5 => ?_⟩, h1, fun d hd => h2 d (hAk hd)⟩
        have hdN := (mem_level.1 hd).1
        have heN := insert_level_subset n N y k (hek e he)
        rcases sub_or_sub' (hnc' d (mem_insert_of_mem hdN) e heN) (hnc' e heN d (mem_insert_of_mem hdN)) h5 h1 with h6 | h6
        · rcases mem_insert.1 he with rfl | he
          · exact h4 (Sub.antisymm h3 h6)
          · exact (mem_cut.1 ((hA e).1 he).1).2.2.2 d hd h3 h4 h6
        · refine h2 d (level_mono N y hkm.le hd) h6.1 ?_ h5
          rintro rfl
          rcases mem_insert.1 he with h7 | h7
          · exact h4 h7
          · exact (mem_cut.1 ((hA d).1 h7).1).2.2.2 d hd h3 h4 (Sub.refl d)
    have hdir : ∀ e ∈ A, ∃ w ∈ cell (polygon n) (level N y m) c, In e w := by
      intro e he
      obtain ⟨_, h1, _, h2⟩ := mem_cut.1 ((hA e).1 he).1
      obtain ⟨w, hw, hw'⟩ := exists_direct (hnc.mono (level_subset N y m)) (hew e (mem_insert_of_mem he)).1
      exact ⟨w, mem_cell_of_direct hcw.2 hw hw' h1 h2, hw⟩
    have hXb := isBase_cell (n := n) (A := level N y m) hcw
    refine ⟨c, A, hXb, hnc.mono hAN, fun d hd => ?_, ?_⟩
    · obtain ⟨hdN, h1, h2, h3⟩ := mem_cut.1 ((hA d).1 hd).1
      have hend : ∀ v, d.1 ≤ v ∧ v ≤ d.2 → ¬ In d v → v ∈ cell (polygon n) (level N y m) c := by
        intro v hv hv'
        refine (mem_cell hcw.2).2 ⟨⟨h1.1.trans hv.1, hv.2.trans h1.2⟩, fun d' hd' h4 h5 h6 => ?_⟩
        have hd'N := (mem_level.1 hd').1
        rcases sub_or_sub' (hnc d' hd'N d hdN) (hnc d hdN d' hd'N) h6 hv with h7 | h7
        · exact h3 d' hd' h4 h5 h7
        · exact hv' h7.2
      have hdw := (hew d (mem_insert_of_mem hd)).1
      obtain ⟨w, hw, hw'⟩ := hdir d hd
      exact ⟨hend _ ⟨le_rfl, by omega⟩ fun h => absurd h.1 (lt_irrefl _), hend _ ⟨by omega, le_rfl⟩ fun h => absurd h.2 (lt_irrefl _),
        h2, w, hw, hw'⟩
    · refine children_eq ?_ ?_ ?_ ?_
      · intro Z hZ
        obtain ⟨e, he, rfl⟩ := mem_image.1 hZ
        rw [hcell e he]
        exact mem_nest.2 ⟨k, mem_cells.2 ⟨e, hek e he, rfl⟩⟩
      · intro Z hZ
        obtain ⟨e, he, rfl⟩ := mem_image.1 hZ
        refine _root_.ssubset_iff_subset_ne.2 ⟨filter_subset _ _, fun h => ?_⟩
        by_cases h1 : e = c
        · subst h1
          obtain ⟨w, hw, hw'⟩ := hdir g hgA
          rw [← h] at hw
          exact (mem_filter.1 hw).2.2 g hgA (hAc g (mem_insert_of_mem hgA)) (mem_cut.1 hg).2.2.1 hw'
        · have h2 := isBase_cell (n := n) (A := level N y k) (hew e he)
          rw [← hcell e he, h] at h2
          exact h1 (h2.unique hXb)
      · intro Z hZ hZX
        obtain ⟨j', hj'⟩ := mem_nest.1 hZ
        obtain ⟨e', he', rfl⟩ := mem_cells.1 hj'
        obtain ⟨hec', f', hf', hjf⟩ := exists_cut_of_ssubset hn hN hnc hc he' hZX
        have hkj : level N y k ⊆ level N y j' := level_mono N y (hjf.trans (hgmax f' hf'))
        have he'w := wide_of_mem hN hn (insert_level_subset n N y j' he')
        obtain ⟨f0, hf0, hmin⟩ := exists_min_image ((insert c A).filter fun f => Sub e' f) (fun f => f.2 - f.1)
          ⟨c, mem_filter.2 ⟨mem_insert_self _ _, hec'⟩⟩
        obtain ⟨hf0A, hef0⟩ := mem_filter.1 hf0
        refine ⟨_, mem_image_of_mem _ hf0A, fun v hv => ?_⟩
        have hv' := (mem_cell he'w.2).1 hv
        refine mem_filter.2 ⟨hZX.subset hv, ⟨hef0.1.trans hv'.1.1, hv'.1.2.trans hef0.2⟩, fun d hd h1 h2 h3 => ?_⟩
        have hdj := hkj (hAk hd)
        have hdN := (mem_level.1 hdj).1
        have he'N := insert_level_subset n N y j' he'
        have h4 : Sub e' d := by
          rcases sub_or_sub' (hnc' d (mem_insert_of_mem hdN) e' he'N) (hnc' e' he'N d (mem_insert_of_mem hdN)) h3 hv'.1 with h4 | h4
          · exact h4
          · by_cases h5 : d = e'
            · rw [h5]; exact Sub.refl _
            · exact absurd h3 (hv'.2 d hdj h4.1 h5)
        have h5 := hmin d (mem_filter.2 ⟨mem_insert_of_mem hd, h4⟩)
        have h6 := hew d (mem_insert_of_mem hd)
        unfold Sub at h1
        exact h2 (Prod.ext (by omega) (by omega))
      · intro Z hZ Z' hZ' hZZ'
        obtain ⟨e, he, rfl⟩ := mem_image.1 hZ
        obtain ⟨e', he', rfl⟩ := mem_image.1 hZ'
        have h1 := isBase_cell (n := n) (A := level N y k) (hew e he)
        have h2 := isBase_cell (n := n) (A := level N y k) (hew e' he')
        rw [← hcell e he] at h1
        rw [← hcell e' he'] at h2
        have h3 : Sub e e' := ⟨(h2.2.2 _ (hZZ' h1.1)).1, (h2.2.2 _ (hZZ' h1.2.1)).2⟩
        by_cases h4 : e = e'
        · rw [h4]
        · exfalso
          have heA : e ∈ A := by
            rcases mem_insert.1 he with rfl | h5
            · exact absurd (Sub.antisymm h3 (hAc e' he')) h4
            · exact h5
          obtain ⟨w, hw, hw'⟩ := exists_direct (hnc.mono (level_subset N y k)) (hew e he).1
          have hwe : w ∈ cell (polygon n) (level N y k) e :=
            mem_cell_of_direct (hew e he).2 hw hw' (Sub.refl e) fun d _ h5 h6 h7 => h6 (Sub.antisymm h5 h7)
          rw [← hcell e he] at hwe
          exact (mem_filter.1 (hZZ' hwe)).2.2 e heA h3 h4 hw

/-! ## 8. Every Matryoshka is the Matryoshka of a weight -/

/-- A minimal polygon of the Matryoshka of a weight is a polygon of the finest subdivision. -/
theorem eq_cell_of_minimal (hn : 1 ≤ n) (hN : N ⊆ diagonals n) (hnc : NonCrossing N) {X : Finset ℕ} (hX : X ∈ nest n N y)
    (hmin : ∀ Y ∈ nest n N y, ¬ Y ⊂ X) : ∃ c ∈ insert (base n) N, X = cell (polygon n) N c := by
  obtain ⟨m, hm⟩ := mem_nest.1 hX
  obtain ⟨c, hc, rfl⟩ := mem_cells.1 hm
  have hcN := insert_level_subset n N y m hc
  have hcw := wide_of_mem hN hn hcN
  refine ⟨c, hcN, ?_⟩
  ext v
  rw [mem_cell hcw.2, mem_cell hcw.2]
  refine and_congr_right fun _ => ⟨fun h d hd h1 h2 h3 => ?_, fun h d hd => h d (level_subset _ _ _ hd)⟩
  by_cases h4 : d ∈ cut N y m c
  · obtain ⟨Z, hZ, hZX⟩ := exists_ssubset_of_cut hn hN hnc hc h4
    exact hmin Z hZ hZX
  · rw [mem_cut] at h4
    push Not at h4
    obtain ⟨d', hd', h5, h6, h7⟩ := h4 hd h1 h2
    exact h d' hd' h5 h6 (h3.of_sub h7)

/-- What is kept while the weight is built: its Matryoshka is inside `M`, and a polygon that is subdivided is subdivided as in `M`. -/
def Partial (n : ℕ) (M : Finset (Finset ℕ)) (N : Finset Chord) (y : Chord → ℕ) : Prop :=
  N ⊆ diagonals n ∧ NonCrossing N ∧ nest n N y ⊆ M ∧
    ∀ X ∈ nest n N y, (∃ Y ∈ nest n N y, Y ⊂ X) → children M X ⊆ nest n N y

/-- One more polygon subdivided. -/
theorem Partial.step (hn : 1 ≤ n) {M : Finset (Finset ℕ)} (hM : IsMatryoshka n M) (h : Partial n M N y) (hne : nest n N y ≠ M) :
    ∃ N' y', Partial n M N' y' ∧ (nest n N y).card < (nest n N' y').card := by
  obtain ⟨hN, hnc, hsub, hinv⟩ := h
  have hnc' := nonCrossing_insert_base hN hnc
  have hmat := isMatryoshka_nest (y := y) hn hN hnc
  -- a polygon that is minimal so far but not in `M`
  obtain ⟨Y, hYM, hYn⟩ : ∃ Y ∈ M, Y ∉ nest n N y := by
    by_contra h
    push Not at h
    exact hne (Subset.antisymm hsub h)
  obtain ⟨X, hX, hXmin⟩ := exists_min_image ((nest n N y).filter fun X => Y ⊆ X) card
    ⟨polygon n, mem_filter.2 ⟨hmat.full, (hM.sub Y hYM).1⟩⟩
  obtain ⟨hXn, hYX⟩ := mem_filter.1 hX
  have hYX' : Y ⊂ X := _root_.ssubset_iff_subset_ne.2 ⟨hYX, fun h => hYn (h ▸ hXn)⟩
  have hmin : ∀ Z ∈ nest n N y, ¬ Z ⊂ X := by
    intro Z hZ hZX
    obtain ⟨W, hW, hYW⟩ := exists_child hYM hYX'
    have hWX := (mem_children.1 hW).2.1
    have h1 := hXmin W (mem_filter.2 ⟨hinv X hXn ⟨Z, hZ, hZX⟩ hW, hYW⟩)
    exact absurd (card_lt_card hWX) (not_lt.2 h1)
  obtain ⟨c, hc, hXc⟩ := eq_cell_of_minimal hn hN hnc hXn hmin
  have hcw := wide_of_mem hN hn hc
  obtain ⟨c0, A, hb, hAnc, hAd, hch⟩ := hM.nest X (hsub hXn) ⟨Y, hYM, hYX'⟩
  have hXb : IsBase c X := by rw [hXc]; exact isBase_cell hcw
  obtain rfl := hXb.unique hb
  -- facts on the new chords
  have hXv : ∀ v ∈ X, ∀ d ∈ N, Sub d c → d ≠ c → ¬ In d v := fun v hv => by
    rw [hXc] at hv
    exact ((mem_cell hcw.2).1 hv).2
  have hXr : ∀ v ∈ X, c.1 ≤ v ∧ v ≤ c.2 := hXb.2.2
  have hAc : ∀ d ∈ A, Sub d c := fun d hd => ⟨(hXr _ (hAd d hd).1).1, (hXr _ (hAd d hd).2.1).2⟩
  have hAN : ∀ d ∈ A, d ∉ N := by
    intro d hd hdN
    obtain ⟨_, _, h1, v, hv, hv'⟩ := hAd d hd
    exact hXv v hv d hdN (hAc d hd) h1 hv'
  have habove : ∀ d ∈ N, ∀ v ∈ X, In d v → Sub c d := by
    intro d hd v hv hdv
    rcases sub_or_sub' (hnc' d (mem_insert_of_mem hd) c hc) (hnc' c hc d (mem_insert_of_mem hd)) hdv (hXr v hv) with h1 | h1
    · exact h1
    · by_cases h2 : d = c
      · rw [h2]; exact Sub.refl _
      · exact absurd hdv (hXv v hv d hd h1.1 h2)
  let N' := N ∪ A
  let y' : Chord → ℕ := fun d => if d ∈ N then y d + 1 else 0
  have hN'd : N' ⊆ diagonals n := by
    intro d hd
    rcases mem_union.1 hd with hd | hd
    · exact hN hd
    · obtain ⟨h1, h2, h3, v, _, hv'⟩ := hAd d hd
      have h4 := hAc d hd
      refine mem_diagonals.2 ⟨h4.2.trans hcw.2, by unfold In at hv'; omega, ?_⟩
      rintro rfl
      exact h3 (Sub.antisymm h4 (sub_base hcw.2))
  have hN'c : NonCrossing N' := by
    intro d hd e he
    rcases mem_union.1 hd with hd | hd <;> rcases mem_union.1 he with he | he
    · exact hnc d hd e he
    · intro hx
      have h1 := habove d hd e.1 (hAd e he).1 ⟨hx.1, hx.2.1⟩
      have h2 := hAc e he
      unfold Crosses at hx; unfold Sub at h1 h2
      omega
    · intro hx
      have h1 := habove e he d.2 (hAd d hd).2.1 ⟨hx.2.1, hx.2.2⟩
      have h2 := hAc d hd
      unfold Crosses at hx; unfold Sub at h1 h2
      omega
    · exact hAnc d hd e he
  have hN'c' := nonCrossing_insert_base hN'd hN'c
  have hcN' : c ∈ insert (base n) N' := insert_subset_insert _ subset_union_left hc
  have hAN' : ∀ e ∈ insert c A, e ∈ insert (base n) N' := by
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact hcN'
    · exact mem_insert_of_mem (mem_union_right _ he)
  have hAc' : ∀ e ∈ insert c A, Sub e c := by
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact Sub.refl _
    · exact hAc e he
  have hlev0 : level N' y' 0 = N' := by ext d; simp [mem_level]
  have hlevS : ∀ m, level N' y' (m + 1) = level N y m := by
    intro m
    ext d
    rw [mem_level, mem_level, mem_union]
    simp only [y']
    by_cases hd : d ∈ N
    · simp [hd]
    · simp [hd]
  -- the cells of the new subdivision
  have hnew : ∀ e ∈ insert c A, cell (polygon n) N' e = cell X A e := by
    intro e he
    have hew := wide_of_mem hN'd hn (hAN' e he)
    have hec := hAc' e he
    ext v
    rw [mem_cell hew.2, cell, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, fun d hd => h2 d (mem_union_right _ hd)⟩
      rw [hXc]
      refine (mem_cell hcw.2).2 ⟨⟨hec.1.trans h1.1, h1.2.trans hec.2⟩, fun d hd h3 h4 h5 => ?_⟩
      have hdN' := mem_insert_of_mem (a := d) (b := base n) (mem_union_left A hd)
      rcases sub_or_sub' (hN'c' d hdN' e (hAN' e he)) (hN'c' e (hAN' e he) d hdN') h5 h1 with h6 | h6
      · rcases mem_insert.1 he with rfl | he
        · exact h4 (Sub.antisymm h3 h6)
        · obtain ⟨_, _, _, z, hz, hz'⟩ := hAd e he
          exact hXv z hz d hd h3 h4 (hz'.of_sub h6)
      · refine h2 d (mem_union_left _ hd) h6.1 ?_ h5
        rintro rfl
        rcases mem_insert.1 he with h7 | h7
        · exact h4 h7
        · exact hAN d h7 hd
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, fun d hd h4 h5 h6 => ?_⟩
      rcases mem_union.1 hd with hd | hd
      · refine hXv v h1 d hd (h4.trans hec) ?_ h6
        rintro rfl
        exact h5 (Sub.antisymm h4 hec)
      · exact h3 d hd h4 h5 h6
  have hold : ∀ e ∈ insert (base n) N, e ≠ c → cell (polygon n) N' e = cell (polygon n) N e := by
    intro e he hne
    have hew := wide_of_mem hN hn he
    ext v
    rw [mem_cell hew.2, mem_cell hew.2]
    refine and_congr_right fun _ => ⟨fun h d hd => h d (mem_union_left _ hd), fun h d hd h1 h2 h3 => ?_⟩
    rcases mem_union.1 hd with hd | hd
    · exact h d hd h1 h2 h3
    · obtain ⟨_, _, _, z, hz, hz'⟩ := hAd d hd
      rcases sub_or_sub (hnc' c hc e he) (hnc' e he c hc) (hz'.of_sub (hAc d hd)) (hz'.of_sub h1) with h4 | h4
      · have h5 : c ∈ N := by
          refine (mem_insert.1 hc).resolve_left ?_
          rintro rfl
          exact hne (Sub.antisymm (sub_base hew.2) h4)
        exact h c h5 h4 (Ne.symm hne) (h3.of_sub (hAc d hd))
      · have h5 : e ∈ N := by
          refine (mem_insert.1 he).resolve_left ?_
          rintro rfl
          exact hne (Sub.antisymm h4 (sub_base hcw.2))
        exact hXv z hz e h5 h4 hne (hz'.of_sub h1)
  have hnest : ∀ Z, Z ∈ nest n N' y' ↔ Z ∈ nest n N y ∨ Z ∈ children M X := by
    intro Z
    constructor
    · intro hZ
      obtain ⟨m, hm⟩ := mem_nest.1 hZ
      rcases m with _ | m
      · rw [hlev0] at hm
        obtain ⟨e, he, rfl⟩ := mem_cells.1 hm
        by_cases h1 : e ∈ insert c A
        · right
          rw [hnew e h1, hch]
          exact mem_image_of_mem _ h1
        · left
          have h2 : e ∈ insert (base n) N := by
            rcases mem_insert.1 he with rfl | he
            · exact mem_insert_self _ _
            · rcases mem_union.1 he with he | he
              · exact mem_insert_of_mem he
              · exact absurd (mem_insert_of_mem he) h1
          rw [hold e h2 fun h => h1 (h ▸ mem_insert_self _ _)]
          refine mem_nest.2 ⟨0, mem_cells.2 ⟨e, ?_, ?_⟩⟩
          · have : level N y 0 = N := by ext d; simp [mem_level]
            rw [this]; exact h2
          · have : level N y 0 = N := by ext d; simp [mem_level]
            rw [this]
      · rw [hlevS] at hm
        exact Or.inl (mem_nest.2 ⟨m, hm⟩)
    · rintro (hZ | hZ)
      · obtain ⟨m, hm⟩ := mem_nest.1 hZ
        exact mem_nest.2 ⟨m + 1, by rw [hlevS]; exact hm⟩
      · rw [hch] at hZ
        obtain ⟨e, he, rfl⟩ := mem_image.1 hZ
        refine mem_nest.2 ⟨0, ?_⟩
        rw [hlev0]
        exact mem_cells.2 ⟨e, hAN' e he, hnew e he⟩
  have hsub' : nest n N' y' ⊆ M := by
    intro Z hZ
    rcases (hnest Z).1 hZ with h1 | h1
    · exact hsub h1
    · exact (mem_children.1 h1).1
  refine ⟨N', y', ⟨hN'd, hN'c, hsub', ?_⟩, ?_⟩
  · rintro W hW ⟨Z, hZ, hZW⟩
    rcases (hnest W).1 hW with hW | hW
    · by_cases hWX : W = X
      · rw [hWX]
        exact fun V hV => (hnest V).2 (Or.inr hV)
      · by_cases h1 : ∃ V ∈ nest n N y, V ⊂ W
        · exact (hinv W hW h1).trans fun V hV => (hnest V).2 (Or.inl hV)
        · exfalso
          push Not at h1
          obtain ⟨c', hc', hWc⟩ := eq_cell_of_minimal hn hN hnc hW h1
          have hZ' : Z ∈ children M X := ((hnest Z).1 hZ).resolve_left fun h2 => h1 Z h2 hZW
          have hZX := (mem_children.1 hZ').2.1
          rw [hch] at hZ'
          obtain ⟨f, hf, rfl⟩ := mem_image.1 hZ'
          have hfw := wide_of_mem hN'd hn (hAN' f hf)
          obtain ⟨w, hw, hw'⟩ := exists_direct hN'c hfw.1
          have hwf : w ∈ cell X A f := by
            rw [← hnew f hf]
            exact mem_cell_of_direct hfw.2 hw hw' (Sub.refl f) fun d _ h5 h6 h7 => h6 (Sub.antisymm h5 h7)
          have hwX := hZX.subset hwf
          have hwW := hZW.subset hwf
          have hc'w := wide_of_mem hN hn hc'
          have hfb : IsBase f (cell X A f) := by rw [← hnew f hf]; exact isBase_cell hfw
          have hWb : IsBase c' W := by rw [hWc]; exact isBase_cell hc'w
          have hfc' : Sub f c' := ⟨(hWb.2.2 _ (hZW.subset hfb.1)).1, (hWb.2.2 _ (hZW.subset hfb.2.1)).2⟩
          have hcc' : c ≠ c' := by
            rintro rfl
            exact hWX (hWc.trans hXc.symm)
          rcases sub_or_sub (hnc' c hc c' hc') (hnc' c' hc' c hc) (hw.of_sub (hAc' f hf)) (hw.of_sub hfc') with h2 | h2
          · have h3 : c ∈ N := by
              refine (mem_insert.1 hc).resolve_left ?_
              rintro rfl
              exact hcc' (Sub.antisymm h2 (sub_base hc'w.2))
            rw [hWc] at hwW
            exact ((mem_cell hc'w.2).1 hwW).2 c h3 h2 hcc' (hw.of_sub (hAc' f hf))
          · have h3 : c' ∈ N := by
              refine (mem_insert.1 hc').resolve_left ?_
              rintro rfl
              exact hcc' (Sub.antisymm (sub_base hcw.2) h2)
            exact hXv w hwX c' h3 h2 hcc'.symm (hw.of_sub hfc')
    · exfalso
      have hWX := (mem_children.1 hW).2.1
      rcases (hnest Z).1 hZ with h1 | h1
      · exact hmin Z h1 (hZW.trans hWX)
      · have h2 := (mem_children.1 h1).2.2 W (mem_children.1 hW).1 hWX hZW.subset
        exact hZW.ne h2.symm
  · obtain ⟨W, hW, _⟩ := exists_child hYM hYX'
    refine card_lt_card (_root_.ssubset_iff_subset_ne.2 ⟨fun Z hZ => (hnest Z).2 (Or.inl hZ), fun h => ?_⟩)
    have h1 : W ∈ nest n N y := by rw [h]; exact (hnest W).2 (Or.inr hW)
    exact hmin W h1 (mem_children.1 hW).2.1

/-- **Every Matryoshka is the Matryoshka of a weight.** -/
theorem exists_nest (hn : 1 ≤ n) {M : Finset (Finset ℕ)} (hM : IsMatryoshka n M) :
    ∃ N y, N ⊆ diagonals n ∧ NonCrossing N ∧ nest n N y = M := by
  have key : ∀ (k : ℕ) (N : Finset Chord) (y : Chord → ℕ), Partial n M N y → M.card - (nest n N y).card ≤ k →
      ∃ N y, N ⊆ diagonals n ∧ NonCrossing N ∧ nest n N y = M := by
    intro k
    induction k with
    | zero =>
      intro N y h hk
      exact ⟨N, y, h.1, h.2.1, eq_of_subset_of_card_le h.2.2.1 (by omega)⟩
    | succ k ih =>
      intro N y h hk
      by_cases hne : nest n N y = M
      · exact ⟨N, y, h.1, h.2.1, hne⟩
      · obtain ⟨N', y', h', hlt⟩ := h.step hn hM hne
        have := card_le_card h'.2.2.1
        exact ih N' y' h' (by omega)
  refine key _ ∅ (fun _ => 0) ⟨empty_subset _, fun c hc => absurd hc (notMem_empty _), ?_, ?_⟩ le_rfl
  all_goals
    have hone : ∀ X ∈ nest n ∅ (fun _ => 0), X = polygon n := by
      intro X hX
      obtain ⟨m, hm⟩ := mem_nest.1 hX
      have h0 : level ∅ (fun _ => 0) m = ∅ := by simp [level]
      rw [h0] at hm
      obtain ⟨c, hc, rfl⟩ := mem_cells.1 hm
      have hcb : c = base n := by simpa using hc
      subst hcb
      ext v
      rw [mem_cell (by simp [base])]
      simp only [base, polygon, mem_range, notMem_empty, false_imp_iff, implies_true, and_true]
      omega
  · intro X hX
    rw [hone X hX]
    exact hM.full
  · rintro X hX ⟨Y, hY, hYX⟩
    rw [hone X hX, hone Y hY] at hYX
    exact absurd hYX (ssubset_irrefl _)

end Nest

end RH.PositiveGeometry.Cosmo

#print axioms RH.PositiveGeometry.Cosmo.cells_mem_nest
#print axioms RH.PositiveGeometry.Cosmo.fam_of_cells
#print axioms RH.PositiveGeometry.Cosmo.isMatryoshka_nest
#print axioms RH.PositiveGeometry.Cosmo.exists_nest
