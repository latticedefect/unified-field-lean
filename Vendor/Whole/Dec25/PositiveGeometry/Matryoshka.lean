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
  simp only at h3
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
      simp only at h8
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

end RH.PositiveGeometry.Cosmo
