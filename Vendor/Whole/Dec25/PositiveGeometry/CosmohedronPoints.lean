import Vendor.Whole.Dec25.PositiveGeometry.Matryoshka

/-!
# The cosmohedron's inequalities, and a point for every Matryoshka

Tom, 2026-12-25: "now prove the cosmohedron as a polytope".

The inequality description of the cosmohedron in arXiv:2603.03425 (its theorem on the inequalities of `Cosmo_{n−1}(a, b)`, §4): in `ℝⁿ`, on the hyperplane
`Σ x_v = Σ a_{ij}`, for every set `A` of non-crossing diagonals,
`Σ_{c ∈ A} X_c ≥ −ε Σ_P b(P)`, the sum over the polygons `P` of the subdivision by `A`, with `X_c = Σ_{v under c} x_v − Σ_{ij under c} a_{ij}`.
Here with the paper's choice `a = 1`, so `X_{(r,s)} = Σ_{r<v<s} x_v − C(s − r, 2)`, and with `b(P) = t(n − t)`, `t = |P| − 2` the number of triangles of
`P`: a concave function of the number of vertices, zero on the whole polygon, as the paper asks.

* `XX x c`, `bfun n P`, **`cosmohedron n ε`**.
* **`sum_bfun`**: with this `b` the right-hand side counts: `Σ_P b(P)` is the number of ordered pairs of the vertices `1, …, n` that some chord of `A`
  separates. So it is a coverage function of `A`, and its submodularity is the algebra of sets.
* `slack x A = Σ_{c ∈ A} X_c + ε · #sepSet A`: `mem_cosmohedron_iff`.
* **`exists_point`**: for non-crossing diagonals `N` with a weight `y` and `0 < ε < 1/(n + 2)⁵` there is a point of the cosmohedron at which the inequality
  of `A` is an equality exactly when `Fam n N y A`. It is `x⁰ + ε z`. `x⁰` spreads the unit mass of every interval of vertices evenly over the vertices of
  the interval that lie directly under it relative to `N`: then `X_c = 0` on `N` and `X_c ≥ 1/n` on every other diagonal. `z` charges every separated pair to
  the heaviest chords of `N` that separate it, in equal shares.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PositiveGeometry.Cosmo

open Finset

/-! ## 1. The inequalities -/

/-- `Σ_{r<v<s} x_v`: the coordinates are indexed by the vertices `1, …, n`, the vertex `v` at the place `v − 1`. -/
def under {n : ℕ} (c : Chord) (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, if In c ((i : ℕ) + 1) then x i else 0

/-- The planar variable `X_c = Σ_{r<v<s} x_v − C(s − r, 2)`. -/
def XX {n : ℕ} (x : Fin n → ℝ) (c : Chord) : ℝ := under c x - ((c.2 - c.1).choose 2 : ℝ)

/-- `b(P) = t(n − t)`, `t = |P| − 2` the number of triangles of `P`. -/
def bfun (n : ℕ) (P : Finset ℕ) : ℝ := ((P.card : ℝ) - 2) * (n - ((P.card : ℝ) - 2))

/-- **The cosmohedron**: the hyperplane `Σ x_v = C(n + 1, 2)`, and one inequality for each subdivision of the `(n + 2)`-gon. -/
def cosmohedron (n : ℕ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ i, x i = ((n + 1).choose 2 : ℝ) ∧
    ∀ A ⊆ diagonals n, NonCrossing A → -ε * ∑ P ∈ cells n A, bfun n P ≤ ∑ c ∈ A, XX x c}

/-- The vertices off the base side. -/
def labels (n : ℕ) : Finset ℕ := Icc 1 n

theorem mem_labels {n v : ℕ} : v ∈ labels n ↔ 1 ≤ v ∧ v ≤ n := mem_Icc

theorem card_labels (n : ℕ) : (labels n).card = n := by simp [labels]

/-- The ordered pairs of vertices separated by some chord of `A`. -/
def sepSet (n : ℕ) (A : Finset Chord) : Finset (ℕ × ℕ) :=
  (labels n ×ˢ labels n).filter fun p => ∃ c ∈ A, Sep c p.1 p.2

theorem mem_sepSet {n : ℕ} {A : Finset Chord} {p : ℕ × ℕ} :
    p ∈ sepSet n A ↔ (p.1 ∈ labels n ∧ p.2 ∈ labels n) ∧ ∃ c ∈ A, Sep c p.1 p.2 := by
  simp only [sepSet, mem_filter, mem_product]

theorem sepSet_union (n : ℕ) (A B : Finset Chord) : sepSet n (A ∪ B) = sepSet n A ∪ sepSet n B := by
  ext p
  simp only [mem_union, mem_sepSet, or_and_right, exists_or, and_or_left]

theorem sepSet_mono {n : ℕ} {A B : Finset Chord} (h : A ⊆ B) : sepSet n A ⊆ sepSet n B := fun p hp => by
  rw [mem_sepSet] at hp ⊢
  exact ⟨hp.1, hp.2.imp fun c hc => ⟨h hc.1, hc.2⟩⟩

theorem card_sepSet_le (n : ℕ) (A : Finset Chord) : ((sepSet n A).card : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : (sepSet n A).card ≤ n * n := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_labels]
  calc ((sepSet n A).card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h
    _ = (n : ℝ) ^ 2 := by push_cast; ring

/-- The vertices directly under `c`. -/
def dir (n : ℕ) (A : Finset Chord) (c : Chord) : Finset ℕ :=
  (labels n).filter fun v => In c v ∧ ∀ d ∈ A, Sub d c → d ≠ c → ¬ In d v

theorem mem_dir {n : ℕ} {A : Finset Chord} {c : Chord} {v : ℕ} :
    v ∈ dir n A c ↔ v ∈ labels n ∧ In c v ∧ ∀ d ∈ A, Sub d c → d ≠ c → ¬ In d v := by simp [dir]

theorem card_cell {n : ℕ} {A : Finset Chord} {c : Chord} (hw : c.1 + 2 ≤ c.2 ∧ c.2 ≤ n + 1) :
    (cell (polygon n) A c).card = (dir n A c).card + 2 := by
  have h : cell (polygon n) A c = insert c.1 (insert c.2 (dir n A c)) := by
    ext v
    rw [mem_cell hw.2, mem_insert, mem_insert, mem_dir, mem_labels]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : v = c.1
      · exact Or.inl h3
      by_cases h4 : v = c.2
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr ⟨by omega, ⟨by omega, by omega⟩, h2⟩)
    · rintro (rfl | rfl | ⟨_, h2, h3⟩)
      · exact ((mem_cell hw.2).1 (isBase_cell (A := A) hw).1)
      · exact ((mem_cell hw.2).1 (isBase_cell (A := A) hw).2.1)
      · exact ⟨⟨h2.1.le, h2.2.le⟩, h3⟩
  rw [h, card_insert_of_notMem, card_insert_of_notMem]
  · intro h1; exact absurd (mem_dir.1 h1).2.1.2 (lt_irrefl _)
  · rw [mem_insert, not_or]
    exact ⟨by omega, fun h1 => absurd (mem_dir.1 h1).2.1.1 (lt_irrefl _)⟩

/-- Every vertex is directly under exactly one chord. -/
theorem exists_dir {n : ℕ} {A : Finset Chord} (hA : A ⊆ diagonals n) {u : ℕ} (hu : u ∈ labels n) :
    ∃ c ∈ insert (base n) A, u ∈ dir n A c := by
  have hu' := mem_labels.1 hu
  obtain ⟨c, hc, hmin⟩ := exists_min_image ((insert (base n) A).filter fun c => In c u) (fun c => c.2 - c.1)
    ⟨base n, mem_filter.2 ⟨mem_insert_self _ _, by simp only [In, base]; omega⟩⟩
  obtain ⟨hcA, hcu⟩ := mem_filter.1 hc
  refine ⟨c, hcA, mem_dir.2 ⟨hu, hcu, fun d hd h1 h2 h3 => ?_⟩⟩
  have h4 := hmin d (mem_filter.2 ⟨mem_insert_of_mem hd, h3⟩)
  have h5 := mem_diagonals.1 (hA hd)
  unfold Sub at h1
  exact h2 (Prod.ext (by omega) (by omega))

theorem dir_unique {n : ℕ} {A : Finset Chord} (hA : A ⊆ diagonals n) (hnc : NonCrossing A) {c c' : Chord}
    (hc : c ∈ insert (base n) A) (hc' : c' ∈ insert (base n) A) {u : ℕ} (h : u ∈ dir n A c) (h' : u ∈ dir n A c') : c = c' := by
  have hnc' := nonCrossing_insert_base hA hnc
  have h1 := mem_dir.1 h
  have h2 := mem_dir.1 h'
  have key : ∀ {c c' : Chord}, c ∈ insert (base n) A → c' ∈ insert (base n) A → u ∈ dir n A c → u ∈ dir n A c' → Sub c c' → c = c' := by
    intro c c' hc hc' h h' hs
    by_contra hne
    rcases mem_insert.1 hc with rfl | hcA
    · rcases mem_insert.1 hc' with rfl | hc'A
      · exact hne rfl
      · exact hne (Sub.antisymm hs (sub_base (mem_diagonals.1 (hA hc'A)).1))
    · exact (mem_dir.1 h').2.2 c hcA hs hne (mem_dir.1 h).2.1
  rcases sub_or_sub (hnc' c hc c' hc') (hnc' c' hc' c hc) h1.2.1 h2.2.1 with h3 | h3
  · exact key hc hc' h h' h3
  · exact (key hc' hc h' h h3).symm

/-- **The correction term counts separated pairs**: `Σ_P t(P)(n − t(P)) = #sepSet A`. -/
theorem sum_bfun {n : ℕ} (hn : 1 ≤ n) {A : Finset Chord} (hA : A ⊆ diagonals n) (hnc : NonCrossing A) :
    ∑ P ∈ cells n A, bfun n P = (sepSet n A).card := by
  classical
  have hnc' := nonCrossing_insert_base hA hnc
  have hinj : Set.InjOn (cell (polygon n) A) (insert (base n) A : Finset Chord) := by
    intro c hc c' hc' h
    have h1 := isBase_cell (n := n) (A := A) (wide_of_mem hA hn (mem_coe.1 hc))
    rw [h] at h1
    exact h1.unique (isBase_cell (wide_of_mem hA hn (mem_coe.1 hc')))
  have hcov : (insert (base n) A).biUnion (dir n A) = labels n := by
    ext u
    rw [mem_biUnion]
    exact ⟨fun ⟨c, _, h⟩ => (mem_dir.1 h).1, fun h => exists_dir hA h⟩
  have hdisj : (↑(insert (base n) A) : Set Chord).PairwiseDisjoint (dir n A) := by
    intro c hc c' hc' hne
    rw [Function.onFun, disjoint_left]
    exact fun u h h' => hne (dir_unique hA hnc (mem_coe.1 hc) (mem_coe.1 hc') h h')
  have hsep : ∀ c ∈ insert (base n) A, ∀ u ∈ dir n A c,
      ((labels n).filter fun v => ∃ d ∈ A, Sep d u v) = labels n \ dir n A c := by
    intro c hc u hu
    have hu' := mem_dir.1 hu
    ext v
    rw [mem_filter, mem_sdiff, mem_dir]
    refine and_congr_right fun hv => ⟨?_, ?_⟩
    · rintro ⟨d, hd, hs⟩ ⟨_, h1, h2⟩
      have hdA := mem_insert_of_mem (b := base n) hd
      have h3 : ∀ z z', In c z → In c z' → In d z → (∀ d ∈ A, Sub d c → d ≠ c → ¬ In d z) → In d z' := by
        intro z z' hz hz' hdz h4
        rcases sub_or_sub (hnc' d hdA c hc) (hnc' c hc d hdA) hdz hz with h5 | h5
        · by_cases h6 : d = c
          · rw [h6]; exact hz'
          · exact absurd hdz (h4 d hd h5 h6)
        · exact hz'.of_sub h5
      exact hs ⟨fun h => h3 u v hu'.2.1 h1 h hu'.2.2, fun h => h3 v u h1 hu'.2.1 h h2⟩
    · intro h1
      by_cases h2 : In c v
      · have h3 : ¬ ∀ d ∈ A, Sub d c → d ≠ c → ¬ In d v := fun h => h1 ⟨hv, h2, h⟩
        push Not at h3
        obtain ⟨d, hd, h4, h5, h6⟩ := h3
        exact ⟨d, hd, fun h => hu'.2.2 d hd h4 h5 (h.2 h6)⟩
      · have hcA : c ∈ A := by
          refine (mem_insert.1 hc).resolve_left ?_
          rintro rfl
          have := mem_labels.1 hv
          exact h2 ⟨by simp only [base]; omega, by simp only [base]; omega⟩
        exact ⟨c, hcA, fun h => h2 (h.1 hu'.2.1)⟩
  have hR : (sepSet n A).card = ∑ u ∈ labels n, ((labels n).filter fun v => ∃ d ∈ A, Sep d u v).card := by
    rw [sepSet, card_filter, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [card_filter]
  rw [cells, sum_image hinj, hR, ← hcov, sum_biUnion hdisj, Nat.cast_sum]
  refine sum_congr rfl fun c hc => ?_
  have hw := wide_of_mem hA hn hc
  rw [hcov, sum_congr rfl fun u hu => by rw [hsep c hc u hu]]
  have hsub : dir n A c ⊆ labels n := filter_subset _ _
  rw [sum_const, card_sdiff_of_subset hsub, card_labels, bfun, card_cell hw, smul_eq_mul, Nat.cast_mul,
    Nat.cast_sub (by have := card_le_card hsub; rwa [card_labels] at this)]
  push_cast
  ring

/-- The slack of the inequality of `A`. -/
def slack {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (A : Finset Chord) : ℝ := ∑ c ∈ A, XX x c + ε * (sepSet n A).card

theorem mem_cosmohedron_iff {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {x : Fin n → ℝ} : x ∈ cosmohedron n ε ↔
    ∑ i, x i = ((n + 1).choose 2 : ℝ) ∧ ∀ A ⊆ diagonals n, NonCrossing A → 0 ≤ slack ε x A := by
  refine and_congr_right fun _ => forall₃_congr fun A hA hnc => ?_
  rw [sum_bfun hn hA hnc, slack]
  constructor <;> intro h <;> linarith

/-- The inequality of `A` is an equality. -/
def Tight {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (A : Finset Chord) : Prop :=
  ∑ c ∈ A, XX x c = -ε * ∑ P ∈ cells n A, bfun n P

theorem tight_iff {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} {x : Fin n → ℝ} {A : Finset Chord} (hA : A ⊆ diagonals n) (hnc : NonCrossing A) :
    Tight ε x A ↔ slack ε x A = 0 := by
  rw [Tight, sum_bfun hn hA hnc, slack]
  constructor <;> intro h <;> linarith

/-! ## 2. Sums over vertices -/

/-- The vector with the value `g v` at the vertex `v`. -/
def vec (n : ℕ) (g : ℕ → ℝ) : Fin n → ℝ := fun i => g ((i : ℕ) + 1)

theorem sum_fin (n : ℕ) (f : ℕ → ℝ) : ∑ i : Fin n, f ((i : ℕ) + 1) = ∑ v ∈ labels n, f v := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) n, labels, range_eq_Ico, sum_Ico_add' f 0 n 1]
  rfl

theorem under_vec (n : ℕ) (c : Chord) (g : ℕ → ℝ) : under c (vec n g) = ∑ v ∈ labels n, if In c v then g v else 0 := by
  rw [← sum_fin]
  rfl

/-- The number of intervals of vertices under `J`. -/
theorem card_intervals (r : ℕ) : ∀ s, r ≤ s →
    ((Icc r s ×ˢ Icc r s).filter fun K : Chord => K.1 + 2 ≤ K.2).card = (s - r).choose 2 := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, Nat.choose_zero_succ, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨p, q⟩ h
    simp only [mem_product, mem_Icc] at h
    simp only
    omega
  | succ s hs ih =>
    have h : ((Icc r (s + 1) ×ˢ Icc r (s + 1)).filter fun K : Chord => K.1 + 2 ≤ K.2)
        = ((Icc r s ×ˢ Icc r s).filter fun K : Chord => K.1 + 2 ≤ K.2) ∪ (Ico r s).image fun p => (p, s + 1) := by
      ext ⟨p, q⟩
      simp only [mem_filter, mem_product, mem_Icc, mem_union, mem_image, mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : q = s + 1
        · exact Or.inr ⟨p, by omega, rfl, h3.symm⟩
        · exact Or.inl ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨p', h1, rfl, rfl⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, by omega⟩
    have hd : Disjoint ((Icc r s ×ˢ Icc r s).filter fun K : Chord => K.1 + 2 ≤ K.2) ((Ico r s).image fun p => (p, s + 1)) := by
      rw [disjoint_left]
      rintro ⟨p, q⟩ h1 h2
      simp only [mem_filter, mem_product, mem_Icc, mem_image, mem_Ico, Prod.mk.injEq] at h1 h2
      obtain ⟨_, _, _, h3⟩ := h2
      omega
    rw [h, card_union_of_disjoint hd, ih, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, Nat.card_Ico,
      show s + 1 - r = (s - r) + 1 by omega, Nat.choose_succ_succ' (s - r) 1, Nat.choose_one_right, add_comm]

/-- All the intervals of vertices, as chords or the base. -/
def intervals (n : ℕ) : Finset Chord := insert (base n) (diagonals n)

theorem mem_intervals {n : ℕ} (hn : 1 ≤ n) {K : Chord} : K ∈ intervals n ↔ K.1 + 2 ≤ K.2 ∧ K.2 ≤ n + 1 := by
  rw [intervals, mem_insert, mem_diagonals]
  constructor
  · rintro (rfl | h)
    · simp only [base]; omega
    · exact ⟨h.2.1, h.1⟩
  · intro h
    by_cases h1 : K = base n
    · exact Or.inl h1
    · exact Or.inr ⟨h.2, h.1, h1⟩

theorem card_sub {n : ℕ} (hn : 1 ≤ n) {J : Chord} (hJ : J.1 ≤ J.2 ∧ J.2 ≤ n + 1) :
    ((intervals n).filter fun K => Sub K J).card = (J.2 - J.1).choose 2 := by
  rw [← card_intervals J.1 J.2 hJ.1]
  congr 1
  ext K
  rw [mem_filter, mem_intervals hn, mem_filter, mem_product, mem_Icc, mem_Icc]
  unfold Sub
  omega

/-! ## 3. The two parts of the point -/

section Point

variable {n : ℕ} {N : Finset Chord} {y : Chord → ℕ}

/-- The vertices of the interval `K` that are directly under it relative to `N`. -/
def spread (n : ℕ) (N : Finset Chord) (K : Chord) : Finset ℕ :=
  (labels n).filter fun v => In K v ∧ ∀ d ∈ N, In d v → Sub K d

theorem mem_spread {K : Chord} {v : ℕ} : v ∈ spread n N K ↔ v ∈ labels n ∧ In K v ∧ ∀ d ∈ N, In d v → Sub K d := by
  simp [spread]

theorem in_labels {K : Chord} (hK : K.2 ≤ n + 1) {v : ℕ} (hv : In K v) : v ∈ labels n := by
  unfold In at hv
  exact mem_labels.2 (by omega)

theorem spread_nonempty (hn : 1 ≤ n) (hnc : NonCrossing N) {K : Chord} (hK : K ∈ intervals n) : (spread n N K).Nonempty := by
  have hKw := (mem_intervals hn).1 hK
  obtain ⟨w, hw, hw'⟩ := exists_direct hnc hKw.1
  exact ⟨w, mem_spread.2 ⟨in_labels hKw.2 hw, hw, hw'⟩⟩

/-- Every interval spreads a unit mass over `spread`. -/
def g0 (n : ℕ) (N : Finset Chord) (v : ℕ) : ℝ := ∑ K ∈ intervals n, if v ∈ spread n N K then ((spread n N K).card : ℝ)⁻¹ else 0

theorem sum_g0 (P : ℕ → Prop) [DecidablePred P] : (∑ v ∈ labels n, if P v then g0 n N v else 0) =
    ∑ K ∈ intervals n, (((spread n N K).filter P).card : ℝ) * ((spread n N K).card : ℝ)⁻¹ := by
  have h : ∀ v ∈ labels n, (if P v then g0 n N v else 0) =
      ∑ K ∈ intervals n, if P v ∧ v ∈ spread n N K then ((spread n N K).card : ℝ)⁻¹ else 0 := by
    intro v _
    by_cases hv : P v
    · simp [g0, hv]
    · simp [hv]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun K _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  rw [show (labels n).filter (fun v => P v ∧ v ∈ spread n N K) = (spread n N K).filter P from ?_]
  ext v
  simp only [mem_filter]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨(mem_spread.1 h1).1, h2, h1⟩

/-- What the first part gives: the excess of `J` is the mass that intervals not under `J` leave in it. -/
theorem under_g0 (hn : 1 ≤ n) (hnc : NonCrossing N) {J : Chord} (hJ : J.1 ≤ J.2 ∧ J.2 ≤ n + 1) :
    under J (vec n (g0 n N)) = ((J.2 - J.1).choose 2 : ℝ) + ∑ K ∈ (intervals n).filter fun K => ¬ Sub K J,
      (((spread n N K).filter fun v => In J v).card : ℝ) * ((spread n N K).card : ℝ)⁻¹ := by
  rw [under_vec, sum_g0, ← sum_filter_add_sum_filter_not (intervals n) (fun K => Sub K J)]
  congr 1
  rw [← card_sub hn hJ, ← nsmul_one, ← sum_const]
  refine sum_congr rfl fun K hK => ?_
  obtain ⟨hKi, hKJ⟩ := mem_filter.1 hK
  have h1 : (spread n N K).filter (fun v => In J v) = spread n N K :=
    filter_true_of_mem fun v hv => (mem_spread.1 hv).2.1.of_sub hKJ
  rw [h1]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_pos.2 (spread_nonempty hn hnc hKi)).ne')

theorem total_g0 (hn : 1 ≤ n) (hnc : NonCrossing N) : ∑ i, vec n (g0 n N) i = ((n + 1).choose 2 : ℝ) := by
  have h := under_g0 (J := base n) hn hnc ⟨by simp [base], by simp [base]⟩
  have h1 : (intervals n).filter (fun K => ¬ Sub K (base n)) = ∅ :=
    filter_eq_empty_iff.2 fun K hK => not_not.2 (sub_base ((mem_intervals hn).1 hK).2)
  rw [h1, sum_empty, add_zero] at h
  simp only [base, Nat.sub_zero] at h
  rw [← h, under]
  refine sum_congr rfl fun i _ => ?_
  rw [if_pos ⟨Nat.succ_pos _, Nat.succ_lt_succ i.2⟩]

theorem XX_g0_of_mem (hn : 1 ≤ n) (hN : N ⊆ diagonals n) (hnc : NonCrossing N) {J : Chord} (hJ : J ∈ N) :
    XX (vec n (g0 n N)) J = 0 := by
  have hJd := mem_diagonals.1 (hN hJ)
  rw [XX, under_g0 hn hnc ⟨by omega, hJd.1⟩, add_sub_cancel_left]
  refine sum_eq_zero fun K hK => ?_
  have h1 : (spread n N K).filter (fun v => In J v) = ∅ :=
    filter_eq_empty_iff.2 fun v hv hv' => (mem_filter.1 hK).2 ((mem_spread.1 hv).2.2 J hJ hv')
  rw [h1, card_empty, Nat.cast_zero, zero_mul]

theorem XX_g0_of_notMem (hn : 1 ≤ n) (hN : N ⊆ diagonals n) (hnc : NonCrossing N) {J : Chord} (hJd : J ∈ diagonals n) (hJ : J ∉ N) :
    1 / (n : ℝ) ≤ XX (vec n (g0 n N)) J := by
  have hJ' := mem_diagonals.1 hJd
  rw [XX, under_g0 hn hnc ⟨by omega, hJ'.1⟩, add_sub_cancel_left]
  have hnc' := nonCrossing_insert_base hN hnc
  -- the smallest chord of `N`, or the base, strictly above `J`, among those over a vertex directly under `J`
  obtain ⟨v, hv⟩ := spread_nonempty hn hnc (mem_insert_of_mem hJd : J ∈ intervals n)
  obtain ⟨hvl, hvJ, hvd⟩ := mem_spread.1 hv
  obtain ⟨G, hG, hmin⟩ := exists_min_image ((insert (base n) N).filter fun d => Sub J d) (fun d => d.2 - d.1)
    ⟨base n, mem_filter.2 ⟨mem_insert_self _ _, sub_base hJ'.1⟩⟩
  obtain ⟨hGN, hJG⟩ := mem_filter.1 hG
  have hGi : G ∈ intervals n := insert_subset_insert _ hN hGN
  have hGne : G ≠ J := by
    rintro rfl
    rcases mem_insert.1 hGN with h | h
    · exact hJ'.2.2 h
    · exact hJ h
  have hGJ : ¬ Sub G J := fun h => hGne (Sub.antisymm h hJG)
  have hvG : v ∈ spread n N G := by
    refine mem_spread.2 ⟨hvl, hvJ.of_sub hJG, fun d hd hdv => ?_⟩
    have h1 := hvd d hd hdv
    rcases sub_or_sub (hnc' G hGN d (mem_insert_of_mem hd)) (hnc' d (mem_insert_of_mem hd) G hGN) (hvJ.of_sub hJG) hdv with h | h
    · exact h
    · have h2 := hmin d (mem_filter.2 ⟨mem_insert_of_mem hd, h1⟩)
      have h3 := mem_diagonals.1 (hN hd)
      unfold Sub at h ⊢
      omega
  have hpos : (0 : ℝ) < (spread n N G).card := Nat.cast_pos.2 (card_pos.2 ⟨v, hvG⟩)
  have hcard : ((spread n N G).card : ℝ) ≤ n := by
    have := card_filter_le (labels n) fun v => In G v ∧ ∀ d ∈ N, In d v → Sub G d
    rw [card_labels] at this
    exact_mod_cast this
  refine le_trans ?_ (single_le_sum (f := fun K => (((spread n N K).filter fun v => In J v).card : ℝ) * ((spread n N K).card : ℝ)⁻¹)
    (fun K _ => by positivity) (mem_filter.2 ⟨hGi, hGJ⟩))
  have h1 : (1 : ℝ) ≤ ((spread n N G).filter fun v => In J v).card :=
    Nat.one_le_cast.2 (card_pos.2 ⟨v, mem_filter.2 ⟨hvG, hvJ⟩⟩)
  rw [one_div]
  calc (n : ℝ)⁻¹ ≤ ((spread n N G).card : ℝ)⁻¹ := inv_anti₀ hpos hcard
    _ = 1 * ((spread n N G).card : ℝ)⁻¹ := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hpos.le)

/-- The heaviest chords of `N` that separate the pair. -/
def heavy (N : Finset Chord) (y : Chord → ℕ) (p : ℕ × ℕ) : Finset Chord :=
  N.filter fun D => Sep D p.1 p.2 ∧ ∀ E ∈ N, Sep E p.1 p.2 → y E ≤ y D

theorem mem_heavy {p : ℕ × ℕ} {D : Chord} :
    D ∈ heavy N y p ↔ D ∈ N ∧ Sep D p.1 p.2 ∧ ∀ E ∈ N, Sep E p.1 p.2 → y E ≤ y D := by simp [heavy]

theorem heavy_nonempty {p : ℕ × ℕ} {C : Chord} (hC : C ∈ N) (hs : Sep C p.1 p.2) : (heavy N y p).Nonempty := by
  obtain ⟨D, hD, hmax⟩ := exists_max_image (N.filter fun D => Sep D p.1 p.2) y ⟨C, mem_filter.2 ⟨hC, hs⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hD
  exact ⟨D, mem_heavy.2 ⟨h1, h2, fun E hE hEs => hmax E (mem_filter.2 ⟨hE, hEs⟩)⟩⟩

/-- The charge of a chord: its share of the pairs it is heaviest for. -/
def charge (n : ℕ) (N : Finset Chord) (y : Chord → ℕ) (I : Chord) : ℝ :=
  ∑ p ∈ labels n ×ˢ labels n, if I ∈ heavy N y p then ((heavy N y p).card : ℝ)⁻¹ else 0

theorem charge_nonneg (I : Chord) : 0 ≤ charge n N y I := sum_nonneg fun p _ => by split_ifs <;> positivity

theorem sum_charge {A : Finset Chord} : ∑ c ∈ A, charge n N y c =
    ∑ p ∈ labels n ×ˢ labels n, ((A ∩ heavy N y p).card : ℝ) * ((heavy N y p).card : ℝ)⁻¹ := by
  unfold charge
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]

theorem sum_charge_le : ∑ c ∈ N, charge n N y c ≤ (n : ℝ) ^ 2 := by
  rw [sum_charge]
  calc _ ≤ ∑ p ∈ labels n ×ˢ labels n, (1 : ℝ) := by
        refine sum_le_sum fun p _ => ?_
        rcases (heavy N y p).eq_empty_or_nonempty with h | h
        · simp [h]
        · have hp : (0 : ℝ) < (heavy N y p).card := Nat.cast_pos.2 (card_pos.2 h)
          rw [← div_eq_mul_inv, div_le_one hp]
          exact_mod_cast card_le_card inter_subset_right
    _ = (n : ℝ) ^ 2 := by rw [sum_const, card_product, card_labels, nsmul_eq_mul]; push_cast; ring

/-- **What a set of chords of `N` owes and pays**: every separated pair costs one, and the chords of `A` pay their shares. It is nonnegative, and zero exactly
on the family. -/
theorem charge_balance {A : Finset Chord} (hA : A ⊆ N) :
    0 ≤ ((sepSet n A).card : ℝ) - ∑ c ∈ A, charge n N y c ∧
      (((sepSet n A).card : ℝ) - ∑ c ∈ A, charge n N y c = 0 ↔ Fam n N y A) := by
  have hterm : ((sepSet n A).card : ℝ) - ∑ c ∈ A, charge n N y c = ∑ p ∈ labels n ×ˢ labels n,
      ((if ∃ c ∈ A, Sep c p.1 p.2 then (1 : ℝ) else 0) - ((A ∩ heavy N y p).card : ℝ) * ((heavy N y p).card : ℝ)⁻¹) := by
    rw [sum_sub_distrib, sum_charge, sepSet, card_filter]
    push_cast
    rfl
  have hpt : ∀ p : ℕ × ℕ, 0 ≤ ((if ∃ c ∈ A, Sep c p.1 p.2 then (1 : ℝ) else 0) -
      ((A ∩ heavy N y p).card : ℝ) * ((heavy N y p).card : ℝ)⁻¹) ∧
      (((if ∃ c ∈ A, Sep c p.1 p.2 then (1 : ℝ) else 0) -
      ((A ∩ heavy N y p).card : ℝ) * ((heavy N y p).card : ℝ)⁻¹) = 0 ↔ ((∃ c ∈ A, Sep c p.1 p.2) → heavy N y p ⊆ A)) := by
    intro p
    by_cases h : ∃ c ∈ A, Sep c p.1 p.2
    · obtain ⟨c, hc, hs⟩ := h
      have hp : (0 : ℝ) < (heavy N y p).card := Nat.cast_pos.2 (card_pos.2 (heavy_nonempty (hA hc) hs))
      have hle : ((A ∩ heavy N y p).card : ℝ) ≤ (heavy N y p).card := by exact_mod_cast card_le_card inter_subset_right
      rw [if_pos ⟨c, hc, hs⟩, ← div_eq_mul_inv]
      refine ⟨sub_nonneg.2 ((div_le_one hp).2 hle), ?_⟩
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hp.ne', Nat.cast_inj]
      constructor
      · intro h _
        have := eq_of_subset_of_card_le (inter_subset_right (s₁ := A) (s₂ := heavy N y p)) h.ge
        rw [← this]
        exact inter_subset_left
      · intro h
        rw [inter_eq_right.2 (h ⟨c, hc, hs⟩)]
    · have h0 : A ∩ heavy N y p = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro c hc
        exact h ⟨c, (mem_inter.1 hc).1, (mem_heavy.1 (mem_inter.1 hc).2).2.1⟩
      rw [if_neg h, h0]
      simp [h]
  rw [hterm]
  refine ⟨sum_nonneg fun p _ => (hpt p).1, ?_⟩
  rw [sum_eq_zero_iff_of_nonneg fun p _ => (hpt p).1]
  constructor
  · intro h
    refine ⟨hA, fun u v hu hv C hC hCs D hD hDs hmax => ?_⟩
    exact ((hpt (u, v)).2.1 (h (u, v) (mem_product.2 ⟨mem_labels.2 hu, mem_labels.2 hv⟩))) ⟨C, hC, hCs⟩ (mem_heavy.2 ⟨hD, hDs, hmax⟩)
  · rintro ⟨_, h⟩ p hp
    refine (hpt p).2.2 ?_
    rintro ⟨C, hC, hCs⟩ D hD
    obtain ⟨h1, h2, h3⟩ := mem_heavy.1 hD
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    exact h p.1 p.2 (mem_labels.1 hp1) (mem_labels.1 hp2) C hC hCs D h1 h2 h3

/-- The second part: for every chord of `N` its charge is moved from a vertex directly under it to a vertex directly outside it. -/
theorem exists_z (hN : N ⊆ diagonals n) (hnc : NonCrossing N) : ∃ z : Fin n → ℝ, ∑ i, z i = 0 ∧
    (∀ J ∈ N, under J z = -charge n N y J) ∧ ∀ J, |under J z| ≤ (n : ℝ) ^ 2 := by
  have hin : ∀ I ∈ N, ∃ w, In I w ∧ ∀ d ∈ N, In d w → Sub I d := fun I hI => exists_direct hnc (mem_diagonals.1 (hN hI)).2.1
  choose! inn hinn hinn' using hin
  choose! out hout1 hout2 hout3 hout4 using fun I hI => exists_outside hN hnc (D := I) hI
  let g : ℕ → ℝ := fun v => ∑ I ∈ N, charge n N y I * ((if v = out I then 1 else 0) - (if v = inn I then 1 else 0))
  have hout : ∀ I ∈ N, out I ∈ labels n := fun I hI => mem_labels.2 ⟨hout1 I hI, hout2 I hI⟩
  have hinl : ∀ I ∈ N, inn I ∈ labels n := fun I hI => in_labels (mem_diagonals.1 (hN hI)).1 (hinn I hI)
  have hsum : ∀ P : ℕ → Prop, ∀ _ : DecidablePred P, (∑ v ∈ labels n, if P v then g v else 0) =
      ∑ I ∈ N, charge n N y I * ((if P (out I) then 1 else 0) - (if P (inn I) then 1 else 0)) := by
    intro P _
    have h : ∀ v ∈ labels n, (if P v then g v else 0) = ∑ I ∈ N, charge n N y I *
        ((if v = out I then (if P v then 1 else 0) else 0) - (if v = inn I then (if P v then 1 else 0) else 0)) := by
      intro v _
      by_cases hv : P v
      · simp [g, hv]
      · simp [hv]
    rw [sum_congr rfl h, sum_comm]
    refine sum_congr rfl fun I hI => ?_
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq' (labels n) (out I), sum_ite_eq' (labels n) (inn I), if_pos (hout I hI),
      if_pos (hinl I hI)]
  have hunder : ∀ J, under J (vec n g) = ∑ I ∈ N, charge n N y I *
      ((if In J (out I) then 1 else 0) - (if In J (inn I) then 1 else 0)) := fun J => by
    rw [under_vec]
    exact hsum (In J) inferInstance
  refine ⟨vec n g, ?_, ?_, ?_⟩
  · have h1 : ∑ i, vec n g i = ∑ v ∈ labels n, if True then g v else 0 := by
      simp only [if_true]
      exact sum_fin n g
    rw [h1, hsum (fun _ => True) inferInstance]
    simp
  · intro J hJ
    rw [hunder, sum_eq_single_of_mem J hJ]
    · have h1 : ¬ In J (out J) := hout3 J hJ
      rw [if_neg h1, if_pos (hinn J hJ)]
      ring
    · intro I hI hne
      have h1 : In J (out I) ↔ Sub I J := (hout4 I hI J hJ).trans ⟨fun h => h.1, fun h => ⟨h, hne.symm⟩⟩
      have h2 : In J (inn I) ↔ Sub I J := ⟨hinn' I hI J hJ, fun h => (hinn I hI).of_sub h⟩
      simp only [h1, h2, sub_self, mul_zero]
  · intro J
    rw [hunder]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun I _ => ?_) (sum_charge_le (n := n) (N := N) (y := y)))
    rw [abs_mul, abs_of_nonneg (charge_nonneg I)]
    refine mul_le_of_le_one_right (charge_nonneg I) ?_
    split_ifs <;> simp

end Point

/-! ## 4. The point -/

theorem under_add_smul {n : ℕ} (c : Chord) (x z : Fin n → ℝ) (ε : ℝ) : under c (x + ε • z) = under c x + ε * under c z := by
  unfold under
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem card_diagonals_le (n : ℕ) : ((diagonals n).card : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by
  have h : (diagonals n).card ≤ (n + 2) * (n + 2) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_range]
  calc ((diagonals n).card : ℝ) ≤ (((n + 2) * (n + 2) : ℕ) : ℝ) := by exact_mod_cast h
    _ = ((n : ℝ) + 2) ^ 2 := by push_cast; ring

/-- **A point of the cosmohedron for every weight**, with the tight inequalities those of the family of the weight. -/
theorem exists_point {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / ((n : ℝ) + 2) ^ 5) {N : Finset Chord} (hN : N ⊆ diagonals n)
    (hnc : NonCrossing N) (y : Chord → ℕ) : ∃ x ∈ cosmohedron n ε, ∀ A ⊆ diagonals n, NonCrossing A → (Tight ε x A ↔ Fam n N y A) := by
  obtain ⟨z, hz0, hzN, hzb⟩ := exists_z (n := n) (y := y) hN hnc
  let x : Fin n → ℝ := vec n (g0 n N) + ε • z
  have hX : ∀ c, XX x c = XX (vec n (g0 n N)) c + ε * under c z := fun c => by
    simp only [XX, x, under_add_smul]
    ring
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hin : ∀ A ⊆ N, slack ε x A = ε * (((sepSet n A).card : ℝ) - ∑ c ∈ A, charge n N y c) := by
    intro A hA
    have h1 : ∑ c ∈ A, XX x c = ∑ c ∈ A, ε * -charge n N y c :=
      sum_congr rfl fun c hc => by rw [hX, XX_g0_of_mem hn hN hnc (hA hc), hzN c (hA hc), zero_add]
    rw [slack, h1, ← mul_sum, sum_neg_distrib]
    ring
  have hout : ∀ A ⊆ diagonals n, ¬ A ⊆ N → 0 < slack ε x A := by
    intro A hA hAN
    obtain ⟨J, hJA, hJN⟩ := not_subset.1 hAN
    have hlow : ∀ c ∈ A, (if c = J then 1 / (n : ℝ) else 0) - ε * (n : ℝ) ^ 2 ≤ XX x c := by
      intro c hc
      have h1 : -(n : ℝ) ^ 2 ≤ under c z := (abs_le.1 (hzb c)).1
      have h2 : (if c = J then 1 / (n : ℝ) else 0) ≤ XX (vec n (g0 n N)) c := by
        split_ifs with h
        · rw [h]; exact XX_g0_of_notMem hn hN hnc (hA hJA) hJN
        · by_cases h3 : c ∈ N
          · rw [XX_g0_of_mem hn hN hnc h3]
          · exact le_trans (by positivity) (XX_g0_of_notMem hn hN hnc (hA hc) h3)
      rw [hX]
      nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
    have h1 := sum_le_sum hlow
    rw [sum_sub_distrib, sum_ite_eq' A J, if_pos hJA, sum_const, nsmul_eq_mul] at h1
    have h2 : (A.card : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := le_trans (by exact_mod_cast card_le_card hA) (card_diagonals_le n)
    have h3 : (A.card : ℝ) * (ε * (n : ℝ) ^ 2) < 1 / (n : ℝ) := by
      have h4 : (A.card : ℝ) * (ε * (n : ℝ) ^ 2) ≤ ((n : ℝ) + 2) ^ 2 * (ε * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
      have h5 : ε * ((n : ℝ) + 2) ^ 5 < 1 := by rwa [lt_div_iff₀ (by positivity)] at hε'
      rw [lt_div_iff₀ (by linarith)]
      have h6 : ((n : ℝ) + 2) ^ 2 * (n : ℝ) ^ 2 * n ≤ ((n : ℝ) + 2) ^ 5 := by
        have h7 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 2) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        calc ((n : ℝ) + 2) ^ 2 * (n : ℝ) ^ 2 * n = ((n : ℝ) + 2) ^ 2 * (n : ℝ) ^ 3 := by ring
          _ ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
          _ = ((n : ℝ) + 2) ^ 5 := by ring
      calc (A.card : ℝ) * (ε * (n : ℝ) ^ 2) * n ≤ ((n : ℝ) + 2) ^ 2 * (ε * (n : ℝ) ^ 2) * n := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = ε * (((n : ℝ) + 2) ^ 2 * (n : ℝ) ^ 2 * n) := by ring
        _ ≤ ε * ((n : ℝ) + 2) ^ 5 := mul_le_mul_of_nonneg_left h6 hε.le
        _ < 1 := h5
    have h4 : 0 ≤ ε * ((sepSet n A).card : ℝ) := by positivity
    rw [slack]
    linarith
  refine ⟨x, (mem_cosmohedron_iff hn).2 ⟨?_, fun A hA hAnc => ?_⟩, fun A hA hAnc => ?_⟩
  · simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hz0, mul_zero, add_zero]
    exact total_g0 hn hnc
  · by_cases h : A ⊆ N
    · rw [hin A h]
      exact mul_nonneg hε.le (charge_balance h).1
    · exact (hout A hA h).le
  · rw [tight_iff hn hA hAnc]
    by_cases h : A ⊆ N
    · rw [hin A h, mul_eq_zero, or_iff_right hε.ne']
      exact (charge_balance h).2
    · exact ⟨fun h1 => absurd h1 (hout A hA h).ne', fun h1 => absurd h1.1 h⟩

end RH.PositiveGeometry.Cosmo

#print axioms RH.PositiveGeometry.Cosmo.sum_bfun
#print axioms RH.PositiveGeometry.Cosmo.exists_point
