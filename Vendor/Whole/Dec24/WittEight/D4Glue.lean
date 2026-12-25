import Vendor.Whole.Dec24.WittEight.Mordell

/-!
# A lattice of rank 4 with the discriminant form of `D₄` has 24 roots and contains a `D₄` frame

For the class number one of the genus of `D₄` (`D4Genus.lean`), from the theta half at rank 8.

* **`D4Like N a b`**: `N ⊂ ℚ⁴` is integral and even for `x · y`, and its dual is `N + ℤ a + ℤ b` with `2a, 2b ∈ N`, `a · a` and
  `b · b` odd, `a · b ∈ ½ + ℤ` (so the three nonzero classes of `N*/N` have odd norm).
* **`glueE`**: two such lattices glued along their duals, scaled by `√2` through `J` (`J X · J Y = 2 (X · Y)`): an even
  unimodular lattice of `ℚ⁸` for `½ x · y` (`glue_int`, `glue_even`, `glue_dual`), so `RootData8` holds for it.
* **`card_eq`**: with 240 roots `(u, w)`, `u · u + w · w = 2`, and `Σ w · w = 240` (the design identity), as many roots have
  `w · w = 2` as have `w · w = 0`: the two lattices have the same number of vectors of norm 2.
* **`diagram_d4`**: a positive-definite diagram on at most 4 nodes with at least 24 roots is `D₄` (at most `6 n` roots).
* **`frame4`**: an integral lattice of `ℚ⁴` with 24 vectors of norm 2 contains simple roots of type `D₄`.
-/

set_option autoImplicit false

namespace RH.WittEight

open Matrix RH.WittRoots RH.WittSixteen

abbrev V4 := Fin 4 → ℚ

/-- `N` is even with the discriminant form of `D₄`, `a` and `b` generating `N*/N`. -/
structure D4Like (N : AddSubgroup V4) (a b : V4) : Prop where
  int : ∀ x ∈ N, ∀ y ∈ N, ∃ z : ℤ, x ⬝ᵥ y = z
  even : ∀ x ∈ N, ∃ z : ℤ, x ⬝ᵥ x = 2 * z
  aN : ∀ x ∈ N, ∃ z : ℤ, a ⬝ᵥ x = z
  bN : ∀ x ∈ N, ∃ z : ℤ, b ⬝ᵥ x = z
  aa : ∃ k : ℤ, a ⬝ᵥ a = 2 * k + 1
  bb : ∃ k : ℤ, b ⬝ᵥ b = 2 * k + 1
  ab : ∃ k : ℤ, a ⬝ᵥ b = k + 1 / 2
  a2 : (2 : ℤ) • a ∈ N
  b2 : (2 : ℤ) • b ∈ N
  dual : ∀ x, (∀ y ∈ N, ∃ z : ℤ, x ⬝ᵥ y = z) → ∃ i j : ℤ, x - i • a - j • b ∈ N

/-- The vectors of norm 2. -/
def roots4 (N : AddSubgroup V4) : Set V4 := {x | x ∈ N ∧ x ⬝ᵥ x = 2}

/-! ## 1. The dot product on `n + i a + j b` -/

theorem dot_comb (a b n n' : V4) (i j i' j' : ℤ) :
    (n + i • a + j • b) ⬝ᵥ (n' + i' • a + j' • b) = n ⬝ᵥ n' + (i' * (a ⬝ᵥ n) + j' * (b ⬝ᵥ n)) +
      (i * (a ⬝ᵥ n') + j * (b ⬝ᵥ n')) + (i * i' * (a ⬝ᵥ a) + (i * j' + j * i') * (a ⬝ᵥ b) + j * j' * (b ⬝ᵥ b)) := by
  simp only [← Int.cast_smul_eq_zsmul ℚ, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm n a, dotProduct_comm n b, dotProduct_comm b a]
  ring

theorem eq_comb {N : AddSubgroup V4} {a b x : V4} {i j : ℤ} (h : x - i • a - j • b ∈ N) :
    ∃ n ∈ N, x = n + i • a + j • b := ⟨_, h, by abel⟩

/-- If `i a + j b ∈ N` then `i` and `j` are even. -/
theorem even_of_mem {N : AddSubgroup V4} {a b : V4} (h : D4Like N a b) {i j : ℤ} (hm : i • a + j • b ∈ N) :
    Even i ∧ Even j := by
  obtain ⟨ka, hka⟩ := h.aa
  obtain ⟨kb, hkb⟩ := h.bb
  obtain ⟨k, hk⟩ := h.ab
  obtain ⟨p, hp⟩ := h.aN _ hm
  obtain ⟨q, hq⟩ := h.bN _ hm
  simp only [← Int.cast_smul_eq_zsmul ℚ, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm b a, hka, hkb,
    hk] at hp hq
  constructor
  · have : i = 2 * (q - i * k - j * (2 * kb + 1)) := by
      have : (i : ℚ) = 2 * (q - i * k - j * (2 * kb + 1)) := by linear_combination 2 * hq
      exact_mod_cast this
    exact ⟨_, this.trans (two_mul _)⟩
  · have : j = 2 * (p - j * k - i * (2 * ka + 1)) := by
      have : (j : ℚ) = 2 * (p - j * k - i * (2 * ka + 1)) := by linear_combination 2 * hp
      exact_mod_cast this
    exact ⟨_, this.trans (two_mul _)⟩

theorem mem_of_even {N : AddSubgroup V4} {a b : V4} (h : D4Like N a b) {i j : ℤ} (hi : Even i) (hj : Even j) :
    i • a + j • b ∈ N := by
  obtain ⟨r, rfl⟩ := hi
  obtain ⟨s, rfl⟩ := hj
  have : (r + r) • a + (s + s) • b = r • ((2 : ℤ) • a) + s • ((2 : ℤ) • b) := by module
  rw [this]
  exact N.add_mem (N.zsmul_mem h.a2 r) (N.zsmul_mem h.b2 s)

/-- The norm of a dual vector is an integer. -/
theorem norm_int {N : AddSubgroup V4} {a b : V4} (h : D4Like N a b) {n : V4} (hn : n ∈ N) (i j : ℤ) :
    ∃ z : ℤ, (n + i • a + j • b) ⬝ᵥ (n + i • a + j • b) = z := by
  obtain ⟨ka, hka⟩ := h.aa
  obtain ⟨kb, hkb⟩ := h.bb
  obtain ⟨k, hk⟩ := h.ab
  obtain ⟨e, he⟩ := h.even n hn
  obtain ⟨p, hp⟩ := h.aN n hn
  obtain ⟨q, hq⟩ := h.bN n hn
  refine ⟨2 * e + 2 * (i * p + j * q) + i * i * (2 * ka + 1) + i * j * (2 * k + 1) + j * j * (2 * kb + 1), ?_⟩
  rw [dot_comb, he, hp, hq, hka, hkb, hk]
  push_cast
  ring

/-! ## 2. The glued lattice in `ℚ⁸` -/

/-- `ℚ⁴ ⊕ ℚ⁴ → ℚ⁸`, scaling the form by 2. -/
def J : (V4 × V4) →ₗ[ℚ] (Fin 8 → ℚ) where
  toFun X := ![X.1 0 + X.1 1, X.1 0 - X.1 1, X.1 2 + X.1 3, X.1 2 - X.1 3,
    X.2 0 + X.2 1, X.2 0 - X.2 1, X.2 2 + X.2 3, X.2 2 - X.2 3]
  map_add' X Y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c X := by funext i; fin_cases i <;> simp <;> ring

theorem J_apply (X : V4 × V4) : J X = ![X.1 0 + X.1 1, X.1 0 - X.1 1, X.1 2 + X.1 3, X.1 2 - X.1 3,
    X.2 0 + X.2 1, X.2 0 - X.2 1, X.2 2 + X.2 3, X.2 2 - X.2 3] := rfl

theorem J_dot (X Y : V4 × V4) : J X ⬝ᵥ J Y = 2 * (X.1 ⬝ᵥ Y.1 + X.2 ⬝ᵥ Y.2) := by
  simp [J_apply, dotProduct, Fin.sum_univ_succ]
  ring

theorem J_injective : Function.Injective J := by
  intro X Y h
  have h0 := J_dot (X - Y) (X - Y)
  rw [map_sub, h, sub_self, zero_dotProduct] at h0
  have n1 : 0 ≤ (X - Y).1 ⬝ᵥ (X - Y).1 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have n2 : 0 ≤ (X - Y).2 ⬝ᵥ (X - Y).2 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e1 : (X - Y).1 = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have e2 : (X - Y).2 = 0 := dotProduct_self_eq_zero.1 (by linarith)
  exact sub_eq_zero.1 (Prod.ext e1 e2)

theorem J_surjective : Function.Surjective J := by
  intro x
  refine ⟨(![(x 0 + x 1) / 2, (x 0 - x 1) / 2, (x 2 + x 3) / 2, (x 2 - x 3) / 2],
    ![(x 4 + x 5) / 2, (x 4 - x 5) / 2, (x 6 + x 7) / 2, (x 6 - x 7) / 2]), ?_⟩
  funext i
  fin_cases i <;> simp [J_apply] <;> ring

/-- The two lattices glued along `a ↔ a'`, `b ↔ b'`. -/
def glue0 (N : AddSubgroup V4) (a b : V4) (N' : AddSubgroup V4) (a' b' : V4) : AddSubgroup (V4 × V4) where
  carrier := {X | ∃ i j : ℤ, X.1 - i • a - j • b ∈ N ∧ X.2 - i • a' - j • b' ∈ N'}
  add_mem' := by
    rintro X Y ⟨i, j, h1, h2⟩ ⟨i', j', h1', h2'⟩
    refine ⟨i + i', j + j', ?_, ?_⟩
    · have : (X + Y).1 - (i + i') • a - (j + j') • b = (X.1 - i • a - j • b) + (Y.1 - i' • a - j' • b) := by
        rw [Prod.fst_add]; module
      rw [this]
      exact N.add_mem h1 h1'
    · have : (X + Y).2 - (i + i') • a' - (j + j') • b' = (X.2 - i • a' - j • b') + (Y.2 - i' • a' - j' • b') := by
        rw [Prod.snd_add]; module
      rw [this]
      exact N'.add_mem h2 h2'
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro X ⟨i, j, h1, h2⟩
    refine ⟨-i, -j, ?_, ?_⟩
    · have : (-X).1 - (-i) • a - (-j) • b = -(X.1 - i • a - j • b) := by rw [Prod.fst_neg]; module
      rw [this]
      exact N.neg_mem h1
    · have : (-X).2 - (-i) • a' - (-j) • b' = -(X.2 - i • a' - j • b') := by rw [Prod.snd_neg]; module
      rw [this]
      exact N'.neg_mem h2

section Glue

variable {N N' : AddSubgroup V4} {a b a' b' : V4}

theorem glue_int (h : D4Like N a b) (h' : D4Like N' a' b') {X Y : V4 × V4} (hX : X ∈ glue0 N a b N' a' b')
    (hY : Y ∈ glue0 N a b N' a' b') : ∃ z : ℤ, X.1 ⬝ᵥ Y.1 + X.2 ⬝ᵥ Y.2 = z := by
  obtain ⟨i, j, h1, h2⟩ := hX
  obtain ⟨i', j', h1', h2'⟩ := hY
  obtain ⟨n, hn, e1⟩ := eq_comb h1
  obtain ⟨m, hm, e2⟩ := eq_comb h2
  obtain ⟨n', hn', e1'⟩ := eq_comb h1'
  obtain ⟨m', hm', e2'⟩ := eq_comb h2'
  rw [e1, e2, e1', e2', dot_comb, dot_comb]
  obtain ⟨ka, hka⟩ := h.aa
  obtain ⟨kb, hkb⟩ := h.bb
  obtain ⟨k, hk⟩ := h.ab
  obtain ⟨la, hla⟩ := h'.aa
  obtain ⟨lb, hlb⟩ := h'.bb
  obtain ⟨l, hl⟩ := h'.ab
  obtain ⟨p1, hp1⟩ := h.int n hn n' hn'
  obtain ⟨p2, hp2⟩ := h.aN n hn
  obtain ⟨p3, hp3⟩ := h.bN n hn
  obtain ⟨p4, hp4⟩ := h.aN n' hn'
  obtain ⟨p5, hp5⟩ := h.bN n' hn'
  obtain ⟨q1, hq1⟩ := h'.int m hm m' hm'
  obtain ⟨q2, hq2⟩ := h'.aN m hm
  obtain ⟨q3, hq3⟩ := h'.bN m hm
  obtain ⟨q4, hq4⟩ := h'.aN m' hm'
  obtain ⟨q5, hq5⟩ := h'.bN m' hm'
  refine ⟨p1 + (i' * p2 + j' * p3) + (i * p4 + j * p5) + (q1 + (i' * q2 + j' * q3) + (i * q4 + j * q5)) +
    (i * i' * (2 * ka + 2 * la + 2) + (i * j' + j * i') * (k + l + 1) + j * j' * (2 * kb + 2 * lb + 2)), ?_⟩
  rw [hka, hkb, hk, hla, hlb, hl, hp1, hp2, hp3, hp4, hp5, hq1, hq2, hq3, hq4, hq5]
  push_cast
  ring

theorem glue_even (h : D4Like N a b) (h' : D4Like N' a' b') {X : V4 × V4} (hX : X ∈ glue0 N a b N' a' b') :
    ∃ z : ℤ, X.1 ⬝ᵥ X.1 + X.2 ⬝ᵥ X.2 = 2 * z := by
  obtain ⟨i, j, h1, h2⟩ := hX
  obtain ⟨n, hn, e1⟩ := eq_comb h1
  obtain ⟨m, hm, e2⟩ := eq_comb h2
  rw [e1, e2, dot_comb, dot_comb]
  obtain ⟨ka, hka⟩ := h.aa
  obtain ⟨kb, hkb⟩ := h.bb
  obtain ⟨k, hk⟩ := h.ab
  obtain ⟨la, hla⟩ := h'.aa
  obtain ⟨lb, hlb⟩ := h'.bb
  obtain ⟨l, hl⟩ := h'.ab
  obtain ⟨p1, hp1⟩ := h.even n hn
  obtain ⟨p2, hp2⟩ := h.aN n hn
  obtain ⟨p3, hp3⟩ := h.bN n hn
  obtain ⟨q1, hq1⟩ := h'.even m hm
  obtain ⟨q2, hq2⟩ := h'.aN m hm
  obtain ⟨q3, hq3⟩ := h'.bN m hm
  refine ⟨p1 + (i * p2 + j * p3) + (q1 + (i * q2 + j * q3)) +
    (i * i * (ka + la + 1) + i * j * (k + l + 1) + j * j * (kb + lb + 1)), ?_⟩
  rw [hka, hkb, hk, hla, hlb, hl, hp1, hp2, hp3, hq1, hq2, hq3]
  push_cast
  ring

theorem glue_dual (h : D4Like N a b) (h' : D4Like N' a' b') {X : V4 × V4}
    (hX : ∀ Y ∈ glue0 N a b N' a' b', ∃ z : ℤ, X.1 ⬝ᵥ Y.1 + X.2 ⬝ᵥ Y.2 = z) : X ∈ glue0 N a b N' a' b' := by
  obtain ⟨i, j, h1⟩ := h.dual X.1 fun y hy => by
    obtain ⟨z, hz⟩ := hX (y, 0) ⟨0, 0, by simpa using hy, by simp⟩
    exact ⟨z, by simpa using hz⟩
  obtain ⟨i', j', h2⟩ := h'.dual X.2 fun y hy => by
    obtain ⟨z, hz⟩ := hX (0, y) ⟨0, 0, by simp, by simpa using hy⟩
    exact ⟨z, by simpa using hz⟩
  refine ⟨i, j, h1, ?_⟩
  obtain ⟨n, hn, e1⟩ := eq_comb h1
  obtain ⟨m, hm, e2⟩ := eq_comb h2
  obtain ⟨ka, hka⟩ := h.aa
  obtain ⟨kb, hkb⟩ := h.bb
  obtain ⟨k, hk⟩ := h.ab
  obtain ⟨la, hla⟩ := h'.aa
  obtain ⟨lb, hlb⟩ := h'.bb
  obtain ⟨l, hl⟩ := h'.ab
  obtain ⟨p2, hp2⟩ := h.aN n hn
  obtain ⟨p3, hp3⟩ := h.bN n hn
  obtain ⟨q2, hq2⟩ := h'.aN m hm
  obtain ⟨q3, hq3⟩ := h'.bN m hm
  obtain ⟨s, hs⟩ := hX (a, a') ⟨1, 0, by simp, by simp⟩
  obtain ⟨t, ht⟩ := hX (b, b') ⟨0, 1, by simp, by simp⟩
  simp only [e1, e2, ← Int.cast_smul_eq_zsmul ℚ, add_dotProduct, smul_dotProduct, smul_eq_mul] at hs ht
  rw [dotProduct_comm n a, dotProduct_comm m a', dotProduct_comm b a, dotProduct_comm b' a', hp2, hq2, hka, hla, hk,
    hl] at hs
  rw [dotProduct_comm n b, dotProduct_comm m b', hp3, hq3, hkb, hlb, hk, hl] at ht
  have hj : Even (j' - j) := by
    refine ⟨s - p2 - q2 - i * (2 * ka + 1) - i' * (2 * la + 1) - j * k - j' * l - j, ?_⟩
    have : ((j' - j : ℤ) : ℚ) = ((2 * (s - p2 - q2 - i * (2 * ka + 1) - i' * (2 * la + 1) - j * k - j' * l - j) : ℤ) : ℚ) := by
      push_cast
      linear_combination 2 * hs
    have h3 : j' - j = 2 * (s - p2 - q2 - i * (2 * ka + 1) - i' * (2 * la + 1) - j * k - j' * l - j) := by
      exact_mod_cast this
    rw [h3]; ring
  have hi : Even (i' - i) := by
    refine ⟨t - p3 - q3 - j * (2 * kb + 1) - j' * (2 * lb + 1) - i * k - i' * l - i, ?_⟩
    have : ((i' - i : ℤ) : ℚ) = ((2 * (t - p3 - q3 - j * (2 * kb + 1) - j' * (2 * lb + 1) - i * k - i' * l - i) : ℤ) : ℚ) := by
      push_cast
      linear_combination 2 * ht
    have h3 : i' - i = 2 * (t - p3 - q3 - j * (2 * kb + 1) - j' * (2 * lb + 1) - i * k - i' * l - i) := by
      exact_mod_cast this
    rw [h3]; ring
  have e : X.2 - i • a' - j • b' = (X.2 - i' • a' - j' • b') + ((i' - i) • a' + (j' - j) • b') := by module
  rw [e]
  exact N'.add_mem h2 (mem_of_even h' hi hj)

/-- The glued lattice in `ℚ⁸`. -/
def glueE (N : AddSubgroup V4) (a b : V4) (N' : AddSubgroup V4) (a' b' : V4) : AddSubgroup (Fin 8 → ℚ) :=
  (glue0 N a b N' a' b').map J.toAddMonoidHom

/-- **The glued lattice is even unimodular of rank 8**, so it has the root data of the theta series (and is `E8`,
`glue_isIsom`). -/
theorem glue_good (h : D4Like N a b) (h' : D4Like N' a' b') :
    (∀ x ∈ glueE N a b N' a' b', ∀ y ∈ glueE N a b N' a' b', ∃ t : ℤ, x ⬝ᵥ y = 2 * t) ∧
      (∀ x ∈ glueE N a b N' a' b', ∃ t : ℤ, x ⬝ᵥ x = 4 * t) ∧
      ∀ x, (∀ y ∈ glueE N a b N' a' b', ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ glueE N a b N' a' b' := by
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    obtain ⟨z, hz⟩ := glue_int h h' hX hY
    exact ⟨z, by rw [← hz]; exact J_dot X Y⟩
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨z, hz⟩ := glue_even h h' hX
    exact ⟨z, (J_dot X X).trans (by rw [hz]; ring)⟩
  · obtain ⟨X, rfl⟩ := J_surjective x
    refine ⟨X, glue_dual h h' fun Y hY => ?_, rfl⟩
    obtain ⟨z, hz⟩ := hx (J Y) ⟨Y, hY, rfl⟩
    rw [J_dot] at hz
    exact ⟨z, by linarith⟩

/-- `N ⊕ N'` glued is `E8`. -/
theorem glue_isIsom (h : D4Like N a b) (h' : D4Like N' a' b') :
    RH.D16Rung.IsIsom (glueE N a b N' a' b') RH.AbsoluteShtuka.e8 :=
  mordellRank8 (glue_good h h').1 (glue_good h h').2.1 (glue_good h h').2.2

/-! ## 3. The two lattices have the same number of roots -/

theorem norm_nonneg4 (x : V4) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- The norm of the second component, from the coordinates. -/
def wn (r : Fin 8 → ℚ) : ℚ := (r 4 ^ 2 + r 5 ^ 2 + r 6 ^ 2 + r 7 ^ 2) / 2

theorem wn_J (X : V4 × V4) : wn (J X) = X.2 ⬝ᵥ X.2 := by
  simp [wn, J_apply, dotProduct, Fin.sum_univ_four]
  ring

/-- The roots of the glued lattice with `w · w = 2` are the vectors of norm 2 of `N'`. -/
theorem roots_right (h : D4Like N a b) (h' : D4Like N' a' b') :
    {r | r ∈ rootsOf8 (glueE N a b N' a' b') ∧ wn r = 2} = (fun w : V4 => J (0, w)) '' roots4 N' := by
  ext r
  constructor
  · rintro ⟨⟨⟨X, hX, rfl⟩, hr⟩, hw⟩
    have hw' : X.2 ⬝ᵥ X.2 = 2 := (wn_J X).symm.trans hw
    have hr' : 2 * (X.1 ⬝ᵥ X.1 + X.2 ⬝ᵥ X.2) = 4 := (J_dot X X).symm.trans hr
    have h0 : X.1 = 0 := dotProduct_self_eq_zero.1 (by linarith)
    obtain ⟨i, j, h1, h2⟩ := hX
    have hm : i • a + j • b ∈ N := by
      have := N.neg_mem h1
      rwa [h0, show -((0 : V4) - i • a - j • b) = i • a + j • b by abel] at this
    obtain ⟨hi, hj⟩ := even_of_mem h hm
    refine ⟨X.2, ⟨?_, hw'⟩, congrArg J (Prod.ext h0.symm rfl)⟩
    have := N'.add_mem h2 (mem_of_even h' hi hj)
    rwa [show X.2 - i • a' - j • b' + (i • a' + j • b') = X.2 by abel] at this
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
    refine ⟨⟨⟨(0, w), ⟨0, 0, by simp, by simpa using hw⟩, rfl⟩, ?_⟩, ?_⟩
    · rw [J_dot]
      simp only [zero_dotProduct, hn]
      norm_num
    · rw [wn_J]
      exact hn

/-- The roots with `w · w = 0` are the vectors of norm 2 of `N`. -/
theorem roots_left (h : D4Like N a b) (h' : D4Like N' a' b') :
    {r | r ∈ rootsOf8 (glueE N a b N' a' b') ∧ wn r = 0} = (fun u : V4 => J (u, 0)) '' roots4 N := by
  ext r
  constructor
  · rintro ⟨⟨⟨X, hX, rfl⟩, hr⟩, hw⟩
    have hw' : X.2 ⬝ᵥ X.2 = 0 := (wn_J X).symm.trans hw
    have hr' : 2 * (X.1 ⬝ᵥ X.1 + X.2 ⬝ᵥ X.2) = 4 := (J_dot X X).symm.trans hr
    have h0 : X.2 = 0 := dotProduct_self_eq_zero.1 hw'
    obtain ⟨i, j, h1, h2⟩ := hX
    have hm : i • a' + j • b' ∈ N' := by
      have := N'.neg_mem h2
      rwa [h0, show -((0 : V4) - i • a' - j • b') = i • a' + j • b' by abel] at this
    obtain ⟨hi, hj⟩ := even_of_mem h' hm
    refine ⟨X.1, ⟨?_, by linarith⟩, congrArg J (Prod.ext rfl h0.symm)⟩
    have := N.add_mem h1 (mem_of_even h hi hj)
    rwa [show X.1 - i • a - j • b + (i • a + j • b) = X.1 by abel] at this
  · rintro ⟨u, ⟨hu, hn⟩, rfl⟩
    refine ⟨⟨⟨(u, 0), ⟨0, 0, by simpa using hu, by simp⟩, rfl⟩, ?_⟩, ?_⟩
    · rw [J_dot]
      simp only [zero_dotProduct, hn]
      norm_num
    · rw [wn_J]
      exact zero_dotProduct _

/-- On a root, `w · w` is `0`, `1` or `2`. -/
theorem wn_cases (h' : D4Like N' a' b') {r : Fin 8 → ℚ} (hr : r ∈ rootsOf8 (glueE N a b N' a' b')) :
    wn r = 0 ∨ wn r = 1 ∨ wn r = 2 := by
  obtain ⟨⟨X, hX, rfl⟩, hr⟩ := hr
  have hr' : 2 * (X.1 ⬝ᵥ X.1 + X.2 ⬝ᵥ X.2) = 4 := (J_dot X X).symm.trans hr
  have n1 := norm_nonneg4 X.1
  have n2 := norm_nonneg4 X.2
  obtain ⟨i, j, -, h2⟩ := hX
  obtain ⟨m, hm, e2⟩ := eq_comb h2
  obtain ⟨z, hz⟩ := norm_int h' hm i j
  rw [← e2] at hz
  have e : wn (J.toAddMonoidHom X) = z := (wn_J X).trans hz
  rw [e]
  rw [hz] at n2 hr'
  have h0 : 0 ≤ z := by exact_mod_cast n2
  have h3 : z ≤ 2 := by
    have : (z : ℚ) ≤ 2 := by linarith
    exact_mod_cast this
  rcases (by omega : z = 0 ∨ z = 1 ∨ z = 2) with rfl | rfl | rfl <;> simp

/-- **Two lattices with the discriminant form of `D₄` have the same number of vectors of norm 2.** -/
theorem card_eq (h : D4Like N a b) (h' : D4Like N' a' b') :
    (roots4 N).Finite ∧ (roots4 N).ncard = (roots4 N').ncard := by
  classical
  obtain ⟨g1, g2, g3⟩ := glue_good h h'
  have hD := rootData8_of_evenUnimodular g1 g2 g3
  set R := rootsOf8 (glueE N a b N' a' b') with hR
  have hsum : ∑ r ∈ hD.finite.toFinset, wn r = 240 := by
    have hk : ∀ k : Fin 8, ∑ r ∈ hD.finite.toFinset, (r k) ^ 2 = 120 := fun k => by
      have := hD.design (Pi.single k 1)
      rw [finsum_mem_eq_finite_toFinset_sum _ hD.finite] at this
      simpa using this
    simp only [wn, ← Finset.sum_div, Finset.sum_add_distrib, hk]
    norm_num
  have hcard : ((hD.finite.toFinset.card : ℕ) : ℚ) = 240 := by
    rw [← Set.ncard_eq_toFinset_card _ hD.finite, hD.card]
    norm_num
  have hsplit : ∑ r ∈ hD.finite.toFinset, (wn r - 1) =
      ((hD.finite.toFinset.filter fun r => wn r = 2).card : ℚ) - ((hD.finite.toFinset.filter fun r => wn r = 0).card : ℚ) := by
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rcases wn_cases h' (hD.finite.mem_toFinset.1 hr) with e | e | e <;> rw [e] <;> norm_num
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, sub_self] at hsplit
  have hset : ∀ c : ℚ, ((hD.finite.toFinset.filter fun r => wn r = c : Finset _) : Set (Fin 8 → ℚ)) =
      {r | r ∈ R ∧ wn r = c} := fun c => by
    ext r
    simp [hR]
  have i1 : Function.Injective fun u : V4 => J (u, 0) := fun u v huv => congrArg Prod.fst (J_injective huv)
  have i2 : Function.Injective fun w : V4 => J (0, w) := fun u v huv => congrArg Prod.snd (J_injective huv)
  have c0 : (hD.finite.toFinset.filter fun r => wn r = 0).card = (roots4 N).ncard := by
    rw [← Set.ncard_coe_finset, hset, roots_left h h', Set.ncard_image_of_injective _ i1]
  have c2 : (hD.finite.toFinset.filter fun r => wn r = 2).card = (roots4 N').ncard := by
    rw [← Set.ncard_coe_finset, hset, roots_right h h', Set.ncard_image_of_injective _ i2]
  refine ⟨?_, ?_⟩
  · have : ((fun u : V4 => J (u, 0)) '' roots4 N).Finite := by
      rw [← roots_left h h']
      exact hD.finite.subset fun r hr => hr.1
    exact this.of_finite_image i1.injOn
  · rw [c0, c2] at hsplit
    have : ((roots4 N).ncard : ℚ) = (roots4 N').ncard := by linarith
    exact_mod_cast this

end Glue

/-! ## 4. The diagram -/

open Diagram in
/-- **At most `6 n` roots on `n ≤ 4` nodes, with equality only for `D₄` (and the empty diagram).** -/
theorem main4 : ∀ n : ℕ, n ≤ 4 → ∀ D : Diagram n, D.PosDef →
    D.roots.Finite ∧ D.roots.ncard ≤ 6 * n ∧
      (D.roots.ncard = 6 * n → n = 0 ∨ ∃ e : Fin 4 ≃ Fin n, Relab D (dDiag 4) e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn D hD
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [roots_empty]
    exact ⟨Set.finite_empty, by simp, fun _ => Or.inl rfl⟩
  by_cases hconn : D.Connected
  · rcases classifyConnected n hpos (by omega) D hconn hD with h | ⟨h4, h⟩ | ⟨hk, h⟩
    · obtain ⟨σ, hσ⟩ := relab_of_iso h
      obtain ⟨hf, hc⟩ := roots_aDiag n (hσ.posDef hD)
      rw [hσ.ncard] at hc
      have : n * (n + 1) < 6 * n := by interval_cases n <;> norm_num
      exact ⟨hσ.finite_iff.1 hf, by omega, fun h' => by omega⟩
    · have h4' : n = 4 := by omega
      subst h4'
      obtain ⟨σ, hσ⟩ := relab_of_iso h
      obtain ⟨hf, hc⟩ := roots_dDiag 4 (by omega) (hσ.posDef hD)
      rw [hσ.ncard] at hc
      exact ⟨hσ.finite_iff.1 hf, by omega, fun _ => Or.inr ⟨σ, hσ⟩⟩
    · omega
  · obtain ⟨a, b, ha, hb, hab, D1, D2, e, he⟩ := exists_split D hconn
    obtain ⟨hP1, hP2⟩ := posDef_of_sumD (he.posDef hD)
    obtain ⟨f1, c1, t1⟩ := ih a (by omega) (by omega) D1 hP1
    obtain ⟨f2, c2, t2⟩ := ih b (by omega) (by omega) D2 hP2
    obtain ⟨fS, cS⟩ := card_sumD hP1 hP2 f1 f2
    have cD : D.roots.ncard = D1.roots.ncard + D2.roots.ncard := by rw [← he.ncard, cS]
    refine ⟨he.finite_iff.1 fS, by omega, fun h => ?_⟩
    rcases t1 (by omega) with h0 | ⟨g1, -⟩
    · omega
    · have := card_eq_of_equiv g1
      omega

/-! ## 5. The frame -/

/-- **An integral lattice of `ℚ⁴` with 24 vectors of norm 2 contains simple roots of type `D₄`.** -/
theorem frame4 {N : AddSubgroup V4} (hint : ∀ x ∈ N, ∀ y ∈ N, ∃ z : ℤ, x ⬝ᵥ y = z) (hfin : (roots4 N).Finite)
    (hcard : (roots4 N).ncard = 24) :
    ∃ β : Fin 4 → V4, (∀ i, β i ∈ N) ∧ ∀ i j, β i ⬝ᵥ β j = ((dDiag 4).cartan i j : ℚ) := by
  let P : V4 →ₗ[ℚ] (Fin 16 → ℚ) := pad ∘ₗ J ∘ₗ LinearMap.inl ℚ V4 V4
  have hP : ∀ x y, P x ⬝ᵥ P y = 2 * (x ⬝ᵥ y) := fun x y => by
    show pad (J (x, 0)) ⬝ᵥ pad (J (y, 0)) = _
    rw [pad_dot, J_dot]
    simp
  have hPi : Function.Injective P := fun x y h =>
    congrArg Prod.fst (J_injective (pad_injective h) : ((x, 0) : V4 × V4) = (y, 0))
  have himg : rootsOf (N.map P.toAddMonoidHom) = P '' roots4 N := by
    ext r
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hr⟩
      have : 2 * (x ⬝ᵥ x) = 4 := (hP x x).symm.trans hr
      exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hr⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hP x x).trans (by rw [hr]; norm_num)⟩
  obtain ⟨S⟩ := simpleRootsExist (N.map P.toAddMonoidHom)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨t, ht⟩ := hint x hx y hy
      exact ⟨t, (hP x y).trans (by rw [ht])⟩)
    (himg ▸ hfin.image _)
  have hmem : ∀ i, ∃ x ∈ N, P x = S.α i := fun i => (S.mem i).1
  choose β hβN hβ using hmem
  have hn : S.n ≤ 4 := by
    have hi : LinearIndependent ℚ β := by
      refine LinearIndependent.of_comp P ?_
      rw [show (P : V4 → Fin 16 → ℚ) ∘ β = S.α from funext hβ]
      exact S.indep
    simpa using hi.fintype_card_le_finrank
  obtain ⟨hDf, hle, ht⟩ := main4 S.n hn S.D S.posDef
  have h24 := S.ncard_le hDf
  rw [himg, Set.ncard_image_of_injective _ hPi, hcard] at h24
  rcases ht (by omega) with h0 | ⟨e, he⟩
  · omega
  · refine ⟨fun i => β (e i), fun i => hβN _, fun i j => ?_⟩
    have h := hP (β (e i)) (β (e j))
    rw [hβ, hβ, S.gram, he.cartan] at h
    linarith

theorem cartan_d4 : (dDiag 4).cartan = !![2, -1, 0, 0; -1, 2, -1, -1; 0, -1, 2, 0; 0, -1, 0, 2] := by decide

end RH.WittEight

#print axioms RH.WittEight.dot_comb
#print axioms RH.WittEight.eq_comb
#print axioms RH.WittEight.even_of_mem
#print axioms RH.WittEight.mem_of_even
#print axioms RH.WittEight.norm_int
#print axioms RH.WittEight.J_apply
#print axioms RH.WittEight.J_dot
#print axioms RH.WittEight.J_injective
#print axioms RH.WittEight.J_surjective
#print axioms RH.WittEight.glue_int
#print axioms RH.WittEight.glue_even
#print axioms RH.WittEight.glue_dual
#print axioms RH.WittEight.glue_good
#print axioms RH.WittEight.glue_isIsom
#print axioms RH.WittEight.norm_nonneg4
#print axioms RH.WittEight.wn_J
#print axioms RH.WittEight.roots_right
#print axioms RH.WittEight.roots_left
#print axioms RH.WittEight.wn_cases
#print axioms RH.WittEight.card_eq
#print axioms RH.WittEight.main4
#print axioms RH.WittEight.frame4
#print axioms RH.WittEight.cartan_d4
