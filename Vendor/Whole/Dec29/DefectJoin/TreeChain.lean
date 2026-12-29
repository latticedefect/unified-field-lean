import Vendor.Whole.Dec29.DeuringCount.PZCore
import Vendor.Whole.Dec25.PositiveGeometry.PenroseLenses

/-!
# Every amplituhedron triangulation is a chain of Popa–Zagier tree triangles

Tom, 2026-12-29: "yeah its the defect on the amplitudehedron", "Yes, after Deuring".

**What the tree had**, used by name. On the amplituhedron side (`RH.PositiveGeometry`): the triangulations `Tri` of a polygon,
their vectors `Tri.vec u w` (a new vertex is the sum of the two it is put between; the left subpolygon is read on the base
`(u, u + w)`, the right on `(u + w, w)`), the bracket `dt`, the number of triangles at a vertex `Tri.count`, and `dt_pos`,
`vec_left`, `vec_right`, `vec_one`, `vec_last`, `vec_rec` (`v_j + v_{j+2} = count_{j+1} v_{j+1}`), `tri_bench` (the bench is `−1`).
On the Deuring side (`RH.DeuringCount`, Popa–Zagier): matrices `Quad`, the moves `mulS`, `mulT`, `mulT'` (right
multiplication by `S`, `T`, `T'`), the tree `T⁺` (`inTP`, root `rootU`, `inTP_mulT`, `inTP_mulT'`).

The join is one observation: **`Tri.vec`'s recursion is Popa–Zagier's descent in `T⁺`, on the columns of the matrix.** For
`γ = quadOf u w`, the matrix with columns `u`, `w`, `γT = quadOf u (u + w)` and `γT' = quadOf (u + w) w` (`mulT_quadOf`,
`mulT'_quadOf`).

* `nodes T γ`: one matrix for each triangle of `T`, `γ` at the top triangle, `T` into a left subpolygon and `T'` into a right one;
  `sideQuads T γ`: one for each side. `length_nodes` (`n − 2` triangles), `length_sideQuads`.
* **`sideQuads_eq`**: the side matrices are `quadOf (v_j, v_{j+1})`, the consecutive columns of the amplituhedron point.
* **`nodes_spec`**: every triangle of `T` is `ν · (∞, 1, 0)` for a node `ν = quadOf (v_i, v_k)` of the chain, its third
  vertex `v_m = v_i + v_k` (Farey's mediant); `detQ_of_mem_nodes`: all have the determinant of the base.
* **`inTP_of_mem_nodes`**, `inTP_of_mem_sideQuads`: on the base `rootU` every triangle of every triangulation is a node of
  Popa–Zagier's tree `T⁺`, and every side too.
* `cusps ν`: the three cusps `ν∞, ν1, ν0` of the triangle of `ν`. **`cusps_eq_pz`**: they are the cusps `γ∞` of Popa–Zagier's three
  triangles `Δ(νT)`, `Δ(νT')`, `Δ(νS)`. **`count_eq_cusps`**: `T.count j` is the number of tree triangles of the chain with
  `v_j` as a cusp.
* **`walk_first`, `walk_step`, `walk_last`, `walk_around`**: going round the polygon's boundary, the side matrix at a vertex `j`
  becomes the next one by `S` and then `count_j` steps `T`: `γ ↦ γ S T^{count_j}`, the parabolic of the cusp `v_j` turned by the
  number of triangles there. Once round, the start comes back as its negative: the product of the moves is `−1`, which is
  `tri_bench` (Conway–Coxeter) written in Popa–Zagier's moves.

**What it teaches.** The lens power `2 − count_j` of the amplituhedron's bench at a vertex is the exponent of the tree's parabolic
`T` at that cusp: the polygon of the amplituhedron is a finite subtree of the tree that Popa–Zagier tile with, read on the columns.

**Triviality check.** `sideQuads_eq`, `nodes_spec` and `count_eq_cusps` relate two different recursions (index bookkeeping in
`Tri.vec`, `Tri.count`; matrix moves in `nodes`), and `count_eq_cusps` needs the positivity of the minors (`dt_pos`) for the
vectors to be distinct. `walk_step` is `vec_rec` in matrices; `walk_around` uses `vec_one` and `vec_last` at the two ends of the base.
-/

set_option autoImplicit false

namespace RH.DefectJoin

open RH.DeuringCount RH.PositiveGeometry

/-! ## 1. The matrix of two columns, and the tree's moves -/

/-- The matrix `(u.1 w.1; u.2 w.2)` with columns `u`, `w`. -/
def quadOf (u w : ℤ × ℤ) : Quad := (u.1, w.1, u.2, w.2)

/-- The cusp `γ∞ = (a, c)` of Popa–Zagier's triangle `Δ(γ)`: the first column. -/
def cuspOf (γ : Quad) : ℤ × ℤ := (γ.1, γ.2.2.1)

theorem detQ_quadOf (u w : ℤ × ℤ) : detQ (quadOf u w) = dt u w := by
  simp only [detQ, quadOf, dt]; ring

theorem mulT_quadOf (u w : ℤ × ℤ) : mulT (quadOf u w) = quadOf u (u + w) := by
  simp [mulT, quadOf]

theorem mulT'_quadOf (u w : ℤ × ℤ) : mulT' (quadOf u w) = quadOf (u + w) w := by
  simp [mulT', quadOf]

theorem mulS_quadOf (u w : ℤ × ℤ) : mulS (quadOf u w) = quadOf w (-u) := by
  simp [mulS, quadOf]

theorem detQ_mulT (γ : Quad) : detQ (mulT γ) = detQ γ := by
  obtain ⟨a, b, c, d⟩ := γ; simp only [detQ, mulT]; ring

theorem detQ_mulT' (γ : Quad) : detQ (mulT' γ) = detQ γ := by
  obtain ⟨a, b, c, d⟩ := γ; simp only [detQ, mulT']; ring

/-! ## 2. The chain of a triangulation -/

/-- The tree's matrix at every triangle of `T`: `γ` at the top triangle, `γT` into the left subpolygon, `γT'` into the right. -/
def nodes : Tri → Quad → List Quad
  | .side, _ => []
  | .tri l r, γ => γ :: (nodes l (mulT γ) ++ nodes r (mulT' γ))

/-- The tree's matrix at every side of `T` other than the base. -/
def sideQuads : Tri → Quad → List Quad
  | .side, γ => [γ]
  | .tri l r, γ => sideQuads l (mulT γ) ++ sideQuads r (mulT' γ)

/-- `n − 2` triangles: `#nodes + 1 = T.sides`. -/
theorem length_nodes : ∀ (T : Tri) (γ : Quad), (nodes T γ).length + 1 = T.sides
  | .side, _ => rfl
  | .tri l r, γ => by
    have h1 := length_nodes l (mulT γ)
    have h2 := length_nodes r (mulT' γ)
    simp only [nodes, List.length_cons, List.length_append, Tri.sides]
    omega

theorem length_sideQuads : ∀ (T : Tri) (γ : Quad), (sideQuads T γ).length = T.sides
  | .side, _ => rfl
  | .tri l r, γ => by
    simp only [sideQuads, List.length_append, Tri.sides, length_sideQuads l, length_sideQuads r]

/-- **The sides of the chain are the consecutive columns of the amplituhedron point**: the matrix at side `j` is
`quadOf (v_j, v_{j+1})`. -/
theorem sideQuads_eq : ∀ (T : Tri) (u w : ℤ × ℤ),
    sideQuads T (quadOf u w) = (List.range T.sides).map fun j => quadOf (T.vec u w j) (T.vec u w (j + 1))
  | .side, u, w => by simp [sideQuads, Tri.sides, Tri.vec]
  | .tri l r, u, w => by
    have hl := l.sides_pos
    rw [sideQuads, mulT_quadOf, mulT'_quadOf, sideQuads_eq l, sideQuads_eq r, Tri.sides, List.range_add,
      List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.1 hj
      rw [Tri.vec_left (by omega), Tri.vec_left (by omega)]
    · refine List.map_congr_left fun j hj => ?_
      simp only [Function.comp_apply]
      rw [Tri.vec_right (by omega), Tri.vec_right (by omega), Nat.add_sub_cancel_left,
        show l.sides + j + 1 - l.sides = j + 1 by omega]

/-- **Every triangle of `T` is `ν · (∞, 1, 0)` for a node `ν` of the chain**: `ν = quadOf (v_i, v_k)`, and the third vertex is the
mediant `v_m = v_i + v_k`, `i < m < k`. -/
theorem nodes_spec : ∀ (T : Tri) (u w : ℤ × ℤ), ∀ ν ∈ nodes T (quadOf u w), ∃ i m k, i < m ∧ m < k ∧ k ≤ T.sides ∧
    ν = quadOf (T.vec u w i) (T.vec u w k) ∧ T.vec u w m = T.vec u w i + T.vec u w k
  | .side, _, _, ν, h => by simp [nodes] at h
  | .tri l r, u, w, ν, h => by
    have hl := l.sides_pos
    have hr := r.sides_pos
    rw [nodes, mulT_quadOf, mulT'_quadOf, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · refine ⟨0, l.sides, l.sides + r.sides, hl, by omega, le_rfl, ?_, ?_⟩
      · rw [Tri.vec_zero, show l.sides + r.sides = (Tri.tri l r).sides from rfl, Tri.vec_sides]
      · rw [Tri.vec_zero, show l.sides + r.sides = (Tri.tri l r).sides from rfl, Tri.vec_sides, Tri.vec_left le_rfl,
          l.vec_sides]
    · obtain ⟨i, m, k, him, hmk, hk, hν, hm⟩ := nodes_spec l u (u + w) ν h
      refine ⟨i, m, k, him, hmk, by simp only [Tri.sides]; omega, ?_, ?_⟩
      · rw [Tri.vec_left (by omega), Tri.vec_left hk]; exact hν
      · rw [Tri.vec_left (by omega), Tri.vec_left (by omega), Tri.vec_left hk]; exact hm
    · obtain ⟨i, m, k, him, hmk, hk, hν, hm⟩ := nodes_spec r (u + w) w ν h
      refine ⟨l.sides + i, l.sides + m, l.sides + k, by omega, by omega, by simp only [Tri.sides]; omega, ?_, ?_⟩
      · rw [Tri.vec_right (by omega), Tri.vec_right (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
        exact hν
      · rw [Tri.vec_right (by omega), Tri.vec_right (by omega), Tri.vec_right (by omega), Nat.add_sub_cancel_left,
          Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
        exact hm

/-- Every node of the chain has the determinant of the base. -/
theorem detQ_of_mem_nodes : ∀ (T : Tri) (γ : Quad), ∀ ν ∈ nodes T γ, detQ ν = detQ γ
  | .side, _, ν, h => by simp [nodes] at h
  | .tri l r, γ, ν, h => by
    rw [nodes, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · rfl
    · rw [detQ_of_mem_nodes l _ ν h, detQ_mulT]
    · rw [detQ_of_mem_nodes r _ ν h, detQ_mulT']

/-- **On the root `U` every triangle of every triangulation is a node of Popa–Zagier's tree `T⁺`.** -/
theorem inTP_of_mem_nodes : ∀ (T : Tri) (γ : Quad), inTP γ → ∀ ν ∈ nodes T γ, inTP ν
  | .side, _, _, ν, h => by simp [nodes] at h
  | .tri l r, γ, hγ, ν, h => by
    rw [nodes, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact hγ
    · exact inTP_of_mem_nodes l _ (inTP_mulT hγ) ν h
    · exact inTP_of_mem_nodes r _ (inTP_mulT' hγ) ν h

/-- And every side of it. -/
theorem inTP_of_mem_sideQuads : ∀ (T : Tri) (γ : Quad), inTP γ → ∀ s ∈ sideQuads T γ, inTP s
  | .side, _, hγ, s, h => by simp only [sideQuads, List.mem_singleton] at h; exact h ▸ hγ
  | .tri l r, γ, hγ, s, h => by
    rw [sideQuads, List.mem_append] at h
    rcases h with h | h
    · exact inTP_of_mem_sideQuads l _ (inTP_mulT hγ) s h
    · exact inTP_of_mem_sideQuads r _ (inTP_mulT' hγ) s h

/-! ## 3. Cusps and the number of triangles at a vertex -/

/-- The three cusps `ν∞, ν1, ν0` of the triangle `ν · (∞, 1, 0)`. -/
def cusps (ν : Quad) : List (ℤ × ℤ) := [(ν.1, ν.2.2.1), (ν.1 + ν.2.1, ν.2.2.1 + ν.2.2.2), (ν.2.1, ν.2.2.2)]

theorem cusps_quadOf (u w : ℤ × ℤ) : cusps (quadOf u w) = [u, u + w, w] := rfl

/-- **The three cusps of a node's triangle are the cusps of Popa–Zagier's triangles `Δ(νT)`, `Δ(νT')`, `Δ(νS)`.** -/
theorem cusps_eq_pz (ν : Quad) : cusps ν = [cuspOf (mulT ν), cuspOf (mulT' ν), cuspOf (mulS ν)] := rfl

theorem dt_self (x : ℤ × ℤ) : dt x x = 0 := by simp only [dt]; ring

/-- The vectors of a triangulation are distinct. -/
theorem vec_inj (T : Tri) {u w : ℤ × ℤ} (h : 0 < dt u w) {i j : ℕ} (hi : i ≤ T.sides) (hj : j ≤ T.sides)
    (he : T.vec u w i = T.vec u w j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have := T.dt_pos u w h i j hij hj
    rw [he, dt_self] at this
    exact absurd this (lt_irrefl _)
  · exact hij
  · have := T.dt_pos u w h j i hij hi
    rw [he, dt_self] at this
    exact absurd this (lt_irrefl _)

/-- The cusps of the chain are vertices of the polygon. -/
theorem mem_cusps (T : Tri) (u w : ℤ × ℤ) {ν : Quad} (hν : ν ∈ nodes T (quadOf u w)) {x : ℤ × ℤ} (hx : x ∈ cusps ν) :
    ∃ i ≤ T.sides, x = T.vec u w i := by
  obtain ⟨i, m, k, him, hmk, hk, rfl, hm⟩ := nodes_spec T u w ν hν
  rw [cusps_quadOf, ← hm] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨i, by omega, rfl⟩
  · exact ⟨m, by omega, rfl⟩
  · exact ⟨k, hk, rfl⟩

/-- **`T.count j` is the number of tree triangles of the chain at the cusp `v_j`.** -/
theorem count_eq_cusps : ∀ (T : Tri) (u w : ℤ × ℤ), 0 < dt u w → ∀ j ≤ T.sides,
    (nodes T (quadOf u w)).countP (fun ν => decide (T.vec u w j ∈ cusps ν)) = T.count j
  | .side, _, _, _, _, _ => by simp [nodes, Tri.count]
  | .tri l r, u, w, h, j, hj => by
    have hl := l.sides_pos
    have hr := r.sides_pos
    have hN : (Tri.tri l r).sides = l.sides + r.sides := rfl
    have hlw : 0 < dt u (u + w) := by rwa [dt_add_left]
    have hrw : 0 < dt (u + w) w := by rwa [dt_add_right]
    rw [nodes, mulT_quadOf, mulT'_quadOf, List.countP_cons, List.countP_append, Tri.count]
    -- the left subpolygon
    have eL : (nodes l (quadOf u (u + w))).countP (fun ν => decide ((Tri.tri l r).vec u w j ∈ cusps ν)) =
        if j ≤ l.sides then l.count j else 0 := by
      split_ifs with h1
      · rw [Tri.vec_left h1]; exact count_eq_cusps l u (u + w) hlw j h1
      · rw [List.countP_eq_zero]
        intro ν hν hmem
        simp only [decide_eq_true_eq] at hmem
        obtain ⟨i, hi, hx⟩ := mem_cusps l u (u + w) hν hmem
        rw [← Tri.vec_left hi] at hx
        have := vec_inj (Tri.tri l r) h (by rw [hN] at hj ⊢; exact hj) (by rw [hN]; omega) hx
        omega
    -- the right subpolygon
    have eR : (nodes r (quadOf (u + w) w)).countP (fun ν => decide ((Tri.tri l r).vec u w j ∈ cusps ν)) =
        if l.sides ≤ j then r.count (j - l.sides) else 0 := by
      split_ifs with h1
      · rw [Tri.vec_right h1]; exact count_eq_cusps r (u + w) w hrw (j - l.sides) (by rw [hN] at hj; omega)
      · rw [List.countP_eq_zero]
        intro ν hν hmem
        simp only [decide_eq_true_eq] at hmem
        obtain ⟨i, hi, hx⟩ := mem_cusps r (u + w) w hν hmem
        rw [show i = l.sides + i - l.sides by omega, ← Tri.vec_right (by omega)] at hx
        have := vec_inj (Tri.tri l r) h hj (by rw [hN]; omega) hx
        omega
    -- the top triangle
    have eT : (if decide ((Tri.tri l r).vec u w j ∈ cusps (quadOf u w)) = true then 1 else 0) =
        if j = 0 ∨ j = l.sides ∨ j = l.sides + r.sides then 1 else 0 := by
      have h0 : u = (Tri.tri l r).vec u w 0 := (Tri.vec_zero _ u w).symm
      have hm : u + w = (Tri.tri l r).vec u w l.sides := by rw [Tri.vec_left le_rfl, l.vec_sides]
      have hw : w = (Tri.tri l r).vec u w (l.sides + r.sides) := by rw [← hN, Tri.vec_sides]
      have key : (Tri.tri l r).vec u w j ∈ cusps (quadOf u w) ↔ j = 0 ∨ j = l.sides ∨ j = l.sides + r.sides := by
        rw [cusps_quadOf]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (e | e | e)
          · exact Or.inl (vec_inj _ h hj (Nat.zero_le _) (e.trans h0))
          · exact Or.inr (Or.inl (vec_inj _ h hj (by rw [hN]; omega) (e.trans hm)))
          · exact Or.inr (Or.inr (vec_inj _ h hj (by rw [hN]) (e.trans hw)))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl h0.symm
          · exact Or.inr (Or.inl hm.symm)
          · exact Or.inr (Or.inr hw.symm)
      by_cases hk : j = 0 ∨ j = l.sides ∨ j = l.sides + r.sides
      · rw [if_pos hk, if_pos (decide_eq_true (key.2 hk))]
      · rw [if_neg hk, if_neg (by simpa using fun h' => hk (key.1 h'))]
    rw [eL, eR, eT]

/-! ## 4. The walk round the boundary -/

/-- One step of the walk: `γ ↦ γ S Tᵏ`. -/
def walkStep (k : ℕ) (γ : Quad) : Quad := mulT^[k] (mulS γ)

/-- The negative of a matrix. -/
def negQ (γ : Quad) : Quad := (-γ.1, -γ.2.1, -γ.2.2.1, -γ.2.2.2)

theorem mulT_iter_quadOf (u : ℤ × ℤ) : ∀ (k : ℕ) (w : ℤ × ℤ), mulT^[k] (quadOf u w) = quadOf u (w + (k : ℤ) • u)
  | 0, w => by simp
  | k + 1, w => by
    rw [Function.iterate_succ_apply, mulT_quadOf, mulT_iter_quadOf u k]
    congr 1
    push_cast
    rw [add_smul, one_smul]
    abel

theorem walkStep_quadOf (k : ℕ) (u w : ℤ × ℤ) : walkStep k (quadOf u w) = quadOf w (-u + (k : ℤ) • w) := by
  rw [walkStep, mulS_quadOf, mulT_iter_quadOf]

/-- **Into the polygon**: from the base, read backwards as `quadOf (−w, u)`, the step `S T^{count_0}` gives the first side. -/
theorem walk_first (T : Tri) (u w : ℤ × ℤ) :
    walkStep (T.count 0) (quadOf (-w) u) = quadOf (T.vec u w 0) (T.vec u w 1) := by
  rw [walkStep_quadOf, Tri.vec_zero, Tri.vec_one, neg_neg, add_comm]

/-- **Round a vertex**: the side matrix after the vertex `j + 1` is the one before it times `S T^{count_{j+1}}`. -/
theorem walk_step (T : Tri) (u w : ℤ × ℤ) {j : ℕ} (hj : j + 1 < T.sides) :
    walkStep (T.count (j + 1)) (quadOf (T.vec u w j) (T.vec u w (j + 1))) =
      quadOf (T.vec u w (j + 1)) (T.vec u w (j + 2)) := by
  rw [walkStep_quadOf, ← T.vec_rec u w j hj]
  congr 1
  abel

/-- **Out of the polygon**: after the last vertex the walk is at `quadOf (w, −u)`, the negative of where it entered. -/
theorem walk_last (T : Tri) (u w : ℤ × ℤ) {m : ℕ} (hm : T.sides = m + 1) :
    walkStep (T.count (m + 1)) (quadOf (T.vec u w m) (T.vec u w (m + 1))) = negQ (quadOf (-w) u) := by
  rw [walkStep_quadOf, T.vec_last u w m hm, ← hm, Tri.vec_sides]
  simp [negQ, quadOf]

/-- The walk: start at the base read backwards, then one step `S T^{count_j}` at each vertex `j`. -/
def walk (T : Tri) (u w : ℤ × ℤ) : ℕ → Quad
  | 0 => quadOf (-w) u
  | j + 1 => walkStep (T.count j) (walk T u w j)

/-- **The walk visits the sides in order**: after the vertex `j` it is at the side matrix `quadOf (v_j, v_{j+1})`. -/
theorem walk_eq_side (T : Tri) (u w : ℤ × ℤ) : ∀ j, j < T.sides → walk T u w (j + 1) = quadOf (T.vec u w j) (T.vec u w (j + 1))
  | 0, _ => walk_first T u w
  | j + 1, h => by
    rw [walk, walk_eq_side T u w j (by omega)]
    exact walk_step T u w h

/-- **Once round the polygon the walk comes back to minus its start**: `γ₀ · Π_j S T^{count_j} = −γ₀`. With `dt u w = 1` the
product of the `n` moves is `−1` in `SL₂(ℤ)`: `tri_bench`, Conway and Coxeter's frieze relation, in Popa–Zagier's moves. -/
theorem walk_around (T : Tri) (u w : ℤ × ℤ) : walk T u w (T.sides + 1) = negQ (walk T u w 0) := by
  obtain ⟨m, hm⟩ : ∃ m, T.sides = m + 1 := ⟨T.sides - 1, by have := T.sides_pos; omega⟩
  have e1 : walk T u w (m + 1 + 1) = walkStep (T.count (m + 1)) (walk T u w (m + 1)) := rfl
  rw [hm, e1, walk_eq_side T u w m (by omega)]
  exact walk_last T u w hm

end RH.DefectJoin
