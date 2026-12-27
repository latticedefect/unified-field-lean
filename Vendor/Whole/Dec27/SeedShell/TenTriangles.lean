import Vendor.Whole.Oct30.Lucas
import Vendor.Whole.Dec25.PositiveGeometry.LensFrobenius
import Vendor.Oct31.ThermoCore
import Vendor.Oct31.IcosianGroup

/-!
# Ten triangles: 55 is how far the strip has gone, and closed up it is the icosahedron

Tom, 2026-12-27: "with the gluing of the amplituhedron do we get the 55, 144 from shellings?", "can you figure it out geometrically mathematically".

**What the tree had**, used by name: the triangulations `Tri` of a polygon and their vectors (`Tri.vec`, a new vertex is the sum of the two it is put
between), the bracket `dt`, the golden matrix and `lucas` (`golden_char`, `trace_golden_pow`), the corner with three triangles
(`RH.LensFrobenius.corner`).

* **`zig_bracket`**: glue triangles on one at a time, turning left and right by turns. After `k` of them the bracket from the first vertex to the newest is
  the Fibonacci number `F(k + 1)`: `bracket_55_89_144` after 9, 10 and 11. `55 + 89 = 144` is the gluing rule. In the fan every such bracket is 1
  (`RH.GrassmannCluster.fan_diagonals_one`): the numbers belong to the order of gluing.
* **`displacement`**: after `2m` triangles, `m` odd, every vector of the strip has moved by `L_m` times a vector: `Fᵐ Fᵐ − 1 = L_m Fᵐ`. At ten triangles
  `((88, 55), (55, 33)) = 11 ((8, 5), (5, 3))` (`ten_triangles`). **`shell_length`**: with `n = F(2m)`, `n + ⌊nφ⌋ φ = L_m φ^(m+1)`: at `m = 5`,
  `55 + 88φ = 11 φ⁶`, the squared length of shell 55 (`RH.SeedShell.shell_fifty_five`). The 88 is 89 less the start.
* **`closed_strip`**: glue side 10 to side 0 and use both faces of every triangle. The twenty faces make a closed surface with 30 edges and 12 vertices, five
  faces at each; `is_icosahedron`: its edges are the pairs at the smallest distance among the twelve points `(0, ±1, ±φ)` and their shifts;
  `fifth_is_two`: a fifth of a turn moves every triangle two places along the strip, one golden step.
* **`closed_strip_eleven`**: in any abelian group, ten vectors round a closed strip, each the sum of the two before, are killed by 11; modulo 11 every start closes
  (`eleven_closes`), so what is left of the lattice is the `11 × 11` grid. `golden_lines`: the golden step fixes two of its lines and turns the rest with period
  five, as a fifth of a turn does with the icosahedron's vertices.

**Triviality check.** `displacement` is Cayley and Hamilton's theorem for `Fᵐ`. `closed_strip` is a finite check on a list written down here; that the closed
strip is the Fibonacci manifold of the figure-eight knot (Helling, Kim and Mennicke) is classical and not used. `fifth_is_two` and `golden_lines` are the same
rotation in two pictures; no map between the grid's lines and the vertices is given beyond that.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SeedShell

open RH.PositiveGeometry Real

/- The grh-compact port makes the classical instances global; keep the computable ones for the kernel. -/
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### Gluing in zigzag -/

/-- The zigzag: `k` triangles, each glued on the side the last one made, turning by turns. `true` starts to the right. -/
def zig : Bool → ℕ → Tri
  | _, 0 => .side
  | true, k + 1 => .tri .side (zig false k)
  | false, k + 1 => .tri (zig true k) .side

/-- The place of the newest vertex along the boundary. -/
def tip : Bool → ℕ → ℕ
  | true, 0 => 1
  | false, 0 => 0
  | true, k + 1 => 1 + tip false k
  | false, k + 1 => tip true k

theorem zig_sides : ∀ (b : Bool) (k : ℕ), (zig b k).sides = k + 1
  | true, 0 => rfl
  | false, 0 => rfl
  | true, k + 1 => by simp only [zig, Tri.sides, zig_sides false k]; omega
  | false, k + 1 => by simp only [zig, Tri.sides, zig_sides true k]

theorem tip_le : ∀ (b : Bool) (k : ℕ), tip b k ≤ k + 1
  | true, 0 => le_rfl
  | false, 0 => Nat.zero_le _
  | true, k + 1 => by have := tip_le false k; simp only [tip]; omega
  | false, k + 1 => by have := tip_le true k; simp only [tip]; omega

theorem zig_vec : ∀ (b : Bool) (k : ℕ) (u w : ℤ × ℤ), (zig b k).vec u w (tip b k) =
    if b then (Nat.fib k : ℤ) • u + (Nat.fib (k + 1) : ℤ) • w else (Nat.fib (k + 1) : ℤ) • u + (Nat.fib k : ℤ) • w
  | true, 0, u, w => by simp [zig, tip, Tri.vec]
  | false, 0, u, w => by simp [zig, tip, Tri.vec]
  | true, k + 1, u, w => by
    rw [zig, Tri.vec_right (by simp [tip, Tri.sides]), tip, Tri.sides, Nat.add_sub_cancel_left, zig_vec false k]
    simp only [Bool.false_eq_true, if_false, if_true, Nat.fib_add_two (n := k)]
    push_cast; module
  | false, k + 1, u, w => by
    rw [zig, Tri.vec_left (by rw [zig_sides, tip]; exact tip_le true k), tip, zig_vec true k]
    simp only [Bool.false_eq_true, if_false, if_true, Nat.fib_add_two (n := k)]
    push_cast; module

/-- **The bracket from the first vertex to the newest is a Fibonacci number.** -/
theorem zig_bracket (k : ℕ) (u w : ℤ × ℤ) : dt u ((zig true k).vec u w (tip true k)) = Nat.fib (k + 1) * dt u w := by
  rw [zig_vec, if_pos rfl]
  simp only [dt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- **55, 89 and 144** after nine, ten and eleven triangles, in polygons of 11, 12 and 13 sides. -/
theorem bracket_55_89_144 :
    dt (1, 0) ((zig true 9).vec (1, 0) (0, 1) (tip true 9)) = 55 ∧ dt (1, 0) ((zig true 10).vec (1, 0) (0, 1) (tip true 10)) = 89 ∧
      dt (1, 0) ((zig true 11).vec (1, 0) (0, 1) (tip true 11)) = 144 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [zig_bracket] <;> decide

/-! ### How far the strip has gone -/

/-- One triangle of the strip: `(v, v') ↦ (v', v + v')`, written on the lattice as the golden matrix. -/
abbrev F : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- Two triangles are the corner with three triangles, the golden step. -/
theorem two_triangles : F ^ 2 = RH.LensFrobenius.corner 3 := by decide

theorem det_F_pow (m : ℕ) : (F ^ m).det = (-1) ^ m := by rw [Matrix.det_pow, Matrix.det_fin_two]; norm_num

/-- **The displacement**: after `2m` triangles, `m` odd, the strip has moved by `L_m` times what it is after `m`. -/
theorem displacement {m : ℕ} (hm : Odd m) : F ^ (2 * m) - 1 = lucas m • F ^ m := by
  have ht : (F ^ m).trace = lucas m := trace_golden_pow m
  have hd := det_F_pow m
  rw [hm.neg_one_pow] at hd
  rw [two_mul, pow_add, ← ht]
  generalize (F ^ m) = G at *
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first | linear_combination -hd | ring

/-- At ten triangles: eleven times five triangles. -/
theorem ten_triangles : F ^ 10 - 1 = !![88, 55; 55, 33] ∧ F ^ 10 - 1 = (11 : ℤ) • F ^ 5 ∧ F ^ 5 = !![8, 5; 5, 3] ∧ (F ^ 10).trace - 2 = 11 ^ 2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem lucas_same : ∀ m : ℕ, lucas m = Thermo47.lucas m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by rw [lucas, Thermo47.lucas, lucas_same m, lucas_same (m + 1)]

theorem fib_floor (m : ℕ) : ⌊(Nat.fib (2 * m) : ℝ) * goldenRatio⌋ = (Nat.fib (2 * m + 1) : ℤ) - 1 := by
  have h := fib_succ_sub_goldenRatio_mul_fib (2 * m)
  have h0 : 0 < goldenConj ^ (2 * m) := by rw [pow_mul]; have := goldenConj_ne_zero; positivity
  have h1 : goldenConj ^ (2 * m) ≤ 1 := by
    rw [pow_mul]; refine pow_le_one₀ (sq_nonneg _) ?_
    nlinarith [goldenConj_neg, neg_one_lt_goldenConj]
  rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

/-- **The squared length at shell `F(2m)`**, `m` odd: `n + ⌊nφ⌋ φ = L_m φ^(m+1)`. -/
theorem shell_length {m : ℕ} (hm : Odd m) :
    (Nat.fib (2 * m) : ℝ) + ⌊(Nat.fib (2 * m) : ℝ) * goldenRatio⌋ * goldenRatio = lucas m * goldenRatio ^ (m + 1) := by
  rw [fib_floor]
  have hL : (lucas m : ℝ) = goldenRatio ^ m + goldenConj ^ m := by
    rw [lucas_same]; exact Thermo47.lucas_binet_vendored m
  have hp : goldenRatio ^ m * goldenConj ^ m = -1 := by rw [← mul_pow, goldenRatio_mul_goldenConj, hm.neg_one_pow]
  have e := fib_succ_sub_goldenConj_mul_fib (2 * m)
  have e' := fib_succ_sub_goldenRatio_mul_fib (2 * m)
  have hs := goldenRatio_sq
  have hsum := goldenRatio_add_goldenConj
  have key : (Nat.fib (2 * m) : ℝ) + Nat.fib (2 * m + 1) * goldenRatio = goldenRatio ^ (2 * m + 1) := by
    rw [pow_succ, ← e]; linear_combination (Nat.fib (2 * m) : ℝ) * goldenRatio_mul_goldenConj
  push_cast
  rw [hL]
  calc (Nat.fib (2 * m) : ℝ) + (Nat.fib (2 * m + 1) - 1) * goldenRatio = goldenRatio ^ (2 * m + 1) - goldenRatio := by linear_combination key
    _ = (goldenRatio ^ m + goldenConj ^ m) * goldenRatio ^ (m + 1) := by
      rw [two_mul, pow_succ, pow_succ, pow_add]; linear_combination (-goldenRatio) * hp

/-- Shell 55: `55 + 88φ = 11 φ⁶`. -/
theorem length_fifty_five : (55 : ℝ) + 88 * goldenRatio = 11 * goldenRatio ^ 6 := by
  have h := shell_length (m := 5) (by decide)
  rw [fib_floor] at h
  have e1 : Nat.fib (2 * 5) = 55 := by decide
  have e2 : Nat.fib (2 * 5 + 1) = 89 := by decide
  have e3 : lucas 5 = 11 := by decide
  rw [e1, e2, e3] at h
  push_cast at h; linear_combination h

/-! ### The strip closed up -/

/-- The upper ring `1 … 5` and the lower ring `6 … 10`; the poles are `0` and `11`. -/
def up (j : ℕ) : Fin 12 := Fin.ofNat 12 (1 + j % 5)
/-- The lower ring. -/
def lo (j : ℕ) : Fin 12 := Fin.ofNat 12 (6 + j % 5)

/-- The front of triangle `i`: from its first corner, side `i` to the second, side `i + 1` on to the third, side `i + 2` straight there. -/
def front (i : ℕ) : Fin 12 × Fin 12 × Fin 12 := if i % 2 = 0 then (0, up (i / 2), up (i / 2 + 1)) else (up ((i + 1) / 2), lo ((i + 1) / 2), up ((i + 1) / 2 + 1))

/-- The back of triangle `i`. -/
def back (i : ℕ) : Fin 12 × Fin 12 × Fin 12 := if i % 2 = 0 then (lo (i / 2), up (i / 2 + 1), lo (i / 2 + 1)) else (11, lo (i / 2), lo (i / 2 + 1))

/-- The three sides of a face with their places on the strip, modulo ten. -/
def labels (i : ℕ) (t : Fin 12 × Fin 12 × Fin 12) : List ((Fin 12 × Fin 12) × ℕ) :=
  [((t.1, t.2.1), i % 10), ((t.2.1, t.2.2), (i + 1) % 10), ((t.1, t.2.2), (i + 2) % 10)]

/-- All sides of the twenty faces. -/
def allLabels : List ((Fin 12 × Fin 12) × ℕ) := (List.range 10).flatMap fun i => labels i (front i) ++ labels i (back i)

/-- The boundary of a face, walked round: the front one way, the back the other. -/
def walk (fwd : Bool) (t : Fin 12 × Fin 12 × Fin 12) : List (Fin 12 × Fin 12) :=
  if fwd then [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] else [(t.2.1, t.1), (t.2.2, t.2.1), (t.1, t.2.2)]

/-- All boundaries. -/
def allWalks : List (Fin 12 × Fin 12) := (List.range 10).flatMap fun i => walk true (front i) ++ walk false (back i)

/-- The faces. -/
def allFaces : List (Fin 12 × Fin 12 × Fin 12) := (List.range 10).flatMap fun i => [front i, back i]

/-- **The closed strip**: twenty different faces; every edge is walked once each way, so the faces close up with two at each edge; 30 edges, 12 vertices, five faces at
each vertex, `12 − 30 + 20 = 2`; and every edge has one place on the strip, whichever face it is read from, three edges to a place. -/
theorem closed_strip :
    allFaces.length = 20 ∧ allFaces.Nodup ∧ allWalks.length = 2 * 30 ∧ allWalks.Nodup ∧ (∀ e ∈ allWalks, (e.2, e.1) ∈ allWalks) ∧
      (∀ v : Fin 12, (allFaces.filter fun t => t.1 = v ∨ t.2.1 = v ∨ t.2.2 = v).length = 5) ∧
      (∀ x ∈ allLabels, ∀ y ∈ allLabels, (x.1 = y.1 → x.2 = y.2) ∧ x.1 ≠ (y.1.2, y.1.1)) ∧
      ∀ k < 10, ((allLabels.filter fun x => x.2 = k).map Prod.fst).dedup.length = 3 := by
  decide +kernel

/-- A fifth of a turn about the poles. -/
def fifthTurn (v : Fin 12) : Fin 12 := if v = 0 ∨ v = 11 then v else if v.val ≤ 5 then up v.val else lo (v.val - 5)

/-- **A fifth of a turn is two triangles**, one golden step along the strip. -/
theorem fifth_is_two : ∀ i < 10, front ((i + 2) % 10) = (fifthTurn (front i).1, fifthTurn (front i).2.1, fifthTurn (front i).2.2) ∧
    back ((i + 2) % 10) = (fifthTurn (back i).1, fifthTurn (back i).2.1, fifthTurn (back i).2.2) := by
  decide +kernel

/-- The twelve points `(0, ±1, ±φ)` and their shifts, `(a, b)` for `a + bφ`, in the order of the strip's vertices. -/
def spot : Fin 12 → GoldenIcosian.Z2 × GoldenIcosian.Z2 × GoldenIcosian.Z2 :=
  ![((0, 0), (1, 0), (0, 1)), ((0, 1), (0, 0), (1, 0)), ((1, 0), (0, 1), (0, 0)), ((-1, 0), (0, 1), (0, 0)), ((0, -1), (0, 0), (1, 0)), ((0, 0), (-1, 0), (0, 1)),
    ((0, 1), (0, 0), (-1, 0)), ((0, 0), (1, 0), (0, -1)), ((0, -1), (0, 0), (-1, 0)), ((-1, 0), (0, -1), (0, 0)), ((1, 0), (0, -1), (0, 0)), ((0, 0), (-1, 0), (0, -1))]

/-- The inner product of two of them, as `a + bφ`. -/
def spotDot (v w : Fin 12) : GoldenIcosian.Z2 :=
  GoldenIcosian.cm (spot v).1 (spot w).1 + GoldenIcosian.cm (spot v).2.1 (spot w).2.1 + GoldenIcosian.cm (spot v).2.2 (spot w).2.2

/-- **It is the icosahedron**: two vertices are joined exactly when their points have inner product `φ`, the largest there is between different ones. -/
theorem is_icosahedron : (∀ v w, (v, w) ∈ allWalks ↔ spotDot v w = (0, 1)) ∧ Function.Injective spot ∧
    ∀ v w, spotDot v w ∈ [((2, 1) : ℤ × ℤ), (0, 1), (0, -1), (-2, -1)] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### What is left of the lattice: eleven by eleven -/

/-- **Ten vectors round a closed strip are killed by 11.** -/
theorem closed_strip_eleven {A : Type*} [AddCommGroup A] (x : ℕ → A) (h : ∀ i, x (i + 2) = x i + x (i + 1)) (hc : ∀ i, x (i + 10) = x i) (i : ℕ) :
    (11 : ℤ) • x i = 0 := by
  have h2 := h i; have h3 := h (i + 1); have h4 := h (i + 2); have h5 := h (i + 3); have h6 := h (i + 4); have h7 := h (i + 5)
  have h8 := h (i + 6); have h9 := h (i + 7); have h10 := h (i + 8); have h11 := h (i + 9)
  have c0 := hc i; have c1 := hc (i + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 c0 c1
  have e10 : x (i + 10) = (34 : ℤ) • x i + (55 : ℤ) • x (i + 1) := by rw [h10, h9, h8, h7, h6, h5, h4, h3, h2]; module
  have e11 : x (i + 11) = (55 : ℤ) • x i + (89 : ℤ) • x (i + 1) := by rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2]; module
  have a : (33 : ℤ) • x i + (55 : ℤ) • x (i + 1) = 0 := by
    have := e10.symm.trans c0; rw [← sub_eq_zero] at this; rw [← this]; module
  have b : (55 : ℤ) • x i + (88 : ℤ) • x (i + 1) = 0 := by
    have := e11.symm.trans (by simpa only [Nat.add_assoc, Nat.reduceAdd] using c1); rw [← sub_eq_zero] at this; rw [← this]; module
  calc (11 : ℤ) • x i = (5 : ℤ) • ((55 : ℤ) • x i + (88 : ℤ) • x (i + 1)) - (8 : ℤ) • ((33 : ℤ) • x i + (55 : ℤ) • x (i + 1)) := by module
    _ = 0 := by rw [a, b]; simp

/-- Modulo 11 the strip closes after ten triangles, whatever the start. -/
theorem eleven_closes : (F ^ 10).map (Int.cast : ℤ → ZMod 11) = 1 := by decide

/-- The golden step on the `11 × 11` grid. -/
def goldStep (v : ZMod 11 × ZMod 11) : ZMod 11 × ZMod 11 := (2 * v.1 + v.2, v.1 + v.2)

/-- **Two lines stay, the others go round in fives**: on the `11 × 11` grid the golden step has period five on every point but the origin, and it keeps exactly the two
lines `x = 8y` and `x = 4y`, the two roots of `x² = x + 1`. -/
theorem golden_lines : (∀ v, (goldStep^[5]) v = v) ∧ (∀ v, goldStep v = v → v = 0) ∧
    ∀ v, (goldStep v).1 * v.2 = (goldStep v).2 * v.1 ↔ v.1 = 8 * v.2 ∨ v.1 = 4 * v.2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end RH.SeedShell

end
