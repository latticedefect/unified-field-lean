import Vendor.Whole.Jan01.PlaneSeven.Frustration
import Vendor.Whole.Jan01.LevelTheta.Orders167
import Vendor.Whole.Dec18.TurokCmHartnollMp.SupersingularJ
import Mathlib.Algebra.Quaternion

/-!
# The two loops of the network's cell 12 are the golden Frobenius, and modulo 7 it is the sixth of a turn

Tom, 2027-01-01: "chase this and keep working". His receipt 87 (Sage, 2026-09-04) reads the two loops of `B₂(167)` at the cell `j = −3375` as the two elements of
norm 2 of `ℤ[(1 + √−7)/2]`, the roots of the golden Frobenius `X² + X + 2`. Here it is in Lean, on the tree's own cell.

**Used by name.** `RH.LevelTheta.shell`, `Gz`, `trv`, `brandt_two_diag` (the fifteen lattices, with the loops of the cell `i` as their vectors of norm 2);
`RH.SupersingularJ.brandt_eq_T2`, `jss_cm` (the network counts the roots of `Φ₂`, and cell 12 is `j = −3375`); `RH.AlphaDigits.rGolden`, `bFrust`.

**Proved here.**
* **Cell 12 is an order** (`emb`, `emb_mul`, `emb_norm`, `emb_trace`): the lattice `Gz 12` is a ring inside the quaternion algebra `(−7, −167)` over `ℚ`, with its norm
  and its trace. `Orders167.lean` has the lattices and says that their multiplication is not checked; for this cell it now is.
* **`loops_are_golden`**: each of the four vectors of norm 2 of cell 12 is, up to its sign, a root of `μ² − rμ + 2`, `r` the trace of the golden pair of `B₂(167)`. Two
  loops, each with two signs (`two_loops`).
* `loop_disc`: so `trace² − 4·norm = −7 = −b` for each loop of cell 12: the 7 of `144 − 7`. **`loops_everywhere`**: the network has loops at three cells only, with the
  discriminants `−4` (cell 0), `−7` (cell 12) and `−8` (cell 14).
* `phi2_diag`: on the curves' side, `Φ₂(X, X) = −(X − 1728)(X − 8000)(X + 3375)²`: one loop, one loop and two, in every characteristic.
* **`golden_root_is_turn`**: modulo 7 the golden polynomial has one root, `3`, and it is the colour of `ζ`, the sixth of a turn of the seven-colouring. `loopColour` is the
  reduction `ℤ[λ] → 𝔽₇`, `λ² + λ + 2 = 0`; `loop_is_turn`: `λ` moves the colours as a sixth of a turn does, and `−λ` goes round a corner.
* `cell_twelve_curve`: over an algebraically closed field of characteristic 167, `cm7` has the cell's invariant, and its endomorphism `ω` goes round a corner.

**Next.** `Maximal.lean`: the order of cell 12 is maximal, and is the full endomorphism ring of a supersingular curve in characteristic 167.

**Not here.** That this curve is `cm7`: both have a loop with the same equation. A map from the golden plane:
the golden vectors vanish at cell 12 (`RH.ThesisCh4.golden_vector_entries`), so the plane and the loops share the polynomial and not a vector. That `137` is the strength of
light is chapter 6's reading.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open Matrix RH.LevelTheta RH.AlphaDigits RH.JitterbugStates.Hex
open scoped Quaternion

/-! ## Cell 12 as an order -/

theorem trv_twelve (x : Fin 4 → ℤ) : trv 12 ⬝ᵥ x = -2 * x 0 - x 1 - x 3 := by
  have h : trv 12 = ![-2, -1, 0, -1] := by decide
  rw [h]
  simp [dotProduct, Fin.sum_univ_four]
  ring

theorem qf_twelve (x : Fin 4 → ℤ) : qfZ 12 x =
    2 * x 0 ^ 2 + 4 * x 1 ^ 2 + 48 * x 2 ^ 2 + 96 * x 3 ^ 2 + 2 * (x 0 * x 1 + x 0 * x 3 - x 1 * x 2 + x 1 * x 3 - 24 * (x 2 * x 3)) := by
  have h : Gz 12 = !![2, 1, 0, 1; 1, 4, -1, 1; 0, -1, 48, -24; 1, 1, -24, 96] := by decide
  rw [qfZ, h]
  simp [dotProduct, mulVec, Fin.sum_univ_four]
  ring

/-- The lattice of cell 12 in the quaternion algebra with `i² = −7`, `j² = −167`. -/
def emb (x : Fin 4 → ℤ) : ℍ[ℚ, -7, -167] :=
  ⟨-x 0 - x 1 / 2 - x 3 / 2, x 1 / 2 - x 2 / 7 + x 3 / 14, -x 3 / 2, -x 2 / 7 + x 3 / 14⟩

/-- The product in the coordinates of the lattice. -/
def prod12 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![-(x 0 * y 0) + 2 * (x 1 * y 1) - x 2 * y 1 + 24 * (x 2 * y 2) + x 3 * y 1 - 24 * (x 3 * y 2) + 48 * (x 3 * y 3),
    -(x 0 * y 1) - x 1 * y 0 - x 1 * y 1 - 24 * (x 2 * y 3) - x 3 * y 1 + 24 * (x 3 * y 2),
    -(x 0 * y 2) - x 1 * y 2 + 2 * (x 1 * y 3) - x 2 * y 0 - x 2 * y 3 - 2 * (x 3 * y 1),
    -(x 0 * y 3) - x 1 * y 2 + x 2 * y 1 - x 3 * y 0 - x 3 * y 1 - x 3 * y 3]

/-- **Cell 12 is closed under multiplication**, with whole coordinates. -/
theorem emb_mul (x y : Fin 4 → ℤ) : emb x * emb y = emb (prod12 x y) := by
  ext <;> simp [emb, prod12] <;> ring

theorem emb_one : emb ![-1, 0, 0, 0] = 1 := by
  ext <;> simp [emb]

theorem emb_add (x y : Fin 4 → ℤ) : emb (x + y) = emb x + emb y := by
  ext <;> simp [emb] <;> ring

theorem emb_neg (x : Fin 4 → ℤ) : emb (-x) = -emb x := by
  ext <;> simp [emb] <;> ring

/-- The norm of the algebra is the lattice's form. -/
theorem emb_norm (x : Fin 4 → ℤ) : emb x * star (emb x) = (((qfZ 12 x : ℤ) : ℚ) / 2 : ℚ) := by
  rw [qf_twelve]
  ext <;> simp [emb] <;> ring

/-- The trace of the algebra is the lattice's trace. -/
theorem emb_trace (x : Fin 4 → ℤ) : emb x + star (emb x) = (((trv 12 ⬝ᵥ x : ℤ) : ℚ) : ℍ[ℚ, -7, -167]) := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((trv 12 ⬝ᵥ x : ℤ) : ℚ) := ⟨_, rfl⟩
  rw [← ht]
  rw [trv_twelve] at ht
  push_cast at ht
  ext <;> simp [emb]
  linarith

/-- Each element solves `x² − (trace) x + (norm) = 0`. -/
theorem emb_square (x : Fin 4 → ℤ) :
    emb x * emb x - (((trv 12 ⬝ᵥ x : ℤ) : ℚ) : ℍ[ℚ, -7, -167]) * emb x + (((qfZ 12 x : ℤ) : ℚ) / 2 : ℚ) = 0 := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = ((trv 12 ⬝ᵥ x : ℤ) : ℚ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℚ, n = ((qfZ 12 x : ℤ) : ℚ) / 2 := ⟨_, rfl⟩
  rw [← ht, ← hn]
  rw [trv_twelve] at ht
  rw [qf_twelve] at hn
  push_cast at ht hn
  ext <;> simp [emb] <;> rw [ht] <;> (try rw [hn]) <;> ring

/-! ## The loops -/

set_option maxRecDepth 100000 in
theorem loop_traces : ∀ x ∈ shell 12 2, trv 12 ⬝ᵥ x = 1 ∨ trv 12 ⬝ᵥ x = -1 := by decide +kernel

/-- **The loops of cell 12 are the golden Frobenius**: each vector of norm 2, or its negative, solves `μ² − rμ + 2 = 0` in the quaternions, with `r` the trace of the
golden pair of `B₂(167)`. -/
theorem loops_are_golden : ∀ x ∈ shell 12 2, ∃ y, (y = x ∨ y = -x) ∧ emb y * emb y - ((rGolden : ℚ) : ℍ[ℚ, -7, -167]) * emb y + 2 = 0 := by
  intro x hx
  have hq : qfZ 12 x = 4 := by have := (mem_shell_iff 12 2 (by norm_num) x).1 hx; omega
  have hs := emb_square x
  rw [hq] at hs
  have e2 : ((((4 : ℤ) : ℚ) / 2 : ℚ) : ℍ[ℚ, -7, -167]) = 2 := by
    rw [show (((4 : ℤ) : ℚ) / 2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]; rfl
  rw [e2] at hs
  have cm : (((-1 : ℤ) : ℚ) : ℍ[ℚ, -7, -167]) = -1 := by ext <;> simp
  have c1 : (((1 : ℤ) : ℚ) : ℍ[ℚ, -7, -167]) = 1 := by ext <;> simp
  rw [rGolden_eq, cm]
  rcases loop_traces x hx with h | h
  · refine ⟨-x, Or.inr rfl, ?_⟩
    rw [h, c1] at hs
    rw [emb_neg, neg_mul_neg, neg_mul_neg]
    exact hs
  · refine ⟨x, Or.inl rfl, ?_⟩
    rw [h, cm] at hs
    exact hs

set_option maxRecDepth 100000 in
/-- **Two loops**: the network's entry at cell 12 is 2, and the four vectors of norm 2 are two, each with two signs. -/
theorem two_loops : RH.Thesis.Framework.Brandt.B167 12 12 = 2 ∧ (shell 12 2).card = 4 ∧ (∀ x ∈ shell 12 2, -x ∈ shell 12 2 ∧ -x ≠ x) := by decide +kernel

/-- **The discriminant of each loop of cell 12 is `−b`**: the 7 of `144 − 7`. -/
theorem loop_disc : ∀ x ∈ shell 12 2, (trv 12 ⬝ᵥ x) ^ 2 - 4 * 2 = -bFrust := by
  intro x hx
  rw [bFrust_eq]
  rcases loop_traces x hx with h | h <;> rw [h] <;> norm_num

set_option maxRecDepth 100000 in
/-- **The network has loops at three cells only**, with the discriminants `−4`, `−7` and `−8`. -/
theorem loops_everywhere : ∀ i, ∀ x ∈ shell i 2,
    (i = 0 ∧ (trv i ⬝ᵥ x) ^ 2 - 8 = -4) ∨ (i = 12 ∧ (trv i ⬝ᵥ x) ^ 2 - 8 = -7) ∨ (i = 14 ∧ (trv i ⬝ᵥ x) ^ 2 - 8 = -8) := by decide +kernel

/-- **The loops on the curves' side**: a curve is joined to itself by a step of degree 2 at `j = 1728`, at `8000`, and twice at `−3375`. -/
theorem phi2_diag {K : Type*} [Field K] (X : K) : RH.SheetSwap.phi2 X X = -((X - 1728) * (X - 8000) * (X + 3375) ^ 2) := by
  unfold RH.SheetSwap.phi2
  ring

/-! ## The loop on the colours -/

/-- **Modulo 7 the golden polynomial has one root, and it is the colour of a sixth of a turn.** -/
theorem golden_root_is_turn (m : ZMod 7) : m ^ 2 - (rGolden : ZMod 7) * m + 2 = 0 ↔ m = colour ζ := by
  rw [rGolden_eq]; revert m; decide

/-- The reduction of `ℤ[λ]`, `λ² = −2 − λ`, to the seven colours. -/
def loopColour : QuadraticAlgebra ℤ (-2) (-1) →+* ZMod 7 where
  toFun z := (z.re : ZMod 7) + 3 * (z.im : ZMod 7)
  map_one' := by
    change ((1 : ℤ) : ZMod 7) + 3 * ((0 : ℤ) : ZMod 7) = 1
    decide
  map_zero' := by
    change ((0 : ℤ) : ZMod 7) + 3 * ((0 : ℤ) : ZMod 7) = 0
    decide
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; push_cast; ring
  map_mul' z w := by
    have h7 : (7 : ZMod 7) = 0 := by decide
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination (-2 * (z.im : ZMod 7) * (w.im : ZMod 7)) * h7

/-- **The golden loop moves the colours as a sixth of a turn does**, and its negative takes `1 → 4 → 2 → 1`, round a corner. -/
theorem loop_is_turn : (∀ z : EZ, loopColour ⟨0, 1⟩ * colour z = colour (ζ * z)) ∧
    ({1, loopColour (-⟨0, 1⟩), loopColour (-⟨0, 1⟩) ^ 2} : Finset (ZMod 7)) = squares 0 := by
  constructor
  · intro z
    rw [colour_turn]; congr 1
  · decide

/-- **Cell 12 is the curve `cm7`**: the cell's invariant is `−3375`, in characteristic 167 the curve has it, and its endomorphism of degree 2 goes round a corner. -/
theorem cell_twelve_curve {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 167] :
    RH.SupersingularJ.jss 12 = -3375 ∧ ∃ _ : (RH.OggShtuka.cm7 κ).IsElliptic, (RH.OggShtuka.cm7 κ).j = -3375 ∧
      ∃ (ω : (RH.OggShtuka.cm7 κ).toAffine.Point →+ (RH.OggShtuka.cm7 κ).toAffine.Point) (Q : (RH.OggShtuka.cm7 κ).toAffine.Point),
        (∀ P, ω (ω P) + (2 : ℤ) • P = ω P) ∧ addOrderOf Q = 7 ∧ ∀ c, ω (at_colour Q c) = at_colour Q (4 * c) := by
  have : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have hE : (RH.OggShtuka.cm7 κ).IsElliptic := RH.OggShtuka.cm7_isElliptic (p := 167) (by norm_num) (by norm_num)
  have h2 : (2 : κ) ≠ 0 := RH.OggShtuka.two_ne_zero_of_charP (p := 167) (by norm_num)
  obtain ⟨ω, Q, -, h1, h7, h4, -⟩ := loop_turns_corner (κ := κ) h2
  exact ⟨RH.SupersingularJ.jss_cm.2.2.2.1, hE, RH.OggShtuka.cm7_j h2 RH.OggShtuka.cm7_seven_ne_zero, ω, Q, h1, h7, h4⟩

end RH.PlaneSeven
