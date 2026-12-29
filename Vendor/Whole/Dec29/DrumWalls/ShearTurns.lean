import Vendor.Whole.Dec29.DrumWalls.NodesBlock
import Vendor.Whole.Dec29.DedekindSum.Formula

/-!
# The billiard's shears turn the cell: each shear carries the stage `t` to `1/t`, and at the cuboctahedron they are the cube's 24 turns, fixing seven

**Status: speculative and exploratory** (Tom, 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"). The theorems below are proved mathematics; every reading of them as `α`, light, a share of the coupling or the electromagnetic force is a guess, not a result.

Tom, 2026-12-29: "Prove the shear. Lean: the billiard's two shears turn the contacts as the cube's 24 turns, fixing that seven"; "you do realize the geometry changes with every
cycle it goes up"; "no I'm just saying it changes".

**What the tree had**, used here by name: the billiard's two shears `shT = (1 1; 0 1)`, `shR = (1 0; 1 1)` and its era matrices `Am`, `Pm` (`RH.DedekindSum`,
`RH.GravityLaw.ClassicalLimit`), the alternating sum of the eras as the linking number of a cycle with the trefoil (`RH.EraKnot.era_dedekind`, `RH.DedekindSum.ghys_dedekind`), the
jitterbug's stages as the contacts stretched (`RH.SeedShell.stretch`, `stretch_stage`, `stretch_move`), and the cube's moves on the pair patterns (`RH.DrumWalls`).

**The turn of a matrix.** A matrix of determinant one, read modulo 4, permutes the six points of the line over `ℤ/4`; these are the six faces of the cube, `[1:0], [1:2]` the two
faces across `x`, `[0:1], [2:1]` across `y`, `[1:1], [1:3]` across `z` (`face`). So every matrix of determinant one turns the cube (`turnOf`, `turnOf_rot`), products go to
products (`turnOf_mul`), and every one of the 24 turns comes from a product of the two shears (`onto_turns`). **`shears_turn`**: `shT` is the quarter turn about `x`, `shR` the quarter
turn about `y`.

**The geometry changes.** The jitterbug's cell at the stage `t` is the twelve contacts stretched by `t`.
* **`shear_flips`**: each shear carries the cell at the stage `t` onto the cell at the stage `1/t`, made `t` times larger, contact to contact: every move that reverses the order of
  the axes does (`stretch_flip`). The icosahedron at `φ` goes to the one at `1/φ`, the octahedron to the octahedron the other way up.
* **`cycle_stage`**: a cycle of the billiard turns the cell back to its own stage when its linking number with the trefoil is even, and to the stage `1/t` when it is odd
  (`cycle_parity`: the sign of the cycle's turn is `(−1)^k`, `k` the alternating sum of the eras).
* So the only stage the shears keep is the one equal to its own reciprocal, `t = 1`: the cuboctahedron. There, and only there, the shears are symmetries of one cell.

**The cuboctahedron.** **`shears_fix_seven`**: a pattern on the 144 pairs is left in place by both shears exactly when it is left in place by all 24 turns, the patterns with no sign
and the handed ones, `5 + 2 = 7` dimensions (`shears_fix_dim`); every cycle of the billiard then leaves them in place (`cycle_fixes`).

**What it teaches.** The billiard and the jitterbug are one motion read twice. A shear of the billiard is a quarter turn of the cube, and a quarter turn of the cube is the jitterbug
run through its middle: stage `t` to stage `1/t`. The billiard's era words step the cell back and forth between `t` and `1/t`, and whether a cycle comes back to the same stage is
the parity of its knotting with the trefoil, the number Dedekind's formula reads off the matrix. Only at the cuboctahedron does the geometry not change.

**Triviality check.** The finite checks are kernel `decide` over the 48 matrices of determinant one modulo 4 and the 48 moves; that a matrix's turn depends only on it modulo 4,
that turns multiply, and the flip of the stretched contacts are proved by hand from them. The map from `SL₂(ℤ)` onto the cube's turns through `PSL₂(ℤ/4) ≅ S₄` is classical.
That the shear is light's turning is a reading.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DrumWalls

open Finset RH.TwelveRound RH.GravityLaw.ClassicalLimit RH.DedekindSum

/- The grh-compact port makes the classical instances global; keep the computable ones for the kernel. -/
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### The turn of a matrix, modulo 4 -/

/-- A `2 × 2` matrix over `ℤ/4`. -/
abbrev M4 := Matrix (Fin 2) (Fin 2) (ZMod 4)

/-- A matrix read modulo 4. -/
def red (M : M2) : M4 := fun i j => (M i j : ZMod 4)

theorem red_mul (M N : M2) : red (M * N) = red M * red N := by
  ext i j; simp [red, Matrix.mul_apply, Fin.sum_univ_two]

/-- The determinant, modulo 4. -/
def det4 (A : M4) : ZMod 4 := A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- Determinant one. -/
def Det1 (M : M2) : Prop := M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1

theorem red_det {M : M2} (h : Det1 M) : det4 (red M) = 1 := by
  have := congrArg (Int.cast : ℤ → ZMod 4) h; push_cast at this; simpa [det4, red] using this

theorem det1_mul {M N : M2} (hM : Det1 M) (hN : Det1 N) : Det1 (M * N) := by
  unfold Det1 at *; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (N 0 0 * N 1 1 - N 0 1 * N 1 0) * hM + hN

/-- The unit vectors. -/
def ev (i : Fin 3) : Fin 3 → ℤ := fun j => if j = i then 1 else 0

/-- **The face of the cube a point of the line over `ℤ/4` is**: `[1:0], [1:2]` across `x`, `[0:1], [2:1]` across `y`, `[1:1], [1:3]` across `z`. -/
def face (w0 w1 : ZMod 4) : Fin 3 → ℤ :=
  if w0.val % 2 = 1 ∧ w1.val % 2 = 0 then (if w1 = 0 then ev 0 else -ev 0)
  else if w0.val % 2 = 0 ∧ w1.val % 2 = 1 then (if w0 = 0 then ev 1 else -ev 1)
  else if w0 = w1 then ev 2 else -ev 2

/-- The points of the faces `+x`, `+y`, `+z`. -/
def base : Fin 3 → ZMod 4 × ZMod 4 := ![(1, 0), (0, 1), (1, 1)]

/-- Where the matrix sends the face `+e_j`. -/
def img (A : M4) (j : Fin 3) : Fin 3 → ℤ := face (A 0 0 * (base j).1 + A 0 1 * (base j).2) (A 1 0 * (base j).1 + A 1 1 * (base j).2)

/-- The turn of space with those columns. -/
def lin (A : M4) (v : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => ∑ j, v j * img A j i

/-- Every matrix of determinant one modulo 4 turns the cube: its columns are those of a turn. -/
theorem turn_exists : ∀ A : M4, det4 A = 1 → ∃ g : Move, chi 3 g = 1 ∧ ∀ j, img A j = move g (ev j) := by decide +kernel

/-- Turns multiply, on the faces. -/
theorem turn_mul : ∀ A B : M4, det4 A = 1 → det4 B = 1 → ∀ j, img (A * B) j = lin A (img B j) := by decide +kernel

/-- A move is known by where it sends the three axes. -/
theorem faithful : ∀ g h : Move, (∀ j, move g (ev j) = move h (ev j)) → g = h := by decide +kernel

theorem move_lin (g : Move) (v : Fin 3 → ℤ) : move g v = fun i => ∑ j, v j * move g (ev j) i := by
  funext i
  simp only [move, ev, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (g.1 i)]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

instance (M : M2) : Decidable (Det1 M) := inferInstanceAs (Decidable (_ = _))

/-- **The turn of a matrix of determinant one.** -/
def turnOf (M : M2) : Move := if h : Det1 M then (turn_exists _ (red_det h)).choose else one

theorem turnOf_spec {M : M2} (h : Det1 M) : chi 3 (turnOf M) = 1 ∧ ∀ j, img (red M) j = move (turnOf M) (ev j) := by
  rw [turnOf, dif_pos h]; exact (turn_exists _ (red_det h)).choose_spec

/-- It is a turn, determinant one. -/
theorem turnOf_rot {M : M2} (h : Det1 M) : chi 3 (turnOf M) = 1 := (turnOf_spec h).1

theorem turnOf_lin {M : M2} (h : Det1 M) (v : Fin 3 → ℤ) : lin (red M) v = move (turnOf M) v := by
  rw [move_lin]; funext i; simp only [lin, (turnOf_spec h).2]

/-- **Products go to products.** -/
theorem turnOf_mul {M N : M2} (hM : Det1 M) (hN : Det1 N) : turnOf (M * N) = mul (turnOf M) (turnOf N) := by
  apply faithful; intro j
  rw [← (turnOf_spec (det1_mul hM hN)).2 j, red_mul, turn_mul _ _ (red_det hM) (red_det hN), (turnOf_spec hN).2 j, turnOf_lin hM, move_mul]

/-! ### The two shears -/

/-- The quarter turn about `x`: `(x, y, z) ↦ (x, −z, y)`. -/
def qT : Move := (Equiv.swap 1 2, ![1, -1, 1])
/-- The quarter turn about `y`: `(x, y, z) ↦ (−z, y, x)`. -/
def qR : Move := (Equiv.swap 0 2, ![-1, 1, 1])

theorem det_shT : Det1 shT := by simp [Det1, shT]
theorem det_shR : Det1 shR := by simp [Det1, shR]

/-- **The shears are the two quarter turns**: `shT` about `x`, `shR` about `y`. -/
theorem shears_turn : turnOf shT = qT ∧ turnOf shR = qR := by
  constructor
  · apply faithful; intro j; rw [← (turnOf_spec det_shT).2 j]; revert j; decide +kernel
  · apply faithful; intro j; rw [← (turnOf_spec det_shR).2 j]; revert j; decide +kernel

theorem turnOf_one : turnOf 1 = one := by
  have h : Det1 (1 : M2) := by simp [Det1]
  apply faithful; intro j; rw [← (turnOf_spec h).2 j]; revert j; decide +kernel

/-- A move done `n` times. -/
def mpow (q : Move) : ℕ → Move
  | 0 => one
  | n + 1 => mul q (mpow q n)

theorem det1_pow {M : M2} (h : Det1 M) : ∀ n : ℕ, Det1 (M ^ n)
  | 0 => by simp [Det1]
  | n + 1 => by rw [pow_succ']; exact det1_mul h (det1_pow h n)

theorem turnOf_pow {M : M2} (h : Det1 M) : ∀ n : ℕ, turnOf (M ^ n) = mpow (turnOf M) n
  | 0 => by rw [pow_zero, turnOf_one]; rfl
  | n + 1 => by rw [pow_succ', turnOf_mul h (det1_pow h n), turnOf_pow h n]; rfl

/-- The 24 turns are words in the two quarter turns. -/
theorem words : ∀ g : Move, chi 3 g = 1 → ∃ a b c : Fin 4, g = mul (mpow qT a) (mul (mpow qR b) (mpow qT c)) := by decide +kernel

/-- **Every one of the 24 turns is the turn of a product of the billiard's two shears.** -/
theorem onto_turns (g : Move) (hg : chi 3 g = 1) : ∃ M : M2, Det1 M ∧ turnOf M = g := by
  obtain ⟨a, b, c, rfl⟩ := words g hg
  refine ⟨shT ^ (a : ℕ) * (shR ^ (b : ℕ) * shT ^ (c : ℕ)), det1_mul (det1_pow det_shT _) (det1_mul (det1_pow det_shR _) (det1_pow det_shT _)), ?_⟩
  rw [turnOf_mul (det1_pow det_shT _) (det1_mul (det1_pow det_shR _) (det1_pow det_shT _)), turnOf_mul (det1_pow det_shR _) (det1_pow det_shT _)]
  simp only [turnOf_pow det_shT, turnOf_pow det_shR, shears_turn.1, shears_turn.2]

/-! ### The geometry changes: stage `t` to stage `1/t` -/

open RH.SeedShell in
/-- The finite fact behind the flip: a move that reverses the order of the axes moves the stretched coordinate of a contact to an unstretched place, and back. -/
theorem zero_swap : ∀ g : Move, Equiv.Perm.sign g.1 = -1 → ∀ c ∈ contacts 2, ∀ i, c (g.1 i) ≠ 0 → (c (g.1 i + 2) = 0 ↔ move g c (i + 2) ≠ 0) := by decide +kernel

open RH.SeedShell in
/-- **A move that reverses the order of the axes carries the stage `t` to the stage `1/t`**, made `t` times larger, contact to contact. -/
theorem stretch_flip {t : ℝ} (ht : t ≠ 0) (g : Move) (hg : Equiv.Perm.sign g.1 = -1) (c : Fin 3 → ℤ) (hc : c ∈ contacts 2) :
    moveR g (stretch t c) = t • stretch t⁻¹ (move g c) := by
  funext i
  simp only [moveR, stretch, Pi.smul_apply, smul_eq_mul]
  have hm : (move g c i : ℝ) = (g.2 i : ℤ) * c (g.1 i) := by simp [move]
  by_cases h0 : c (g.1 i) = 0
  · have : move g c i = 0 := by simp [move, h0]
    simp [h0, this]
  · have key := zero_swap g hg c hc i h0
    by_cases h2 : c (g.1 i + 2) = 0
    · have h3 : move g c (i + 2) ≠ 0 := key.1 h2
      rw [if_pos h2, if_neg h3, hm]; field_simp
    · have h3 : move g c (i + 2) = 0 := not_not.1 (mt key.2 h2)
      rw [if_neg h2, if_pos h3, hm]; ring

theorem sign_qT : Equiv.Perm.sign qT.1 = -1 := by decide
theorem sign_qR : Equiv.Perm.sign qR.1 = -1 := by decide

open RH.SeedShell in
/-- **Each shear carries the cell at the stage `t` onto the cell at the stage `1/t`**, `t` times larger, contact to contact. -/
theorem shear_flips {t : ℝ} (ht : t ≠ 0) :
    (∀ c ∈ contacts 2, moveR (turnOf shT) (stretch t c) = t • stretch t⁻¹ (move (turnOf shT) c)) ∧
      (∀ c ∈ contacts 2, moveR (turnOf shR) (stretch t c) = t • stretch t⁻¹ (move (turnOf shR) c)) ∧
      (∀ v ∈ Jitterbug.P t, ∃ w ∈ Jitterbug.P t⁻¹, moveR (turnOf shT) v = t • w ∧ ∃ w' ∈ Jitterbug.P t⁻¹, moveR (turnOf shR) v = t • w') := by
  rw [shears_turn.1, shears_turn.2]
  refine ⟨fun c hc => stretch_flip ht qT sign_qT c hc, fun c hc => stretch_flip ht qR sign_qR c hc, fun v hv => ?_⟩
  obtain ⟨c, hc, rfl⟩ := (stretch_stage t v).1 hv
  exact ⟨_, (stretch_stage _ _).2 ⟨_, move_mem qT c hc, rfl⟩, stretch_flip ht qT sign_qT c hc,
    _, (stretch_stage _ _).2 ⟨_, move_mem qR c hc, rfl⟩, stretch_flip ht qR sign_qR c hc⟩

/-! ### A cycle comes back to its stage by the parity of its knotting -/

/-- `±1` by parity. -/
def par (k : ℤ) : ℤ := if Even k then 1 else -1

theorem par_add (k l : ℤ) : par (k + l) = par k * par l := by
  unfold par; by_cases hk : Even k <;> by_cases hl : Even l <;> simp [hk, hl, Int.even_add]

theorem par_sub (k l : ℤ) : par (k - l) = par k * par l := by
  unfold par; by_cases hk : Even k <;> by_cases hl : Even l <;> simp [hk, hl, Int.even_sub]

theorem par_nat : ∀ n : ℕ, par n = (-1) ^ n
  | 0 => by simp [par]
  | n + 1 => by
    rw [pow_succ, ← par_nat n]; push_cast
    rw [par_add]; simp [par]

theorem chi1_mul (a b : Move) : chi 1 (mul a b) = chi 1 a * chi 1 b := (signs 1 (by decide)).1 a b

theorem chi1_one : chi 1 one = 1 := by decide

theorem chi1_pow (q : Move) : ∀ n, chi 1 (mpow q n) = chi 1 q ^ n
  | 0 => by simp [mpow, chi1_one]
  | n + 1 => by rw [mpow, chi1_mul, chi1_pow q n, pow_succ']

theorem chi1_qT : chi 1 qT = -1 := by decide
theorem chi1_qR : chi 1 qR = -1 := by decide

theorem shT_pow : ∀ n : ℕ, shT ^ n = !![1, (n : ℤ); 0, 1]
  | 0 => by ext i j; fin_cases i <;> fin_cases j <;> simp
  | n + 1 => by
    rw [pow_succ, shT_pow n]; ext i j; fin_cases i <;> fin_cases j <;> simp [shT, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring

theorem shR_pow : ∀ n : ℕ, shR ^ n = !![1, 0; (n : ℤ), 1]
  | 0 => by ext i j; fin_cases i <;> fin_cases j <;> simp
  | n + 1 => by
    rw [pow_succ, shR_pow n]; ext i j; fin_cases i <;> fin_cases j <;> simp [shR, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two eras are one shear `a` times and the other `b` times. -/
theorem era_pair (a b : ℕ) : Am a * Am b = shT ^ a * shR ^ b := by
  rw [shT_pow, shR_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

/-- **The sign of a cycle's turn is `(−1)^k`**, `k` the alternating sum of its eras: its linking number with the trefoil. -/
theorem cycle_parity {α : ℝ} (hα : 0 < α) : ∀ n : ℕ, Det1 (Pm α (2 * n)) ∧
    chi 1 (turnOf (Pm α (2 * n))) = par (∑ i ∈ range n, (⌊cq α (2 * i)⌋ - ⌊cq α (2 * i + 1)⌋))
  | 0 => by
    refine ⟨by simp [Pm, Det1], ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, Pm]
    rw [turnOf_one, chi1_one]; rfl
  | n + 1 => by
    obtain ⟨hd, hc⟩ := cycle_parity hα n
    have ha := RH.EraKnot.cq_floor hα (2 * n)
    have hb := RH.EraKnot.cq_floor hα (2 * n + 1)
    obtain ⟨a, ea⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨b, eb⟩ := Int.eq_ofNat_of_zero_le hb
    have e : Pm α (2 * (n + 1)) = Pm α (2 * n) * (shT ^ a * shR ^ b) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Pm, Pm, mul_assoc, ea, eb, era_pair]
    have hp : Det1 (shT ^ a * shR ^ b) := det1_mul (det1_pow det_shT a) (det1_pow det_shR b)
    refine ⟨by rw [e]; exact det1_mul hd hp, ?_⟩
    rw [e, turnOf_mul hd hp, turnOf_mul (det1_pow det_shT a) (det1_pow det_shR b), turnOf_pow det_shT, turnOf_pow det_shR, shears_turn.1, shears_turn.2,
      chi1_mul, chi1_mul, chi1_pow, chi1_pow, chi1_qT, chi1_qR, hc, Finset.sum_range_succ, par_add, par_sub, ea, eb, par_nat, par_nat]

open RH.SeedShell in
/-- **A cycle of the billiard comes back to its own stage when its linking number with the trefoil is even, and goes to the stage `1/t` when it is odd.**
`k` is the alternating sum of the eras, which is the linking number with the trefoil (`RH.EraKnot.era_dedekind`, `RH.DedekindSum.ghys_dedekind`). -/
theorem cycle_stage {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (Even (∑ i ∈ range n, (⌊cq α (2 * i)⌋ - ⌊cq α (2 * i + 1)⌋)) → ∀ t c, stretch t (move (turnOf (Pm α (2 * n))) c) = moveR (turnOf (Pm α (2 * n))) (stretch t c)) ∧
      (¬ Even (∑ i ∈ range n, (⌊cq α (2 * i)⌋ - ⌊cq α (2 * i + 1)⌋)) → ∀ t : ℝ, t ≠ 0 → ∀ c ∈ contacts 2,
        moveR (turnOf (Pm α (2 * n))) (stretch t c) = t • stretch t⁻¹ (move (turnOf (Pm α (2 * n))) c)) := by
  obtain ⟨-, hc⟩ := cycle_parity hα n
  have hs : ∀ g : Move, chi 1 g = (Equiv.Perm.sign g.1 : ℤ) := fun g => by
    show ps 0 1 g = _; rw [ps_eq]; simp [sgn]
  constructor
  · intro he t c
    refine stretch_move t _ ?_ c
    have := hs (turnOf (Pm α (2 * n))); rw [hc, par, if_pos he] at this
    exact Units.val_eq_one.1 this.symm
  · intro ho t ht c hcm
    refine stretch_flip ht _ ?_ c hcm
    have := hs (turnOf (Pm α (2 * n))); rw [hc, par, if_neg ho] at this
    exact Units.ext (by rw [← this]; rfl)

/-! ### At the cuboctahedron: the 24 turns and their seven -/

variable (K : Type*) [Field K]

theorem R_comp (h g : Move) (F : Ct × Ct → K) : R K (mul h g) F = R K g (R K h F) := by
  funext p; simp only [R_apply, act_mul]

theorem R_one (F : Ct × Ct → K) : R K one F = F := by
  funext p; simp only [R_apply, act_one]

theorem fix_pow {q : Move} {F : Ct × Ct → K} (hq : R K q F = F) : ∀ n, R K (mpow q n) F = F
  | 0 => R_one K F
  | n + 1 => by rw [mpow, R_comp, hq, fix_pow hq n]

theorem chi3_qT : chi 3 qT = 1 := by decide
theorem chi3_qR : chi 3 qR = 1 := by decide

/-- **The patterns the two shears leave in place are the seven that all 24 turns leave in place**: no sign, or handed. -/
theorem shears_fix_seven [CharZero K] (F : Ct × Ct → K) :
    (R K (turnOf shT) F = F ∧ R K (turnOf shR) F = F) ↔ F ∈ kind K (chi 0) ⊔ kind K (chi 3) := by
  rw [shears_turn.1, shears_turn.2, ← turns_fix_seven]
  constructor
  · rintro ⟨hT, hR⟩ g hg
    obtain ⟨a, b, c, rfl⟩ := words g hg
    rw [R_comp, R_comp, fix_pow K hT, fix_pow K hR, fix_pow K hT]
  · intro h; exact ⟨h qT chi3_qT, h qR chi3_qR⟩

/-- Seven dimensions. -/
theorem shears_fix_dim [CharZero K] : Module.finrank K ↥(kind K (chi 0) ⊔ kind K (chi 3)) = 7 := turns_fix_dim K

/-- **Every matrix of the billiard leaves those seven in place.** -/
theorem cycle_fixes [CharZero K] (M : M2) (hM : Det1 M) (F : Ct × Ct → K) (hF : F ∈ kind K (chi 0) ⊔ kind K (chi 3)) : R K (turnOf M) F = F :=
  (turns_fix_seven K F).2 hF _ (turnOf_rot hM)

end RH.DrumWalls

end
