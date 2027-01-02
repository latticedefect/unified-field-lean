import Vendor.Whole.Dec31.ThesisCh9.Condensates

/-!
# An `A₂` mode of odd degree is not blocked by the mirrors

Tom, 2027-01-02: "there was a lot of little nuggets". Reader D, N1 (`intake/raw/plans_2027-01-01/fresh_start_second/reader_D.md`), on
notes 46:34–37, 186–190: "those six vanish on the {110} faces, so they are blocked".

The octahedral group `O` has the six half-turns `c2d i` about the face diagonals `(1, ±1, 0)`, `(1, 0, ±1)`, `(0, 1, ±1)`, on which the
character of `A₂` is `−1`. The six diagonal mirrors are `σᵢ = −c2d i`, each fixing its plane `x = ±y`, `x = ±z`, `y = ±z`.

* **`mirror_rule`**: if `f(c2d i v) = −f(v)` and `f(−v) = (−1)ˡ f(v)`, then `f(σᵢ v) = (−1)ˡ⁺¹ f(v)`.
* **`even_vanishes`**: so an `A₂` mode of even degree vanishes on all six mirror planes.
* **`odd_not_blocked`**: of odd degree it need not: `xyz` is an `A₂` mode (`−1` on every `c2d i`, `+1` on the three-fold turn), odd,
  and equals `1` at `(1, 1, 1)`, which lies on three of the mirrors.
* **`six_modes_mirrors`**: with the tree's `a2_count`, of the six `A₂` modes up to `l = 11` (at `l = 3, 6, 7, 9, 10, 11`) the two
  even ones, `6` and `10`, vanish on the mirrors; the four odd ones are not forced to. So the note's "six blocked" is two.
-/

set_option autoImplicit false

namespace RH.FreshNuggets

/-- The six half-turns of `O` about the face diagonals. -/
def c2d : Fin 6 → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  | 0 => fun v => ![v 1, v 0, -v 2]
  | 1 => fun v => ![-v 1, -v 0, -v 2]
  | 2 => fun v => ![v 2, -v 1, v 0]
  | 3 => fun v => ![-v 2, -v 1, -v 0]
  | 4 => fun v => ![-v 0, v 2, v 1]
  | 5 => fun v => ![-v 0, -v 2, -v 1]

/-- The six diagonal mirrors, `σᵢ = −c2d i`. -/
def mirror (i : Fin 6) (v : Fin 3 → ℝ) : Fin 3 → ℝ := -c2d i v

/-- The plane fixed by the mirror `i`: `x = −y`, `x = y`, `x = −z`, `x = z`, `y = −z`, `y = z`. -/
def OnMirror : Fin 6 → (Fin 3 → ℝ) → Prop
  | 0 => fun v => v 0 = -v 1
  | 1 => fun v => v 0 = v 1
  | 2 => fun v => v 0 = -v 2
  | 3 => fun v => v 0 = v 2
  | 4 => fun v => v 1 = -v 2
  | 5 => fun v => v 1 = v 2

theorem mirror_fixes (i : Fin 6) {v : Fin 3 → ℝ} (h : OnMirror i v) : mirror i v = v := by
  funext k
  fin_cases i <;> fin_cases k <;> simp [mirror, c2d, OnMirror] at h ⊢ <;> linarith

/-- **The mirror rule**: `f(σᵢ v) = (−1)ˡ⁺¹ f(v)` for `f` odd or even of degree `l` with `f ∘ c2d i = −f`. -/
theorem mirror_rule (f : (Fin 3 → ℝ) → ℝ) (l : ℕ) (i : Fin 6) (hr : ∀ v, f (c2d i v) = -f v)
    (hpar : ∀ v, f (-v) = (-1) ^ l * f v) (v : Fin 3 → ℝ) : f (mirror i v) = (-1) ^ (l + 1) * f v := by
  rw [mirror, hpar, hr, pow_succ]
  ring

/-- **An `A₂` mode of even degree vanishes on all six mirror planes.** -/
theorem even_vanishes (f : (Fin 3 → ℝ) → ℝ) (l : ℕ) (hl : Even l) (hr : ∀ i v, f (c2d i v) = -f v)
    (hpar : ∀ v, f (-v) = (-1) ^ l * f v) (i : Fin 6) {v : Fin 3 → ℝ} (hv : OnMirror i v) : f v = 0 := by
  have h := mirror_rule f l i (hr i) hpar v
  rw [mirror_fixes i hv, pow_succ, hl.neg_one_pow] at h
  linarith

/-- `xyz`, the cubic `A₂` mode. -/
def xyz (v : Fin 3 → ℝ) : ℝ := v 0 * v 1 * v 2

/-- **An `A₂` mode of odd degree is not blocked**: `xyz` is `−1` on every face-diagonal half-turn, `+1` on the three-fold turn,
odd of degree 3, and `1` at `(1, 1, 1)`, on the mirrors `x = y`, `x = z`, `y = z`. -/
theorem odd_not_blocked :
    (∀ i v, xyz (c2d i v) = -xyz v) ∧ (∀ v : Fin 3 → ℝ, xyz ![v 1, v 2, v 0] = xyz v) ∧
      (∀ v, xyz (-v) = (-1) ^ 3 * xyz v) ∧
      (OnMirror 1 ![1, 1, 1] ∧ OnMirror 3 ![1, 1, 1] ∧ OnMirror 5 ![1, 1, 1]) ∧ xyz ![1, 1, 1] = 1 := by
  refine ⟨fun i v => ?_, fun v => ?_, fun v => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · fin_cases i <;> simp only [xyz, c2d, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> ring
  · simp [xyz]; ring
  · simp [xyz]; ring
  all_goals simp [OnMirror, xyz]

/-- **The six `A₂` modes of the tree's `a2_count` and the mirrors**: they sit at `l = 3, 6, 7, 9, 10, 11`; the even ones `6, 10`
vanish on every mirror, and the rule leaves the odd ones `3, 7, 9, 11` free, `xyz` at `l = 3` being nonzero on three mirrors. -/
theorem six_modes_mirrors :
    ((List.range 12).filter fun l => RH.Thesis.Framework.YangMills.a2Times24 l = 24) = [3, 6, 7, 9, 10, 11] ∧
      (((List.range 12).filter fun l => RH.Thesis.Framework.YangMills.a2Times24 l = 24).filter fun l => l % 2 == 0) = [6, 10] ∧
      (∀ (f : (Fin 3 → ℝ) → ℝ) (l : ℕ), l ∈ [6, 10] → (∀ i v, f (c2d i v) = -f v) →
        (∀ v, f (-v) = (-1) ^ l * f v) → ∀ i v, OnMirror i v → f v = 0) := by
  refine ⟨by decide, by decide, fun f l hl hr hpar i v hv => even_vanishes f l ?_ hr hpar i hv⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> decide

end RH.FreshNuggets
