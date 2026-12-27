import Vendor.Whole.Dec25.WeakCoupling.WeakCoupling

/-!
# The one-box criterion on two cubes, and what an exact blocking does to it

Tom, 2026-12-27: "is this the right way to do it seths work and maybe garbage"; "does it restate the problem in a dumb way vs. the lean we have".

The one-box criterion (`RH.OneBox.SmallBox`; the statement is Seth Schultz's, for `SU(2)`) uses the box `L × (2L)³`. OpenAI's renormalisation group knows only cubes: `YM.RG.History.partition_eq` says that blocking keeps the partition function of a cube of their
family exactly. So the criterion is put on cubes here.

* `cubeDefect N β L = 16 log Z(L⁴) − log Z((2L)⁴)`: sixteen small cubes against one big one. It is `16` times ym_gap's `StiffnessDoor.doublingDefect` (restated in `RH.YmChainJoins`).
* **`boxDefect_le_cubeDefect`**, **`smallBox_iff_cubeDefect`**: some box has a defect below `1/80` exactly when some cube has `cubeDefect < 1/80`. No free energy of infinite volume enters (`smallBox_iff_torusExcess` has it).
* **`blocked_gap`**: let the lattice of side `b P` have the partition function `A`, and its double `B`, at one coupling `β`, wherever `A` and `B` come from. If `16 log A − log B ≤ u < 1/80`, the transfer operator has the ratio `e^{−m/b}`, `m = −log(80u)/P`, on every
  side `L ≥ 2bP`. In units of the block `b` the mass `m` does not depend on `b`.

**What it says of the criterion.** Read at weak coupling on the fine lattice it is a poor target: one number on a box of side `e^{cβ}`, with every scale hidden in it. Read after an exact blocking it is a good one: the two partition functions are those of the blocked theory on the
sides `P` and `2P`, and the gap that comes out has a fixed size in physical units. A blocking that is not exact loses this. Bond moving (`RH.SameTable.Purer`) gives up a free energy at each site, and the losses of the two boxes must then agree to `1/L⁴` a site.

**What is missing for their family** (ym_gap found both, `FamilyDoubling.lean`, `PLAN.md` F6). `FamilyDoubling.nativeDefect_eq_level0` is the exact identity for two cubes of the family, each at its own coupling: the bare coupling is tuned volume by volume, and `blocked_gap` asks for one `β`
at both. And at the bottom, where their coupling is `bar > 650000`, nothing bounds `16 log A − log B`. Neither is proved here, so no gap follows.

**Triviality check.** `boxDefect_le_cubeDefect` is `log x ≤ x − 1` and the convexity of `log Z` in the periods, as in `defect_le_excess`; `blocked_gap` is `transfer_hasRatio_of_box` after it, and its `A`, `B` are names. The content is that cubes are enough.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open Filter Topology StatementsV3 RH.OneBox RH.TransferOperator RH.WeakCoupling

/-- For a function of four periods: the defect of the box `L × (2L)³` is at most sixteen cubes of side `L` against one of side `2L`. -/
theorem defect_le_cubes {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Box Z) {L : ℕ} (hL : 2 ≤ L) :
    1 - Z (2 * L) (2 * L) (2 * L) (2 * L) / Z L (2 * L) (2 * L) (2 * L) ^ 2 ≤ 16 * Real.log (Z L L L L) - Real.log (Z (2 * L) (2 * L) (2 * L) (2 * L)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hP : 0 < Z (2 * L) (2 * L) (2 * L) (2 * L) / Z L (2 * L) (2 * L) (2 * L) ^ 2 := div_pos (h.pos _ _ _ _) (pow_pos (h.pos _ _ _ _) 2)
  have k1 := h.log_cube_le L hL (by omega : L ≤ 2 * L)
  have k2 : Real.log (Z L (2 * L) (2 * L) (2 * L)) ≤ 8 * Real.log (Z L L L L) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (L : ℝ) ^ 3)
    push_cast at k1
    calc _ ≤ _ := k1
      _ = _ := by ring
  have k4 := Real.add_one_le_exp (Real.log (Z (2 * L) (2 * L) (2 * L) (2 * L) / Z L (2 * L) (2 * L) (2 * L) ^ 2))
  rw [Real.exp_log hP, Real.log_div (h.pos _ _ _ _).ne' (pow_pos (h.pos _ _ _ _) 2).ne', Real.log_pow] at k4
  push_cast at k4
  linarith

/-- **Sixteen small cubes against one big one.** -/
def cubeDefect (N : ℕ) (β : ℝ) (L : ℕ) : ℝ := 16 * Real.log (boxZ N β L L L L) - Real.log (boxZ N β (2 * L) (2 * L) (2 * L) (2 * L))

/-- It is read off Wilson's partition function on two cubic tori. -/
theorem cubeDefect_eq (N L : ℕ) [NeZero L] [NeZero (2 * L)] (β : ℝ) :
    cubeDefect N β L = 16 * Real.log (wilsonPartitionFunction N L β) - Real.log (wilsonPartitionFunction N (2 * L) β) := by
  unfold cubeDefect; rw [boxZ_wilson, boxZ_wilson]

/-- **The box is bounded by the cubes.** -/
theorem boxDefect_le_cubeDefect (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) : boxDefect N β L ≤ cubeDefect N β L :=
  defect_le_cubes (box_boxZ N hβ) hL

theorem cubeDefect_le_excess (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) : cubeDefect N β L ≤ 16 * torusExcess N β L := by
  have h := torusExcess_nonneg N hβ (L := 2 * L) (by omega)
  unfold torusExcess excess at *
  unfold cubeDefect
  push_cast at h
  linarith

/-- **The one-box criterion on two cubes.** -/
theorem smallBox_iff_cubeDefect (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) : SmallBox N β ↔ ∃ L : ℕ, 2 ≤ L ∧ cubeDefect N β L < 1 / 80 := by
  refine ⟨fun h => ?_, fun ⟨L, hL, h⟩ => ⟨L, hL, (boxDefect_le_cubeDefect N hβ hL).trans_lt h⟩⟩
  obtain ⟨L, hL, he⟩ := (smallBox_iff_torusExcess N hβ).1 h
  exact ⟨L, hL, (cubeDefect_le_excess N hβ hL).trans_lt (by linarith)⟩

/-- **The gap from two blocked cubes, in the units of the block.** `A` and `B` are the partition functions of the cubes of sides `b P` and `2 b P` at one coupling; the mass `−log(80u)/P` does not depend on `b`. -/
theorem blocked_gap {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {b P : ℕ} (hb : 1 ≤ b) (hP : 2 ≤ P) {A B u : ℝ}
    (hA : boxZ N β (b * P) (b * P) (b * P) (b * P) = A) (hB : boxZ N β (2 * (b * P)) (2 * (b * P)) (2 * (b * P)) (2 * (b * P)) = B)
    (hu0 : 0 < u) (hu : u < 1 / 80) (h : 16 * Real.log A - Real.log B ≤ u) (L : ℕ) [NeZero L] (hL : 2 * (b * P) ≤ L) :
    HasRatio (transfer N L β) (Real.exp (-(-Real.log (80 * u) / P / b))) := by
  have hbP : 2 ≤ b * P := hP.trans (Nat.le_mul_of_pos_left P hb)
  subst hA hB
  have h1 := transfer_hasRatio_of_box hβ hbP hu0 hu ((boxDefect_le_cubeDefect N hβ hbP).trans h) L hL
  have e : -Real.log (80 * u) / ((b * P : ℕ) : ℝ) = -Real.log (80 * u) / P / b := by push_cast; rw [div_div, mul_comm (b : ℝ)]
  rwa [e] at h1

end RH.DefectClimb

end
