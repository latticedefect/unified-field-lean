import Vendor.Whole.Dec30.GoldenLadder.Lengths
import Vendor.Whole.Dec30.GoldenLadder.Steps29
import Vendor.Whole.Dec30.GoldenLadder.Steps19

/-!
# The counts at 19 and 29, and the seventh rung: shell 377 is `120 · 30 · 30`

Tom, 2026-12-30: "Prove it in Lean", "General length identity for every rung, plus the counts at 19 and 29 as kernel checks".

**What the tree had**, used here by name: at 11, `120 · 12 · 12` icosians of squared length 11 and the shell 55 in the window
(`RH.SeedShell.norm_eleven_ncard`, `shell_fifty_five`).

* **`norm_twentynine_ncard`**: there are `120 · 30 · 30` icosians of squared length 29, each `(2 + φu)(2 + φ⁻¹v) w` for one pair of
  half-turns `u`, `v` (the icosahedron's edges) and one unit `w`.
* **`norm_nineteen_ncard`**: there are `120 · 20 · 20` of squared length 19, each `(2 + φ⁻¹u)(2 + φv) w` for one pair of third-turns
  (the icosahedron's faces) and one unit.
* **`shell_377`**: the shell `vᵀ E₈ v = 2 · 377` of `E₈`, cut by the golden window, has `120 · 30 · 30` points. `377 = F(14)` and
  `L_7 = 29`, so this is the seventh rung of `RH.GoldenLadder.rung_count_odd`, as 55 is the fifth.

**What it teaches.** On the odd rungs the norm is a Lucas number; when it is a prime `p`, it splits in `ℤ[φ]` and the shell is
`120 · (p + 1)²` points: a step at each of the two primes above `p`, and a unit. At 11, 19 and 29 the `p + 1` steps of each kind are
the turns of the icosahedron about its vertices, faces and edges, 12, 20 and 30 of them. So the fifth rung counts ordered pairs of
vertices and the seventh ordered pairs of edges; the faces come at 19, which divides the ninth rung's norm `L_9 = 76 = 4 · 19`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell Real CartanMatrix
open scoped Matrix

/-- **`120 · 30 · 30` icosians of squared length 29**, all of them counted. -/
theorem norm_twentynine_ncard :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 29}.ncard = 120 * (30 * 30) := by
  have h := split29.norm_ncard
  have hA : split29.SA.length = 30 := halves_thirty.2.1
  have hB : split29.SB.length = 30 := halves_thirty.2.2.1
  rw [hA, hB, Nat.cast_ofNat] at h
  exact h

/-- **`120 · 20 · 20` icosians of squared length 19**, all of them counted. -/
theorem norm_nineteen_ncard :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 19}.ncard = 120 * (20 * 20) := by
  have h := split19.norm_ncard
  have hA : split19.SA.length = 20 := thirds_twenty.2.2.1
  have hB : split19.SB.length = 20 := thirds_twenty.2.2.2.1
  rw [hA, hB, Nat.cast_ofNat] at h
  exact h

/-- **The seventh rung**: shell 377 of `E₈` in the golden window has `120 · 30 · 30` points, one copy of the 600-cell for each
ordered pair of edges of the icosahedron. -/
theorem shell_377 : {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2 * 377 ∧ across v < goldenRatio⁻¹}.ncard = 120 * (30 * 30) := by
  have h := rung_count_odd (m := 7) ⟨3, rfl⟩
  have hf : ((Nat.fib (2 * 7) : ℕ) : ℤ) = 377 := by decide
  have hl : ((lucas 7 : ℤ) : ℝ) = 29 := by
    have : lucas 7 = 29 := by decide
    rw [this]; norm_num
  rw [hf, hl, norm_twentynine_ncard] at h
  exact h

/-- **The ladder at its first prime rungs**, in one statement: the lengths `φ^(2m+1) − φ` at every rung, the counts at 11, 19, 29,
and the shells 55 and 377. -/
theorem golden_ladder :
    (∀ m : ℕ, (Nat.fib (2 * m) : ℝ) + ⌊(Nat.fib (2 * m) : ℝ) * goldenRatio⌋ * goldenRatio = goldenRatio ^ (2 * m + 1) - goldenRatio) ∧
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (12 * 12) ∧
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 19}.ncard = 120 * (20 * 20) ∧
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 29}.ncard = 120 * (30 * 30) ∧
    {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2 * 55 ∧ across v < goldenRatio⁻¹}.ncard = 120 * (12 * 12) ∧
    {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2 * 377 ∧ across v < goldenRatio⁻¹}.ncard = 120 * (30 * 30) :=
  ⟨ladder_length, norm_eleven_ncard, norm_nineteen_ncard, norm_twentynine_ncard, shell_fifty_five, shell_377⟩

end RH.GoldenLadder

end
