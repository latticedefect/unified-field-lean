import Mathlib
import Vendor.Nov01.E8Fold
import Vendor.Whole.Nov18.H4Fold.H4FoldClock
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 4 (September text): the E₈ → H₄ fold, on the tree's fold

From `docs/thesis_ch4_substrate_september_2026-09-25.md` §4.1.4c, §4.1.9, §4.5.2c. The tree already has the fold twice:
`Nov01/E8Fold` (the golden operator `G = C⁶ + C²⁴` of the Coxeter element, its `1/φ` and `−φ` eigenspaces, the two shells
of 120 roots, Moody–Patera / Elser–Sloane) and `Nov18/H4Fold` (Moxness's folding matrix onto the icosians, and the clock:
multiplication by `φ` on the icosian ring as an integer matrix on `ℤ⁸`). The chapter's items are statements on these:

* **Item 11, the two shells.** Every root's projection onto the `1/φ`-space has squared length `1 ± 1/√5`, 120 roots each,
  ratio `φ²`, none zero (`E8Fold.two_shells_vendored`, `roots_G_count_*`); the two squared lengths sum to `2` (the root's
  length: the projections are complementary, `proj_add_vendored`) and multiply to `4/5` (`two_shells`).
* **Items 61, 130, the rung operator `M_φ = φP∥ + ψP⊥`.** It is the tree's clock `C`: an integer matrix, invertible over `ℤ`
  (so it preserves E₈), with `C² = C + 1`, self-adjoint for the E₈ form, of trace 4 (so the eigenvalues `φ`, `ψ` come
  four times each, `charpoly (x² − x − 1)⁴`), and it scales the physical icosian by `φ` and the internal one by `ψ`, so it
  carries the inner shell onto the outer (`rung_operator`; `H4FoldClock.clock_spec`, `clock_boost`).
* **Items 74, 76, the shells' incidences.** The shell of a root is read from the integer `⟨v, Gv⟩ ∈ {0, −2}`
  (`E8Fold.shell_formula_vendored`). Antipodes stay in their shell; every root has, in its own shell, 1 antipode,
  32 neighbours (`⟨v, w⟩ = 1`), 54 orthogonal roots and 32 at `⟨v, w⟩ = −1`, and in the other shell 24, 72, 24
  (`shell_incidence`). So each shell has `60, 1920, 3240, 1920` pairs at `⟨v, w⟩ = −2, −1, 0, 1`, and the 6720 neighbour
  pairs split `3840` within the shells and `2880` across, `4 : 3` (`shell_pairs`).
-/

namespace RH.ThesisCh4.H4

open Matrix RH.Connect.E8Fold

/-! ## Item 11: the two shells -/

/-- **The two shells.** Each root projects to squared length `1 + √5/5` or `1 − √5/5` (120 each, positive, ratio `φ²`);
the two values are `1 ± 1/√5`, they sum to `2` and multiply to `4/5`. -/
theorem two_shells :
    (∀ v ∈ roots, Bf (proj (Real.sqrt 5) (vR v)) (proj (Real.sqrt 5) (vR v)) = 1 + Real.sqrt 5 / 5 ∨
      Bf (proj (Real.sqrt 5) (vR v)) (proj (Real.sqrt 5) (vR v)) = 1 - Real.sqrt 5 / 5) ∧
    roots.countP (fun v => decide (ip v (goldE8 *ᵥ v) = 0)) = 120 ∧
    roots.countP (fun v => decide (ip v (goldE8 *ᵥ v) = -2)) = 120 ∧
    (1 + Real.sqrt 5 / 5 = Real.goldenRatio ^ 2 * (1 - Real.sqrt 5 / 5)) ∧ 0 < 1 - Real.sqrt 5 / 5 ∧
    (1 + Real.sqrt 5 / 5) + (1 - Real.sqrt 5 / 5) = 2 ∧ (1 + Real.sqrt 5 / 5) * (1 - Real.sqrt 5 / 5) = 4 / 5 ∧
    Real.sqrt 5 / 5 = 1 / Real.sqrt 5 := by
  obtain ⟨h1, h2, h3⟩ := two_shells_vendored
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨h1, roots_G_count_zero_vendored, roots_G_count_neg_two_vendored, h2, h3, by ring, ?_, ?_⟩
  · linear_combination (-1 / 25 : ℝ) * h5
  · field_simp; linarith

/-! ## Items 61, 130: the rung operator is the clock -/

open RH.Connect.H4Fold in
/-- **The rung operator `M_φ` is the tree's E₈ clock `C`**: `C` and `C⁻¹` are integer matrices (so `C` preserves E₈),
`C² = C + 1`, `Cᵀ E₈ = E₈ C` (self-adjoint), `tr C = 4` (so `φ` and `ψ` are each eigenvalues four times: `φa + ψb = 4`,
`a + b = 8` force `a = b = 4`), and `C` multiplies the physical icosian by `φ`, the internal one by `ψ`: the step from the
inner shell to the outer. -/
theorem rung_operator :
    clock * clockInv = 1 ∧ clockInv * clock = 1 ∧ clock * clock = clock + 1 ∧ clockᵀ * CartanMatrix.E₈ = CartanMatrix.E₈ * clock ∧
      clock.trace = 4 ∧
      ∀ v : Fin 8 → ℤ, foldQ (clock *ᵥ v) = Real.goldenRatio • foldQ v ∧
        GoldenIcosian.R Real.goldenConj (foldZ (toSRE (clock *ᵥ v))).half =
          Real.goldenConj • GoldenIcosian.R Real.goldenConj (foldZ (toSRE v)).half := by
  obtain ⟨a, b, c, d⟩ := clock_spec
  exact ⟨a, b, c, d, by decide +kernel, fun v => ⟨(clock_boost v).2.2.1, (clock_boost v).2.2.2⟩⟩

/-! ## Items 74, 76: incidences by shell -/

/-- The shell of a root: `⟨v, Gv⟩`, which is `0` (outer) or `−2` (inner). -/
def shell (v : V) : ℤ := ip v (goldE8 *ᵥ v)

/-- The number of roots `w` in the shell `s`-relation to `v` (`same` or not) at inner product `k`. -/
def inc (v : V) (same : Bool) (k : ℤ) : ℕ :=
  roots.countP fun w => decide ((shell w = shell v) = same ∧ ip v w = k)

/-- **Incidences by shell**: antipodes keep their shell; in its own shell each root meets 1, 32, 54, 32 roots at
`⟨v, w⟩ = −2, −1, 0, 1` (and itself at 2), in the other shell 24, 72, 24 at `−1, 0, 1`. -/
theorem shell_incidence :
    (∀ v ∈ roots, shell (-v) = shell v) ∧
    ∀ v ∈ roots, (inc v true (-2), inc v true (-1), inc v true 0, inc v true 1, inc v true 2) = (1, 32, 54, 32, 1) ∧
      (inc v false (-1), inc v false 0, inc v false 1) = (24, 72, 24) := by
  constructor
  · intro v _; simp [shell, ip, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  · decide +kernel

/-- **The pair counts**: per shell `60, 1920, 3240, 1920` unordered pairs at `⟨v, w⟩ = −2, −1, 0, 1` (`C(120, 2) = 7140`);
the `240·56/2 = 6720` neighbour pairs split `120·32 = 3840` within the shells and `240·24/2 = 2880` across, `4 : 3`. -/
theorem shell_pairs :
    120 * 1 / 2 = 60 ∧ 120 * 32 / 2 = 1920 ∧ 120 * 54 / 2 = 3240 ∧ 60 + 1920 + 3240 + 1920 = 120 * 119 / 2 ∧
      2 * (120 * 32 / 2) = 3840 ∧ 240 * 24 / 2 = 2880 ∧ 3840 + 2880 = 240 * 56 / 2 ∧ 3 * 3840 = 4 * 2880 := by
  norm_num

end RH.ThesisCh4.H4
