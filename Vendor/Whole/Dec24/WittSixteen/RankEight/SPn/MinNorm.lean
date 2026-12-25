-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/MinNorm.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
-- WITTN: dimension-generic copy of the `SP16/` file of the same name (`ℝ¹⁶ → EuclideanSpace ℝ (Fin n)`, `n` a variable, namespace `Dim16 → RankN`), for `Vendor/Whole/Dec24/WittSixteen/RankEight/`; the `PORT:` lines are the original port's.
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.LatticeInvariants  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.LatticeInvariants`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Even lattices: a min-norm bound

We record a simple consequence of the hypotheses `EvenNormSq L` and `Rootless L`: every nonzero
vector in `L` has norm at least `2`.

## Main statements
* `two_le_norm_of_evenNormSq_rootless`
-/


namespace SpherePacking.RankN.Uniqueness.RigidityClassify

open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
/-- In an even rootless lattice, every nonzero vector has norm at least `2`. -/
lemma two_le_norm_of_evenNormSq_rootless (L : Submodule ℤ ℝⁿ)  -- PORT: dropped `public`
    (hEven : EvenNormSq L) (hRootless : Rootless L) :
    ∀ v : ℝⁿ, v ∈ L → v ≠ 0 → (2 : ℝ) ≤ ‖v‖ := by
  intro v hv hv0
  rcases hEven v hv with ⟨n, hn⟩
  have hn0 : n ≠ 0 := by
    intro hn0
    simp_all
  have hn1 : n ≠ 1 := by
    intro hn1
    have : ‖v‖ ^ 2 = (2 : ℝ) := by simpa [hn1] using hn
    exact (hRootless v hv hv0) this
  have hn2 : 2 ≤ n := by
    omega
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hsq : (2 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [hn, hn']
  exact (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg v)).1 hsq

end SpherePacking.RankN.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
