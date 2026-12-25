-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/Discrete.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
-- WITTN: dimension-generic copy of the `SP16/` file of the same name (`ℝ¹⁶ → EuclideanSpace ℝ (Fin n)`, `n` a variable, namespace `Dim16 → RankN`), for `Vendor/Whole/Dec24/WittSixteen/RankEight/`; the `PORT:` lines are the original port's.
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.MinNorm  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.MinNorm`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Discreteness from a min-norm bound

If a subgroup of a metric additive group admits a positive lower bound on distances between
distinct points, then it carries the discrete topology.

We specialize this observation to `Submodule ℤ ℝⁿ`, using the min-norm bound for even rootless
lattices from `EvenUnimodular.MinNorm`.

## Main statements
* `discreteTopology_of_two_le_norm`
* `instDiscreteTopology_of_even_rootless`
-/


namespace SpherePacking.RankN.Uniqueness.RigidityClassify

open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
/-- If every nonzero vector in `L` has norm at least `2`, then `L` has the discrete topology. -/
theorem discreteTopology_of_two_le_norm (L : Submodule ℤ ℝⁿ)  -- PORT: dropped `public`
    (hmin : ∀ v : ℝⁿ, v ∈ L → v ≠ 0 → (2 : ℝ) ≤ ‖v‖) :
    DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rw [Metric.isOpen_iff]
  intro y hy
  have hy' : y = x := by simpa [Set.mem_singleton_iff] using hy
  subst y
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro z hz
  by_cases hzx : z = x
  · simp [Set.mem_singleton_iff, hzx]
  have hsub : ((z : ℝⁿ) - (x : ℝⁿ)) ∈ L := sub_mem z.property x.property
  have hsub0 : ((z : ℝⁿ) - (x : ℝⁿ)) ≠ 0 := by
    intro h0
    apply hzx
    apply Subtype.ext
    exact sub_eq_zero.mp h0
  have hge : (2 : ℝ) ≤ ‖(z : ℝⁿ) - (x : ℝⁿ)‖ := hmin _ hsub hsub0
  have hge' : (2 : ℝ) ≤ dist z x := by simpa [Subtype.dist_eq, dist_eq_norm] using hge
  have hz' : dist z x < 2 := by
    exact lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num)
  exact False.elim ((not_lt_of_ge hge') hz')

/-- An even rootless lattice has the discrete topology. -/
theorem instDiscreteTopology_of_even_rootless (L : Submodule ℤ ℝⁿ)  -- PORT: dropped `public`; `instance` → `theorem`, same type: Lean v4.33 rejects an instance whose explicit `hEven`/`hRootless` typeclass synthesis cannot infer (`Meta.checkImpossibleInstance`, no option to turn it off); the two uses (Niemeier/Setup.lean, ThetaEquality.lean) call it by name
    (hEven : EvenNormSq L) (hRootless : Rootless L) :
    DiscreteTopology L :=
  discreteTopology_of_two_le_norm (L := L)
    (hmin := two_le_norm_of_evenNormSq_rootless (L := L) hEven hRootless)

end SpherePacking.RankN.Uniqueness.RigidityClassify

end SPPort  -- PORT: see the namespace line
