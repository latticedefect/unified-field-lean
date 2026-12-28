import Vendor.Whole.Dec27.SyntheticRR.StokesFour

/-!
# The `m = 4` BCFW sum is a signed sum over the facets of the cyclic polytope (2026-12-27)

Tom, 2026-12-27: "Prove it for every n", "Find the dual triangulation in closed form and prove positivity for all n in Lean".

The BCFW triangulation of the cyclic polytope `C(N + 1, 4)` with vertices `0, …, N` is the set of simplices `{0, i, i+1, j, j+1}`,
`1 ≤ i`, `i + 2 ≤ j`, `j + 1 ≤ N` (`BlockCanonicalFour.canonical4`). Writing each simplex form in its Stokes form
(`StokesFour.stokes4`), every face interior to the polytope occurs twice with opposite signs, and what is left is a sum over the
boundary, closed form in `N`:

  `Σ_BCFW Ω₄ = Σ_{i + 1 < j, j + 1 ≤ N} B₄(i, i+1, j, j+1) − Σ_{1 ≤ i ≤ N − 2} B₄(0, i, i+1, N)`   (`bcfw_eq`),

the first sum over the inner facets of Gale's evenness, the second over the facets through the closing pair `{N, 0}`. The proof is
an induction on `N`: passing to `N + 1` adds the simplices `{0, i, i+1, N, N+1}`, `1 ≤ i ≤ N − 2`, whose faces are the new inner
facets `{i, i+1, N, N+1}` (sign `+`), the old wrap facets `{0, i, i+1, N}` (`+`, cancelling the old boundary), the new wrap facets
`{0, i, i+1, N+1}` (`−`), and the interior faces `{0, i, N, N+1}` (`+`) and `{0, i+1, N, N+1}` (`−`), which telescope to the new inner
facet `{0, 1, N, N+1}` and the new wrap facet `{0, N−1, N, N+1}`. It holds for every choice `cf` of the level-one references, so long
as the denominators of the Stokes forms are nonzero (`StokesGood`).
-/

namespace RH.SyntheticRR.BCFWFour

open RH.SyntheticRR.StokesFour

section Defs

variable (K : ℕ) (t μ : ℕ → ℝ) (cf : ℕ → ℕ → ℕ → ℕ)

/-- The BCFW sum of simplex forms at the point `M`, over the vertices `0, …, N`. -/
noncomputable def bcfw (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 (N - 2), ∑ j ∈ Finset.Ico (i + 2) N, Om4 K t μ 1 (t 0) (t i) (t (i + 1)) (t j) (t (j + 1))

/-- The sum of `B₄` over the inner facets `{i, i+1, j, j+1}` of `C(N + 1, 4)`. -/
noncomputable def innerSum (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 2 N, ∑ i ∈ Finset.range (j - 1), B4 K t μ 1 i (i + 1) j (j + 1) cf

/-- The sum of `B₄` over the facets `{0, i, i+1, N}` through the closing pair. -/
noncomputable def wrapSum (N : ℕ) : ℝ := ∑ i ∈ Finset.Ico 1 (N - 1), B4 K t μ 1 0 i (i + 1) N cf

/-- The denominators of the Stokes form of a simplex with vertex set `τ` are nonzero. -/
def StokesGood (τ : Finset ℕ) : Prop :=
  (∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
    Mo K t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)) ≠ 0) ∧
  Mo K t μ 1 ≠ 0 ∧
  (∀ v, v ∈ τ → Mo K t μ (1 * p1 (t v) * p1 (t v)) ≠ 0) ∧
  (∀ v u, v ∈ τ → u ∈ τ → v ≠ u → Mo K t μ (1 * p1 (t v) * p1 (t u) * (p1 (t v) * p1 (t u))) ≠ 0) ∧
  (∀ v u x, v ∈ τ → u ∈ τ → x ∈ τ → v ≠ u → v ≠ x → u ≠ x →
    Mo K t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cf v u x))) ≠ 0)

end Defs

variable {K : ℕ} {t μ : ℕ → ℝ} {cf : ℕ → ℕ → ℕ → ℕ}

/-- The Stokes form of a new simplex `{0, i, i+1, N, N+1}`. -/
theorem simplex_stokes {i N : ℕ} (hi : 1 ≤ i) (hiN : i + 2 ≤ N)
    (h : StokesGood K t μ cf {0, i, i + 1, N, N + 1}) :
    Om4 K t μ 1 (t 0) (t i) (t (i + 1)) (t N) (t (N + 1)) =
      B4 K t μ 1 i (i + 1) N (N + 1) cf - B4 K t μ 1 0 (i + 1) N (N + 1) cf + B4 K t μ 1 0 i N (N + 1) cf -
        B4 K t μ 1 0 i (i + 1) (N + 1) cf + B4 K t μ 1 0 i (i + 1) N cf :=
  stokes4 1 _ 0 i (i + 1) N (N + 1) cf (by simp) (by simp) (by simp) (by simp) (by simp)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- A telescoping sum over `1, …, M + 1`. -/
theorem sum_Ico_telescope (g : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Finset.Ico 1 (M + 2), (g i - g (i + 1)) = g 1 - g (M + 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show M + 1 + 2 = M + 2 + 1 from rfl, Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-- **The BCFW sum is the signed sum of `B₄` over the boundary facets**, for every `N ≥ 3`. -/
theorem bcfw_eq : ∀ N, 3 ≤ N →
    (∀ i j, 1 ≤ i → i + 2 ≤ j → j + 1 ≤ N → StokesGood K t μ cf {0, i, i + 1, j, j + 1}) →
    bcfw K t μ N = innerSum K t μ cf N - wrapSum K t μ cf N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    intro _
    simp only [bcfw, innerSum, wrapSum, show (3 : ℕ) - 2 = 1 from rfl, Finset.Ico_self, Finset.sum_empty,
      show (3 : ℕ) - 1 = 2 from rfl, show Finset.Ico 2 3 = {2} from rfl, show Finset.Ico 1 2 = {1} from rfl,
      Finset.sum_singleton, Finset.sum_range_one]
    ring
  | succ N hN ih =>
    intro hG
    have ih' := ih fun i j h1 h2 h3 => hG i j h1 h2 (by omega)
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
    -- the new simplices
    have hnew : bcfw K t μ (M + 3 + 1) = bcfw K t μ (M + 3) +
        ∑ i ∈ Finset.Ico 1 (M + 2), Om4 K t μ 1 (t 0) (t i) (t (i + 1)) (t (M + 3)) (t (M + 3 + 1)) := by
      unfold bcfw
      rw [show M + 3 + 1 - 2 = M + 1 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1),
        show M + 3 - 2 = M + 1 by omega]
      have hsplit : ∀ i ∈ Finset.Ico 1 (M + 1),
          ∑ j ∈ Finset.Ico (i + 2) (M + 3 + 1), Om4 K t μ 1 (t 0) (t i) (t (i + 1)) (t j) (t (j + 1)) =
            ∑ j ∈ Finset.Ico (i + 2) (M + 3), Om4 K t μ 1 (t 0) (t i) (t (i + 1)) (t j) (t (j + 1)) +
              Om4 K t μ 1 (t 0) (t i) (t (i + 1)) (t (M + 3)) (t (M + 3 + 1)) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        exact Finset.sum_Ico_succ_top (by omega) _
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
        show M + 1 + 2 = M + 3 from rfl, Finset.sum_Ico_succ_top (le_refl (M + 3)), Finset.Ico_self,
        Finset.sum_empty, zero_add, Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1) (fun i =>
          Om4 K t μ 1 (t 0) (t i) (t (i + 1)) (t (M + 3)) (t (M + 3 + 1)))]
      ring
    have hS : ∀ i ∈ Finset.Ico 1 (M + 2),
        Om4 K t μ 1 (t 0) (t i) (t (i + 1)) (t (M + 3)) (t (M + 3 + 1)) =
          B4 K t μ 1 i (i + 1) (M + 3) (M + 3 + 1) cf +
            (B4 K t μ 1 0 i (M + 3) (M + 3 + 1) cf - B4 K t μ 1 0 (i + 1) (M + 3) (M + 3 + 1) cf) -
              B4 K t μ 1 0 i (i + 1) (M + 3 + 1) cf + B4 K t μ 1 0 i (i + 1) (M + 3) cf := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [simplex_stokes hi.1 (by omega) (hG i (M + 3) hi.1 (by omega) le_rfl)]
      ring
    rw [Finset.sum_congr rfl hS] at hnew
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hnew
    rw [← Finset.sum_sub_distrib, sum_Ico_telescope (fun i => B4 K t μ 1 0 i (M + 3) (M + 3 + 1) cf)] at hnew
    have hinner : innerSum K t μ cf (M + 3 + 1) = innerSum K t μ cf (M + 3) +
        B4 K t μ 1 0 (0 + 1) (M + 3) (M + 3 + 1) cf +
          ∑ i ∈ Finset.Ico 1 (M + 2), B4 K t μ 1 i (i + 1) (M + 3) (M + 3 + 1) cf := by
      unfold innerSum
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ M + 3), show M + 3 - 1 = M + 2 by omega, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M + 2)]
      ring
    have hwrap : wrapSum K t μ cf (M + 3 + 1) =
        ∑ i ∈ Finset.Ico 1 (M + 2), B4 K t μ 1 0 i (i + 1) (M + 3 + 1) cf +
          B4 K t μ 1 0 (M + 2) (M + 2 + 1) (M + 3 + 1) cf := by
      unfold wrapSum
      rw [show M + 3 + 1 - 1 = M + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 2)]
    have hwrap0 : wrapSum K t μ cf (M + 3) = ∑ i ∈ Finset.Ico 1 (M + 2), B4 K t μ 1 0 i (i + 1) (M + 3) cf := by
      unfold wrapSum
      rw [show M + 3 - 1 = M + 2 by omega]
    rw [hnew, ih', hinner, hwrap, hwrap0]
    simp only [show (0 : ℕ) + 1 = 1 from rfl, show M + 2 + 1 = M + 3 from rfl]
    ring

end RH.SyntheticRR.BCFWFour
