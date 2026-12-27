import Vendor.Whole.Dec27.SyntheticRR.WeilLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Solution

/-!
# The joins of `WeilLength`, with OpenAI's cohomology supplied (2026-12-27)

Tom, 2026-12-27: "port the SAC proof so Spectral.Zeta is unconditional", "but amke sure you don't just overport", "look to see
how it wries and reduces into my stuff". The import cone of OpenAI's `BSDSpec.SAC.Solution` (3,381 files of openai/math
@0364b3e0, none of them in the tree before) is in `Ports/OpenaiErh`; the wiring map, piece by piece against the tree, is in
`intake/raw/plans_2026-12-27/sac_port/NOTES.md`.

`BSDSpec.SAC.result` gives a stock of arithmetic sections `A` and a cohomology `R` on it that satisfies both the functorial
Riemann–Roch structure (`RiemannRoch`: rectangles are tensor products of one-axis sections, the joint kernels, the forest
determinant, the two-axis concentration) and the zeta formula (`Spectral.Zeta`), for the same `R`. Every statement below
carries `RiemannRoch` beside the join, so that the cohomology is OpenAI's construction and not any system rigged to the
numbers: `Spectral.Zeta` alone could be met by a category whose lengths are set to the formula.

* `exists_cohomology`: the cohomology, from `result`.
* `riemannRoch_window_unconditional`: on every window, `χ_arith = (w(A) − M₀)(w(B) − M₀) − W_x(g)/2`, and at `w(A) = M₀` only
  `H¹`, of length `W_x(g)/2`.
* `h1W_eq_two_len_unconditional`: Tom's `h¹` (`RH.RiemannRochAttack.h1W`) is twice the length of `H¹`.
* `chiW_eq_two_chi_unconditional`: Tom's `χ` (`RH.RiemannRochAttack.chiW`) is twice `χ_arith` at widths zero.
* `h1_echo_graph_unconditional`: the window glued along the `j`-th Frobenius graph of `RH.BsdRank` has
  `ℓ H¹ = Σ_ρ m_ρ ĝ(γ_ρ)² (1 + T_j(2 cos(γ_ρ log q))/2)`.
-/

open CategoryTheory CategoryTheory.Limits MeasureTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.Thesis

namespace RH.SyntheticRR

-- OpenAI's `Solution.cohomology` is stated where only the statement files are imported, so the zero morphisms of `Ind A.C`
-- there come from the `Abelian` it binds. The proof's cone adds `IndBasic`'s priority-1100 `Preadditive (Ind C)` and
-- Mathlib's `CategoryTheory.Preadditive.Indization`; both are set aside here so that the statements below read as OpenAI's do.
attribute [-instance] OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Ind.instPreadditiveIndOfHasFiniteColimits_oAI
  CategoryTheory.instPreadditiveInd

/-- **OpenAI's synthetic arithmetic cohomology exists**, from their proof `BSDSpec.SAC.result`: weights `w`, a stock of
arithmetic sections `A`, and one cohomology `R` on it with the Riemann–Roch structure and the zeta formula. -/
theorem exists_cohomology :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧ Spectral.Zeta w R := by
  obtain ⟨w, A, hA⟩ := result
  obtain ⟨i1, i2, R, hRR, -, -, -, hZ, -⟩ := hA.cohomology
  exact ⟨w, A, i1, i2, R, hRR, hZ⟩

/-- **Synthetic Riemann–Roch on every window, unconditionally.** -/
theorem riemannRoch_window_unconditional :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧
      ∀ {x : ℝ}, 0 < x → ∀ {g : ℝ → ℝ}, IsWindow x g →
        ∃ s : Seam, Spectral.Carries (seamOf g) s ∧ ∀ P Q : Pole,
          chi R (pair P Q (-s)) =
              (w.width P - poleMoment g) * (w.width Q - poleMoment g) - weilForm x g / 2 ∧
            (w.width P = poleMoment g → Concentrated R (pair P Q (-s)) 1 (weilForm x g / 2)) := by
  obtain ⟨w, A, i1, i2, R, hRR, hZ⟩ := exists_cohomology
  exact ⟨w, A, i1, i2, R, hRR, fun hx _ hg => riemannRoch_window hZ hx hg⟩

/-- **Tom's `h¹` is twice the length of `H¹_arith`, unconditionally.** -/
theorem h1W_eq_two_len_unconditional :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧
      ∀ {x : ℝ}, 0 < x → ∀ {g : ℝ → ℝ}, IsWindow x g →
        ∃ s : Seam, Spectral.Carries (seamOf g) s ∧ ∀ P Q : Pole, w.width P = poleMoment g →
          RH.RiemannRochAttack.h1W x g = 2 * len (R.H (pair P Q (-s)) 1) ∧
            ∀ j : ℤ, j ≠ 1 → IsZero (R.H (pair P Q (-s)) j) := by
  obtain ⟨w, A, i1, i2, R, hRR, hZ⟩ := exists_cohomology
  exact ⟨w, A, i1, i2, R, hRR, fun hx _ hg => h1W_eq_two_len hZ hx hg⟩

/-- **Tom's `χ` is twice `χ_arith` at widths zero, unconditionally.** -/
theorem chiW_eq_two_chi_unconditional :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧
      ∀ {x : ℝ}, 0 < x → ∀ {g : ℝ → ℝ}, IsWindow x g →
        ∃ s : Seam, Spectral.Carries (seamOf g) s ∧ ∀ P Q : Pole, w.width P = 0 → w.width Q = 0 →
          RH.RiemannRochAttack.chiW x g = 2 * chi R (pair P Q (-s)) := by
  obtain ⟨w, A, i1, i2, R, hRR, hZ⟩ := exists_cohomology
  exact ⟨w, A, i1, i2, R, hRR, fun hx _ hg => chiW_eq_two_chi hZ hx hg⟩

/-- **`H¹` of a window glued along the `j`-th Frobenius graph, unconditionally.** -/
theorem h1_echo_graph_unconditional :
    ∃ (w : Weights) (A : Stock w) (_ : Abelian (Ind A.C)) (_ : (Ind.yoneda (C := A.C)).PreservesZeroMorphisms)
      (R : Cohomology A.C), RiemannRoch w A.W R ∧
      ∀ {x : ℝ} {g : ℝ → ℝ}, IsWindow x g → ∀ (q : ℝ) (j : ℕ),
        ∃ s : Seam, Spectral.Carries (Spectral.translateAdd (seamOf g) (j * Real.log q)) s ∧ ∀ P Q : Pole,
          w.width P = Spectral.p0 (Spectral.translateAdd (seamOf g) (j * Real.log q)) →
          HasSum (fun z : Spectral.zeros =>
              (Spectral.multiplicity z : ℝ) * cosTransform g z.val.im ^ 2 *
                (1 + RH.BsdRank.graphNum (2 * Real.cos (z.val.im * Real.log q)) j / 2))
            (Spectral.L R s P Q) := by
  obtain ⟨w, A, i1, i2, R, hRR, hZ⟩ := exists_cohomology
  exact ⟨w, A, i1, i2, R, hRR, fun hg q j => h1_echo_graph hZ hg q j⟩

end RH.SyntheticRR
