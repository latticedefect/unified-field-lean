import Vendor.Whole.Dec24.D16Rung.Gap
import Vendor.Whole.Dec27.EichlerProof.D4Theta
import Vendor.Whole.Dec30.TreeStitch.LinksGlnCounts

/-!
# `CountCL` is Chenevier–Lannes's Théorème V.2.2: the rank-16 input is a published theorem

Tom, 2026-12-30: "Check Ikeda, then write. Match SchottkyEigen to Ikeda's published eigenvalue; if it matches, upgrade
CountCL and write it up".

**The published theorem.** G. Chenevier and J. Lannes, *Formes automorphes et voisins de Kneser des réseaux de Niemeier*
(arXiv:1409.7616; in English as *Automorphic Forms and Even Unimodular Lattices*, Ergebnisse der Mathematik 69, Springer
2019), Théorème V.2.2: for every prime `p`,

  (i) the eigenvalue of the Kneser operator `T_p` on `[E₈ ⊕ E₈] − [E₁₆]` is `p⁴ (p⁷ − 1)/(p − 1) + p⁷ + τ(p) (p⁴ − 1)/(p − 1)`;
  (ii) the eigenvalue of the Hecke operator on the line `S₈(Sp₈(ℤ))`, spanned by the Schottky form, is
       `p⁴ + τ(p) p⁻³ (p⁴ − 1)/(p − 1)`.

(i) and (ii) are equivalent by Eichler's commutation relations (their Proposition V.1.1). (ii) is Ikeda's theorem
(Ann. of Math. 154 (2001), the Duke–Imamoḡlu conjecture) at `k = 12`, `g = 4`, `f = Δ`: the Ikeda lift `I₄(Δ)` is a
nonzero element of `S₈(Sp₈(ℤ))`, which is one-dimensional (Poor–Yuen 1996), with Hecke eigenvalue
`p^g (1 + a_p p^{−(k+g)/2+1} (p^g − 1)/(p − 1))`. Chenevier and Lannes give a second proof of (ii), independent of Ikeda's,
by triality for `PGSO₈` over `ℤ` (their §V.4), and a third, conditional on Arthur's theory, from the parameter
`Δ₁₁[4] ⊕ [7] ⊕ [1]` (§VIII.5.7). Breulmann and Kuss had checked (ii) at `p = 2`.

**In the tree.** `RH.Rank16Holonomy.CLSpectrum genusNbr` asks that the matrix of `T_p` on functions on the two classes have
`N₁₆(p)` on `(1, 1)` and `μ₁₆(p)` on `(405, −286)`; `405 : 286` is the ratio `|O(E₁₆)| : |O(E₈ ⊕ E₈)|` that turns the
vector `[E₈ ⊕ E₈] − [E₁₆]` of formal sums into a function, as in the paper's passage from Théorème V.2.2 to its
Théorème A. `mu16_eq_chenevierLannes`: `μ₁₆(p)` is the printed eigenvalue (i), term for term. The first eigenvalue is
Kneser's count, the number of isotropic lines (`ward_rows_genusNbr`). So `CLSpectrum genusNbr` at the odd primes is
Théorème V.2.2 (i), and `CountCL genusNbr` is equivalent to it (`RH.D16Rung.clSpectrum_iff_countCL`, with
`RH.WittSixteen.wardBalanced16`). The tree's `SchottkyEigen` is equivalent to `CountCL` (`countCL_iff_schottkyEigen`):
it is (ii) read at the Fourier coefficient `D₄`. The tree has (i) at `p = 2` and `3` from the lattices themselves
(`RH.Rank16Joins.countCLAt_lattices`), where it agrees.

* `mu16_eq_chenevierLannes`, `ikeda_eigenvalue`: the two printed eigenvalues.
* `countCL_of_chenevierLannes`, `schottkyEigen_of_chenevierLannes`: the tree's rank-16 inputs from the published theorem.
* `shtuka_picture_of_published`: **the shtuka picture of the rank-16 lattices**, every field, on constantterm/gln's accepted
  Lean and Chenevier–Lannes's theorem, with one input left: Lehmer at the primes past `396156469247999` in three classes.
-/

set_option autoImplicit false

namespace RH.TreeStitch.ChenevierLannes

open RH.Rank16Holonomy RH.GluedGenus RH.GLnGalois RH.PhaseIndependence

/-- **Chenevier–Lannes, Théorème V.2.2 (i)** (published; not in Lean), at the odd primes, in the tree's terms: the Kneser
operator of the rank-16 genus has the eigenvalues `N₁₆(p)` and `μ₁₆(p)`. -/
def ChenevierLannesV22 : Prop := CLSpectrum RH.D16Rung.genusNbr

/-- The tree's `μ₁₆(p)` is Chenevier–Lannes's printed eigenvalue (i). -/
theorem mu16_eq_chenevierLannes (p : ℕ) (hp : 2 ≤ p) :
    mu16 p = (p : ℚ) ^ 4 * ((p : ℚ) ^ 7 - 1) / ((p : ℚ) - 1) + (p : ℚ) ^ 7 +
      (tau p : ℚ) * ((p : ℚ) ^ 4 - 1) / ((p : ℚ) - 1) := by
  have h1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  simp only [mu16, Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

/-- Ikeda's eigenvalue `p^g (1 + a_p p^{−(k+g)/2+1} (p^g − 1)/(p − 1))` at `k = 12`, `g = 4`, `a_p = τ(p)` is the printed
eigenvalue (ii), `p⁴ + τ(p) p⁻³ (p⁴ − 1)/(p − 1)`. -/
theorem ikeda_eigenvalue (p : ℕ) (hp : 2 ≤ p) :
    (p : ℝ) ^ 4 * (1 + (tau p : ℝ) * (p : ℝ) ^ (-(12 + 4 : ℝ) / 2 + 1) * ((p : ℝ) ^ 4 - 1) / ((p : ℝ) - 1)) =
      (p : ℝ) ^ 4 + (tau p : ℝ) * ((p : ℝ) ^ 3)⁻¹ * ((p : ℝ) ^ 4 - 1) / ((p : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have e : (p : ℝ) ^ (-(12 + 4 : ℝ) / 2 + 1) = ((p : ℝ) ^ 7)⁻¹ := by
    rw [show (-(12 + 4 : ℝ) / 2 + 1) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp0.le, Real.rpow_natCast]
  rw [e]
  field_simp

/-- **`CountCL` for the lattices' own counts, from Chenevier–Lannes's theorem.** -/
theorem countCL_of_chenevierLannes (h : ChenevierLannesV22) : CountCL RH.D16Rung.genusNbr :=
  (RH.D16Rung.clSpectrum_iff_countCL RH.D16Rung.genusNbr RH.WittSixteen.wardBalanced16).1 h

theorem chenevierLannes_iff_countCL : ChenevierLannesV22 ↔ CountCL RH.D16Rung.genusNbr :=
  RH.D16Rung.clSpectrum_iff_countCL RH.D16Rung.genusNbr RH.WittSixteen.wardBalanced16

/-- The tree's Ikeda input, the Hecke relation of the Schottky form at `D₄`, from Chenevier–Lannes's theorem. -/
theorem schottkyEigen_of_chenevierLannes (h : ChenevierLannesV22) : RH.EichlerProof.SchottkyEigen :=
  RH.EichlerProof.countCL_iff_schottkyEigen.1 (countCL_of_chenevierLannes h)

/-- **The shtuka picture of the rank-16 lattices on accepted and published theorems**: constantterm/gln's three statements,
Chenevier–Lannes's Théorème V.2.2, and Lehmer at the primes past `396156469247999` in three classes, read as the cusp count
off the window's centre. -/
theorem shtuka_picture_of_published (hG : LanglandsGroup) (hR : EigenformRepresentation) (hT : RepresentationRamanujan)
    (hCL : ChenevierLannesV22)
    (hN : ∀ p : ℕ, p.Prime → 396156469247999 ≤ p → RH.LehmerClasses.InResidualClasses16384 p →
      691 * (cuspT RH.D16Rung.genusNbr p : ℚ) ≠ (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11)) :
    RH.PhaseIndependence.Shtuka.ShtukaPicture RH.D16Rung.genusNbr :=
  RH.TreeStitch.LinksGlnCounts.shtuka_picture_of_counts hG hR hT (countCL_of_chenevierLannes hCL) hN

/-- The same with Lehmer at the primes as stated. -/
theorem shtuka_picture_of_published_lehmer (hG : LanglandsGroup) (hR : EigenformRepresentation)
    (hT : RepresentationRamanujan) (hCL : ChenevierLannesV22) (hL : LehmerTau) :
    RH.PhaseIndependence.Shtuka.ShtukaPicture RH.D16Rung.genusNbr :=
  RH.TreeStitch.LinksGlnShtuka.shtuka_picture_of_gln hG hR hT (countCL_of_chenevierLannes hCL) hL

end RH.TreeStitch.ChenevierLannes

#print axioms RH.TreeStitch.ChenevierLannes.mu16_eq_chenevierLannes
#print axioms RH.TreeStitch.ChenevierLannes.ikeda_eigenvalue
#print axioms RH.TreeStitch.ChenevierLannes.countCL_of_chenevierLannes
#print axioms RH.TreeStitch.ChenevierLannes.chenevierLannes_iff_countCL
#print axioms RH.TreeStitch.ChenevierLannes.schottkyEigen_of_chenevierLannes
#print axioms RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published
#print axioms RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published_lehmer
