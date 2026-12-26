import Vendor.Whole.Dec25.ZetaDirac.HilbertPolya
import Vendor.Whole.Dec25.ZetaDirac.SimpleZeros
import Vendor.Whole.Dec25.ZetaDirac.DiracKrein
import Vendor.Whole.Dec25.ZetaDirac.ZetaPrime
import Theorems.Thm_RH_riemann_hypothesis

/-!
# Laugesen's scalar operator on the tree's RH (2026-12-25)

`RH.riemann_hypothesis` discharges the hypothesis of `eigenvalue_real`: every eigenvalue of Laugesen's scalar operator
is real, with no hypothesis. What a Hilbert–Pólya or Krein metric for the operator still decides is simplicity
(`real_and_simple`, `exists_chain_iff`).

On RH every zero `ρ = ½ + iγ` has a real `γ = zOf ρ` (`zOf_real`), so Laugesen's Dirac eigenfunction at `γ` has the
Krein norm of `DiracKrein.lean`, and with `SimpleZeros.lean` it is explicit: `[Y_γ, Y_γ]_J = -ρ(ρ - 1)/2 · Γℝ(ρ) · ζ′(ρ) · i`
(`krein_at_zero`). It vanishes exactly at the multiple zeros (`krein_eq_zero_iff`).
-/

namespace RH.ZetaDirac

open RH.Thesis.Polya

/-- **Every eigenvalue of Laugesen's scalar operator is real** (on `RH.riemann_hypothesis`). -/
theorem eigenvalue_real_onRH {z : ℂ} {w : ℝ → ℂ} (h : IsEigenfunction z w) : z.im = 0 :=
  eigenvalue_real RH.riemann_hypothesis h

/-- The spectrum of `T` is the zero set of `Ξ`, and it lies on the real line. -/
theorem spectrum_real {z : ℂ} (hz : xiLine z = 0) : z.im = 0 := by
  obtain ⟨w, hw⟩ := (exists_eigenfunction_iff z).mpr hz
  exact eigenvalue_real_onRH hw

/-- On RH, `γ = zOf ρ = -i(ρ - ½)` is real at every nontrivial zero. -/
theorem zOf_real {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    ((RH.Plans.FillDeBruijn.zOf ρ).re : ℂ) = RH.Plans.FillDeBruijn.zOf ρ := by
  have hre : ρ.re = 1 / 2 := RH.riemann_hypothesis ρ hρ.1 hρ.not_trivial.1 hρ.not_trivial.2
  apply Complex.ext <;> simp [RH.Plans.FillDeBruijn.zOf, hre]

theorem xiLine_re_zOf {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    xiLine ((RH.Plans.FillDeBruijn.zOf ρ).re : ℂ) = 0 := by
  rw [zOf_real hρ]
  exact RH.Plans.FillDeBruijn.xiLine_zOf ((RH.Thesis.Xi.xi_zero_iff ρ).mpr hρ)

/-- **The Krein norm of Laugesen's eigenfunction at a zero of `ζ`** is the archimedean factor times `ζ′(ρ)`. -/
theorem krein_at_zero {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    krein (RH.Plans.FillDeBruijn.zOf ρ).re =
      -(ρ * (ρ - 1) / 2 * Complex.Gammaℝ ρ * deriv riemannZeta ρ * Complex.I) := by
  rw [krein_eq (xiLine_re_zOf hρ), zOf_real hρ, deriv_xiLine_zOf hρ]

/-- **The eigenfunction is Krein-neutral exactly at a multiple zero.** -/
theorem krein_eq_zero_iff {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    krein (RH.Plans.FillDeBruijn.zOf ρ).re = 0 ↔ Zeta23.zeroMult ρ ≠ 1 := by
  rw [krein_eq (xiLine_re_zOf hρ), zOf_real hρ, neg_eq_zero, Ne, zeroMult_eq_one_iff hρ, not_not]

/-- **On the tree's RH, at least a third of every window carries positive normalised Hilbert–Pólya weight**
`|ζ′(½ + iγ)|` (`ZetaPrime.third_positive`). -/
theorem third_positive_onRH : type_of% (third_positive RH.riemann_hypothesis) :=
  third_positive RH.riemann_hypothesis

end RH.ZetaDirac
