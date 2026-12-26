import Vendor.Whole.Dec25.ZetaDirac.HilbertPolya
import Theorems.Thm_RH_riemann_hypothesis

/-!
# Laugesen's scalar operator on the tree's RH (2026-12-25)

`RH.riemann_hypothesis` discharges the hypothesis of `eigenvalue_real`: every eigenvalue of Laugesen's scalar operator
is real, with no hypothesis. What a Hilbert–Pólya or Krein metric for the operator still decides is simplicity
(`real_and_simple`, `exists_chain_iff`).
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

end RH.ZetaDirac
