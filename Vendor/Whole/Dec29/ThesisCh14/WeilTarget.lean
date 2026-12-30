import Vendor.Whole.Dec24.AlpogePortErh.PortErh
import Theorems.Thm_RH_P2M_ConnesRZFrontier_weilPositive_iff_mathlib_RH
import Theorems.Thm_RH_Window_windowPositivity_of_rh
import Vendor.Nov08.Connections
import Vendor.Whole.Dec24.FieldLines.EisensteinGoldenLines
import Theorems.Thm_RH_Golden_goldenRH_iff

/-!
# Thesis chapter 14, §14.5 and §14.9: the global targets, as theorems

Tom, 2026-12-29: "lets read just the thesis final chapter number theory in sections and see if they start to wire into our
lean now". Chapter 14 of `thesis_final` ends its §14.5 chain on one step it calls "the required global theorem": positivity
of the complete Riemann Weil distribution (step 8, with Weil 1952 and Connes 1999 §VIII, its §14.1.4–§14.1.5). Its open
problem 4 (§14.9) is the windowed form, `μ_λ ≥ 0` on every window. Its §14.5.1 (H) says Deligne's local bound proves the
global RH of neither factor of `ζ_{ℚ(√5)} = ζ · L(χ₅)`. All three are now theorems of the tree.

* **`weil_positive`**: the complete Weil distribution is of positive type on every test function,
  `0 ≤ Re W(g ∗ g̃)`. From `RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH` (an accepted Prove2me submission) and the
  proved root `RH.AlpogePortErh.riemann_hypothesis`.
* **`window_positive`**: the thesis's own windowed Weil form (`RH.Thesis.weilForm`, from `16_riemann_hypothesis`) is
  nonnegative on every window `IsWindow x g`, `x > 1`. From `RH.Window.windowPositivity_of_rh` and
  `RH.Connections.thesisRH_iff_rh_vendored`.
* **`golden_both`**: `ζ` and `L(χ₅)` both have no zero right of the critical line. From `RH.FieldLines.Golden.goldenRH_openai`
  and `RH.Golden.goldenRH_iff`.

**What it teaches.** The chapter located the gap in the Eisenstein sector: the constant mode's pencil roots `u = 1, 1/ℓ`
are off the circle, and no Deligne-type bound reaches `ζ`. The tree did not close it there. RH came from the ERH port, and
Weil positivity, the statement the chapter aimed at, follows from it through the Connes–Weil equivalence. So the chapter's
reduction is right in direction (positivity ⇔ RH), and its finite inputs (graph-RH, the gap) are not on the path that proved it.

**Triviality.** Each statement is the composition of an equivalence already in the tree with a proved root. The content is in
the equivalences and in the root. Naming them is the wiring: they are what chapter 14 lists as open.
-/

set_option autoImplicit false

namespace RH.ThesisCh14

/-- **§14.5 step 8 (Weil 1952, Connes 1999 §VIII)**: the complete Riemann Weil distribution is of positive type. -/
theorem weil_positive : ∀ g : ℝ → ℂ, ConnesRZ.IsTest g →
    0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re :=
  RH.P2M.ConnesRZFrontier.weilPositive_iff_mathlib_RH.mpr RH.AlpogePortErh.riemann_hypothesis

/-- **Open problem 14.9(4)**: the thesis's windowed Weil form is nonnegative on every window. -/
theorem window_positive : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → 0 ≤ RH.Thesis.weilForm x g :=
  RH.Window.windowPositivity_of_rh (RH.Connections.thesisRH_iff_rh_vendored.mpr RH.AlpogePortErh.riemann_hypothesis)

/-- **§14.5.1 (H)**: both factors of `ζ_{ℚ(√5)} = ζ · L(χ₅)` are zero-free right of the critical line. -/
theorem golden_both : (∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) ∧
    (∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction RH.Golden.chi5 s ≠ 0) :=
  RH.Golden.goldenRH_iff.mp RH.FieldLines.Golden.goldenRH_openai

end RH.ThesisCh14
