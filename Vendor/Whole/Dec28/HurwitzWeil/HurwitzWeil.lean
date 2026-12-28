import Vendor.Whole.Dec28.WeilRoots.WeilRoots
import Vendor.Whole.Dec25.SpinCharacters.HurwitzLaw

/-!
# Hurwitz: Sato–Tate for the quaternion angles from the Weil conjectures

Tom, 2026-12-28: "and with huritwtiz", after the phase join.

What the tree has on the Hurwitz side (`RH.SpinCharacters`, `Vendor/Whole/Dec25/SpinCharacters/`): every Hurwitz quaternion
`x` of norm `m` is a pure phase, `(tr x)² ≤ 4m` (`htr_sq_le`), with class angle `θ_x ∈ [0, π]` (`hurwitzAngle`); the Hecke
trace is the spin-`n/2` harmonic of those angles, `heckeTr n m = √mⁿ Σ_{N x = m} χ_n(θ_x)` (`heckeTr_eq_angles`), and by
Eichler's link `24 Σ_i a_{g_i}(m)` over the weight-`n + 2` eigenforms on `Γ₀(2)` (`double_character`). The moments of the
`24(p + 1)` angles at `p` are bounded by `n + 1` with nothing assumed; they tend to the Sato–Tate law `(2/π) sin²θ` under
`FormsRamanujan`, Deligne's bound `|a(p)| ≤ 2 p^{(n+1)/2}` for those forms (`hurwitz_satoTate_of_forms`), which the tree
does not have for weight `≥ 3`: the pointwise phases give each quaternion's term, and Ramanujan for the forms is the
square-root cancellation among the `p + 1` of them.

Here that hypothesis is reduced, through `RH.GLnPolarized.WeilRoots`, to the Weil conjectures and one occurrence:

* `FormsInCohomology`: the Satake roots `α, β` (`α + β = a(p)`, `αβ = p^{n+1}`) of every such form at every odd prime sit in
  the weight-`n + 1` cohomology of a smooth proper variety over `𝔽_p` (Deligne: the Kuga–Sato variety of dimension
  `n + 1` over the modular curve, Scholl's motive of the form);
* `formsRamanujan_of_weil`: the Weil conjectures and `FormsInCohomology` give `FormsRamanujan`;
* `hurwitzRamanujan_of_weil`, `hurwitz_satoTate_of_weil`: so the Hurwitz quaternion angles at `p` tend to the Sato–Tate
  law as `p → ∞`, from the Weil conjectures and the occurrence.

`RH.WeilDischarge.weilConjectures` (AxiomMath's theorem through `Ports/AxiomWeil`, compiling) is the first hypothesis; the
occurrence is the second, and it is the dimension `n + 1 ≥ 2` that the port's general `d` is for.
-/

set_option autoImplicit false

noncomputable section

open Real
open RH.HeckeAngleLaw (haar)
open RH.GLnPolarized.WeilRoots (InCohomology roots_of_inCohomology)
open RH.SpinCharacters
open RH.EichlerHurwitz RH.EichlerLink CongruenceSubgroup UpperHalfPlane ModularFormClass

namespace RH.HurwitzWeil

/-- **The level-2 eigenforms in cohomology**: at every odd prime `p`, the Satake roots of every normalized Hecke eigenform of
weight `n + 2` on `Γ₀(2)` occur in the weight-`n + 1` cohomology of a smooth proper geometrically irreducible variety over a
field with `p` elements (`InCohomology`). -/
def FormsInCohomology : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ g : CuspForm (Gamma0 2) ((n : ℤ) + 2), IsNormalizedEigenformWt (n + 2) 2 g →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ α β : ℂ, α + β = (qExpansion 1 g).coeff p ∧ α * β = (p : ℂ) ^ (n + 1) ∧
      InCohomology p (n + 1) {α, β}

/-- **Deligne's bound for the level-2 eigenforms from the Weil conjectures**: with the Satake roots in cohomology, each has
size `p^{(n+1)/2}`, so `|a(p)| ≤ 2 p^{(n+1)/2}`. -/
theorem formsRamanujan_of_weil (hW : RHIntake.WeilDeligne.WeilConjecturesStatement) (hC : FormsInCohomology) :
    FormsRamanujan := by
  intro n hn g hg p hp hp2
  obtain ⟨α, β, hsum, -, hcoh⟩ := hC n hn g hg p hp hp2
  obtain ⟨hpure, -⟩ := roots_of_inCohomology hW hcoh
  have hα := hpure α (by simp) (RingHom.id ℂ)
  have hβ := hpure β (by simp) (RingHom.id ℂ)
  simp only [RingHom.id_apply] at hα hβ
  have e : (p : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) = Real.sqrt p ^ (n + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [← hsum]
  calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
    _ = 2 * Real.sqrt p ^ (n + 1) := by rw [hα, hβ, e]; ring

/-- **The Hurwitz traces have square-root cancellation**, from the Weil conjectures and the occurrence. -/
theorem hurwitzRamanujan_of_weil (hW : RHIntake.WeilDeligne.WeilConjecturesStatement) (hC : FormsInCohomology) :
    HurwitzRamanujan :=
  hurwitzRamanujan_of_forms (formsRamanujan_of_weil hW hC)

/-- **Sato–Tate for the Hurwitz quaternion angles from the Weil conjectures**: the mean of any continuous `f` over the
`24(p + 1)` angles `θ_x ∈ [0, π]` of the Hurwitz quaternions of norm `p` tends to `∫₀^π f (2/π) sin²θ` as `p → ∞`. -/
theorem hurwitz_satoTate_of_weil (hW : RHIntake.WeilDeligne.WeilConjecturesStatement) (hC : FormsInCohomology)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P ≤ p →
      |hurwitzMean p f - ∫ θ in (0 : ℝ)..π, f θ * haar θ| < ε :=
  hurwitz_satoTate_of_forms (formsRamanujan_of_weil hW hC) hf

end RH.HurwitzWeil
