import re, json
OUT='/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Dec24/FieldWeilLevels/'
SRC='/Users/tomblackburn/Developer/rh-lean/Vendor/Whole/Nov05/EFBridge.lean'
L=open(SRC).read().split('\n')
MATHLIB=[l for l in L[:404] if l.startswith('import Mathlib')]
DEFS=['import Definitions.Def_RH_Thesis_WeilForm','import Definitions.Def_RH_Thesis_Xi','import Definitions.Def_RH_Thesis_Zeros']
def rep(t,a,b,count=1):
    n=t.count(a)
    assert n==count, (a[:80],n)
    return t.replace(a,b)
wa=open('WindowA.body').read(); wb=open('WindowB.body').read()
had=open('Hadamard.body').read(); zs=open('ZeroSide.body').read()
# ---- patches
had=rep(had,'open Complex ExplicitFormulaWindows Xi','open Complex RH.FieldWeilLevels.Xi')
had=rep(had,"""    simp only [Set.mem_setOf_eq, Ne, xi_zero_iff]
    rintro ⟨-, -, h3⟩
    norm_num at h3""","""    simp only [Set.mem_setOf_eq, Ne]
    intro h2
    have h3 := ((xi_strip Ξ) 2 h2).2
    norm_num at h3""")
had=rep(had,"""  rw [Ne, xi_zero_iff]
  rintro ⟨-, -, h3⟩
  norm_num at h3""","""  intro h2
  have h3 := ((xi_strip Ξ) 2 h2).2
  norm_num at h3""")
zs=rep(zs,"noncomputable instance : Countable (XiZeros Ξ) := (xiZeroSet_countable Ξ).to_subtype",
 "noncomputable instance instCountableXiZeros : Countable (XiZeros Ξ) := (xiZeroSet_countable Ξ).to_subtype")
zs=rep(zs,"((xi_zero_iff u.val).mp u.property).2.2","((xi_strip Ξ) u.val u.property).2",2)
zs=rep(zs,"""  have hxi2 : Ξ (2:ℂ) ≠ 0 := by
    intro h
    rw [xi_eq_completed (by norm_num) (by norm_num)] at h
    have h2 : completedRiemannZeta (2:ℂ) = 0 := by
      have he : ((2:ℂ) * (2 - 1) / 2) = 1 := by norm_num
      rw [he, one_mul] at h
      exact h
    exact RH.FieldWeilLevels.PoleTerms.completedRiemannZeta_ne_zero_of_one_lt_re
      (by norm_num : (1:ℝ) < (2:ℂ).re) h2""","""  have hxi2 : Ξ (2:ℂ) ≠ 0 := RH.FieldWeilLevels.Xi.xi_two_ne_zero Ξ""")
zs=rep(zs,"""    have h' : riemannZeta u.val = 0 ∧ 0 < (u.val).re ∧ (u.val).re < 1 :=
      (xi_zero_iff u.val).mp u.property
    exact ⟨h'.2.1, h'.2.2⟩""","""    exact (xi_strip Ξ) u.val u.property""")
zs=rep(zs,"obtain ⟨_, hre0, hre1⟩ := (xi_zero_iff ρ.val).mp ρ.property","obtain ⟨hre0, hre1⟩ := (xi_strip Ξ) ρ.val ρ.property")
PRELUDE='''
section

namespace RH.FieldWeilLevels.Xi

/-- An entire function of order one with the shape of `ξ`: `Ξ(0) = ½`, `Ξ(1 − s) = Ξ(s)`, every zero in the open strip
`0 < Re s < 1`, and `‖Ξ(s)‖ ≤ exp(C‖s‖ log ‖s‖)` for `‖s‖ ≥ 2`. On the proof path it is what the Hadamard factorisation
and the zero side of the explicit formula on windows read of `ξ`; the completed Dirichlet `L`-functions of `χ₋₄`, `χ₋₃`,
`χ₅` (normalised) are instances. -/
class ZeroData (Ξ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ Ξ
  zero_eq : Ξ 0 = 1 / 2
  one_sub : ∀ s : ℂ, Ξ (1 - s) = Ξ s
  strip : ∀ s : ℂ, Ξ s = 0 → 0 < s.re ∧ s.re < 1
  growth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖Ξ s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)

variable (Ξ : ℂ → ℂ) [ZeroData Ξ]

/-- `Ξ` is entire. -/
theorem xi_differentiable : Differentiable ℂ Ξ := ZeroData.differentiable

/-- `Ξ(0) = ½`. -/
theorem xi_zero : Ξ 0 = 1 / 2 := ZeroData.zero_eq

/-- The functional equation `Ξ(1 − s) = Ξ(s)`. -/
theorem xi_one_sub (s : ℂ) : Ξ (1 - s) = Ξ s := ZeroData.one_sub s

/-- `Ξ(1) = ½`. -/
theorem xi_one : Ξ 1 = 1 / 2 := by
  have h := xi_one_sub Ξ 0
  rw [sub_zero] at h
  rw [h, xi_zero Ξ]

/-- Every zero of `Ξ` lies in the open strip `0 < Re s < 1`. -/
theorem xi_strip (ρ : ℂ) (h : Ξ ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := ZeroData.strip ρ h

/-- Order-one growth of `Ξ`. -/
theorem xi_growth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖Ξ s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖) :=
  ZeroData.growth

end RH.FieldWeilLevels.Xi

end
'''
def module(imports, doc, body):
    return '\n'.join(imports)+'\n\n'+doc+'\nset_option autoImplicit false\n\n'+body.strip()+'\n'
DOCA='''/-!
# Windows, digamma and Mellin transforms on vertical lines (the `ζ`-free part of the thesis explicit formula)

The declarations of the thesis explicit formula on windows (`Vendor/Whole/Nov05/EFBridge.lean`, where they are private)
that do not read `ξ`: the autocorrelation of a window, Weierstrass's product for `1/Γ` and the digamma series, the zero
transform `Z_g(ρ) = ∫ A_g(w) e^{(ρ−½)w} dw` and its square on the critical line, `Γℝ`'s log-derivative, the decay and
inversion of the window transform on vertical lines. On the proof path they serve the explicit formula on windows of
every completed `L`-function of the shape of `ξ` (`FieldWeilLevels.Formula`), the `χ₋₄`, `χ₋₃`, `χ₅` routes.
-/
'''
DOCB='''/-!
# Vertical-line integrals of window transforms (the `ζ`-free part of the thesis explicit formula, second half)

The `ξ`-free declarations of the zero-side swap, the right-line comb, the pole terms, the line shift and the assembly
bricks of the thesis explicit formula (`Vendor/Whole/Nov05/EFBridge.lean`): majorant integrals for `1/(s − ρ)` against
window decay, the half-line Mellin root of `1/(s − ρ)`, the rectangle shift between vertical lines, digamma growth on
strips. On the proof path they serve the explicit formula on windows of `FieldWeilLevels.Formula`.
-/
'''
DOCH='''/-!
# Hadamard's factorisation for an entire function of the shape of `ξ`

`ZeroData Ξ`: `Ξ` entire, `Ξ(0) = ½`, `Ξ(1 − s) = Ξ(s)`, zeros in `0 < Re s < 1`, order-one growth. Under it, the thesis's
Hadamard layer for `ξ` (`Vendor/Whole/Nov05/EFBridge.lean`), with `ξ` replaced by `Ξ`: the zero count `O(R log R)` from
Jensen, `Σ_ρ m_ρ/‖ρ‖² < ∞`, the genus-one product, `Ξ = e^{A+Bs} Π_ρ E₁(s/ρ)^{m_ρ}` and
`Ξ′/Ξ(s) = B + Σ_ρ m_ρ (1/(s − ρ) + 1/ρ)`. On the proof path it is the zero side of the explicit formula on windows of
`L(s, χ₋₄)`, `L(s, χ₋₃)`, `L(s, χ₅)`.
-/
'''
DOCZ='''/-!
# The zero side of the explicit formula on windows, for `Ξ` of the shape of `ξ`

The thesis's zero-side swap and zero-line collapse (`Vendor/Whole/Nov05/EFBridge.lean`) with `ξ` replaced by any `Ξ`
with `ZeroData Ξ`: `Σ_ρ m_ρ log(2 + ‖ρ‖)/‖ρ‖² < ∞`, the swap of the vertical integral with the zero series, the reflection
`ρ ↦ 1 − ρ` of the zeros with their multiplicities, the constant `B = −½ Σ_ρ m_ρ (1/ρ + 1/(1 − ρ))`, and the collapse
`B·I₀ + Σ_ρ m_ρ ∫ M(σ+iτ)(1/(s − ρ) + 1/ρ) dτ = π Σ_ρ m_ρ Z_g(ρ)`. On the proof path it is the zero side of the explicit
formula on windows of `L(s, χ₋₄)`, `L(s, χ₋₃)`, `L(s, χ₅)`.
-/
'''
P='Vendor.Whole.Dec24.FieldWeilLevels.'
open(OUT+'WindowA.lean','w').write(module(DEFS+MATHLIB,DOCA,wa))
open(OUT+'WindowB.lean','w').write(module(['import '+P+'WindowA'],DOCB,wb))
open(OUT+'Hadamard.lean','w').write(module(DEFS+MATHLIB,DOCH,PRELUDE+'\n'+had))
open(OUT+'ZeroSide.lean','w').write(module(['import '+P+'Hadamard','import '+P+'WindowB'],DOCZ,zs))
print('written')
