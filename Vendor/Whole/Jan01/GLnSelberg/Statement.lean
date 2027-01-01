import Vendor.Whole.Dec29.GLnWaves.Statement
import Vendor.Whole.Dec29.GLnGalois.Statement

/-!
# Selberg's ¼ for the classical Maass forms of every level, from constantterm/gln, as a named statement

Tom, 2027-01-01: "Do Selberg's ¼"; "I thought you had the answer in GLn".

Source: `github.com/constantterm/gln`, commit `2e2c0bfdd88e`, `Challenge.lean`, namespace
`MainClauses.ArithmeticGeometry.Congruence` (lines 30904–31134). The definitions of §1 are copied word for word (lines 30916–31084).
The named statement of §2 is two conjuncts of theirs with fields dropped, so it is weaker than theirs and not word for word:
`SelbergBoundClassicalForms` (line 31131), a conjunct of `Results.ramanujan_selberg` (line 37630), is
`(∀ F, (∀ n > 0, Selberg F n) ∧ Hyperbolic F ∧ Hecke F ∧ …) ∧ ∀ N > 0, Rational N`; here we keep, of `Hyperbolic F` at `F = ℚ`,
the field `real`, and of `Rational N` the fields `zero` and `forms`. (`EigenvalueOneQuarterClassicalForms`, line 31134, a conjunct of
`Results.eigenvalue_one_quarter_implies_artin`, has the same two.)

* `Hyperbolic.real`: a nonzero Maass form of weight `k` on `GL₂` over a number field has, at each real place, eigenvalue `μ` with
  `μ` real and `μ ≥ ¼`, or `μ = (l/2)(1 − l/2)` for an integer `2 ≤ l ≤ |k|` of the parity of `k` (the discrete series).
* `Rational.zero`, `Rational.forms`: over `ℚ`, the classical Maass forms of level `N`, character `χ` and weight `k` are exactly those
  Maass forms, through `family`; at weight `0` they are the tree's `RH.GLnWaves.IsMaassForm` (gln's `Classical2.IsMaassForm`).

Nothing of that repository is compiled here; the statement is a hypothesis wherever it is used.
-/

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex MeasureTheory
open NumberField.mixedEmbedding (normAtPlace latticeBasis mixedSpaceOfRealSpace)
open scoped Classical ComplexConjugate nonZeroDivisors MatrixGroups

noncomputable section

namespace RH.GLnGalois.Congruence

open RamanujanSelberg (G Pl q)

/-! ## 1. Their definitions -/

abbrev RealPlace (F : Type) [Field F] [NumberField F] := {w : InfinitePlace F // w.IsReal}

abbrev InfiniteAdeleSpace (F : Type) [Field F] [NumberField F] := mixedEmbedding.mixedSpace F

abbrev ComplexPlace (F : Type) [Field F] [NumberField F] := {w : InfinitePlace F // w.IsComplex}

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def arch : GL (Fin n) F →* GL (Fin n) (InfiniteAdeleSpace F) := GeneralLinearGroup.map (mixedEmbedding F)

def Γ (N : ℕ) : Set (GL (Fin n) F) := {γ | γ.val.det = 1 ∧ ∀ a b, ∃ x : 𝓞 F, (γ.val - 1) a b = N * x}

def MeanZero {ι : Type} [Fintype ι] (u : (ι → InfiniteAdeleSpace F) → ℂ) : Prop := ∃ M : ℕ, M ≠ 0 ∧ (∀ (b : ι → 𝓞 F) x, u (x + fun i => mixedEmbedding F (M * b i)) = u x) ∧
  ∫ x in Set.univ.pi fun _ : ι => ZSpan.fundamentalDomain (latticeBasis F), u (M • x) = 0

def AtLeast (x : ℝ) (c : ℂ) : Prop := c.im = 0 ∧ x ≤ c.re

variable (F) in
abbrev Pt : Type := InfiniteAdeleSpace F × (InfinitePlace F → ℝ)

def upper : Set (Pt F) := {p | ∀ w, 0 < p.2 w}

section

variable (k : RealPlace F → ℤ) (μ : InfinitePlace F → ℂ) (f : Pt F → ℂ) (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F)

def den (w : InfinitePlace F) : ℝ := normAtPlace w (g 1 0 * p.1 + g 1 1) ^ 2 + (normAtPlace w (g 1 0) * p.2 w) ^ 2

def act : Pt F := (((g 0 0 * p.1 + g 0 1) * star (g 1 0 * p.1 + g 1 1) + g 0 0 * star (g 1 0) * mixedSpaceOfRealSpace (p.2 ^ 2)) * mixedSpaceOfRealSpace (den g p)⁻¹,
  fun w => normAtPlace w g.val.det * p.2 w / den g p w)

def slash : ℂ := (∏ w, ((((g 1 0 * p.1 + g 1 1).1 w : ℝ) + ((g 1 0).1 w * p.2 w.1 : ℝ) * I) / √(den g p w.1)) ^ (-k w)) * f (act g p)

def Positive : Prop := ∀ w, 0 < g.val.det.1 w

def along (x : InfiniteAdeleSpace F) (y : InfinitePlace F → ℝ) (u : Pt F → ℂ) (z : Pt F) : ℂ := fderiv ℝ u z (x, y)

structure IsMaass : Prop where
  zero : ∀ p ∉ upper, f p = 0
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) f upper
  real (w : RealPlace F) : let X := along (Pi.single w 1, 0) 0; let Y := along 0 (Pi.single w.1 1)
    ∀ p ∈ upper, -(p.2 w.1 : ℂ) ^ 2 * (X (X f) p + Y (Y f) p) + I * k w * p.2 w.1 * X f p = μ w.1 * f p
  complex (w : ComplexPlace F) : let X := along (0, Pi.single w 1) 0; let X' := along (0, Pi.single w I) 0; let Y := along 0 (Pi.single w.1 1)
    ∀ p ∈ upper, -(p.2 w.1 : ℂ) ^ 2 * (X (X f) p + X' (X' f) p + Y (Y f) p) + p.2 w.1 * Y f p = μ w.1 * f p
  level : ∃ N ≠ 0, ∀ γ ∈ Γ N, slash k f (arch γ) = f
  growth : ∃ (C : ℝ) (m : ℕ), ∀ p, ‖f p‖ ≤ C * (1 + ‖p‖ + ‖p.2⁻¹‖) ^ m
  cusp (σ : GL (Fin 2) F) : σ.val.det = 1 → ∀ p, MeanZero fun x : Unit → InfiniteAdeleSpace F => slash k f (arch σ) (p + (x (), 0))

end

variable (F) in
abbrev Ideals : Type := (FractionalIdeal (𝓞 F)⁰ F)ˣ

def prime (v : Pl F) : Ideals F := Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)

section

variable (𝔫 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) →* ℂ) (k : RealPlace F → ℤ) (μ : InfinitePlace F → ℂ) (f : Ideals F → Pt F → ℂ) (b : Pl F → ℂ)

def Links (𝔠 : Ideal (𝓞 F)) (𝔞 𝔟 : Ideals F) (γ : GL (Fin 2) F) : Prop := let c : FractionalIdeal (𝓞 F)⁰ F := 𝔠
  γ 0 0 ∈ c * (𝔞 / 𝔟).val ∧ γ 0 1 ∈ c * 𝔞.val ∧ γ 1 0 ∈ c * 𝔫 * 𝔟⁻¹.val ∧ γ 1 1 ∈ c ∧ γ 1 1 - 1 ∈ (𝔫 : FractionalIdeal (𝓞 F)⁰ F) ∧
    FractionalIdeal.spanSingleton _ γ.val.det = c ^ 2 * (𝔞 / 𝔟).val ∧ Positive (arch γ)

structure IsForm : Prop where
  level : 𝔫 ≠ ⊥ ∧ ∀ v : Pl F, v.asIdeal ∣ 𝔫 → χ v.asIdeal = 0
  maass (𝔞) : IsMaass k μ (f 𝔞)
  law (𝔠 𝔞 𝔟 γ) : Links 𝔫 𝔠 𝔞 𝔟 γ → χ 𝔠 • slash k (f 𝔞) (arch γ) = f 𝔟

def hecke (v : Pl F) (𝔞 : Ideals F) (p : Pt F) : ℂ :=
  (∑ᶠ β : 𝔞.val.coeToSubmodule ⧸ (𝔞 * prime v).val.coeToSubmodule.submoduleOf 𝔞.val.coeToSubmodule, f (𝔞 * prime v) (p + (mixedEmbedding F β.out.1, 0)) +
    χ v.asIdeal * f (𝔞 / prime v) p) / √(q v)

end

section

open UpperHalfPlane hiding I
variable {N : ℕ} (k : ℤ) (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : ℍ → ℂ)

def phase (γ : SL(2, ℤ)) (z : ℍ) : ℂ := (γ 1 0 * z + γ 1 1) / ‖(γ 1 0 * z + γ 1 1 : ℂ)‖

structure IsMaassForm : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) + I * k * z.im * fderiv ℝ (f ∘ ofComplex) z 1 = μ * f z
  modular : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * phase γ z ^ k * f z
  growth (γ : SL(2, ℤ)) : ∃ m : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ m
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, phase γ (x +ᵥ z) ^ (-k) * f (γ • (x +ᵥ z)) = 0

def family (𝔞 : Ideals ℚ) (p : Pt ℚ) : ℂ := if p ∈ upper then
  f (ofComplex ((p.1.1 ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ + p.2 Rat.infinitePlace * I) / FractionalIdeal.absNorm 𝔞.val)) else 0

def onIdeals : Ideal (𝓞 ℚ) →* ℂ := χ.toMonoidHom.comp ((Nat.castRingHom (ZMod N)).toMonoidHom.comp Ideal.absNorm.toMonoidHom)

end

/-! ## 2. The named statement (fields dropped) -/

variable (F) in
/-- Of their `Hyperbolic F` (line 31032), the field `real`. -/
def HyperbolicReal : Prop := ∀ (k μ) (f : Pt F → ℂ) (w : RealPlace F), IsMaass k μ f →
  (f ≠ 0 → AtLeast (1 / 4) (μ w.1) ∨ ∃ l : ℤ, 2 ≤ l ∧ l ≤ |k w| ∧ Even (k w - l) ∧ μ w.1 = l / 2 * (1 - l / 2))

variable (N : ℕ) in
/-- Of their `Rational N` (line 31075), the field `zero` and the first two conjuncts of `forms`. -/
structure RationalForms : Prop where
  zero (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : UpperHalfPlane → ℂ) : IsMaassForm 0 χ μ f ↔ RH.GLnWaves.IsMaassForm χ μ f
  forms (k : ℤ) (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : UpperHalfPlane → ℂ) :
    (IsMaassForm k χ μ f ↔ IsForm (Ideal.span {(N : 𝓞 ℚ)}) (onIdeals χ) (fun _ => k) (fun _ => μ) (family f)) ∧ (family f = 0 ↔ f = 0)

/-- **constantterm/gln's Selberg bound for the classical forms, at `ℚ`**: `Hyperbolic.real` over `ℚ` and `Rational N` (fields
`zero`, `forms`) at every level. Weaker than their `SelbergBoundClassicalForms` (fields dropped). -/
def SelbergClassical : Prop := HyperbolicReal ℚ ∧ ∀ N > 0, RationalForms N

end RH.GLnGalois.Congruence
