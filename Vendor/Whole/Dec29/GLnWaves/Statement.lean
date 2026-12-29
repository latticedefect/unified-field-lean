import Mathlib

/-!
# The classical Maass forms of constantterm/gln, as named statements

Tom, 2026-12-29: `https://github.com/constantterm/gln`.

Source: `github.com/constantterm/gln`, commit `2e2c0bfdd88e` (anonymous, Apache 2.0; Lean 4.34.1; 129,496 Lean files, 18,164,373
lines). The definitions of §1 are copied word for word from its `Challenge.lean`:
`GeneralLinearForms.MainStatements₂.Classical2` (lines 20454–20530) and `MainClauses.ArithmeticGeometry.MaassFormsAdelic`
(`cyclotomicIntegers`, `maassHecke`, `Coefficients`, lines 24892–24965). They use Mathlib alone.

The two statements of §2 are two fields of `MaassFormsAdelic.Result` (lines 25007–25016), the second conjunct of the theorem
`Results.eigenvalue_one_quarter_implies_artin` (line 37647; proof `MaassFormsAdelic.result`, module `Results.Main`):
* `MaassCoefficients` is the field `coefficients`, word for word.
* `EigenformSource` is **not** word for word. It is the field `oldforms` with conjuncts dropped, so it is weaker than theirs: of
  `IsSource` it keeps `normal`, `character`, `eigenvalues` and `parity`, and of the cuspidal representation in `adelic` it keeps
  `Attached.completion`: one `Λ` with `Complete` and with the field `zeros` of `IsCompletion`.

Nothing of that repository is compiled here. Both statements are hypotheses wherever they are used. Outside status on 2026-12-29
15:31 UTC (`math.mit.edu/~drew/gln`): 5 of 8 checks passed, the comparator still running, 2 without a verdict because the export is
too large, none rejected.
-/

set_option autoImplicit false

open NumberField Filter Topology Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ContDiff

noncomputable section

namespace RH.GLnWaves

/-! ## 1. Their definitions -/

structure IsMaassForm {N : ℕ} (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) = μ * f z
  modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * f z
  growth (γ : SL(2, ℤ)) : ∃ n : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ n
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0

inductive Kind | hol (w : ℕ) | maass (t : ℝ)

def Kind.k : Kind → ℤ | .hol w => w + 1 | .maass _ => 0

def Kind.W : Kind → ℝ → ℝ
  | .hol w, y => √y ^ (w + 1) * Real.exp (-2 * π * y)
  | .maass t, y => √y * ∫ u : ℝ, Real.exp (-2 * π * y * Real.cosh u) * Real.cos (t * u)

def Kind.refl : Kind → (ℍ → ℂ) → ℍ → ℂ | .hol _, f => f | .maass _, f => fun z => f (J • z)

def Kind.shifts (e m : ℕ) : Kind → Multiset ℂ
  | .hol w => ((Multiset.range ((m + 1) / 2)).bind fun j : ℕ => {((m : ℂ) - 2 * j) * w / 2, ((m : ℂ) - 2 * j) * w / 2 + 1}) + if 2 ∣ m then {((m / 2 % 2 : ℕ) : ℂ)} else 0
  | .maass t => (Multiset.range (m + 1)).map fun j : ℕ => ((e * m % 2 : ℕ) : ℂ) + ((m : ℂ) - 2 * j) * t * I

open Polynomial in
def two (t d : ℂ) : Multiset ℂ := (X ^ 2 - C t * X + C d).roots

abbrev rt (n : ℕ) : ℂ := (√(n : ℝ) : ℝ)

section

variable (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (b : ℕ → ℂ)

def IsForm : Prop := match κ with
  | .hol w => (∃ g : CuspForm (Gamma1 N) (w + 1), ⇑g = f) ∧ ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * (γ 1 0 * z + γ 1 1) ^ (w + 1) * f z
  | .maass t => IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f

def hecke (p : ℕ) (z : ℍ) : ℂ := (χ p * (p : ℂ) ^ (κ.k - 1) * f (ofComplex (p * z)) + (∑ j ∈ .range p, f (ofComplex ((z + j) / p))) / p) / (√(p : ℝ) : ℂ) ^ (κ.k - 1)

def dil (d : ℕ) (z : ℍ) : ℂ := f (ofComplex (d * z))

def oldForms (N : ℕ) : Set (ℍ → ℂ) := {h | ∃ (M d : ℕ) (ψ : DirichletCharacter ℂ M) (g : ℍ → ℂ), M < N ∧ M * d ∣ N ∧ IsForm κ ψ g ∧ h = dil g d}

def peterssonIntegral₂ (N : ℕ) (g f : ℍ → ℂ) : ℂ := ∑ᶠ γ : SL(2, ℤ) ⧸ Gamma1 N, ∫ z in ModularGroup.fd, petersson κ.k g f (γ.out⁻¹ • z)

structure IsEigenform : Prop where
  pos : 0 < N
  form : IsForm κ χ f
  ne : f ≠ 0
  eigen : ∀ p : ℕ, p.Prime → ¬p ∣ N → hecke κ χ f p = b p • f

structure IsNew : Prop extends IsEigenform κ χ f b where
  new : ∀ g ∈ oldForms κ N, peterssonIntegral₂ κ N g f = 0

def Expands (c : ℤ → ℂ) : Prop := c 0 = 0 ∧ (∃ C, ∀ n, ‖c n‖ ≤ C) ∧
  ∀ z : ℍ, HasSum (fun n : ℤ => c n * κ.W (|(n : ℝ)| * z.im) * exp (2 * π * I * n * z.re)) ((√z.im : ℂ) ^ κ.k * f z)

def roots (p : ℕ) : Multiset ℂ := (two (b p) (χ p)).filter (· ≠ 0)

def Complete (β : ℕ → Multiset ℂ) (μ : Multiset ℂ) (Q : ℕ) (ε : ℂ) (Λ : ℂ → ℂ) : Prop := Differentiable ℂ Λ ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧
  ∀ s : ℂ, 2 < s.re → HasProd (fun p : Nat.Primes => ((β p).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) (Λ s / ((Q : ℂ) ^ (s / 2) * (μ.map fun m => Gammaℝ (s + m)).prod))

structure Normal (e : ℕ) (η : ℂ) : Prop extends IsNew κ χ f b where
  coeff : b 1 = 1 ∧ ∃ c, Expands κ f c ∧ ∀ n : ℕ, b n = √(n : ℝ) * c n
  all : ∀ p : ℕ, p.Prime → hecke κ χ f p = b p • f
  parity : e ≤ 1 ∧ κ.refl f = (-1 : ℂ) ^ e • f
  fricke : ‖η‖ = 1 ∧ ∀ z : ℍ, f (ofComplex (-1 / (N * z))) = η * (√(N : ℝ) * z : ℂ) ^ κ.k * conj (f (J • z))

def sign (e : ℕ) (η : ℂ) : ℂ := I ^ κ.k * (-1) ^ e * η

end

def cyclotomicIntegers (M : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {exp (2 * π * I / M)}

def maassHecke {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (√n : ℂ)⁻¹ * ∑ ad ∈ n.divisorsAntidiagonal, χ ad.1 *
    ∑ b ∈ Finset.range ad.2, f (ofComplex ((ad.1 * z + b) / ad.2))

structure Coefficients {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (f : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) : Prop where
  eigenvalue (n) : maassHecke χ n f = b n • f
  fourier : Expands (.maass t) f fun n => (if n < 0 then (-1) ^ e else 1) * b n.natAbs / rt n.natAbs
  product (m n) : b m * b n = ∑ d ∈ (m.gcd n).divisors, χ d * b (m * n / d ^ 2)
  bound (n) : ‖b n‖ ≤ n.divisors.card
  euler (s : ℂ) : 1 < s.re → LSeriesSummable b s ∧
    HasProd (fun p : Nat.Primes => (1 - b p * ((p : ℕ) : ℂ) ^ (-s) + χ (p : ℕ) * (((p : ℕ) : ℂ) ^ (-s)) ^ 2)⁻¹) (LSeries b s)
  algebraic : t = 0 → ∃ M > 0, ∀ n, b n ∈ cyclotomicIntegers M

/-! ## 2. Their two theorems -/

/-- **Ramanujan's bound for Maass newforms** (their field `MaassFormsAdelic.Result.coefficients`, word for word): the coefficients of a
normalised newform of level `N` and eigenvalue `¼ + t²` are its Hecke eigenvalues, multiply as Hecke's do, and satisfy
`‖b n‖ ≤ d(n)`. -/
def MaassCoefficients : Prop :=
  ∀ (t : ℝ) (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ),
    Normal (.maass t) χ f b e η → Coefficients χ t f b e

/-- What is kept of their `IsSource`: `f` comes from the normalised newform `g` of level `M ∣ N`, with the same eigenvalues and
parity, and the completed `L`-function of `g` is entire, has its functional equation and Euler product, and vanishes only on
`Re s = ½`. -/
structure Source (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ) {M : ℕ} (ψ : DirichletCharacter ℂ M)
    (g : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ) : Prop where
  normal : Normal κ ψ g b e η
  character : ∃ h : M ∣ N, DirichletCharacter.changeLevel h ψ = χ
  eigenvalues (p : ℕ) : p.Prime → ¬p ∣ N → a p = b p
  parity : κ.refl f = (-1 : ℂ) ^ e • f
  completion : ∃ Λ : ℂ → ℂ, (∀ s, Λ s = 0 → s.re = 1 / 2) ∧ Complete (roots ψ b) (κ.shifts e 1) M (sign κ e η) Λ

/-- **Every eigenform comes from a newform whose completed `L`-function has all its zeros on the line** (their field
`MaassFormsAdelic.Result.oldforms`, conjuncts dropped as the header says). -/
def EigenformSource : Prop :=
  ∀ (κ : Kind) (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ), IsEigenform κ χ f a →
    ∃ M, ∃ ψ : DirichletCharacter ℂ M, ∃ g b e η, Source κ χ f a ψ g b e η

end RH.GLnWaves
