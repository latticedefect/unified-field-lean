import Vendor.Whole.Dec25.SymSqEntire.Series
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Shimura's integral for `SymSqEntire`: the interface

The open input `RH.GravityLaw.WaveRamanujan.SymSqEntire` (`Vendor/Whole/Dec24/GravityLaw/WaveRamanujan/SymSq.lean:102`) is,
with nothing assumed, `SymSqSeriesEntire` (`symSqEntire_iff_series`, `Vendor/Whole/Dec25/SymSqEntire/Series.lean`): the
completed Euler product `Γ_ℝ(w)Γ_ℝ(w+2ν)Γ_ℝ(w−2ν) L(Sym², w)` of every odd Hecke wave agrees on `w > 1` with an entire
function. This module fixes the objects and the statements of Shimura's proof (Shimura 1975, in the Maaß case as in
Gelbart–Jacquet 1978), so that the pieces can be proved apart and joined.

## The route

`θ(z) = ∑_n e^{2πin²z}` (`theta`, Mathlib's `jacobiTheta (2z)`). For `γ = [[a,b],[c,d]] ∈ Γ₀(4)`, `c > 0`,
`θ(γz) = (c/d) ε_d⁻¹ (cz+d)^{1/2} θ(z)` (`ThetaMultiplier`). The weight-½ Eisenstein series at `∞`,

  `E(z,u) = y^u + ∑_{c>0, 4∣c, (c,d)=1} κ(c,d) (cz+d)^{−1/2} (y/|cz+d|²)^u`, `κ(c,d) = (c/d) ε_d` (`eisHalf`),

is `∑_{Γ_∞\Γ₀(4)} j(γ,z)⁻¹ Im(γz)^u` with `j(γ,z) = θ(γz)/θ(z)`; by the multiplier,
`θ̄(z) E(z,u) y^{1/2} = ∑_{Γ_∞\Γ₀(4)} θ̄(γz) Im(γz)^{u+1/2}`, so with `ψ(4z)` (`Γ₀(4)`-invariant) the integral over the
fundamental domain `F4` unfolds to the strip (`Unfolding`). The zero mode in `x` of `ψ(4z) θ̄(z)` keeps the coefficients
`a(k²)`, and its Mellin transform is `4C₁ (8π)^{−u} A(u) ∑ b(k²) k^{−2u}` (`ZeroMode`), with
`A(u) = ∫₀^∞ besselKernel ν t e^{−t} t^{u−1} dt = √π 2^{1−u} Γ(u+ν)Γ(u−ν)/Γ(u+½)` and
`∑ b(k²) k^{−w} = L(Sym², w)/ζ(2w)` (`LocalFactors`). The completed series `ξ(4u) E(z,u)` continues to `Re u > 0` minus
`{¼, ½}`, of moderate growth in `y` uniformly on compacts (`EisContinuation`), from its Fourier expansion at `∞` alone
(`FourierExpansion`): the coefficients `ζ(4u) Z(n,u)` are quadratic Dirichlet `L`-values `L(2u, χ_n)` times finite
Dirichlet polynomials (`EisArith`), the archimedean factors are Whittaker integrals. Against the rapidly decaying `ψ(4z)`
the folded integral is then holomorphic on that region (`FoldedHolomorphy`), and it equals `C₁ 4^{1−u} Λ(Sym², 2u)`
(`Λ(Sym², w) = gammaSym ν w · symSqL b w`) on `u > 4`, by `Γ(2u) = 2^{2u−1}π^{−1/2}Γ(u)Γ(u+½)`. The zeros of `ξ` lie in
`0 < Re w < 1`, `ξ(½) ≠ 0`, so the identity theorem puts the order of `symSqΛ` at every zero of `ξ` at `≥ 0`
(`Vendor/Whole/Dec25/SymSqEntire/Order.lean`, `symSqEntire_of_order_nonneg`), which is `SymSqEntire` (`Join`).

## The pieces (each one `Prop` here; none uses another's proof)

1. `ThetaMultiplier`.
2. `Unfolding ∧ FoldedHolomorphy` (`Unfolding` is stated as an implication from `ThetaMultiplier`).
3. `ZeroMode`.
4. `LocalFactors`.
5. `EisFourier := EisArith → EisContinuation`.
6. `EisArith`.

The join: `Join := ThetaMultiplier → Unfolding → FoldedHolomorphy → ZeroMode → LocalFactors → EisContinuation →
SymSqSeriesEntire`. Proved here: `symSqSeriesEntire_of_pieces` and `symSqEntire_of_pieces` (the six pieces and `Join`
give `SymSqSeriesEntire` and `SymSqEntire`). `FourierExpansion` is an intermediate of piece 5 fixed here for its builder,
not used by the join.

**Used by name.** `RH.GravityLaw.SymSqEntireProof.SymSqSeriesEntire`, `symSqEntire_iff_series` (`Series.lean`);
`RH.BilliardBound.HeckeWave` (`Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean:210`), `HeckeRec`
(`WaveEuler.lean:33`), `symSqL` (`WaveSymSq.lean:36`), `upper` (`Vendor/Whole/Dec21/BilliardBound/Table.lean:90`);
`RH.Bessel.ArchBessel.besselKernel` (`Definitions/Def_RH_Bessel.lean:14`, `= 2K_ν`); Mathlib's `jacobiTheta`, `jacobiSym`,
`riemannZeta`, `completedRiemannZeta`. **New**: the definitions and statements; no theorem of substance.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex RH.BilliardBound RH.Bessel.ArchBessel MeasureTheory

/-! ## 1. Theta and its multiplier -/

/-- `θ(z) = ∑_{n ∈ ℤ} e^{2πi n² z}`, Mathlib's `jacobiTheta` at `2z`. -/
noncomputable def theta (z : ℂ) : ℂ := jacobiTheta (2 * z)

/-- `ε_d = 1` for `d ≡ 1 (mod 4)`, `ε_d = i` for `d ≡ 3 (mod 4)` (`Int.emod`, so `ε_{−1} = i`). -/
noncomputable def epsD (d : ℤ) : ℂ := if d % 4 = 1 then 1 else I

/-- `κ(c, d) = (c/d) ε_d`, with `(c/d)` the Jacobi symbol `J(c | |d|)` (Shimura's symbol for `c > 0`). -/
noncomputable def kappa (c d : ℤ) : ℂ := (jacobiSym c d.natAbs : ℂ) * epsD d

/-- **Piece 1.** The theta multiplier on `Γ₀(4)` (Shimura 1973, Koblitz IV §1):
for `[[a, b], [c, d]] ∈ SL₂(ℤ)` with `c > 0`, `4 ∣ c`, `θ(γz) = (c/d) ε_d⁻¹ (cz + d)^{1/2} θ(z)`, principal branch. -/
def ThetaMultiplier : Prop :=
  ∀ a b c d : ℤ, a * d - b * c = 1 → 0 < c → 4 ∣ c → ∀ z : ℂ, 0 < z.im →
    theta (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) =
      (jacobiSym c d.natAbs : ℂ) * (epsD d)⁻¹ * ((c : ℂ) * z + d) ^ (1 / 2 : ℂ) * theta z

/-! ## 2. The weight-½ Eisenstein series of `Γ₀(4)` at `∞` -/

/-- The bottom rows `(c, d)` of `Γ_∞ \ Γ₀(4)` other than the identity coset: `c > 0`, `4 ∣ c`, `(c, d) = 1`. -/
def bottomRows : Set (ℤ × ℤ) := {p | 0 < p.1 ∧ 4 ∣ p.1 ∧ IsCoprime p.1 p.2}

/-- `κ(c, d) (cz + d)^{−1/2} (y/|cz + d|²)^u`. -/
noncomputable def eisTerm (z u : ℂ) (p : ℤ × ℤ) : ℂ :=
  kappa p.1 p.2 * ((p.1 : ℂ) * z + p.2) ^ (-(1 / 2 : ℂ)) *
    ((z.im / Complex.normSq ((p.1 : ℂ) * z + p.2) : ℝ) : ℂ) ^ u

/-- `E(z, u) = y^u + ∑_{(c,d)} κ(c,d) (cz+d)^{−1/2} (y/|cz+d|²)^u`, absolutely convergent for `Re u > 3/4`. -/
noncomputable def eisHalf (z u : ℂ) : ℂ := ((z.im : ℝ) : ℂ) ^ u + ∑' p : bottomRows, eisTerm z u p

/-! ## 3. The fundamental domain and the integrals -/

/-- `(x, y) ↦ x + iy`. -/
def toC (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * I

/-- The fundamental domain of `Γ₀(4)`: `|x| ≤ ½`, `|z − ¼| ≥ ¼`, `|z + ¼| ≥ ¼` (an ideal quadrilateral with vertices
`∞, −½, 0, ½`, area `2π`; sides paired by `T` and `z ↦ z/(4z+1)`). -/
def F4 : Set ℂ :=
  {z | 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ Complex.normSq (4 * z - 1) ∧ 1 ≤ Complex.normSq (4 * z + 1)}

/-- `ψ(4z) θ̄(z) F(z) y^{1/2}`, times `1/y²` (the hyperbolic measure in the coordinates `(x, y)`). -/
noncomputable def shimuraIntegrand (ψ F : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ψ (4 * toC p) * (starRingEnd ℂ) (theta (toC p)) * F (toC p) * ((Real.sqrt p.2 / p.2 ^ 2 : ℝ) : ℂ)

/-- `∫_{Γ₀(4)\ℍ} ψ(4z) θ̄(z) F(z) y^{1/2} dμ`. -/
noncomputable def foldedIntegral (ψ F : ℂ → ℂ) : ℂ := ∫ p in toC ⁻¹' F4, shimuraIntegrand ψ F p

/-- `∫₀^∞ ∫₀¹ ψ(4z) θ̄(z) y^{u + 1/2} dx dy/y²`. -/
noncomputable def unfoldedIntegral (ψ : ℂ → ℂ) (u : ℂ) : ℂ :=
  ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ),
    ψ (4 * toC p) * (starRingEnd ℂ) (theta (toC p)) * ((p.2 : ℂ) ^ (u + 1 / 2)) / ((p.2 ^ 2 : ℝ) : ℂ)

/-- **Piece 2a.** Unfolding: for `Re u > 1` the folded integral against `E(·, u)` is the strip integral. -/
def Unfolding : Prop :=
  ThetaMultiplier → ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam →
    ∀ u : ℂ, 1 < u.re → foldedIntegral ψ (fun z => eisHalf z u) = unfoldedIntegral ψ u

/-- **Piece 2b.** Against `ψ(4z)`, which decays at every cusp of `Γ₀(4)`, the folded integral of any family of moderate
growth, holomorphic in the parameter, is holomorphic in the parameter. -/
def FoldedHolomorphy : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam →
    ∀ (U : Set ℂ), IsOpen U → ∀ F : ℂ → ℂ → ℂ,
      (∀ z : ℂ, 0 < z.im → DifferentiableOn ℂ (F z) U) →
      (∀ u ∈ U, ContinuousOn (fun z => F z u) upper) →
      (∀ K ⊆ U, IsCompact K → ∃ C A : ℝ, ∀ z : ℂ, 0 < z.im → ∀ u ∈ K,
        ‖F z u‖ ≤ C * (z.im ^ A + z.im ^ (-A))) →
      DifferentiableOn ℂ (fun u => foldedIntegral ψ (fun z => F z u)) U

/-! ## 4. The Dirichlet side -/

/-- `A(ν, u) = ∫₀^∞ besselKernel ν t · e^{−t} t^{u−1} dt` (`besselKernel = 2K_ν`). -/
noncomputable def archInt (ν u : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), besselKernel ν t * ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (u - 1)

/-- **Piece 3.** The zero mode of `ψ(4z) θ̄(z)` and its Mellin transform: with the Hecke-normalised coefficients `b` of the
wave (`coeffLine ψ n y = C₁ b(n) prof ν (2π n) y`), for `Re u > 4`,
`∫₀^∞∫₀¹ ψ(4z) θ̄(z) y^{u+1/2} dx dy/y² = 4 C₁ (8π)^{−u} A(ν, u) ∑_{k ≥ 1} b(k²) k^{−2u}`, `ν = s − ½`. -/
def ZeroMode : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam →
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) ∧
      ∀ u : ℂ, 4 < u.re →
        unfoldedIntegral ψ u =
          4 * C₁ * (8 * (Real.pi : ℂ)) ^ (-u) * archInt (s - 1 / 2) u * ∑' k : ℕ, b (k ^ 2) * (k : ℂ) ^ (-(2 * u))

/-- **Piece 4.** The local factors: the archimedean integral, the Euler product of `∑ b(k²) k^{−w}`, and `ξ(½) ≠ 0`. -/
def LocalFactors : Prop :=
  (∀ ν u : ℂ, ν.re = 0 → 0 < u.re →
    archInt ν u = (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ (1 - u) * Complex.Gamma (u + ν) * Complex.Gamma (u - ν) /
      Complex.Gamma (u + 1 / 2)) ∧
  (∀ b : ℕ → ℂ, HeckeRec b → b 0 = 0 → (∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) → ∀ w : ℂ, 8 < w.re →
    ∑' k : ℕ, b (k ^ 2) * (k : ℂ) ^ (-w) = symSqL b w / riemannZeta (2 * w)) ∧
  completedRiemannZeta (1 / 2) ≠ 0

/-! ## 5. The continuation of `ξ(4u) E(z, u)` -/

/-- The region `Re u > 0`, `u ≠ ¼, ½`. -/
def Omega : Set ℂ := {u | 0 < u.re ∧ u ≠ 1 / 4 ∧ u ≠ 1 / 2}

/-- `ξ(4u) E(z, u)` continues to `Omega`, continuous in `z`, of moderate growth in `y` uniformly on compacts of `Omega`. -/
def EisContinuation : Prop :=
  ∃ Es : ℂ → ℂ → ℂ,
    (∀ z : ℂ, 0 < z.im → DifferentiableOn ℂ (Es z) Omega) ∧
    (∀ u ∈ Omega, ContinuousOn (fun z => Es z u) upper) ∧
    (∀ K ⊆ Omega, IsCompact K → ∃ C A : ℝ, ∀ z : ℂ, 0 < z.im → ∀ u ∈ K,
      ‖Es z u‖ ≤ C * (z.im ^ A + z.im ^ (-A))) ∧
    ∀ z : ℂ, 0 < z.im → ∀ u : ℂ, 1 < u.re → Es z u = completedRiemannZeta (4 * u) * eisHalf z u

/-- `K(n, c) = ∑_{d mod c, (d, c) = 1} κ(c, d) e(nd/c)`. -/
noncomputable def gaussK (n : ℤ) (c : ℕ) : ℂ :=
  ∑ d ∈ (Finset.range c).filter (fun d => Nat.Coprime d c),
    kappa c d * cexp (2 * Real.pi * I * (((n : ℝ) * d / c : ℝ) : ℂ))

/-- `Z(n, u) = ∑_{c > 0, 4 ∣ c} K(n, c) c^{−1/2−2u}`, absolutely convergent for `Re u > 3/4`. -/
noncomputable def eisZ (n : ℤ) (u : ℂ) : ℂ :=
  ∑' c : ℕ, if 0 < c ∧ 4 ∣ c then gaussK n c * (c : ℂ) ^ (-(1 / 2 + 2 * u)) else 0

/-- **Piece 6.** The coefficients: `ζ(4u) Z(n, u)` continues to `Re u > 0`, `u ≠ ½`, polynomially in `n` on compacts. -/
def EisArith : Prop :=
  ∃ Zc : ℤ → ℂ → ℂ,
    (∀ n : ℤ, DifferentiableOn ℂ (Zc n) {u | 0 < u.re ∧ u ≠ 1 / 2}) ∧
    (∀ (n : ℤ) (u : ℂ), 1 < u.re → Zc n u = riemannZeta (4 * u) * eisZ n u) ∧
    ∀ K ⊆ {u : ℂ | 0 < u.re ∧ u ≠ 1 / 2}, IsCompact K →
      ∃ C B : ℝ, ∀ (n : ℤ), ∀ u ∈ K, ‖Zc n u‖ ≤ C * (1 + |(n : ℝ)|) ^ B

/-- **Piece 5.** The Fourier expansion at `∞`, the Whittaker integrals and the assembly. -/
def EisFourier : Prop := EisArith → EisContinuation

/-- `v(T, u) = ∫_ℝ (t + i)^{−1/2} (t² + 1)^{−u} e(−Tt) dt`. -/
noncomputable def whitInt (T : ℝ) (u : ℂ) : ℂ :=
  ∫ t : ℝ, ((t : ℂ) + I) ^ (-(1 / 2 : ℂ)) * ((t ^ 2 + 1 : ℝ) : ℂ) ^ (-u) *
    cexp (-(2 * Real.pi * I * ((T * t : ℝ) : ℂ)))

/-- Intermediate of piece 5 (not used by the join): for `Re u > 1`,
`E(z, u) = y^u + y^{1/2−u} ∑_n Z(n, u) v(ny, u) e(nx)` (Poisson summation in `d`). -/
def FourierExpansion : Prop :=
  ∀ z : ℂ, 0 < z.im → ∀ u : ℂ, 1 < u.re →
    eisHalf z u = ((z.im : ℝ) : ℂ) ^ u + ((z.im : ℝ) : ℂ) ^ (1 / 2 - u) *
      ∑' n : ℤ, eisZ n u * whitInt (n * z.im) u * cexp (2 * Real.pi * I * (((n : ℝ) * z.re : ℝ) : ℂ))

/-! ## 6. The join -/

/-- **The join.** The pieces give `SymSqSeriesEntire`. -/
def Join : Prop :=
  ThetaMultiplier → Unfolding → FoldedHolomorphy → ZeroMode → LocalFactors → EisContinuation → SymSqSeriesEntire

/-- The six pieces and the join give `SymSqSeriesEntire`. -/
theorem symSqSeriesEntire_of_pieces (hJ : Join) (h1 : ThetaMultiplier) (h2 : Unfolding ∧ FoldedHolomorphy)
    (h3 : ZeroMode) (h4 : LocalFactors) (h5 : EisFourier) (h6 : EisArith) : SymSqSeriesEntire :=
  hJ h1 h2.1 h2.2 h3 h4 (h5 h6)

/-- The six pieces and the join give `SymSqEntire`, the open input of Root I. -/
theorem symSqEntire_of_pieces (hJ : Join) (h1 : ThetaMultiplier) (h2 : Unfolding ∧ FoldedHolomorphy)
    (h3 : ZeroMode) (h4 : LocalFactors) (h5 : EisFourier) (h6 : EisArith) :
    RH.GravityLaw.WaveRamanujan.SymSqEntire :=
  symSqEntire_iff_series.2 (symSqSeriesEntire_of_pieces hJ h1 h2 h3 h4 h5 h6)

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.symSqSeriesEntire_of_pieces
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire_of_pieces
