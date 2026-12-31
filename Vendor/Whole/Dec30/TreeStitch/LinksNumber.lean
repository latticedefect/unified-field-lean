import Vendor.Whole.Dec13.RhTieOut.TieOutHand
import Vendor.Whole.Nov15.GoldenDoor
import Theorems.Thm_RH_generalized_riemann_hypothesis
import Vendor.Whole.Dec14.VertexWalks.VertexWalks
import Vendor.Whole.Dec29.TowerShape.Levels
import Theorems.Thm_RH_Rank16Holonomy_tau_one
import Vendor.Whole.Dec17.GaussianLadder.GaussianLadder
import Vendor.Whole.Dec24.FieldWeilLevels.Levels
import Vendor.Whole.Dec24.TwistHasse.TwistHasse
import Vendor.Whole.Dec13.PhaseIndependence.AngleValuation
import Vendor.Whole.Dec25.TwoClassGenus.TunnellPrimes
import Vendor.Whole.Dec28.OneFrobenius.SymStalk
import Vendor.Whole.Dec26.CurveExplicit.Coefficients
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Theorems.Thm_RH_PhaseIndependence_heckeAngle_spec
import Vendor.Whole.Dec27.EichlerProof.QuadricCount
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka
import Vendor.Whole.Dec29.EichlerSelberg.TowerOne
import Vendor.Whole.Dec29.WeilES.TowerOne
import Vendor.Whole.Dec29.WeilFamily.JLine
import Vendor.Whole.Dec29.CollatzWindow.Window
import Vendor.Whole.Dec27.Collatz.CycleAbc
import Vendor.Whole.Dec29.CollatzKnot.CollatzKnot
import Vendor.Whole.Dec29.FormalConjectures.Millennium
import Theorems.Thm_RH_Golden_chi5_ne_one
import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Whole.Dec29.LehmerMahler.Salem
import Vendor.Whole.Dec29.WeilSums.CubicSums
import Vendor.Whole.Dec30.ThesisCh5.Readings

/-!
# Number links: thirteen folders of number theory, each used by a theorem outside it

Tom, 2026-12-30: "we have a lot of lean but a lot of stuff not connected", then "can't we close and link these". Each theorem
below takes a theorem of one folder and feeds it into, or sets it beside, a theorem of another folder, and says something
neither folder said.

1. **GRH gives the golden Dedekind zeta** (`dedekindGolden_of_grh`): GRH for Dirichlet `L` (`RH.generalized_riemann_hypothesis`)
   through `RH.TieOutHand.goldenRH_of_everyCharacter` (RhTieOut) and `RH.GoldenResidue.goldenRH_iff_dedekind`: the continuation
   of `(s − 1) ζ_{ℚ(√5)}(s)` to `Re s > ½` has no zero there.
2. **Powers of `τ(p)` as Hecke values** (`tau_pow_ballot`): VertexWalks' ballot expansion (`RH.VertexWalks.pow_eq_sum`) with
   TowerShape's Hecke recursion for `τ` (`RH.TowerShape.tau_rec`): `τ(p)ᵏ = Σ_j c(k, j) τ(pʲ)`.
3. **The Gaussian explicit formula is bounded at every level** (`gauss_explicit_bound`): GaussianLadder's reading of `PFLevelK`
   (`RH.GaussianLadder.pfLevelK_iff`) with FieldWeilLevels' `PFLevelK` at every `x > 1` (`RH.FieldWeilLevels.pfLevelK`).
4. **The Kloosterman angle is irrational** (`kloosterman_angle_irrational`): TwistHasse's Hasse bound
   (`RH.TwistHasse.kloosterman_hasse`) and the valuation argument for Hecke angles
   (`RH.PhaseIndependence.heckeAngles_linearIndependent`): `π` and the Frobenius angle of `y² + xy = x³ + a` over `𝔽_{2ⁿ}` are
   linearly independent over `ℚ`.
5. **Tunnell's eigenvalues obey Ramanujan's bound strictly** (`tunnell_eigen_ramanujan`): TwoClassGenus' Hecke relation at the
   odd primes `p ≤ 17` (`RH.TwoClassGenus.genusHeckeEigen_le_seventeen`) has eigenvalue `p + 1 − #E(𝔽_p)` for `y² = x³ − x`,
   and OneFrobenius' strict Hasse bound (`RH.OneFrobenius.trace_sq_lt`) puts its square under `4p`.
6. **The coefficients of `L(E, s)` at `pᵏ` are `SU(2)` characters** (`curve_coeff_su2`): CurveExplicit's local coefficients
   (`RH.CurveExplicit.curveA_prime_pow`, `pairN_cases`), PhaseIndependence's Hecke angle (`heckeAngle_spec`) and BoostRotation's
   rotation (`heckePow_rotation`).
7. **The pure quaternions mod `p` form a conic of `p + 1` lines** (`d4_pure_conic`): EichlerProof's count of isotropic vectors
   orthogonal to an anisotropic vector (`RH.EichlerProof.card_isotropic_perp_ne_zero`) beside HurwitzShtuka's count of the
   isotropic vectors of `D₄` mod `p` (`RH.HurwitzShtuka.d4_isotropic_count`).
8. **`τ(p)` from the point counts of the curves** (`tau_of_point_counts`): the first floor of the tower
   (`RH.EichlerSelberg.towerOne`, `RH.WeilES.towerSum_one_eq_lefschetzSum`, `RH.WeilES.lefschetzSum_eq_zmod`) and OneFrobenius'
   `Sym¹⁰` stalk from point counts (`RH.OneFrobenius.sym10_counts`).
9. **Collatz cycles and the trefoil** (`collatz_gauss_link_pos`, `cycle_least_abc_odd`): CollatzWindow's knot count
   (`RH.CollatzWindow.cycle_knot_pos`) in CollatzKnot's Gauss integral (`RH.CollatzKnot.collatz_cycle_ghys`); CollatzWindow's
   heat ceiling (`RH.CollatzWindow.two_pow_le_four_pow`) in Collatz's abc ceiling (`RH.Collatz.cycle_least_le_abc`).
10. **The golden field's zeros, in the whole plane** (`goldenField_zeros_on_line`): Formal Conjectures' GRH
    (`RH.FormalConjectures.generalized_riemann_hypothesis`) at `χ₅` and the Riemann hypothesis (`RH.riemann_hypothesis`).
11. **The normalised Frobenius polynomial has Mahler measure one** (`frobenius_mahler_one`): LehmerMahler's in-band quadratics
    (`RH.LehmerMahler.mahler_quad_in`, `quad_in_root`) and OneFrobenius' strict Hasse bound.
12. **The linear shifts of a cubic cannot all cancel** (`cubic_shifts_spread`): WeilSums' Weil bound
    (`RH.WeilSums.cubic_sum_sq_le`) and Parseval over TwistLadder's characters (`RH.TwistLadder.sum_chi_affine`).
13. **No elliptic curve over a prime field condenses** (`curve_never_condenses`): chapter 5's condition below the edge
    (`RH.ThesisCh5.no_condensation_below_edge`) with OneFrobenius' strict Hasse bound.
-/

set_option autoImplicit false

-- an import makes the classical instances global; the counts and characters below use the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TreeStitch.LinksNumber

/-! ## 1. GRH gives the golden Dedekind zeta -/

/-- **GRH for Dirichlet `L` continues the Dedekind zeta function of `ℚ(√5)` without zeros right of `½`.** Some function
holomorphic on `Re s > ½`, equal to `(s − 1) ζ_K(s)` on `Re s > 1` (`K = ℚ(√5)`), has no zero with `Re s > ½`. RhTieOut turns
GRH into `GoldenRH` (`ζ` and `L(χ₅)` both zero-free there), and the golden door reads `GoldenRH` as this statement about the
field's own zeta function. `RH.FieldLines.Golden.goldenRH_openai` reaches the same input from OpenAI's ERH at the field. -/
theorem dedekindGolden_of_grh :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → G s = (s - 1) * NumberField.dedekindZeta RH.GoldenResidue.K s) ∧
      ∀ s : ℂ, 1 / 2 < s.re → G s ≠ 0 :=
  RH.GoldenResidue.goldenRH_iff_dedekind.1 (RH.TieOutHand.goldenRH_of_everyCharacter RH.generalized_riemann_hypothesis)

/-! ## 2. Powers of `τ(p)` as Hecke values -/

/-- **`τ(p)ᵏ` is a combination of the `τ(pʲ)` with the ballot numbers as weights**: `τ(p)ᵏ = Σ_{j ≤ k} c(k, j) τ(pʲ)`,
`c(k, j) = m(k, j) p^{11(k − j)/2}` when `k − j` is even and `0` otherwise, `m(k, j)` the multiplicity of spin `j/2` in
`(spin ½)^{⊗k}`. VertexWalks proved the expansion for any element obeying Hecke's recursion; TowerShape proved that `τ` at
the powers of `p` obeys it. The closed walks at a vertex of a Brandt graph and the powers of `τ(p)` follow one identity. -/
theorem tau_pow_ballot (p : ℕ) [Fact p.Prime] (k : ℕ) :
    RH.Rank16Holonomy.tau p ^ k =
      ∑ j ∈ Finset.range (k + 1), RH.VertexWalks.walkCoeff ((p : ℤ) ^ 11) k j * RH.Rank16Holonomy.tau (p ^ j) := by
  have h := RH.VertexWalks.pow_eq_sum (R := ℤ) (A := ℤ) ((p : ℤ) ^ 11) (RH.Rank16Holonomy.tau p)
    (fun j => RH.Rank16Holonomy.tau (p ^ j))
    (by show RH.Rank16Holonomy.tau (p ^ 0) = 1; rw [pow_zero, RH.Rank16Holonomy.tau_one])
    (by show RH.Rank16Holonomy.tau (p ^ 1) = _; rw [pow_one])
    (fun j => by
      show RH.Rank16Holonomy.tau (p ^ (j + 2)) =
        RH.Rank16Holonomy.tau p * RH.Rank16Holonomy.tau (p ^ (j + 1)) - (p : ℤ) ^ 11 • RH.Rank16Holonomy.tau (p ^ j)
      rw [smul_eq_mul]
      exact RH.TowerShape.tau_rec p j) k
  simpa only [smul_eq_mul] using h

/-! ## 3. The Gaussian explicit formula is bounded at every level -/

open RH.Thesis RH.Plans.DedekindGaussian in
/-- **The Gaussian shtuka's explicit formula is bounded by its archimedean side at every level `x > 1`.** On every pole-free
window, `2 Σ_{n ≤ x} Λ_K(n) n^{−1/2} A_g(log n) ≤ (1/π)∫ĝ²k + (1/π)∫ĝ²k_χ`, with `Λ_K(n) = Λ(n)(1 + χ₄(n))` the von Mangoldt
function of `ζ(s) L(s, χ₄)`, which at a prime is `log p` times the shtuka's Hecke count. GaussianLadder showed this is
`PFLevelK x`; FieldWeilLevels proved `PFLevelK x` at every level from RH and GRH for `χ₄`. -/
theorem gauss_explicit_bound (x : ℝ) (hx : 1 < x) :
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, RH.GaussianLadder.gaussVM n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) ≤
        (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
          + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ) :=
  (RH.GaussianLadder.pfLevelK_iff x).1 (RH.FieldWeilLevels.pfLevelK x hx)

/-! ## 4. The Kloosterman angle is irrational -/

section Kloosterman

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

omit [CharP F 2] in
/-- The Kloosterman sum over a field with `2ⁿ` elements, `n ≥ 1`, is even: it is a sum of `2ⁿ` signs. -/
theorem kloosterman_even (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) (a : F) :
    ((RH.TwistLadder.kloosterman n a : ℤ) : ZMod 2) = 0 := by
  unfold RH.TwistLadder.kloosterman
  push_cast
  have h1 : ∀ x : F, ((RH.TwistLadder.chi n (x⁻¹ + a * x) : ℤ) : ZMod 2) = 1 := by
    intro x
    unfold RH.TwistLadder.chi
    split_ifs
    · simp
    · simp only [Int.cast_neg, Int.cast_one]
      decide
  simp only [h1, Finset.sum_const, Finset.card_univ, hF, nsmul_eq_mul, mul_one]
  rw [Nat.cast_pow, ZMod.natCast_self, zero_pow hn.ne']

/-- **The Frobenius angle of the Kloosterman curve is an irrational multiple of `π`.** For `a ≠ 0` in a field with `2ⁿ`
elements, the curve `y² + xy = x³ + a` has trace `1 − K(a)` and angle `θ_a = arccos((1 − K(a))/(2√(2ⁿ)))`; then `π` and `θ_a`
are linearly independent over `ℚ`. TwistHasse gives Hasse's bound `(K(a) − 1)² ≤ 4·2ⁿ`; the trace is odd, so `2ⁿ` does not
divide its square, and AngleValuation's 2-adic argument, written for the angles of `Δ`, applies. The curve is ordinary: no
power of its Frobenius is a real multiple of a power of `2`. -/
theorem kloosterman_angle_irrational (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {a : F} (ha : a ≠ 0) :
    LinearIndependent ℚ (fun o : Option Unit =>
      Option.elim o Real.pi (fun _ => RH.PhaseIndependence.heckeAngle (1 - RH.TwistLadder.kloosterman n a) (2 ^ n))) := by
  have hK := kloosterman_even hF hn a
  have hram : ((1 - RH.TwistLadder.kloosterman n a : ℤ) : ℝ) ^ 2 ≤ 4 * ((2 ^ n : ℕ) : ℝ) := by
    have h := RH.TwistHasse.kloosterman_hasse hF hn ha
    have e : (1 - RH.TwistLadder.kloosterman n a) ^ 2 = (RH.TwistLadder.kloosterman n a - 1) ^ 2 := by ring
    have h' : (1 - RH.TwistLadder.kloosterman n a) ^ 2 ≤ 4 * 2 ^ n := by rw [e]; exact h
    exact_mod_cast h'
  have hdiv : ¬ ((2 : ℕ) : ℤ) ^ n ∣ (1 - RH.TwistLadder.kloosterman n a) ^ 2 := by
    intro h
    have h2 : (2 : ℤ) ∣ (1 - RH.TwistLadder.kloosterman n a) ^ 2 :=
      (dvd_pow_self (2 : ℤ) hn.ne').trans (by exact_mod_cast h)
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((1 - RH.TwistLadder.kloosterman n a) ^ 2) 2).2 (by exact_mod_cast h2)
    push_cast at h0
    rw [hK] at h0
    simp at h0
  exact RH.PhaseIndependence.heckeAngles_linearIndependent (ι := Unit) (fun _ => 2) (fun _ => Nat.prime_two)
    (fun x y _ => Subsingleton.elim x y) (fun _ => n) (fun _ => 1 - RH.TwistLadder.kloosterman n a)
    (fun _ => hram) (fun _ => hdiv)

end Kloosterman

/-! ## 5. Tunnell's eigenvalues obey Ramanujan's bound strictly -/

/-- **The Hecke eigenvalues of Tunnell's weight-`3/2` class difference at the odd primes `p ≤ 17` are below `2√p`.**
TwoClassGenus proved, from the lattice counts of the genus of `x² + 2y² + 32z²`, that `C = R(2, 32) − R'(2)` satisfies
`C(p²n) + (−n/p) C(n) + p C(n/p²) = λ_p C(n)` for odd `n`, with `λ_p = p + 1 − #E(𝔽_p)` for `E : y² = x³ − x`; that `λ_p` is the
trace of Frobenius of `E` over `𝔽_p`, and OneFrobenius' strict Hasse bound gives `λ_p² < 4p`. The Shimura correspondence of
the genus meets the Riemann hypothesis for the curve. -/
theorem tunnell_eigen_ramanujan (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (h17 : p ≤ 17) :
    ∃ lam : ℤ, (lam : ℝ) ^ 2 < 4 * p ∧ ∀ n : ℕ, n % 2 = 1 →
      let C : ℕ → ℤ := fun k => (RH.CongruentNumber.repCount 2 32 k : ℤ) - RH.CongruentNumber.repCount' 2 k
      C (p ^ 2 * n) + jacobiSym (-(n : ℤ)) p * C n + (if p ^ 2 ∣ n then (p : ℤ) * C (n / p ^ 2) else 0) =
        lam * C n := by
  have : (RH.CongruentNumber.curveMod p 1).IsElliptic :=
    RH.CongruentNumber.curveMod_isElliptic p hp2 (fun h => hp.out.one_lt.ne' (Nat.dvd_one.1 h))
  refine ⟨(p : ℤ) + 1 - Nat.card (RH.CongruentNumber.curveMod p 1).toAffine.Point, ?_,
    RH.TwoClassGenus.genusHeckeEigen_le_seventeen p hp hp2 h17⟩
  have h := RH.OneFrobenius.trace_sq_lt (RH.CongruentNumber.curveMod p 1)
  have e : (RH.CongruentNumber.curveMod p 1).traceOfFrobenius =
      (p : ℤ) + 1 - Nat.card (RH.CongruentNumber.curveMod p 1).toAffine.Point := by
    simp [WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card]
  rwa [e] at h

/-! ## 6. The coefficients of `L(E, s)` at `pᵏ` are `SU(2)` characters -/

/-- OpenAI's Euler coefficients are the Hecke powers of BoostRotation: the same recursion `x_{k+2} = t x_{k+1} − q x_k`. -/
theorem eulerCoeff_eq_heckePow (t q : ℤ) : ∀ k : ℕ,
    OAI.NumberTheory.Transcendence.Modularity.eulerCoeff ((t : ℤ) : ℂ) ((q : ℤ) : ℂ) k =
      ((RH.BoostRotation.heckePow (q : ℝ) (t : ℝ) k : ℝ) : ℂ)
  | 0 => by simp [OAI.NumberTheory.Transcendence.Modularity.eulerCoeff, RH.BoostRotation.heckePow]
  | 1 => by simp [OAI.NumberTheory.Transcendence.Modularity.eulerCoeff, RH.BoostRotation.heckePow]
  | k + 2 => by
    rw [OAI.NumberTheory.Transcendence.Modularity.eulerCoeff, RH.BoostRotation.heckePow,
      eulerCoeff_eq_heckePow t q (k + 1), eulerCoeff_eq_heckePow t q k]
    push_cast
    ring

/-- **At every good prime of every elliptic curve over `ℚ`, the coefficient of `L(E, s)` at `pᵏ` is `p^{k/2} χ_k(θ_p)`**, with
`χ_k` the spin-`k/2` character of `SU(2)` and `θ_p` one angle with `e^{iθ_p}` algebraic. CurveExplicit gives the coefficients
of Mathlib's `L`-function at `pᵏ` from OpenAI's local pair and Hasse's bound at every prime; PhaseIndependence gives the angle of a
Hecke value in the band, and BoostRotation turns the Hecke recursion at that angle into the characters. This is the setting of
Sato–Tate for every curve over `ℚ`, in the same words as `RH.TreeStitch.NumberJoins.tau_pow_eq_heckePow` for `Δ`. -/
theorem curve_coeff_su2 (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime)
    (hgood : (RH.CurveExplicit.pairN E p).2 = p) :
    ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∈ algebraicClosure ℚ ℂ ∧
      ∀ k : ℕ, RH.CurveExplicit.curveA E (p ^ k) = ((Real.sqrt p ^ k * RH.BoostRotation.su2Char k θ : ℝ) : ℂ) := by
  have hbound : (((RH.CurveExplicit.pairN E p).1 : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
    rcases RH.CurveExplicit.pairN_cases E hp with ⟨-, hh⟩ | ⟨hd, -⟩
    · exact_mod_cast hh
    · exfalso
      have : (p : ℤ) = 0 := hgood.symm.trans hd
      exact hp.ne_zero (by exact_mod_cast this)
  obtain ⟨hcos, halg⟩ := RH.PhaseIndependence.heckeAngle_spec (a := (RH.CurveExplicit.pairN E p).1) (q := p) hp.pos hbound
  refine ⟨RH.PhaseIndependence.heckeAngle (RH.CurveExplicit.pairN E p).1 p, halg, fun k => ?_⟩
  rw [RH.CurveExplicit.curveA_prime_pow E hp k, hgood, eulerCoeff_eq_heckePow, Int.cast_natCast, hcos,
    RH.BoostRotation.heckePow_rotation (Nat.cast_nonneg p)]

/-! ## 7. The pure quaternions mod `p` form a conic of `p + 1` lines -/

/-- **Of the `(p + 1)²` isotropic lines of `D₄` mod `p`, exactly `p + 1` are pure quaternions.** Over `𝔽_p`, `p` odd, the sum of four
squares has `(p − 1)(p + 1)²` nonzero isotropic vectors (HurwitzShtuka: the split quaternary quadric, the `p`-neighbours of the
Hurwitz order), and those with first coordinate `0` number `(p − 1)(p + 1)` (EichlerProof: the hyperplane orthogonal to the
anisotropic vector `1` is a nondegenerate quadric of odd rank `3`, with `p²` zeros). The pure-quaternion conic has `p + 1` points,
as many as the lines of each ruling of the quadric. -/
theorem d4_pure_conic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (((Finset.univ.filter fun y : Fin 4 → ZMod p => y ⬝ᵥ y = 0).card : ℤ) - 1 = ((p : ℤ) - 1) * ((p : ℤ) + 1) ^ 2) ∧
      ((Finset.univ.filter fun y : Fin 4 → ZMod p => y ≠ 0 ∧ y ⬝ᵥ y = 0 ∧ y 0 = 0).card : ℤ) =
        ((p : ℤ) - 1) * ((p : ℤ) + 1) := by
  constructor
  · obtain ⟨h1, h2⟩ := RH.HurwitzShtuka.d4_isotropic_count (p := p) hp2
    rw [h2] at h1
    push_cast at h1
    convert h1
  · have h := RH.EichlerProof.card_isotropic_perp_ne_zero hp2 (n := 4) ⟨2, rfl⟩
      (1 : Matrix (Fin 4) (Fin 4) (ZMod p)) Matrix.transpose_one (by simp) (Pi.single 0 1) (by simp)
    have hp1 : 1 ≤ p ^ (4 - 2) := Nat.one_le_pow _ _ hp.out.pos
    have hcard : (Finset.univ.filter fun y : Fin 4 → ZMod p => y ≠ 0 ∧ y ⬝ᵥ y = 0 ∧ y 0 = 0).card =
        p ^ (4 - 2) - 1 := by
      rw [← h]
      congr 1
      ext y
      simp [Matrix.one_mulVec]
    rw [hcard, Nat.cast_sub hp1]
    push_cast
    ring

/-! ## 8. `τ(p)` from the point counts of the curves -/

/-- **Ramanujan's `τ(p)` from the points of the curves `y² = x³ + ax + b` over `𝔽_{p²}, 𝔽_{p⁴}, …, 𝔽_{p¹⁰}`**, every prime
`p ≥ 5`: `(p − 1)(−1 − τ(p))` is the sum over the nonsingular `(a, b) ∈ 𝔽_p²` of
`Σ_{j < 5} pʲ (p^{10−2j} + 1 − #E_{a,b}(𝔽_{p^{10−2j}})) + p⁵`. The first floor of the tower (Eichler–Selberg for `τ` with Deuring's
count) sums `h₁₀(a_E, p)` over the curves; OneFrobenius reads each `h₁₀(a_E, p)` off the curve's point counts over the even
extensions, through the trace of powers of Frobenius on its Tate module. -/
theorem tau_of_point_counts (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    ((p : ℤ) - 1) * (-1 - RH.Rank16Holonomy.tau p) =
      ∑ a : ZMod p, ∑ b : ZMod p, if 4 * a ^ 3 + 27 * b ^ 2 = 0 then 0 else
        (∑ j ∈ Finset.range 5, (p : ℤ) ^ j * ((p : ℤ) ^ (10 - 2 * j) + 1 -
          (RH.CurveZeta.count p (RH.TowerCancellation.shortW a b) (10 - 2 * j) : ℤ)) + (p : ℤ) ^ 5) := by
  have hp2 : p ≠ 2 := by omega
  have hT : RH.TowerCancellation.towerSum p 1 = ((p : ℤ) - 1) * (-1 - RH.Rank16Holonomy.tau p) :=
    RH.EichlerSelberg.towerOne h5
  rw [← hT, RH.WeilES.towerSum_one_eq_lefschetzSum p h5, RH.WeilES.lefschetzSum_eq_zmod p hp2 10]
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hF
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : 4 * a ^ 3 + 27 * b ^ 2 = 0
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have : (RH.TowerCancellation.shortW a b).IsElliptic := RH.RankinPower.isElliptic_shortW h2 a b h
    have htr : -RH.WeilES.charSum a b = RH.CurveZeta.trace p (RH.TowerCancellation.shortW a b) := by
      rw [RH.OneFrobenius.curveZeta_trace_eq (RH.TowerCancellation.shortW a b),
        RH.WeilFamily.traceOfFrobenius_shortW hF a b h, RH.WeilES.charSum]
    rw [htr]
    exact RH.OneFrobenius.sym10_counts _

/-! ## 9. Collatz cycles and the trefoil -/

/-- **The Gauss linking integral of a nontrivial Collatz cycle with the trefoil is at least `1`.** CollatzKnot computes Ghys's
Gauss integral of the billiard orbit of a cycle with the trefoil, seen from any point of the three-sphere off both loops, as
`2m − K`; CollatzWindow's heat ceiling shows `2m − K ≥ 1` for every cycle other than `1 → 2 → 1`. A nontrivial cycle would be
a modular knot genuinely linked with the trefoil. -/
theorem collatz_gauss_link_pos {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : RH.Collatz.orbit n K = n)
    (hnt : n ≠ 1 ∧ n ≠ 2) (p : RH.GhysLink.Sph)
    (h₁ : ∀ t, RH.CollatzKnot.collatzLoop (RH.Collatz.natPat n) K t ≠ p.1) (h₂ : ∀ u, RH.GhysLink.knot u ≠ p.1) :
    1 ≤ RH.HopfLink.gaussLink
      (fun t => RH.HopfLink.st (RH.GhysLink.spin p.1 (RH.CollatzKnot.collatzLoop (RH.Collatz.natPat n) K t)))
      (fun u => RH.HopfLink.st (RH.GhysLink.spin p.1 (RH.GhysLink.knot u))) := by
  rw [RH.CollatzKnot.collatz_cycle_ghys hn hK0 hK p h₁ h₂]
  exact_mod_cast (RH.CollatzWindow.cycle_knot_pos hn hK0 hK hnt).1

/-- **The abc ceiling on the least element of a cycle, in its odd steps alone**: `(3n₀ + 1)^{1+δ} ≤
cutoff(δ) (6m)^{1+δ} (4^m)^δ` for every `δ > 0`. Collatz's ceiling from effective abc carries `(2^K)^δ`; CollatzWindow's heat
ceiling `2^K ≤ 4^m` (each odd point heats the cycle by at most `4/3`) removes `K`. -/
theorem cycle_least_abc_odd {n K n₀ : ℕ} (δ : ℝ) (hδ : 0 < δ) (hn : 0 < n) (hK0 : 0 < K)
    (hK : RH.Collatz.orbit n K = n) (h₀ : ∀ i ∈ Finset.range K, n₀ ≤ RH.Collatz.orbit n i) :
    ((3 * n₀ + 1 : ℕ) : ℝ) ^ (1 + δ) ≤ (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) *
      ((6 * (RH.Collatz.oddSteps n K).card : ℕ) : ℝ) ^ (1 + δ) *
        ((4 ^ (RH.Collatz.oddSteps n K).card : ℕ) : ℝ) ^ δ := by
  refine (RH.Collatz.cycle_least_le_abc δ hδ hn hK0 hK h₀).trans ?_
  have h24 : ((2 ^ K : ℕ) : ℝ) ≤ ((4 ^ (RH.Collatz.oddSteps n K).card : ℕ) : ℝ) := by
    exact_mod_cast RH.CollatzWindow.two_pow_le_four_pow hn hK
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h24 hδ.le) (by positivity)

/-! ## 10. The golden field's zeros, in the whole plane -/

/-- `χ₅` is primitive: its conductor divides `5` and is not `1`, since `χ₅ ≠ 1`. -/
theorem chi5_isPrimitive : RH.Golden.chi5.IsPrimitive := by
  have hd := DirichletCharacter.conductor_dvd_level RH.Golden.chi5
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 hd with h | h
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h) RH.Golden.chi5_ne_one
  · exact h

/-- **Every nontrivial zero of `ζ_{ℚ(√5)} = ζ · L(χ₅)` lies on `Re s = ½`, in the whole plane.** A zero of `ζ(s) L(s, χ₅)` that is
not a trivial zero of `ζ`, not a trivial zero of `L(χ₅)` in Formal Conjectures' sense, and not `s = 1`, has real part `½`. The
`ζ` factor is the Riemann hypothesis; the `L(χ₅)` factor is Formal Conjectures' GRH for the primitive character `χ₅`, which holds
at every `s`. RhTieOut's `GoldenRH` and the golden door are the half-plane `Re s > ½`; this is the Riemann hypothesis for the
golden field itself. -/
theorem goldenField_zeros_on_line (s : ℂ)
    (hs : riemannZeta s * DirichletCharacter.LFunction RH.Golden.chi5 s = 0)
    (hζ : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1))
    (hL : s ∉ (Int.cast : ℤ → ℂ) '' RH.FormalConjectures.FC.GRH.trivialZeros RH.Golden.chi5) (h1 : s ≠ 1) :
    s.re = 1 / 2 := by
  rcases mul_eq_zero.1 hs with h | h
  · exact RH.riemann_hypothesis s h hζ h1
  · exact RH.FormalConjectures.generalized_riemann_hypothesis 5 RH.Golden.chi5 chi5_isPrimitive s h hL

/-! ## 11. The normalised Frobenius polynomial has Mahler measure one -/

/-- **The normalised Frobenius polynomial of every elliptic curve over `𝔽_p` has Mahler measure `1`, both roots on the unit
circle.** `X² − (a_p/√p) X + 1` is LehmerMahler's quadratic `Q (a_p/√p)`; OneFrobenius' strict Hasse bound `a_p² < 4p` puts
`a_p/√p` inside `(−2, 2)`, where LehmerMahler computed the measure. Lehmer's polynomial factors into four such in-band
quadratics and one outside the band; the Riemann hypothesis for the curve is the in-band case. -/
theorem frobenius_mahler_one {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    (RH.LehmerMahler.Q ((W.traceOfFrobenius : ℝ) / Real.sqrt p)).mahlerMeasure = 1 ∧
      ∀ μ : ℂ, (RH.LehmerMahler.Q ((W.traceOfFrobenius : ℝ) / Real.sqrt p)).eval μ = 0 → ‖μ‖ = 1 := by
  have ha := RH.OneFrobenius.trace_sq_lt W
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy : ((W.traceOfFrobenius : ℝ) / Real.sqrt p) ^ 2 < 4 := by
    rw [div_pow, Real.sq_sqrt hp0.le, div_lt_iff₀ hp0]
    exact ha
  exact ⟨RH.LehmerMahler.mahler_quad_in _ hy, fun μ h => RH.LehmerMahler.quad_in_root _ hy h⟩

/-! ## 12. The linear shifts of a cubic cannot all cancel -/

section Cubic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- **At least a quarter of the linear shifts of a cubic have a nonzero character sum.** Over a field with `q = 2ⁿ` elements,
for `c ≠ 0`, the sums `S_b = Σ_x χ(c x³ + b₂ x² + b x + b₀)` satisfy Parseval, `Σ_b S_b² = q²` (TwistLadder's character sums),
and Weil's bound `S_b² ≤ 4q` (WeilSums, through the Artin–Schreier curve); so at least `q/4` of them are nonzero. Square-root
cancellation is spread over the shifts: it cannot concentrate on a few `b`. -/
theorem cubic_shifts_spread (hF : Fintype.card F = 2 ^ n) (hn : 0 < n) {c : F} (hc : c ≠ 0) (b₂ b₀ : F) :
    2 ^ n ≤ 4 * (Finset.univ.filter fun b : F =>
      ∑ x : F, RH.TwistLadder.chi n (c * x ^ 3 + b₂ * x ^ 2 + b * x + b₀) ≠ 0).card := by
  have hchar : ∀ x y : F, x + y = 0 ↔ y = x := fun x y => by
    rw [add_eq_zero_iff_neg_eq, CharTwo.neg_eq, eq_comm]
  -- Parseval
  have hpar : ∑ b : F, (∑ x : F, RH.TwistLadder.chi n (c * x ^ 3 + b₂ * x ^ 2 + b * x + b₀)) ^ 2 =
      (2 ^ n : ℤ) * 2 ^ n := by
    have e1 : ∀ b : F, (∑ x : F, RH.TwistLadder.chi n (c * x ^ 3 + b₂ * x ^ 2 + b * x + b₀)) ^ 2 =
        ∑ x : F, ∑ y : F, RH.TwistLadder.chi n
          ((c * x ^ 3 + b₂ * x ^ 2 + b₀ + (c * y ^ 3 + b₂ * y ^ 2 + b₀)) + b * (x + y)) := by
      intro b
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← RH.TwistLadder.chi_add hF]
      congr 1
      ring
    have e2 : ∀ x : F, ∑ b : F, ∑ y : F, RH.TwistLadder.chi n
        ((c * x ^ 3 + b₂ * x ^ 2 + b₀ + (c * y ^ 3 + b₂ * y ^ 2 + b₀)) + b * (x + y)) = 2 ^ n := by
      intro x
      rw [Finset.sum_comm]
      simp only [RH.TwistLadder.sum_chi_affine hF hn, hchar]
      simp [CharTwo.add_self_eq_zero, RH.TwistLadder.chi_zero]
    rw [Finset.sum_congr rfl fun b _ => e1 b, Finset.sum_comm, Finset.sum_congr rfl fun x _ => e2 x,
      Finset.sum_const, Finset.card_univ, hF, nsmul_eq_mul]
    push_cast
    ring
  -- only the nonzero sums contribute, each at most `4q`
  have hsplit : ∑ b : F, (∑ x : F, RH.TwistLadder.chi n (c * x ^ 3 + b₂ * x ^ 2 + b * x + b₀)) ^ 2 =
      ∑ b ∈ Finset.univ.filter (fun b : F =>
        ∑ x : F, RH.TwistLadder.chi n (c * x ^ 3 + b₂ * x ^ 2 + b * x + b₀) ≠ 0),
        (∑ x : F, RH.TwistLadder.chi n (c * x ^ 3 + b₂ * x ^ 2 + b * x + b₀)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      rw [h]
      ring
  have hle := Finset.sum_le_sum (s := Finset.univ.filter (fun b : F =>
      ∑ x : F, RH.TwistLadder.chi n (c * x ^ 3 + b₂ * x ^ 2 + b * x + b₀) ≠ 0))
    (fun b _ => RH.WeilSums.cubic_sum_sq_le hF hn hc b₂ b b₀)
  rw [← hsplit, hpar, Finset.sum_const, nsmul_eq_mul] at hle
  have h2 : (0 : ℤ) < 2 ^ n := by positivity
  have key : (2 : ℤ) ^ n ≤ 4 * ((Finset.univ.filter fun b : F =>
      ∑ x : F, RH.TwistLadder.chi n (c * x ^ 3 + b₂ * x ^ 2 + b * x + b₀) ≠ 0).card : ℤ) := by
    nlinarith
  exact_mod_cast key

end Cubic

/-! ## 13. No elliptic curve over a prime field condenses -/

/-- **No elliptic curve over `𝔽_p` condenses.** Chapter 5 reads a state of temperature `a` at `q` as condensing when the Hessian
`1 − a · hop q ρ` vanishes at a positive horizon variable, and shows that below the Ramanujan edge `a < 2√q` it never does and the
off-shell free energy is monotone. OneFrobenius' strict Hasse bound puts every curve's trace `a_p` strictly below `2√p`: at its
own temperature no curve over a prime field forms a black hole. -/
theorem curve_never_condenses {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {ρ : ℝ} (hρ : 0 < ρ) :
    0 < 1 - (W.traceOfFrobenius : ℝ) * RH.ThesisCh5.hop p ρ ∧
      MonotoneOn (RH.HorizonFreeEnergy.offShell (RH.ThesisCh9.adsDim p) (W.traceOfFrobenius : ℝ)) (Set.Ioi 0) := by
  have ha := RH.OneFrobenius.trace_sq_lt W
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hsq : ((W.traceOfFrobenius : ℤ) : ℝ) ^ 2 < (2 * Real.sqrt p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hlt : ((W.traceOfFrobenius : ℤ) : ℝ) < 2 * Real.sqrt p :=
    lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq hsq (by positivity))
  exact RH.ThesisCh5.no_condensation_below_edge hp1 hlt hρ

end RH.TreeStitch.LinksNumber

#print axioms RH.TreeStitch.LinksNumber.dedekindGolden_of_grh
#print axioms RH.TreeStitch.LinksNumber.tau_pow_ballot
#print axioms RH.TreeStitch.LinksNumber.gauss_explicit_bound
#print axioms RH.TreeStitch.LinksNumber.kloosterman_even
#print axioms RH.TreeStitch.LinksNumber.kloosterman_angle_irrational
#print axioms RH.TreeStitch.LinksNumber.tunnell_eigen_ramanujan
#print axioms RH.TreeStitch.LinksNumber.eulerCoeff_eq_heckePow
#print axioms RH.TreeStitch.LinksNumber.curve_coeff_su2
#print axioms RH.TreeStitch.LinksNumber.d4_pure_conic
#print axioms RH.TreeStitch.LinksNumber.tau_of_point_counts
#print axioms RH.TreeStitch.LinksNumber.collatz_gauss_link_pos
#print axioms RH.TreeStitch.LinksNumber.cycle_least_abc_odd
#print axioms RH.TreeStitch.LinksNumber.chi5_isPrimitive
#print axioms RH.TreeStitch.LinksNumber.goldenField_zeros_on_line
#print axioms RH.TreeStitch.LinksNumber.frobenius_mahler_one
#print axioms RH.TreeStitch.LinksNumber.cubic_shifts_spread
#print axioms RH.TreeStitch.LinksNumber.curve_never_condenses
