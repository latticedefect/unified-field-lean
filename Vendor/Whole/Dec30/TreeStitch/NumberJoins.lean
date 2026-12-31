import Vendor.Whole.Dec29.KleinCount.JacobiSum
import Vendor.Whole.Dec29.TowerShape.Proved
import Vendor.Whole.Dec29.TowerShape.Levels
import Vendor.Whole.Dec29.WeilFamily.JLine
import Vendor.Whole.Dec30.FreyChain.TwinFrey
import Vendor.Whole.Dec30.TwinPrime.TwinFrey
import Vendor.Whole.Dec13.TwinGoldFqt.PoleArgument
import Vendor.Whole.Dec29.RamanujanTau.Comparison
import Vendor.Whole.Dec25.GaussianFrobenius.GaussianFrobenius
import Vendor.Whole.Dec28.PhaseJoin.PhaseJoin
import Vendor.Whole.Dec29.WeilShtuka.EichlerHalfStep
import Vendor.Whole.Dec30.WaveSystem.TrackK1.Spectral
import Vendor.Whole.Dec30.ThesisCh5.Family
import Vendor.Whole.Dec27.WeilCurves.WeilCurves
import Vendor.Whole.Dec13.PhaseIndependence.DeltaAngles
import Vendor.Whole.Dec25.BoostCyclotomic.BoostCyclotomic
import Theorems.Thm_RH_Rank16Holonomy_tau_one

/-!
# Number joins: eight places where two files of the tree hold one object

Tom, 2026-12-30: "we have a lot of lean but a lot of stuff not connected", "we have like 2-3 things of math that are the same
thing". Each row below joins theorems that were proved apart and never fed into each other.

1. **Klein's quartic satisfies Weil's bound at every prime** (`klein_hasse_weil`): `(p + 1 − #X(𝔽_p))² ≤ 4 · 3² · p`, from the
   Jacobi-sum count at `p ≡ 1 (mod 7)` (`RH.KleinCount.kleinCount_jacobi`) and the torus count otherwise
   (`RH.KleinCount.kleinCount_of_not_one`). The old `RH.RHCurves.klein_hasse_weil_counts` was a kernel table for `p ≤ 31`.
2. **The `j`-line identity with no tower hypothesis** (`jLine_closed`): `RH.WeilFamily.jLine_of_towerLefschetz` took
   `TowerLefschetz p` as a hypothesis; `RH.TowerShape.towerLefschetz` proves it at every prime `p ≥ 5`.
3. **The two twin Frey curves are one curve** (`twinFrey_eq`): FreyChain's `y² = x(x − n)(x + 2)` and TwinPrime's `freyAB n 2`.
   So TwinPrime's curve is elliptic (`twinFrey_isElliptic`), the sign of its functional equation is the parity of its rank
   (`twinPrime_twinFrey_sign`), and the order of its `L`-function at `1` is its rank (`twinPrime_twinFrey_order`), the theorem
   TwinPrime's file cited and did not import.
4. **The pole argument is the independence of exponentials** (`exp_coeff_eq_zero_of_pole`, `pole_eq_exp_coeff`): Lichtman's
   pole argument (`RH.TwinGoldFqt.pole_argument`) at `R = C = 0` proves RamanujanTau's `exp_coeff_eq_zero` word for word.
5. **PhaseJoin's Gaussian phase is the Frobenius of `y² = x³ − x`** (`frobenius_gaussian_pure`): the Gaussian integer of
   `RH.GaussianFrobenius.exists_gaussian_frobenius` has its powers pure of weight `j` over `ℚ(i)` (`RH.PhaseJoin.gaussian_pureAt`).
6. **WeilShtuka's count matrix is TrackK1's `BR`** (`countMatrix_eq_BR`, by `rfl`), so Eichler's correspondence for a half-step
   family puts every eigenvalue of its symmetrisation at the vacuum or in the band (`spec_dichotomy_of_familyEichler`), and every
   non-vacuum mode of chapter 5's hop in `|λ| ≤ 2√q` (`family_band_of_familyEichler`).
7. **Weil for curves gives the family's Eichler correspondence** (`familyEichler_of_pointCount_curve`): the point counts of a
   smooth projective curve over `𝔽_q` whose Frobenius pairs carry the eigenvalues give `RH.WeilShtuka.FamilyEichler F`, through
   `RH.WeilCurves.eichlerCorrespondence_of_pointCount_curve`, with no Weil port; then the band (`spec_dichotomy_of_pointCount_curve`).
8. **Lehmer at `p` spreads to every `pᵏ`** (`tau_pow_ne_zero`): `τ(pᵏ) = p^{11k/2} χ_k(θ_p)` (`tau_pow_eq_heckePow`, the Hecke
   recursion `RH.TowerShape.tau_rec` and `RH.BoostRotation.heckePow_rotation`); `χ_k(θ) = 0` only when `e^{2iθ}` is a root of
   unity (`RH.BoostCyclotomic.su2Char_eq_zero_iff`), which would be a rational relation between `θ_p` and `π`, excluded by
   `RH.PhaseIndependence.deltaAngles_linearIndependent_of` once `τ(p) ≠ 0` (`not_dvd_tau_sq`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TreeStitch.NumberJoins

/-! ## 1. Klein's quartic: Weil's bound at every prime -/

/-- **Klein's quartic `x³y + y³z + z³x = 0` has `(p + 1 − #X(𝔽_p))² ≤ 4g²p` with `g = 3`, at every prime.** The Jacobi-sum count
(`#X = p + 1 + 3s`, `4p = s² + 7b²` at `p ≡ 1 mod 7`) and the torus count (`#X = p + 1` otherwise) are one bound: Weil's Riemann
hypothesis for the genus-3 curve. This replaces the kernel table `RH.RHCurves.klein_hasse_weil_counts` (`p ≤ 31`) at every prime. -/
theorem klein_hasse_weil (p : ℕ) [Fact p.Prime] :
    ((p : ℤ) + 1 - RH.RHCurves.kleinCount p) ^ 2 ≤ 4 * 3 ^ 2 * p := by
  by_cases h7 : p % 7 = 1
  · obtain ⟨s, b, hs, hk⟩ := RH.KleinCount.kleinCount_jacobi (p := p) h7
    rw [hk]
    have e : ((p : ℤ) + 1 - (p + 1 + 3 * s)) ^ 2 = 9 * s ^ 2 := by ring
    rw [e]
    nlinarith [sq_nonneg b]
  · rw [RH.KleinCount.kleinCount_of_not_one (p := p) h7]
    have e : ((p : ℤ) + 1 - ((p + 1 : ℕ) : ℤ)) ^ 2 = 0 := by push_cast; ring
    rw [e]
    positivity

/-! ## 2. The `j`-line identity, closed -/

/-- **The `j`-line form of `τ`'s tower identity at every prime `p ≥ 5` and every `n ≥ 1`, with no hypothesis**: the generic
`j`-line sum carries `−1 − (αⁿ + βⁿ)` (`α + β = τ(p)`, `αβ = p¹¹`) up to the two special fibres. `jLine_of_towerLefschetz` and
`towerLefschetz` are one statement once fed: the tower proved over every `𝔽_{pⁿ}` is the `j`-line identity. -/
theorem jLine_closed (p n : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hn : 1 ≤ n)
    [Fintype (GaloisField p n)] [DecidableEq (GaloisField p n)] :
    ((p : ℤ) ^ n - 1) * (∑ c ∈ Finset.univ.filter (fun c : GaloisField p n => c ≠ 0 ∧ 4 * c + 27 ≠ 0),
        RH.WeilFamily.hTen ((p : ℤ) ^ n) c c + 1 +
          RH.TowerCancellation.powSum (RH.Rank16Holonomy.tau p) ((p : ℤ) ^ 11) n) =
      -(∑ b ∈ Finset.univ.filter (fun b : GaloisField p n => b ≠ 0), RH.WeilFamily.hTen ((p : ℤ) ^ n) 0 b +
        ∑ a ∈ Finset.univ.filter (fun a : GaloisField p n => a ≠ 0), RH.WeilFamily.hTen ((p : ℤ) ^ n) a 0) :=
  RH.WeilFamily.jLine_of_towerLefschetz p n hp (RH.TowerShape.towerLefschetz p hp) hn

/-! ## 3. The twin Frey curves of FreyChain and TwinPrime are one curve -/

section TwinFrey

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-- **FreyChain's twin Frey curve is TwinPrime's**: `y² = x(x − n)(x + 2)` with `a₂ = 2 − n`, `a₄ = −2n` is `freyAB n 2`
(`a₂ = 2 − n`, `a₄ = −(2n)`), for `n = 2k + 1`. The curve that carries the rank theorem and the curve that carries the Fricke
signs and the sheet swap are the same Weierstrass curve. -/
theorem twinFrey_eq (k : ℕ) :
    RH.FreyChain.twinFrey k = RH.TwinPrime.twinFrey ((RH.FreyChain.tw k : ℕ) : ℚ) := by
  rw [RH.TwinPrime.twinFrey, RH.FreyStitch.freyAB]
  ext <;> simp only [RH.FreyChain.twinFrey]
  ring

/-- TwinPrime's twin Frey curve at odd `n` is elliptic: it is FreyChain's curve, whose discriminant `64n²(n + 2)²` is not `0`. -/
instance twinFrey_isElliptic (k : ℕ) : (RH.TwinPrime.twinFrey ((RH.FreyChain.tw k : ℕ) : ℚ)).IsElliptic :=
  twinFrey_eq k ▸ inferInstance

/-- **The sign of TwinPrime's twin Frey curve is the parity of its rank**: `L(E_n, s)` has a completion with `Λ(2 − s) = wΛ(s)`,
`w = ±1`, `w = (−1)^rank E_n(ℚ)`. TwinPrime's Fricke signs and FreyChain's root number now sit on one curve. -/
theorem twinPrime_twinFrey_sign (k : ℕ) :
    ∃ Λ : ℂ → ℂ, IsCompletion (RH.TwinPrime.twinFrey ((RH.FreyChain.tw k : ℕ) : ℚ))
        (RH.DensityFunctional.curveL (RH.TwinPrime.twinFrey ((RH.FreyChain.tw k : ℕ) : ℚ))) Λ ∧
      ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ (∀ s, Λ (2 - s) = w * Λ s) ∧
        w = (-1) ^ Module.finrank ℤ (RH.TwinPrime.twinFrey ((RH.FreyChain.tw k : ℕ) : ℚ)).toAffine.Point :=
  RH.DensityFunctional.exists_sign _

/-- **The order of `L(E_n, s)` at `1` is the rank of TwinPrime's twin Frey curve** (weakBSD, `order_curveL_eq_finrank`), the
theorem `RH.TwinPrime`'s file cited and did not import. -/
theorem twinPrime_twinFrey_order (k : ℕ) :
    analyticOrderNatAt (RH.DensityFunctional.curveL (RH.TwinPrime.twinFrey ((RH.FreyChain.tw k : ℕ) : ℚ))) 1 =
      Module.finrank ℤ (RH.TwinPrime.twinFrey ((RH.FreyChain.tw k : ℕ) : ℚ)).toAffine.Point :=
  RH.DensityFunctional.order_curveL_eq_finrank _

end TwinFrey

/-! ## 4. The pole argument is the independence of exponentials -/

/-- **Exponential sums with distinct bases are independent, from the pole argument**: if `Σ_{u ∈ S} c u · uᴺ = 0` for every
`N ≥ 1`, then `c u = 0` at every `u ≠ 0` of `S`. Lichtman's pole argument (`RH.TwinGoldFqt.pole_argument`) at radius `R = 0` and
constant `C = 0` puts every base with a nonzero weight in the disc of radius `0`. This is the statement of
`RH.RamanujanTau.exp_coeff_eq_zero` (Dedekind's independence of characters there): the twin-prime pole and the step that puts
`τ`'s tower eigenvalue in odd degree are one lemma. -/
theorem exp_coeff_eq_zero_of_pole (S : Finset ℂ) (c : ℂ → ℂ) (h : ∀ N : ℕ, 1 ≤ N → ∑ u ∈ S, c u * u ^ N = 0) :
    ∀ u ∈ S, u ≠ 0 → c u = 0 := by
  intro u hu hu0
  by_contra hc
  have key := RH.TwinGoldFqt.pole_argument (ι := S) (fun x => (x : ℂ)) (fun x => c x) Subtype.val_injective
    (R := 0) (C := 0) le_rfl (fun s hs => by
      have e : ∑ i : S, c i * (i : ℂ) ^ s = ∑ u ∈ S, c u * u ^ s := Finset.sum_coe_sort S (fun u => c u * u ^ s)
      rw [e, h s hs]
      simp) ⟨u, hu⟩ hc
  exact hu0 (norm_le_zero_iff.1 key)

/-- The two lemmas have the same statement: `RH.RamanujanTau.exp_coeff_eq_zero` is `exp_coeff_eq_zero_of_pole`. -/
theorem pole_eq_exp_coeff : @RH.RamanujanTau.exp_coeff_eq_zero = @exp_coeff_eq_zero_of_pole := rfl

/-! ## 5. The Gaussian phase is the Frobenius of `y² = x³ − x` -/

/-- **The Frobenius of `y² = x³ − x` over `𝔽_p`, `p ≡ 1 (mod 4)`, is a Gaussian integer `π = a + bi` of norm `p` whose powers are
pure of weight `j` over `ℚ(i)`.** `GaussianFrobenius` found `π` from Jacobsthal's sums (`a_p = 2 Re π`, `N(π) = p`); `PhaseJoin`
proved `{(a + bi)ʲ, (a − bi)ʲ}` is OpenAI's `PureAt` over `ℚ(i)` whenever `a² + b² = p`. The point count's Frobenius and the CM phase
are one Gaussian integer. -/
theorem frobenius_gaussian_pure (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ π : GaussianInt, π.norm = p ∧
      RH.CongruentNumber.trace (RH.CongruentNumber.shortCurve (-1 : ZMod p) 0) = 2 * π.re ∧
      ∀ j : ℕ, OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PureAt RH.PhaseJoin.gaussField p j
        {((π.re : ℂ) + π.im * Complex.I) ^ j, ((π.re : ℂ) - π.im * Complex.I) ^ j} := by
  have : Fact (ringChar (ZMod p) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; omega⟩
  obtain ⟨π, hn, ht⟩ := RH.GaussianFrobenius.exists_gaussian_frobenius (F := ZMod p) (by rw [ZMod.card]; exact hp4)
  rw [ZMod.card] at hn
  refine ⟨π, hn, ht, fun j => RH.PhaseJoin.gaussian_pureAt ?_ j⟩
  rw [← hn, Zsqrtd.norm_def]
  ring

/-! ## 6. WeilShtuka's count matrix is TrackK1's `BR` -/

section Family

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **The count matrix of WeilShtuka and the `BR` of the wave system's track K1 are the same matrix** `(count i j : ℝ)`. -/
theorem countMatrix_eq_BR (F : YangMills.HalfStepFamily ι) :
    RH.WeilShtuka.countMatrix F = RH.WaveSystem.TrackK1.Family.BR F := rfl

/-- **Eichler's correspondence puts every eigenvalue of the family's symmetrisation at the vacuum `q + 1` or in the band
`λ² ≤ 4q`.** WeilShtuka's `FamilyEichler` gives Ramanujan for the family; TrackK1's spectral dichotomy reads it on the
eigenvalues of `M^{1/2} B M^{−1/2}`. -/
theorem spec_dichotomy_of_familyEichler (F : YangMills.HalfStepFamily ι) (hq : 0 < F.q)
    (hE : RH.WeilShtuka.FamilyEichler F) (i : ι) :
    RH.WaveSystem.TrackK1.Family.spec F i = F.q + 1 ∨ RH.WaveSystem.TrackK1.Family.spec F i ^ 2 ≤ 4 * F.q :=
  RH.WaveSystem.TrackK1.Family.spec_dichotomy F (RH.WeilShtuka.ramanujan_of_familyEichler F hq hE) i

/-- **Eichler's correspondence puts every non-vacuum mode of chapter 5's hop in the band `|λ| ≤ 2√q`.** -/
theorem family_band_of_familyEichler (F : YangMills.HalfStepFamily ι) (hq : 0 < F.q)
    (hE : RH.WeilShtuka.FamilyEichler F) {u : ι → ℝ} {lam : ℝ} (hne : u ≠ 0)
    (he : ∀ i, RH.OpenEnd.WindingFamily.hop F u i = lam * u i) (hl : lam ≠ (F.q : ℝ) + 1) :
    |lam| ≤ 2 * √(F.q : ℝ) :=
  RH.ThesisCh5.family_band F (RH.WeilShtuka.ramanujan_of_familyEichler F hq hE) hne he hl

/-! ## 7. Weil for curves gives the family's Eichler correspondence -/

section Curves

open CategoryTheory AlgebraicGeometry

/-- **The point counts of a curve give the family's Eichler correspondence, with no Weil port.** If over a field `K` with
`q` elements there are a smooth projective geometrically irreducible curve `X` and complex `α j, β j` with
`#X(𝔽_{qⁿ}) = 1 + qⁿ − Σ_j (α jⁿ + β jⁿ)` for every `n ≥ 1`, and every eigenvalue of the counts on a nonzero mass-zero vector is
some `α j + β j`, then `FamilyEichler F`. The Weil conjectures for the curve (`RH.WeilCurves`) and WeilShtuka's Eichler step are
one passage. -/
theorem familyEichler_of_pointCount_curve (F : YangMills.HalfStepFamily ι)
    (hPC : ∃ (K : Type) (_ : Finite K) (_ : Field K) (_ : Nat.card K = F.q)
      (X : Over (Spec (.of K))) (_ : GeometricallyIrreducible X.hom) (_ : WeilConjectures.IsProjectiveOver K X.hom)
      (_ : SmoothOfRelativeDimension 1 X.hom) (κ : Type) (_ : Fintype κ) (α β : κ → ℂ),
      (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E),
        Module.finrank K E = n ∧
        (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap K E) ⟶ X) : ℂ) =
          1 + (F.q : ℂ) ^ n - ∑ j, (α j ^ n + β j ^ n)) ∧
      ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → F.mass ⬝ᵥ v = 0 → RH.WeilShtuka.countMatrix F *ᵥ v = lam • v →
        ∃ j, (lam : ℂ) = α j + β j) :
    RH.WeilShtuka.FamilyEichler F :=
  RH.WeilCurves.eichlerCorrespondence_of_pointCount_curve fun ℓ hℓ => by
    obtain rfl := Set.mem_singleton_iff.1 hℓ
    exact hPC

/-- **From the point counts of a curve to the band**: under the same hypothesis, every eigenvalue of the family's
symmetrisation is the vacuum `q + 1` or has `λ² ≤ 4q`. -/
theorem spec_dichotomy_of_pointCount_curve (F : YangMills.HalfStepFamily ι) (hq : 0 < F.q)
    (hPC : ∃ (K : Type) (_ : Finite K) (_ : Field K) (_ : Nat.card K = F.q)
      (X : Over (Spec (.of K))) (_ : GeometricallyIrreducible X.hom) (_ : WeilConjectures.IsProjectiveOver K X.hom)
      (_ : SmoothOfRelativeDimension 1 X.hom) (κ : Type) (_ : Fintype κ) (α β : κ → ℂ),
      (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E),
        Module.finrank K E = n ∧
        (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap K E) ⟶ X) : ℂ) =
          1 + (F.q : ℂ) ^ n - ∑ j, (α j ^ n + β j ^ n)) ∧
      ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → F.mass ⬝ᵥ v = 0 → RH.WeilShtuka.countMatrix F *ᵥ v = lam • v →
        ∃ j, (lam : ℂ) = α j + β j) (i : ι) :
    RH.WaveSystem.TrackK1.Family.spec F i = F.q + 1 ∨ RH.WaveSystem.TrackK1.Family.spec F i ^ 2 ≤ 4 * F.q :=
  spec_dichotomy_of_familyEichler F hq (familyEichler_of_pointCount_curve F hPC) i

end Curves

end Family

/-! ## 8. Lehmer at `p` spreads to every `pᵏ` -/

/-- **`τ(pᵏ)` is the `k`-th Hecke power of `τ(p)`**: `τ(pᵏ) = heckePow(p¹¹, τ(p), k)`, the recursion
`x_{k+2} = τ(p) x_{k+1} − p¹¹ x_k` of `RH.TowerShape.tau_rec` and `RH.BoostRotation.heckePow`. -/
theorem tau_pow_eq_heckePow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (RH.Rank16Holonomy.tau (p ^ k) : ℝ) =
      RH.BoostRotation.heckePow ((p ^ 11 : ℕ) : ℝ) (RH.Rank16Holonomy.tau p : ℝ) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [RH.BoostRotation.heckePow, RH.Rank16Holonomy.tau_one]
    | 1, _ => simp [RH.BoostRotation.heckePow]
    | k + 2, ih =>
      rw [RH.TowerShape.tau_rec p k]
      simp only [RH.BoostRotation.heckePow]
      rw [← ih (k + 1) (by omega), ← ih k (by omega)]
      push_cast
      ring

/-- **Lehmer at a prime spreads to all its powers**: with Ramanujan's bound `τ(p)² ≤ 4p¹¹` and `τ(p) ≠ 0`, `τ(pᵏ) ≠ 0` for every
`k`. `τ(pᵏ) = p^{11k/2} χ_k(θ_p)` with `χ_k` the spin-`k/2` character of `SU(2)` at `Δ`'s angle; `χ_k(θ) = 0` only when `e^{2iθ}`
is a root of unity of order dividing `k + 1`, a rational relation `dθ_p = mπ`; `π` and `θ_p` are linearly independent over `ℚ`
once `p¹¹ ∤ τ(p)²`, which `τ(p) ≠ 0` gives. Lehmer's conjecture at the primes, the SU(2) characters and the phase independence of
`Δ`'s angles are one statement about the powers of `p`. -/
theorem tau_pow_ne_zero {p : ℕ} (hp : p.Prime)
    (hram : (RH.Rank16Holonomy.tau p : ℝ) ^ 2 ≤ 4 * ((p ^ 11 : ℕ) : ℝ))
    (hL : RH.Rank16Holonomy.tau p ≠ 0) (k : ℕ) : RH.Rank16Holonomy.tau (p ^ k) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 0 < p ^ 11 := pow_pos hp.pos 11
  obtain ⟨hcos, -⟩ := RH.PhaseIndependence.heckeAngle_spec (a := RH.Rank16Holonomy.tau p) (q := p ^ 11) hq hram
  -- `τ(pᵏ) = √(p¹¹)ᵏ χ_k(θ_p)`
  have hτk : (RH.Rank16Holonomy.tau (p ^ k) : ℝ) =
      √((p ^ 11 : ℕ) : ℝ) ^ k * RH.BoostRotation.su2Char k (RH.PhaseIndependence.deltaAngle p) := by
    rw [tau_pow_eq_heckePow p k, hcos]
    exact RH.BoostRotation.heckePow_rotation (Nat.cast_nonneg _) _ k
  -- Deligne's form of the bound, for `not_dvd_tau_sq`
  have hDB : |(RH.Rank16Holonomy.tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have e : ((p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 = (p : ℝ) ^ 11 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; norm_num
    have hb : 0 ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by positivity
    rw [← sq_le_sq₀ (abs_nonneg _) hb, sq_abs, mul_pow, e]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    have := hram
    push_cast at this
    linarith
  have hdiv := RH.PhaseIndependence.not_dvd_tau_sq hp hDB hL
  -- `χ_k(θ_p) ≠ 0`
  have hsu : RH.BoostRotation.su2Char k (RH.PhaseIndependence.deltaAngle p) ≠ 0 := by
    intro h0
    obtain ⟨d, hd, -, hprim⟩ := (RH.BoostCyclotomic.su2Char_eq_zero_iff k _).1 h0
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hd
      omega
    have h1 := hprim.pow_eq_one
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hrel : (d : ℝ) * RH.PhaseIndependence.deltaAngle p = n * Real.pi := by
      have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hc : (((d : ℝ) * RH.PhaseIndependence.deltaAngle p : ℝ) : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by
        push_cast
        apply mul_right_cancel₀ hI
        linear_combination hn
      exact Complex.ofReal_injective hc
    have hli := RH.PhaseIndependence.deltaAngles_linearIndependent_of (ι := Unit) (fun _ => p) (fun _ => hp)
      (fun a b _ => Subsingleton.elim a b) (fun _ => hram) (fun _ => hdiv)
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ o : Option Unit, (Option.elim o (-(n : ℚ)) (fun _ => (d : ℚ))) •
        Option.elim o Real.pi (fun _ => RH.PhaseIndependence.deltaAngle p) = 0 := by
      simp [Fintype.sum_option, Rat.smul_def]
      linarith
    have h0 := hli (fun o => Option.elim o (-(n : ℚ)) (fun _ => (d : ℚ))) hsum (some ())
    simp at h0
    exact hd0 h0
  intro h0
  have h0' : (RH.Rank16Holonomy.tau (p ^ k) : ℝ) = 0 := by exact_mod_cast h0
  rw [hτk] at h0'
  have hsq : 0 < √((p ^ 11 : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq)
  exact hsu ((mul_eq_zero.1 h0').resolve_left (pow_ne_zero _ hsq.ne'))

end RH.TreeStitch.NumberJoins

#print axioms RH.TreeStitch.NumberJoins.klein_hasse_weil
#print axioms RH.TreeStitch.NumberJoins.jLine_closed
#print axioms RH.TreeStitch.NumberJoins.twinFrey_eq
#print axioms RH.TreeStitch.NumberJoins.twinFrey_isElliptic
#print axioms RH.TreeStitch.NumberJoins.twinPrime_twinFrey_sign
#print axioms RH.TreeStitch.NumberJoins.twinPrime_twinFrey_order
#print axioms RH.TreeStitch.NumberJoins.exp_coeff_eq_zero_of_pole
#print axioms RH.TreeStitch.NumberJoins.pole_eq_exp_coeff
#print axioms RH.TreeStitch.NumberJoins.frobenius_gaussian_pure
#print axioms RH.TreeStitch.NumberJoins.countMatrix_eq_BR
#print axioms RH.TreeStitch.NumberJoins.spec_dichotomy_of_familyEichler
#print axioms RH.TreeStitch.NumberJoins.family_band_of_familyEichler
#print axioms RH.TreeStitch.NumberJoins.familyEichler_of_pointCount_curve
#print axioms RH.TreeStitch.NumberJoins.spec_dichotomy_of_pointCount_curve
#print axioms RH.TreeStitch.NumberJoins.tau_pow_eq_heckePow
#print axioms RH.TreeStitch.NumberJoins.tau_pow_ne_zero
