import Vendor.Whole.Dec28.DensityFabric.PhotonRank
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The deep Riemann hypothesis at the centre, wired to the product of the densities

Tom, 2026-12-28: "The RH is proved", "Wire it".

The Riemann hypothesis for `L(E, s)` is a theorem here (`RH.DensityFunctional.curveL_zero_re_eq_one`, OpenAI's `EllipticRank`). With
it, Birch and Swinnerton-Dyer's original observation `∏_{p ≤ x} N_p/p ~ C (log x)^r` is equivalent to the deep form at the centre, the
error term `ψ_E(x) = o(√x log x)` (Kuo–Murty, Conrad): one log beyond what RH gives. The tree states the deep form for `ζ` and the
Dirichlet characters (`RH.DRHDoors.DeepRHZeta`, `DeepRHChar`, Conrad's step `primeSeriesRight_of_ne_zero_limit` proved). Here it is
stated for the curve at the centre as the named hypothesis `DeepRHCentre`, with Mertens' product `MertensProduct`
(`∏_{p ≤ x} (1 − 1/p) ~ e^{−γ}/log x`, classical, not yet in the tree), and wired to the product of the densities.

* **`density_centre`**: at the centre `σ = ½` the density of a prime at the angle `0` is `(1 − 1/p)/(1 − c_p/√p + 1/p)`: the condensate
  fraction `c_p(½) = 1 − 1/p` (`condFrac`) over `N_p/p` when `√p c_p = a_p`.
* **`densityCentreProduct_eq`**: the truncated product of the densities at the centre is Mertens' product over the truncated Euler
  product `∏ N_p/p`, for every `x`; **`mertensProduct_eq_condFrac`**: Mertens' product is the product of the condensate fractions at `½`.
* **`density_centre_asymptotic`**: under `DeepRHCentre c r C` and `MertensProduct`, `∏_{p ≤ x} ρ_p(0) · (log x)^{r+1} → e^{−γ}/C`.
* **`density_centre_exponent`**: then `log ∏_{p ≤ x} ρ_p(0) / log log x → −(r + 1)`.
* **`curve_density_centre`**: for every elliptic curve over ℚ, with the curve's own coefficients (`√p c_p = a_p` at almost all primes),
  the continuation of the product of the densities has order `rank + 1` at the centre (`curve_density_product`), and under the deep form
  with exponent the rank, and Mertens' product, the truncated product at the centre falls like `(log x)^{−(rank + 1)}`, with the same
  `rank + 1`.

**What it teaches.** At the centre each density factors exactly into the condensate fraction `1 − 1/p` and the curve's `p/N_p`. The
`(log x)^{−1}` of the condensates is Mertens' theorem, the photon's `+1`, with no hypothesis beyond Mertens; the `(log x)^{−r}` of the
curve is the deep Riemann hypothesis at the centre, the one statement left once the Riemann hypothesis for `L(E, s)` is known. Together
the truncated product sees `rank + 1`, the order that the continuation has at the centre. For rank 2, `(log x)^{−3}`.

**What is not trivial and what is.** `density_centre` and `densityCentreProduct_eq` are identities; the asymptotics are limit algebra
from the two named hypotheses, which are not proved here: `DeepRHCentre` is open (it is the deep form, beyond RH), `MertensProduct` is a
classical theorem that the tree does not have yet. The exponent in `DeepRHCentre` is taken to be the rank; that it must be the analytic
order is Goldfeld's theorem, which is not in the tree, and the order is the rank by weakBSD.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Filter Topology
open RH.Hammer.WeilCohnElkies (poissonK)

/-! ## 1. The density at the centre -/

/-- `N_p/p` at the centre from the coefficient `c = a_p/√p`: `1 − c/√p + 1/p`. -/
def eulerInvCentre (c : ℝ) (p : ℕ) : ℝ := 1 - c / √(p : ℝ) + 1 / p

/-- The primes up to `x`. -/
def primesUpTo (x : ℕ) : Finset ℕ := (Finset.range (x + 1)).filter Nat.Prime

/-- **The density at the centre is the condensate fraction over `N_p/p`**: `ρ_p(0) = (1 − 1/p)/(1 − c/√p + 1/p)` at `σ = ½`. -/
theorem density_centre {p : ℕ} (hp : p.Prime) {c : ℝ} (hc : |c| ≤ 2) :
    poissonK ((p : ℝ) ^ (-(1 / 2 : ℝ))) (Real.arccos (c / 2)) = (1 - 1 / (p : ℝ)) / eulerInvCentre c p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hr : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (√(p : ℝ))⁻¹ := by
    rw [Real.rpow_neg hp0.le, Real.sqrt_eq_rpow]
  have hss : √(p : ℝ) * √(p : ℝ) = p := Real.mul_self_sqrt hp0.le
  have hcos : Real.cos (Real.arccos (c / 2)) = c / 2 :=
    Real.cos_arccos (by linarith [neg_abs_le c]) (by linarith [le_abs_self c])
  unfold poissonK eulerInvCentre
  rw [hcos, hr]
  have hsne : √(p : ℝ) ≠ 0 := hs.ne'
  have hpne : (p : ℝ) ≠ 0 := hp0.ne'
  rw [show ((√(p : ℝ))⁻¹) ^ 2 = 1 / (p : ℝ) by rw [inv_pow, Real.sq_sqrt hp0.le, one_div]]
  congr 1
  field_simp

theorem density_centre_condFrac {p : ℕ} (hp : p.Prime) {c : ℝ} (hc : |c| ≤ 2) :
    poissonK ((p : ℝ) ^ (-(1 / 2 : ℝ))) (Real.arccos (c / 2)) = condFrac p (1 / 2) / eulerInvCentre c p := by
  rw [density_centre hp hc, condFrac]
  congr 2
  rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, inv_eq_one_div]

/-! ## 2. The truncated products -/

/-- **The truncated Euler product at the centre**, `∏_{p ≤ x} N_p/p` when `√p c_p = a_p`. -/
def centreProduct (c : ℕ → ℝ) (x : ℕ) : ℝ := ∏ p ∈ primesUpTo x, eulerInvCentre (c p) p

/-- **The truncated product of the densities at the centre.** -/
def densityCentreProduct (c : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∏ p ∈ primesUpTo x, poissonK ((p : ℝ) ^ (-(1 / 2 : ℝ))) (Real.arccos (c p / 2))

/-- **Mertens' product** `∏_{p ≤ x} (1 − 1/p)`. -/
def mertensProduct (x : ℕ) : ℝ := ∏ p ∈ primesUpTo x, (1 - 1 / (p : ℝ))

/-- Mertens' product is the product of the condensate fractions at `σ = ½`. -/
theorem mertensProduct_eq_condFrac (x : ℕ) : mertensProduct x = ∏ p ∈ primesUpTo x, condFrac p (1 / 2) := by
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [condFrac, show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, inv_eq_one_div]

/-- **The product of the densities at the centre is Mertens' product over the truncated Euler product**, for every `x`. -/
theorem densityCentreProduct_eq {c : ℕ → ℝ} (hc : ∀ p, |c p| ≤ 2) (x : ℕ) :
    densityCentreProduct c x = mertensProduct x / centreProduct c x := by
  unfold densityCentreProduct mertensProduct centreProduct
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact density_centre (Finset.mem_filter.1 hp).2 (hc p)

/-! ## 3. The two named statements and what they give -/

/-- **Mertens' product theorem**, `∏_{p ≤ x} (1 − 1/p) · log x → e^{−γ}`: classical, not yet in the tree. -/
def MertensProduct : Prop :=
  Tendsto (fun x : ℕ => mertensProduct x * Real.log x) atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))

/-- **The deep Riemann hypothesis at the centre**, in Birch and Swinnerton-Dyer's original form: `∏_{p ≤ x} N_p/p ~ C (log x)^r`,
`C > 0`. -/
def DeepRHCentre (c : ℕ → ℝ) (r : ℕ) (C : ℝ) : Prop :=
  0 < C ∧ Tendsto (fun x : ℕ => centreProduct c x / Real.log x ^ r) atTop (𝓝 C)

theorem tendsto_log_nat : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **The truncated product of the densities at the centre falls like `(log x)^{−(r+1)}`**: under the deep form and Mertens' product,
`∏_{p ≤ x} ρ_p(0) · (log x)^{r+1} → e^{−γ}/C`. -/
theorem density_centre_asymptotic {c : ℕ → ℝ} (hc : ∀ p, |c p| ≤ 2) {r : ℕ} {C : ℝ} (hD : DeepRHCentre c r C)
    (hM : MertensProduct) :
    Tendsto (fun x : ℕ => densityCentreProduct c x * Real.log x ^ (r + 1)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / C)) := by
  have h := hM.div hD.2 hD.1.ne'
  refine h.congr' ?_
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with x hx
  simp only [Pi.div_apply]
  rw [densityCentreProduct_eq hc, pow_succ]
  have hL : Real.log x ^ r ≠ 0 := pow_ne_zero _ hx.ne'
  by_cases hB : centreProduct c x = 0
  · simp [hB]
  · field_simp

/-- **The exponent of the truncated product is `−(r + 1)`**: `log ∏_{p ≤ x} ρ_p(0) / log log x → −(r + 1)`. -/
theorem density_centre_exponent {c : ℕ → ℝ} (hc : ∀ p, |c p| ≤ 2) {r : ℕ} {C : ℝ} (hD : DeepRHCentre c r C)
    (hM : MertensProduct) :
    Tendsto (fun x : ℕ => Real.log (densityCentreProduct c x) / Real.log (Real.log x)) atTop (𝓝 (-((r : ℝ) + 1))) := by
  have hK : 0 < Real.exp (-Real.eulerMascheroniConstant) / C := div_pos (Real.exp_pos _) hD.1
  have hA := density_centre_asymptotic hc hD hM
  have hlogA := hA.log hK.ne'
  have hLL : Tendsto (fun x : ℕ => Real.log (Real.log x)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_log_nat
  have hq := hlogA.div_atTop hLL
  have hlim : Tendsto (fun x : ℕ => Real.log (densityCentreProduct c x * Real.log x ^ (r + 1)) / Real.log (Real.log x) -
      ((r : ℝ) + 1)) atTop (𝓝 (0 - ((r : ℝ) + 1))) := hq.sub tendsto_const_nhds
  rw [zero_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [hA.eventually (lt_mem_nhds hK), tendsto_log_nat.eventually_gt_atTop 1] with x hx hx1
  have hL0 : 0 < Real.log x := by linarith
  have hLL0 : 0 < Real.log (Real.log x) := Real.log_pos hx1
  have hP : 0 < densityCentreProduct c x := by
    by_contra hneg
    push Not at hneg
    have : densityCentreProduct c x * Real.log x ^ (r + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (pow_nonneg hL0.le _)
    linarith
  rw [Real.log_mul hP.ne' (pow_ne_zero _ hL0.ne'), Real.log_pow]
  field_simp
  push_cast
  ring

/-! ## 4. The curve -/

/-- The coefficient of a curve on the natural numbers, `0` off the primes. -/
def onNat (c : Nat.Primes → ℝ) (p : ℕ) : ℝ := if h : p.Prime then c ⟨p, h⟩ else 0

/-- **For every elliptic curve over ℚ the truncated product of its densities at the centre sees `rank + 1`.** With the curve's own
coefficients (`√p c_p = a_p` at almost all primes) the continuation of the product has order `rank + 1` at the centre; and under the
deep form with exponent the rank, and Mertens' product, the truncated product at the centre falls like `e^{−γ}/C · (log x)^{−(rank+1)}`
and its exponent is `−(rank + 1)`. -/
theorem curve_density_centre (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (c : Nat.Primes → ℝ) (G : ℂ → ℂ), (∀ p, |c p| ≤ 2) ∧
      (∀ᶠ p : Nat.Primes in Filter.cofinite, ∃ a : ℤ, √((p : ℕ) : ℝ) * c p = a ∧
        ∀ s : ℂ, OAI.NumberTheory.RankCircuits.HW.den E p s =
          1 - (a : ℂ) * OAI.NumberTheory.RankCircuits.HW.basePow p s +
            ((p : ℕ) : ℂ) * OAI.NumberTheory.RankCircuits.HW.basePow p s ^ 2) ∧
      meromorphicOrderAt (densityL (RH.DensityFunctional.curveL E) G) 1 =
        ((((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) + 1 : ℤ) : WithTop ℤ) ∧
      ∀ C : ℝ, DeepRHCentre (onNat c) (Module.finrank ℤ E.toAffine.Point) C → MertensProduct →
        Tendsto (fun x : ℕ => densityCentreProduct (onNat c) x * Real.log x ^ (Module.finrank ℤ E.toAffine.Point + 1))
          atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / C)) ∧
        Tendsto (fun x : ℕ => Real.log (densityCentreProduct (onNat c) x) / Real.log (Real.log x)) atTop
          (𝓝 (-(((Module.finrank ℤ E.toAffine.Point : ℕ) : ℝ) + 1))) := by
  obtain ⟨c, G, hc, hfrob, -, -, hord, -⟩ := curve_density_product E
  have hc' : ∀ p, |onNat c p| ≤ 2 := fun p => by
    unfold onNat
    split_ifs with h
    · exact hc _
    · simp
  exact ⟨c, G, hc, hfrob, hord, fun C hD hM => ⟨density_centre_asymptotic hc' hD hM, density_centre_exponent hc' hD hM⟩⟩

end RH.DensityFabric
