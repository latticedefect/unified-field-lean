import Vendor.Whole.Dec20.BsdRank.QuotientShtuka
import Vendor.Whole.Dec14.CdBalance.CdBalance
import Vendor.Whole.Dec24.SpectralShtuka.SpectralLegs
import Vendor.Whole.Dec24.GravityLaw.CoverClock
import Vendor.Whole.Dec24.GravityLaw.CoverL
import Vendor.Whole.Dec26.JitterbugPhase.ThreeLegs

/-!
# One half: the leg balanced at `∞`, the critical line, the sphere between the horizons, the edge of `Gr(3, 6)`

Tom, 2026-12-27: "prove the reading", "the legs and grassmianian its all there". The reading: the `½` that the balance at `∞`
puts on every leg is the `½` of the critical line and of the sphere `r = a` between the two horizons.

**Used by name.** The legs balanced with `∞` as a leg: BSD's common quotient at scale `1/N`
(`RH.BsdRank.quotInf_balancedInf_iff`), the Čerednik–Drinfeld shift at `1/q` (`RH.CdBalance.cdMod_balancedInf_iff`, the half
twist `cd_length_scale`), Beal's flags at `1/∏ p_v^{k_v}` (`RH.SpectralShtuka.flagsInf_balancedInf_iff`, `exp_neg_weights`);
the balanced length as OpenAI's weights (`RH.BsdRank.sqrt_inv_eq_prod`). The covers' weight `n^{−u}/√n`
(`RH.GravityLaw.HoleLattice.coverWeight`, the weight of `wave_cover_sum`). The vacuum hole of `N`, `M = (N + 1)/4`,
`a = √N/2`, with `r₋ < a < r₊` (`RH.GravityLaw.CoverClock.critical_radius`); the radius `r = 1/(2x)` of the Euler variable
`x` (`euler_pole_iff_horizon`). The star with `q` legs and its edge `√q` (`RH.JitterbugPhase.edge_star`, `stars_are`), the star
seed of `Gr(3, 6)` (`RH.GrassmannCluster.gr36_star`).

**New here.** Put the Dirichlet weight on the metric at `∞`: scale `c = |N^{−s}|²` (`weight`).
* **`quot_balanced_iff`**, **`cd_balanced_iff`**, **`flags_balanced_iff`**: BSD's leg of index `N`, the Čerednik–Drinfeld shift of
  norm `q` and Beal's flags of level `∏ p_v^{k_v}` are each balanced with `∞` as a leg exactly when `Re s = ½`.
* **`cover_balanced_iff`**: with the scale `|w|²`, `w` the weight of a cover of degree `N` in the `L`-function, the leg of index
  `N` is balanced exactly when `Re u = 0`, the centre line of `Σ b(n) n^{−u}`.
* **`radius_eq_crit_iff`**, **`radius_mirror`**, **`radius_fixed_iff`**: at the radius `r(s) = 1/(2|N^{−s}|)` the inversion
  `r ↦ a²/r` is `s ↦ 1 − s`, and `r(s) = a` exactly when `Re s = ½`.
* **`star_edge_balance`**, **`gr36_edge_balance`**: a star with `q` legs has the edge `(q^{−1/2})⁻¹`, the inverse of the length at
  which a leg of index `q` balances; at `q = 3` that is the star seed of `Gr(3, 6)`, with edge `2 cos(π/6)`.
  **`ramanujan_edge_balance`**: the Ramanujan ratio `2√q/(q + 1)` is `2/(ℓ + ℓ⁻¹)` with `ℓ = q^{−1/2}` the balanced length.
* **`one_half`**: the first two together with the hole: balanced at `∞` ⟺ `Re s = ½` ⟺ `r(s) = a`, the sphere strictly
  between the horizons, fixed by the mirror, which swaps the horizons (`a²/r₋ = r₊`, from `critical_radius`); and there `|N^{−s}| = ∏_{p ∣ N} p^{−v_p(N)/2}`, OpenAI's weight.

**Test for triviality.** Every statement here is a substitution. The balance condition of each leg is `c = 1/N`, proved where
the leg is built; `c = |N^{−s}|² = N^{−2 Re s}` turns it into `Re s = ½`; the radius and the mirror are the same substitution in
`r = 1/(2|x|)`; the star's edge is `edge_star`. What the file shows is that the three halves are one condition on one variable:
the scale at `∞` that balances a leg, the line fixed by the functional equation, and the sphere between the horizons. It says
nothing new about zeros, Frobenius roots or lattices, and it does not choose the scale: `c = |N^{−s}|²` is put in. The choice is
the one OpenAI's rank proof makes at `s = ½` (`sqrt_inv_eq_prod`) and the one the covers make (`cover_balanced_iff`).

What is not here: Frey's leg, whose change of degree is bounded by Szpiro's `(6 + ε) Σ log p + log K`
(`RH.AbsoluteShtuka.frey_szpiro_legs`) rather than set to zero, so it has no balancing scale to substitute; and a reason, from
the lattices, why the Dirichlet weight is the right scale at `∞`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalfBalance

open RH.AbsoluteShtuka RH.CdBalance RH.BsdRank RH.SpectralShtuka OAI.NumberTheory.Beal
  OAI.NumberTheory.Transcendence.Arith Quaternion QuaternionAlgebra

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

/-! ## 1. The Dirichlet weight as a scale at `∞` -/

theorem norm_cpow_neg {N : ℕ} (hN : 0 < N) (s : ℂ) : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hN, Complex.neg_re]

/-- The scale at `∞` that the Dirichlet weight `N^{−s}` puts on the form: `|N^{−s}|²`. -/
def weight (N : ℕ) (s : ℂ) : ℝ := ‖(N : ℂ) ^ (-s)‖ ^ 2

theorem weight_eq {N : ℕ} (hN : 0 < N) (s : ℂ) : weight N s = (N : ℝ) ^ (-(2 * s.re)) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [weight, norm_cpow_neg hN, ← Real.rpow_two, ← Real.rpow_mul hN0]
  congr 1
  ring

theorem weight_pos {N : ℕ} (hN : 0 < N) (s : ℂ) : 0 < weight N s := by
  rw [weight_eq hN]
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- **`|N^{−s}|² = 1/N` exactly on the critical line**, for `N > 1`. -/
theorem weight_eq_inv_iff {N : ℕ} (hN : 1 < N) (s : ℂ) : weight N s = (N : ℝ)⁻¹ ↔ s.re = 1 / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hN1 : (N : ℝ) ≠ 1 := by exact_mod_cast (show N ≠ 1 by omega)
  rw [weight_eq (Nat.zero_lt_of_lt hN), ← Real.rpow_neg_one, Real.rpow_right_inj hN0 hN1]
  constructor <;> intro h <;> linarith

/-! ## 2. Three legs, balanced with `∞` exactly on the critical line -/

/-- **BSD's common quotient**: the leg of index `N` with the form at `∞` scaled by `|N^{−s}|²` is balanced with `∞` as a leg
exactly when `Re s = ½`. -/
theorem quot_balanced_iff {N : ℕ} (hN : 1 < N) (s : ℂ) :
    (quotInf (Nat.zero_lt_of_lt hN) (weight N s) (weight_pos (Nat.zero_lt_of_lt hN) s)).BalancedInf ↔ s.re = 1 / 2 :=
  (quotInf_balancedInf_iff _ _ _).trans (weight_eq_inv_iff hN s)

/-- **The Čerednik–Drinfeld shift** of norm `q`, with the form at `∞` scaled by `|q^{−s}|²`, has change of degree `0` with
`∞` as a leg exactly when `Re s = ½`. -/
theorem cd_balanced_iff {a b : ℚ} (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b]) {q : ℕ} (hq1 : 1 < q)
    (hq : nrd π = q) (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) (s : ℂ) :
    degChangeInf (cdMod bI π q (by omega) hq hle) 4 (weight q s) = 0 ↔ s.re = 1 / 2 :=
  (cdMod_balancedInf_iff bI π q (by omega) hq hle (weight_pos (Nat.zero_lt_of_lt hq1) s)).trans
    (weight_eq_inv_iff hq1 s)

/-- **Beal's flags**: all the flags as one modification of level `∏ p_v^{k_v}`, with the form at `∞` scaled by the weight of
that level, are balanced with `∞` as a leg exactly when `Re s = ½`. -/
theorem flags_balanced_iff (flag : OAI.NumberTheory.Transcendence.Arith.FinPlace ℚ → Spectral.Flag)
    (k : OAI.NumberTheory.Transcendence.Arith.FinPlace ℚ → ℕ) (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace ℚ))
    (hw : ∀ v ∈ S, (flag v).w = k v * Real.log (pr v)) (hl : 1 < level k S) (s : ℂ) :
    (flagsInf flag k S (weight (level k S) s) (weight_pos (Nat.zero_lt_of_lt hl) s)).BalancedInf ↔ s.re = 1 / 2 := by
  rw [flagsInf_balancedInf_iff flag k S hw, exp_neg_weights flag k S hw]
  exact weight_eq_inv_iff hl s

/-! ## 3. The covers' weight -/

open RH.GravityLaw.HoleLattice in
/-- A cover of degree `N` weighs `N^{−u}/√N` in the `L`-function; squared, that is the weight at `s = u + ½`. -/
theorem norm_coverWeight_sq {N : ℕ} (hN : 0 < N) (u : ℂ) : ‖coverWeight u N‖ ^ 2 = weight N (u + 1 / 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hre : (u + 1 / 2).re = u.re + 1 / 2 := by simp
  have hpos : (0 : ℝ) < (N : ℝ) ^ (-u.re) := Real.rpow_pos_of_pos hN0 _
  rw [weight_eq hN, hre, coverWeight, norm_div, norm_cpow_neg hN, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hN0.le, ← Real.rpow_two,
    ← Real.rpow_mul hN0.le, show -(2 * (u.re + 1 / 2)) = -u.re * 2 + (-1) by ring, Real.rpow_add hN0,
    Real.rpow_neg_one, div_eq_mul_inv]

open RH.GravityLaw.HoleLattice in
/-- **The covers balance the leg on the centre line**: with the form at `∞` scaled by the squared weight of a cover of
degree `N`, the leg of index `N` is balanced with `∞` as a leg exactly when `Re u = 0`. -/
theorem cover_balanced_iff {N : ℕ} (hN : 1 < N) (u : ℂ) :
    (quotInf (Nat.zero_lt_of_lt hN) (‖coverWeight u N‖ ^ 2)
      (by rw [norm_coverWeight_sq (Nat.zero_lt_of_lt hN)]; exact weight_pos (Nat.zero_lt_of_lt hN) _)).BalancedInf ↔
      u.re = 0 := by
  rw [quotInf_balancedInf_iff, norm_coverWeight_sq (Nat.zero_lt_of_lt hN), weight_eq_inv_iff hN]
  have hre : (u + 1 / 2).re = u.re + 1 / 2 := by simp
  rw [hre]
  constructor <;> intro h <;> linarith

/-! ## 4. The sphere between the horizons -/

/-- The radius `r = 1/(2x)` of the Euler variable `x = |N^{−s}|` (`RH.GravityLaw.CoverEuler.euler_pole_iff_horizon`). -/
def radius (N : ℕ) (s : ℂ) : ℝ := 1 / (2 * ‖(N : ℂ) ^ (-s)‖)

theorem radius_eq {N : ℕ} (hN : 0 < N) (s : ℂ) : radius N s = (N : ℝ) ^ s.re / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) ^ s.re := Real.rpow_pos_of_pos hN0 _
  rw [radius, norm_cpow_neg hN, Real.rpow_neg hN0.le]
  field_simp

/-- **`r(s)` is the radius `a = √N/2` of the vacuum hole exactly on the critical line.** -/
theorem radius_eq_crit_iff {N : ℕ} (hN : 1 < N) (s : ℂ) : radius N s = √(N : ℝ) / 2 ↔ s.re = 1 / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hN1 : (N : ℝ) ≠ 1 := by exact_mod_cast (show N ≠ 1 by omega)
  rw [radius_eq (Nat.zero_lt_of_lt hN), Real.sqrt_eq_rpow]
  constructor
  · intro h
    have h' : (N : ℝ) ^ s.re = (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
    exact (Real.rpow_right_inj hN0 hN1).1 h'
  · intro h
    rw [h]

/-- **The mirror `s ↦ 1 − s` is the inversion `r ↦ a²/r`**, `a = √N/2`, at the radius of the Euler variable. -/
theorem radius_mirror {N : ℕ} (hN : 0 < N) (s : ℂ) : (√(N : ℝ) / 2) ^ 2 / radius N s = radius N (1 - s) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) ^ s.re := Real.rpow_pos_of_pos hN0 _
  have hre : (1 - s).re = 1 - s.re := by simp
  rw [radius_eq hN, radius_eq hN, div_pow, Real.sq_sqrt hN0.le, hre, Real.rpow_sub hN0, Real.rpow_one]
  field_simp

/-- **The mirror fixes the radius exactly on the critical line.** -/
theorem radius_fixed_iff {N : ℕ} (hN : 1 < N) (s : ℂ) : radius N (1 - s) = radius N s ↔ s.re = 1 / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hN1 : (N : ℝ) ≠ 1 := by exact_mod_cast (show N ≠ 1 by omega)
  have hre : (1 - s).re = 1 - s.re := by simp
  rw [radius_eq (Nat.zero_lt_of_lt hN), radius_eq (Nat.zero_lt_of_lt hN), hre]
  constructor
  · intro h
    have h' : (N : ℝ) ^ (1 - s.re) = (N : ℝ) ^ s.re := by linarith
    have := (Real.rpow_right_inj hN0 hN1).1 h'
    linarith
  · intro h
    rw [h]
    norm_num

/-! ## 5. The legs of `Gr(3, 6)` -/

open RH.JitterbugPhase in
/-- **A star with `q` legs has the edge `(q^{−1/2})⁻¹`**, the inverse of the length `√(1/q)` at which a leg of index `q` is
balanced with `∞` as a leg. -/
theorem star_edge_balance {q : ℕ} (hq : 0 < q) :
    Edge (starC q) (Real.sqrt ((q : ℝ)⁻¹))⁻¹ ∧
      (quotInf hq (Real.sqrt ((q : ℝ)⁻¹) ^ 2)
        (pow_pos (Real.sqrt_pos.2 (inv_pos.2 (by exact_mod_cast hq))) 2)).BalancedInf := by
  refine ⟨?_, (quotInf_balancedInf_iff hq _ _).2 (Real.sq_sqrt (inv_nonneg.2 (Nat.cast_nonneg q)))⟩
  rw [Real.sqrt_inv, inv_inv]
  exact edge_star hq

open RH.JitterbugPhase RH.GrassmannCluster in
/-- **The star seed of `Gr(3, 6)` has the edge `(3^{−1/2})⁻¹ = 2 cos(π/6)`**: the inverse of the balanced length at the leg
`3`. -/
theorem gr36_edge_balance :
    Edge (companion (mutateList [0, 3] (grid 2 2))) (Real.sqrt ((3 : ℝ)⁻¹))⁻¹ ∧
      (Real.sqrt ((3 : ℝ)⁻¹))⁻¹ = 2 * Real.cos (Real.pi / 6) := by
  refine ⟨?_, ?_⟩
  · have h := (star_edge_balance (q := 3) (by norm_num)).1
    push_cast at h
    rw [stars_are.1] at h
    rw [gr36_star]
    exact h
  · rw [Real.sqrt_inv, inv_inv, Real.cos_pi_div_six]
    ring

/-- **The Ramanujan ratio is `2/(ℓ + ℓ⁻¹)` at the balanced length `ℓ = q^{−1/2}`.** -/
theorem ramanujan_edge_balance {q : ℝ} (hq : 0 < q) :
    2 * √q / (q + 1) = 2 / (Real.sqrt q⁻¹ + (Real.sqrt q⁻¹)⁻¹) := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hss : √q ^ 2 = q := Real.sq_sqrt hq.le
  rw [Real.sqrt_inv, inv_inv]
  field_simp
  rw [hss]
  ring

/-! ## 6. One half -/

/-- **One half.** For `N > 1` and every `s`: the leg of index `N` with the form at `∞` scaled by `|N^{−s}|²` is balanced with
`∞` as a leg exactly when `Re s = ½`; exactly then its radius `1/(2|N^{−s}|)` is the radius `a = √N/2` of the vacuum hole of
`N`; the mirror `s ↦ 1 − s` is the inversion `r ↦ a²/r` and fixes the radius exactly then; `a` lies strictly between the two
horizons, and the same inversion sends the inner horizon to the outer; and there `|N^{−s}| = ∏_{p ∣ N} p^{−v_p(N)/2}`, the weight of OpenAI's rank proof. -/
theorem one_half {N : ℕ} (hN : 1 < N) (s : ℂ) :
    ((quotInf (Nat.zero_lt_of_lt hN) (weight N s) (weight_pos (Nat.zero_lt_of_lt hN) s)).BalancedInf ↔ s.re = 1 / 2) ∧
    (radius N s = √(N : ℝ) / 2 ↔ s.re = 1 / 2) ∧
    (√(N : ℝ) / 2) ^ 2 / radius N s = radius N (1 - s) ∧
    (radius N (1 - s) = radius N s ↔ s.re = 1 / 2) ∧
    (RH.KerrComplexTime.rm (((N : ℝ) + 1) / 4) (√(N : ℝ) / 2) < √(N : ℝ) / 2 ∧
      √(N : ℝ) / 2 < RH.KerrComplexTime.rp (((N : ℝ) + 1) / 4) (√(N : ℝ) / 2)) ∧
    (√(N : ℝ) / 2) ^ 2 / RH.KerrComplexTime.rm (((N : ℝ) + 1) / 4) (√(N : ℝ) / 2) =
      RH.KerrComplexTime.rp (((N : ℝ) + 1) / 4) (√(N : ℝ) / 2) ∧
    (s.re = 1 / 2 →
      ‖(N : ℂ) ^ (-s)‖ = ∏ p ∈ N.primeFactors, (p : ℝ) ^ (-(N.factorization p : ℝ) / 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hcr := RH.GravityLaw.CoverClock.critical_radius (p := (N : ℝ)) (by exact_mod_cast hN)
  have hs : 0 < √(N : ℝ) / 2 := div_pos (Real.sqrt_pos.2 hN0) two_pos
  have hrm : RH.KerrComplexTime.rm (((N : ℝ) + 1) / 4) (√(N : ℝ) / 2) ≠ 0 := by
    intro h0
    have h2 := hcr.2.1
    rw [h0, mul_zero] at h2
    exact (pow_pos hs 2).ne' h2
  refine ⟨quot_balanced_iff hN s, radius_eq_crit_iff hN s, radius_mirror (Nat.zero_lt_of_lt hN) s,
    radius_fixed_iff hN s, ⟨hcr.2.2.1, hcr.2.2.2⟩, by rw [hcr.2.1, mul_div_cancel_right₀ _ hrm], fun h => ?_⟩
  rw [norm_cpow_neg (Nat.zero_lt_of_lt hN), h, ← sqrt_inv_eq_prod (Nat.zero_lt_of_lt hN), Real.sqrt_inv,
    Real.sqrt_eq_rpow, Real.rpow_neg hN0.le]

end RH.HalfBalance

#print axioms RH.HalfBalance.weight_eq_inv_iff
#print axioms RH.HalfBalance.quot_balanced_iff
#print axioms RH.HalfBalance.cd_balanced_iff
#print axioms RH.HalfBalance.flags_balanced_iff
#print axioms RH.HalfBalance.norm_coverWeight_sq
#print axioms RH.HalfBalance.cover_balanced_iff
#print axioms RH.HalfBalance.radius_eq_crit_iff
#print axioms RH.HalfBalance.radius_mirror
#print axioms RH.HalfBalance.radius_fixed_iff
#print axioms RH.HalfBalance.star_edge_balance
#print axioms RH.HalfBalance.gr36_edge_balance
#print axioms RH.HalfBalance.ramanujan_edge_balance
#print axioms RH.HalfBalance.one_half
