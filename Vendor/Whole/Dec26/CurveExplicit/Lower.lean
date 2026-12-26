import Vendor.Whole.Dec26.CurveExplicit.Coefficients
import Vendor.Whole.Dec26.CurveExplicit.Growth
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied
import Vendor.Whole.Dec26.NFExplicit.NFExplicitDefs

/-!
# `L(E, s)`: a lower bound on `Re s = 5/2`, its zeros, and `−L′/L` (2026-12-26)

For an elliptic curve `E` over `ℚ` and `F(u) = L(E, u + ½)` (`curveF`, `Growth.lean`):

* **`curveF_lower`**: `‖F(2 + it)‖ ≥ e^{−M}` for every `t`, from the Euler product of Mathlib's local factors
  (`RH.DensityFunctional.hasProd_localFactor_lSeries`, `Vendor/Whole/Dec24/DensityFunctional/EulerLSeries.lean`): the local factor
  is `(1 − X_p)⁻¹`, `X_p = t_p p^{−s} − d_p p^{−2s}`, nonzero (`HW.den_ne`), with `‖X_p‖ ≤ 3 p^{−3/2}` at `Re s = 5/2` by Hasse
  (`norm_root_le`, `Coefficients.lean`: `|t_p| ≤ 2√p`, `|d_p| ≤ p`), and `‖(1 − X)⁻¹‖ ≥ (1 + ‖X‖)⁻¹ ≥ e^{−‖X‖}`.
* **The zeros**: **`curveF_zero_re`**: every zero of `F` with `Re ρ > −½` has `Re ρ = ½`. This is the tree's Riemann hypothesis for
  `L(E, s)`, `RH.DensityFunctional.curveL_zero_re_eq_one` (`Vendor/Whole/Dec24/DensityFunctional/WeakBSDApplied.lean`, from
  OpenAI's `EllipticRank.arithmetic`). The bound `−½` is sharp: `F(−½) = L(E, 0) = 0`, the trivial zero. `curveF_zero_ne`:
  `F(0) = L(E, ½) ≠ 0`, `curveF_one_ne`: `F(1) = L(E, 3/2) ≠ 0`, both from the same theorem (`Re s ≠ 1`). The central zero
  `u = ½` (`s = 1`, of order the rank) is a zero on the line.
* **`logDeriv_curveL`**: `L′/L(E, s) = −Σ Λ_E(n) n^{−s}` on `Re s > 3/2` (`deriv_LSeries_curve`, `Coefficients.lean`, with
  `RH.DensityFunctional.curveL_eq_lSeries`); **`logDeriv_curveF`**: `F′/F(u) = −Σ c(n) n^{−u}` on `Re u > 1`, `c(n) = Λ_E(n)/√n`.

**Triviality check.** The lower bound is uniform in `t`, not the nonvanishing of `L`. The zeros clause has no hypothesis: it is the
proved Riemann hypothesis for `L(E, s)`, used here only through `curveL_zero_re_eq_one`; it is not vacuous, since `L(E, s)` has zeros
on `Re s = 1` (the zero density of `InputZeros.lean` counts them).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveExplicit

open Complex Filter Topology
open OAI.NumberTheory.RankCircuits.XL.Classic OAI.NumberTheory.Transcendence.Modularity

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-! ## 1. The local factor and its size -/

/-- Mathlib's local factor of `E` at `q`: `(1 − t_q q^{−s} + d_q q^{−2s})⁻¹`. -/
theorem localFactor_eq (q : Nat.Primes) (s : ℂ) :
    OAI.NumberTheory.RankCircuits.HW.localFactor E s q =
      (1 - ((pairN E q).1 : ℂ) * ((q : ℕ) : ℂ) ^ (-s) + ((pairN E q).2 : ℂ) * (((q : ℕ) : ℂ) ^ (-s)) ^ 2)⁻¹ := by
  obtain ⟨A, -, hA⟩ := OAI.NumberTheory.RankCircuits.XL.Reef.Pier.exists_atlas E
  have hpq : pairN E q = (A.trace q, A.det q) := by
    rw [pairN_prime E q.2]; exact pair_eq_atlas E A hA q
  rw [hpq]
  unfold OAI.NumberTheory.RankCircuits.HW.localFactor
  simp_rw [hA]
  rw [Atlas.poly]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one, Int.coe_castRingHom]

/-- `|t_q| ≤ 2q` and `|d_q| ≤ q`, from `|α_q|, |β_q| ≤ √q`. -/
theorem norm_pair_le {q : ℕ} (hq : q.Prime) :
    ‖((pairN E q).1 : ℂ)‖ ≤ 2 * q ∧ ‖((pairN E q).2 : ℂ)‖ ≤ q := by
  obtain ⟨α, β, hs, hm⟩ := RH.CurveZeta.exists_roots (pairN E q).1 (pairN E q).2
  have ha := norm_root_le E hq hs hm
  have hb := norm_root_le E hq (α := β) (β := α) (by rw [add_comm]; exact hs) (by rw [mul_comm]; exact hm)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hsq : √(q : ℝ) ≤ q := Real.sqrt_le_left (by linarith) |>.mpr (by nlinarith)
  have hss : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt (by linarith)
  constructor
  · rw [← hs]
    calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
      _ ≤ √(q : ℝ) + √(q : ℝ) := add_le_add ha hb
      _ ≤ 2 * q := by linarith
  · rw [← hm, norm_mul, ← hss]
    exact mul_le_mul ha hb (norm_nonneg _) (Real.sqrt_nonneg _)

/-! ## 2. The lower bound on `Re s = 5/2` -/

/-- **`‖F(2 + it)‖ ≥ e^{−M}` for every `t`**, from the Euler product. -/
theorem curveF_lower : ∃ M : ℝ, ∀ t : ℝ, Real.exp (-M) ≤ ‖curveF E (2 + t * I)‖ := by
  set g : Nat.Primes → ℝ := fun p => 3 * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p => by simp only [hg]; positivity
  have hgs : Summable g :=
    ((Real.summable_nat_rpow.2 (by norm_num : (-(3 / 2) : ℝ) < -1)).comp_injective Subtype.val_injective).mul_left 3
  refine ⟨∑' p, g p, fun t => ?_⟩
  set s : ℂ := 2 + t * I + 1 / 2 with hs
  have hsre : s.re = 5 / 2 := by simp [hs]; norm_num
  have hs32 : 3 / 2 < s.re := by rw [hsre]; norm_num
  set X : Nat.Primes → ℂ := fun p => ((pairN E p).1 : ℂ) * ((p : ℕ) : ℂ) ^ (-s) -
    ((pairN E p).2 : ℂ) * (((p : ℕ) : ℂ) ^ (-s)) ^ 2 with hX
  have hfX : ∀ p, OAI.NumberTheory.RankCircuits.HW.localFactor E s p = (1 - X p)⁻¹ := fun p => by
    rw [localFactor_eq]; simp only [hX]; congr 1; ring
  have hX1 : ∀ p : Nat.Primes, 1 - X p ≠ 0 := fun p => by
    have := (OAI.NumberTheory.RankCircuits.HW.localFactor_reg E p (by rw [hsre]; norm_num : (1 : ℝ) ≤ s.re)).2
    rw [hfX] at this
    exact fun h => this (by rw [h, inv_zero])
  have hρ : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := fun p => by
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re, hsre]
  have hXle : ∀ p : Nat.Primes, ‖X p‖ ≤ g p := by
    intro p
    obtain ⟨ht, hd⟩ := norm_pair_le E p.2
    have hp1 : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
    set ρ := ((p : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) with hρdef
    have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by linarith) _
    have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
    have hpρ : ((p : ℕ) : ℝ) * ρ = ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hρdef, ← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
    calc ‖X p‖ ≤ ‖((pairN E p).1 : ℂ) * ((p : ℕ) : ℂ) ^ (-s)‖ + ‖((pairN E p).2 : ℂ) * (((p : ℕ) : ℂ) ^ (-s)) ^ 2‖ :=
          norm_sub_le _ _
      _ = ‖((pairN E p).1 : ℂ)‖ * ρ + ‖((pairN E p).2 : ℂ)‖ * ρ ^ 2 := by rw [norm_mul, norm_mul, norm_pow, hρ]
      _ ≤ (2 * (p : ℕ)) * ρ + ((p : ℕ) : ℝ) * ρ :=
          add_le_add (mul_le_mul_of_nonneg_right ht hρ0)
            (mul_le_mul hd (by nlinarith) (by positivity) (by positivity))
      _ = 3 * (((p : ℕ) : ℝ) * ρ) := by ring
      _ = g p := by rw [hpρ]
  have hfin : ∀ F : Finset Nat.Primes, Real.exp (-∑' p, g p) ≤
      ∏ p ∈ F, ‖OAI.NumberTheory.RankCircuits.HW.localFactor E s p‖ := by
    intro F
    have hloc : ∀ p ∈ F, Real.exp (-g p) ≤ ‖OAI.NumberTheory.RankCircuits.HW.localFactor E s p‖ := by
      intro p _
      rw [hfX, norm_inv]
      have hpos : 0 < ‖1 - X p‖ := norm_pos_iff.2 (hX1 p)
      have h1 : ‖1 - X p‖ ≤ 1 + g p := by
        have := norm_sub_le (1 : ℂ) (X p); rw [norm_one] at this; linarith [hXle p]
      have h2 : 1 + g p ≤ Real.exp (g p) := by linarith [Real.add_one_le_exp (g p)]
      rw [Real.exp_neg]
      exact inv_anti₀ hpos (h1.trans h2)
    calc Real.exp (-∑' p, g p) ≤ Real.exp (-∑ p ∈ F, g p) :=
          Real.exp_le_exp.2 (neg_le_neg (hgs.sum_le_tsum F fun p _ => hg0 p))
      _ = ∏ p ∈ F, Real.exp (-g p) := by rw [← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ p ∈ F, ‖OAI.NumberTheory.RankCircuits.HW.localFactor E s p‖ :=
          Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) hloc
  have hprod := RH.DensityFunctional.hasProd_localFactor_lSeries E hs32
  have hF : curveF E (2 + t * I) = E.LSeries s := by
    rw [curveF, RH.DensityFunctional.curveL_eq_lSeries E hs32]
  rw [hF]
  exact ge_of_tendsto hprod.norm (Eventually.of_forall hfin)

/-! ## 3. The zeros -/

/-- **Every zero of `F` with `Re ρ > −½` is on `Re ρ = ½`** (the Riemann hypothesis for `L(E, s)`). -/
theorem curveF_zero_re {ρ : ℂ} (hρ : -1 / 2 < ρ.re) (h0 : curveF E ρ = 0) : ρ.re = 1 / 2 := by
  have h := RH.DensityFunctional.curveL_zero_re_eq_one E (s := ρ + 1 / 2) (by simp; linarith) h0
  simp at h
  linarith

/-- `L(E, s) ≠ 0` for `0 < Re s ≠ 1`. -/
theorem curveL_ne_zero_of {s : ℂ} (hs : 0 < s.re) (h1 : s.re ≠ 1) : RH.DensityFunctional.curveL E s ≠ 0 :=
  fun h => h1 (RH.DensityFunctional.curveL_zero_re_eq_one E hs h)

/-- **`F(0) = L(E, ½) ≠ 0`.** -/
theorem curveF_zero_ne : curveF E 0 ≠ 0 := by
  rw [curveF, zero_add]
  exact curveL_ne_zero_of E (by norm_num) (by norm_num)

/-- **`F(1) = L(E, 3/2) ≠ 0`.** -/
theorem curveF_one_ne : curveF E 1 ≠ 0 := by
  rw [curveF]
  exact curveL_ne_zero_of E (by norm_num) (by norm_num)

/-- `F` is entire with `F(1) ≠ 0`. -/
theorem entireOne_curveF : RH.NFExplicit.EntireOne (curveF E) := ⟨differentiable_curveF E, curveF_one_ne E⟩

/-! ## 4. `−L′/L` -/

/-- **`L′/L(E, s) = −Σ Λ_E(n) n^{−s}` on `Re s > 3/2`.** -/
theorem logDeriv_curveL {s : ℂ} (hs : 3 / 2 < s.re) :
    logDeriv (RH.DensityFunctional.curveL E) s = -LSeries (curveVM E) s := by
  have hev : RH.DensityFunctional.curveL E =ᶠ[𝓝 s] LSeries (curveA E) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact RH.DensityFunctional.curveL_eq_lSeries E hz
  have hne : LSeries (curveA E) s ≠ 0 := by
    rw [← hev.self_of_nhds]
    exact curveL_ne_zero_of E (by linarith) (by linarith)
  rw [logDeriv_apply, hev.deriv_eq, deriv_LSeries_curve E hs, hev.self_of_nhds]
  field_simp

/-- **`F′/F(u) = −Σ c(n) n^{−u}` on `Re u > 1`**, `c(n) = Λ_E(n)/√n`. -/
theorem logDeriv_curveF {u : ℂ} (hu : 1 < u.re) : logDeriv (curveF E) u = -LSeries (curveC E) u := by
  have h : logDeriv (curveF E) u = logDeriv (RH.DensityFunctional.curveL E) (u + 1 / 2) := by
    rw [logDeriv_apply, logDeriv_apply]
    congr 1
    exact deriv_comp_add_const (RH.DensityFunctional.curveL E) (1 / 2) u
  rw [h, logDeriv_curveL E (by simp; linarith), LSeries_curveC]

end RH.CurveExplicit

end

#print axioms RH.CurveExplicit.localFactor_eq
#print axioms RH.CurveExplicit.curveF_lower
#print axioms RH.CurveExplicit.curveF_zero_re
#print axioms RH.CurveExplicit.curveF_zero_ne
#print axioms RH.CurveExplicit.entireOne_curveF
#print axioms RH.CurveExplicit.logDeriv_curveL
#print axioms RH.CurveExplicit.logDeriv_curveF
