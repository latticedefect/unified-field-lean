import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.WeilForm
import Vendor.Nov08.Lvl3ArchKernel

/-!
# The arch kernel's single crossing — τ₀'s lemma package

Campaign #64 (feeds #60, the payment inequality): the archimedean kernel
`k(τ) = Re ψ(¼ + iτ/2) − log π` crosses zero EXACTLY ONCE on `(0, ∞)` — at
`τ₀ = 6.289835988836902` (receipt 159, bisection at dps 30). The near band
`(0, τ₀]`, where `k < 0`, is what the pole pays; the far band `(τ₀, ∞)` is
where the kernel is nonnegative. The mechanism (sweep 3, 2026-07-03, hand
derivation BEFORE this module): `ψ′(z) = Σ_{n≥0} (z+n)⁻²` has strictly
negative imaginary part on the vertical line `Re z = ¼`, `Im z > 0`, so
`Re ψ(¼ + iτ/2)` is strictly increasing in `τ` — one crossing, no more.

τ₀'s asymptotic home (audit of receipt 159, 2026-07-03): since
`ψ(z) = log z − 1/(2z) + O(z⁻²)`, the kernel is `k(τ) = log(τ/2π) + O(τ⁻²)`
— the smooth zero-density logarithm — so the crossing sits asymptotically AT
`2π`; the measured gap `τ₀ − 2π = 0.0066` is the size of the `−1/(2z)`
digamma correction (two-term estimate: `k(2π) ≈ −0.009`, crossing just
above). The near band is "below one turn".

## Physical reading (the disguise map)

The pole pays precisely the band where the smooth zero-density log runs
negative — the region the explicit formula cannot fill with zeros. The
payment inequality (`archNearBandBound`, #60) is the statement that the
mirror's square covers that deficit; receipt 159 measures its ratio
`ρ_near < 1` at every window and level, monotone in `x` — the
FG-inequality shape (monotone ratio, boundary constant), which is the d8
recipe this band geometry feeds.

## Statements vs proofs

Statements in this file are ledger-fixed (proof.md campaign board #59–#67);
proofs may be filled by grinders under the keep-the-sorry rule (statements
untouchable; a grinder that believes a statement is wrong STOPS and
reports). This module is imported by the umbrella; sorry-free as of 2026-07-05 (weierstrassFactor_sub_one_bound filled).

Audit (rebuild rule): stands on Mathlib's
`Mathlib.Analysis.SpecialFunctions.Gamma.Digamma` (`Complex.digamma`) and
`Mathlib.Analysis.SpecialFunctions.Gamma.Basic` (`differentiableAt_Gamma`);
the sibling in-tree derivation is `RiemannHypothesis/ArchWeld.lean`
(`logDeriv_Gammaℝ`, `archKernel_eq_two_re_logDeriv_Gammaℝ`). The vendored
packing corpus contains NO digamma/Mellin content (shown: package-wide
grep, Poisson deep-dive 2026-07-02 — Mellin, Hecke, Petersson, von
Mangoldt all absent); this layer is built on Mathlib alone.
-/

namespace RiemannHypothesis.ArchKernel

open Complex

/-! ### The keystone's build, DRAFTED (2026-07-04; the 8-step plan from
PROOF_SKETCH — the Γ-place instance of `logDeriv_tprod_eq_tsum`'s engine,
template `eta_logDeriv`). Sorry-stubbed skeleton: one wall, finer sockets;
fill in order. The 2026-07-03 absence verdict above is superseded for the
ROUTE (the engine is public in this Mathlib: `logDeriv_tprod_eq_tsum`,
`Analysis/Calculus/LogDerivUniformlyOn`); the identity itself remains the
open fill. -/

/-- Step 1b: quadratic closeness to `1` on balls —
`(1+u)e^{−u} − 1 = O(u²)` with `u = w/(n+1)`. -/
lemma weierstrassFactor_sub_one_bound (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (w : ℂ), ‖w‖ ≤ R →
      ‖weierstrassFactor n w - 1‖ ≤ C / ((n : ℝ) + 1) ^ 2 := by
  set M : ℝ := (1 + R) * Real.exp R + 1 with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ (1 + R) * Real.exp R := by positivity
    simp only [hM]; linarith
  refine ⟨R ^ 2 * (3 + M), by positivity, ?_⟩
  intro n w hw
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℂ := w / ((n : ℂ) + 1) with hu
  have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hnu : ‖u‖ = ‖w‖ / ((n : ℝ) + 1) := by
    rw [hu, hnc, norm_div, Complex.norm_real, Real.norm_of_nonneg hn1.le]
  have hthis : -w / ((n : ℂ) + 1) = -u := by rw [neg_div, ← hu]
  -- key algebra factorization
  have hfac : weierstrassFactor n w - 1
      = (Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1) := by
    rw [weierstrassFactor, hthis, ← hu]; ring
  by_cases hu1 : ‖u‖ ≤ 1
  · -- quadratic branch
    have h1 : ‖Complex.exp (-u) - 1 - (-u)‖ ≤ ‖(-u)‖ ^ 2 :=
      Complex.norm_exp_sub_one_sub_id_le (by simpa using hu1)
    have h2 : ‖Complex.exp (-u) - 1‖ ≤ 2 * ‖(-u)‖ :=
      Complex.norm_exp_sub_one_le (by simpa using hu1)
    have hb : ‖weierstrassFactor n w - 1‖ ≤ 3 * ‖u‖ ^ 2 := by
      rw [hfac]
      calc ‖(Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1)‖
          ≤ ‖Complex.exp (-u) - 1 - (-u)‖ + ‖u‖ * ‖Complex.exp (-u) - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖u‖ ^ 2 + ‖u‖ * (2 * ‖u‖) := by
            gcongr
            · simpa using h1
            · simpa using h2
        _ = 3 * ‖u‖ ^ 2 := by ring
    have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg w, hw, hR.le]
    have hue : ‖u‖ ^ 2 * ((n : ℝ) + 1) ^ 2 = ‖w‖ ^ 2 := by
      rw [hnu, div_pow, div_mul_cancel₀]
      positivity
    have hstep : 3 * ‖u‖ ^ 2 ≤ (R ^ 2 * (3 + M)) / ((n : ℝ) + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
      nlinarith [hue, hw2, mul_nonneg (sq_nonneg R) hM0]
    exact le_trans hb hstep
  · -- coarse branch: ‖u‖ > 1 means ‖w‖ > n+1, so n+1 < R
    push_neg at hu1
    have huR : ‖u‖ ≤ R := by
      rw [hnu]
      calc ‖w‖ / ((n : ℝ) + 1) ≤ ‖w‖ :=
            div_le_self (norm_nonneg w) (le_add_of_nonneg_left (Nat.cast_nonneg n))
        _ ≤ R := hw
    have hwf : weierstrassFactor n w = (1 + u) * Complex.exp (-u) := by
      rw [weierstrassFactor, hu, neg_div]
    have hnorm : ‖weierstrassFactor n w‖ ≤ (1 + R) * Real.exp R := by
      rw [hwf, norm_mul]
      have hA : ‖1 + u‖ ≤ 1 + R := by
        calc ‖1 + u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_add_le _ _
          _ = 1 + ‖u‖ := by rw [norm_one]
          _ ≤ 1 + R := by linarith [huR]
      have hB : ‖Complex.exp (-u)‖ ≤ Real.exp R := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (-u).re = -u.re := by simp
        rw [hre]
        calc -u.re ≤ |u.re| := neg_le_abs _
          _ ≤ ‖u‖ := Complex.abs_re_le_norm u
          _ ≤ R := huR
      exact mul_le_mul hA hB (norm_nonneg _) (by positivity)
    have hcoarse : ‖weierstrassFactor n w - 1‖ ≤ M := by
      calc ‖weierstrassFactor n w - 1‖ ≤ ‖weierstrassFactor n w‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ = ‖weierstrassFactor n w‖ + 1 := by rw [norm_one]
        _ ≤ (1 + R) * Real.exp R + 1 := by linarith [hnorm]
        _ = M := by rw [hM]
    have hn1R : (n : ℝ) + 1 < R := by
      rw [hnu] at hu1
      have := (one_lt_div hn1).mp hu1
      linarith [hw]
    have hnsq : ((n : ℝ) + 1) ^ 2 ≤ R ^ 2 := by
      nlinarith [hn1R, hn1, hR.le]
    have hfinal : M ≤ (R ^ 2 * (3 + M)) / ((n : ℝ) + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
      nlinarith [mul_le_mul_of_nonneg_left hnsq hM0, sq_nonneg R]
    exact le_trans hcoarse hfinal

/-- **At most one root** (τ₀'s uniqueness): strict monotonicity leaves the
crossing no second chance. -/
theorem archKernel_root_unique {τ₁ τ₂ : ℝ} (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂)
    (r₁ : archKernel τ₁ = 0) (r₂ : archKernel τ₂ = 0) : τ₁ = τ₂ :=
  archKernel_strictMonoOn.injOn h₁ h₂ (r₁.trans r₂.symm)

/-- The kernel starts negative:
`k(0) = ψ(¼) − log π = −γ − 3·log 2 − π/2 − log π ≈ −5.372` (receipt 159's
`k_at_0`). Route (classical, availability to inventory): the recurrence
`ψ(x+1) = ψ(x) + 1/x` plus real-digamma monotonicity anchors
`ψ(¼) = ψ(5/4) − 4 < ψ(2) − 4 < −3 < log π`. -/
theorem archKernel_neg_at_zero : archKernel 0 < 0 := by
  -- Bridge: at a positive real `x`, the real derivative of `log ∘ Real.Gamma`
  -- is the real part of `Complex.digamma x` (real_of_complex + logDeriv unfolding).
  have hbridge : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => Real.log (Real.Gamma t)) ((Complex.digamma (x : ℂ)).re) x := by
    intro x hx
    have hxne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h => by
      rw [h] at hx; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hxCne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m h => by
      apply hxne m
      have := congrArg Complex.re h
      simpa using this
    have hGRx : DifferentiableAt ℝ Real.Gamma x := Real.differentiableAt_Gamma hxne
    have hGCx : DifferentiableAt ℂ Complex.Gamma (x : ℂ) := Complex.differentiableAt_Gamma _ hxCne
    have hHDC : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) := hGCx.hasDerivAt
    have hHDR' : HasDerivAt (fun t : ℝ => (Complex.Gamma (t : ℂ)).re)
        (deriv Complex.Gamma (x : ℂ)).re x := hHDC.real_of_complex
    have hcongr : (fun t : ℝ => (Complex.Gamma (t : ℂ)).re) = Real.Gamma := by
      funext t; rw [Complex.Gamma_ofReal]; simp
    rw [hcongr] at hHDR'
    have hderiv_eq : deriv Real.Gamma x = (deriv Complex.Gamma (x : ℂ)).re :=
      hGRx.hasDerivAt.unique hHDR'
    have hGRxne : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
    have hlog : HasDerivAt (fun t => Real.log (Real.Gamma t))
        (deriv Real.Gamma x / Real.Gamma x) x := hGRx.hasDerivAt.log hGRxne
    convert hlog using 1
    rw [hderiv_eq]
    have hdig : Complex.digamma (x : ℂ) = deriv Complex.Gamma (x : ℂ) / Complex.Gamma (x : ℂ) :=
      Complex.digamma_def ▸ rfl
    rw [hdig, Complex.Gamma_ofReal, Complex.div_ofReal_re]
  have h14 : HasDerivAt (fun t : ℝ => Real.log (Real.Gamma t))
      ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re) (1 / 4 : ℝ) := hbridge (1 / 4) (by norm_num)
  have h12 : HasDerivAt (fun t : ℝ => Real.log (Real.Gamma t))
      ((Complex.digamma ((1 / 2 : ℝ) : ℂ)).re) (1 / 2 : ℝ) := hbridge (1 / 2) (by norm_num)
  -- Bohr–Mollerup convexity of `log ∘ Real.Gamma` gives monotonicity of its
  -- derivative: `ψ(¼) ≤ ψ(½)` via the secant-slope sandwich.
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ Real.Gamma) := Real.convexOn_log_Gamma
  have hmem14 : (1 / 4 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hmem12 : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hlt : (1 / 4 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hle : (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re ≤ (Complex.digamma ((1 / 2 : ℝ) : ℂ)).re := by
    have hs1 := hconv.le_slope_of_hasDerivAt hmem14 hmem12 hlt h14
    have hs2 := hconv.slope_le_of_hasDerivAt hmem14 hmem12 hlt h12
    exact hs1.trans hs2
  -- The exact value at ½ (`digamma_one_half`) already sits far below `log π`.
  have hval :
      (Complex.digamma ((1 / 2 : ℝ) : ℂ)).re = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
    have heq2 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [heq2, Complex.digamma_one_half]
    simp [Complex.log_re]
  have hkey : (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re ≤ -2 * Real.log 2 - Real.eulerMascheroniConstant :=
    hval ▸ hle
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγpos : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hlogπpos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have harg_eq : (1 / 4 + ((0 : ℝ) : ℂ) / 2 * Complex.I) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
  show (Complex.digamma (1 / 4 + ((0 : ℝ) : ℂ) / 2 * Complex.I)).re - Real.log Real.pi < 0
  rw [harg_eq]
  linarith

/-- The archimedean line `τ ↦ ¼ + iτ/2` — helper abbreviation for the
far-band limit `archKernel_tendsto_atTop`. -/
private noncomputable def zof (τ : ℝ) : ℂ := 1 / 4 + (τ : ℂ) / 2 * Complex.I

/-- The digamma tail terms `(n+1)⁻¹ − (z+n)⁻¹ = (z−1)/((n+1)(z+n))` are `O(n⁻²)`
hence summable, on the vertical line `Re z = ¼`. -/
private theorem tail_summable (z : ℂ) (hzre : z.re = 1 / 4) :
    Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) := by
  have hbase : Summable (fun n : ℕ => ‖z - 1‖ * (4 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2
    simpa [div_eq_mul_inv] using h2.mul_left (4 : ℝ)
  apply Summable.of_norm_bounded hbase
  intro n
  have hzn : z.re + (n : ℝ) ≤ ‖z + (n : ℂ)‖ := by
    have := Complex.re_le_norm (z + (n : ℂ))
    simp only [Complex.add_re, Complex.natCast_re] at this; linarith
  rw [hzre] at hzn
  have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hne1 : ((n : ℂ) + 1) ≠ 0 := by
    intro h; have : ((n : ℂ) + 1).re = 0 := by rw [h]; simp
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at this
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
  have hne2 : z + (n : ℂ) ≠ 0 := by
    intro h; have : (z + (n : ℂ)).re = 0 := by rw [h]; simp
    simp only [Complex.add_re, Complex.natCast_re, hzre] at this
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
  have hid : ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹ = (z - 1) / (((n : ℂ) + 1) * (z + n)) := by
    field_simp; ring
  rw [hid, norm_div, norm_mul]
  have hden1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hlow : ((n : ℝ) + 1) / 4 ≤ ‖z + (n : ℂ)‖ := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
  rw [hden1]
  calc ‖z - 1‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ)‖)
      ≤ ‖z - 1‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 4)) := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = ‖z - 1‖ * (4 / ((n : ℝ) + 1) ^ 2) := by field_simp

open Filter in
/-- The kernel ends positive: `k(τ) → ∞` (`Re ψ(¼ + iτ/2) ~ log(τ/2)`). -/
theorem archKernel_tendsto_atTop :
    Filter.Tendsto archKernel Filter.atTop Filter.atTop := by
  -- `Re((¼+iτ/2 + n)⁻¹) → 0` as `τ → ∞` (fixed `n`): numerator constant, `|·|²` grows.
  have hreterm : ∀ n : ℕ, Tendsto (fun τ : ℝ => ((zof τ + (n : ℂ))⁻¹).re) atTop (nhds 0) := by
    intro n
    have heq : ∀ τ : ℝ, ((zof τ + (n : ℂ))⁻¹).re
        = (1 / 4 + (n : ℝ)) / ((1 / 4 + (n : ℝ)) ^ 2 + (τ / 2) ^ 2) := by
      intro τ
      rw [Complex.inv_re, Complex.normSq_apply]
      have hre : (zof τ + (n : ℂ)).re = 1 / 4 + (n : ℝ) := by simp [zof]
      have him : (zof τ + (n : ℂ)).im = τ / 2 := by simp [zof]
      rw [hre, him]; ring
    simp_rw [heq]
    have hdenom : Tendsto (fun τ : ℝ => (1 / 4 + (n : ℝ)) ^ 2 + (τ / 2) ^ 2) atTop atTop := by
      apply tendsto_atTop_add_const_left
      have h1 : Tendsto (fun τ : ℝ => τ / 2) atTop atTop := by
        apply tendsto_atTop_atTop.2; intro b; exact ⟨2 * b, fun x hx => by linarith⟩
      exact (tendsto_pow_atTop (two_ne_zero)).comp h1
    have hlim := (hdenom.inv_tendsto_atTop).const_mul (1 / 4 + (n : ℝ))
    simp only [mul_zero] at hlim
    exact hlim.congr (fun τ => by simp only [Pi.inv_apply, div_eq_mul_inv])
  have hinvre : ∀ n : ℕ, (((n : ℂ) + 1)⁻¹).re = 1 / ((n : ℝ) + 1) := fun n => by
    rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  -- the τ-independent convergent part `c n = 1/(n+1) − 1/(¼+n)` (`O(n⁻²)`)
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) - 1 / (1 / 4 + n) with hc
  have hc_sum : Summable c := by
    have hbase : Summable (fun n : ℕ => (3 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2
      simpa [div_eq_mul_inv] using h2.mul_left (3 : ℝ)
    apply Summable.of_norm_bounded hbase
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hid : c n = (-3 / 4) / (((n : ℝ) + 1) * (1 / 4 + n)) := by rw [hc]; field_simp; ring
    rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * (1 / 4 + n)),
      show |(-3 / 4 : ℝ)| = 3 / 4 by rw [abs_of_neg (by norm_num)]; norm_num,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hn, sq_nonneg ((n : ℝ) + 1)]
  set C : ℝ := ∑' n, c n with hC
  have hReeq : ∀ (τ : ℝ) (n : ℕ),
      ((zof τ + (n : ℂ))⁻¹).re = (1 / 4 + (n : ℝ)) / ((1 / 4 + (n : ℝ)) ^ 2 + (τ / 2) ^ 2) := by
    intro τ n
    rw [Complex.inv_re, Complex.normSq_apply]
    have hre : (zof τ + (n : ℂ)).re = 1 / 4 + (n : ℝ) := by simp [zof]
    have him : (zof τ + (n : ℂ)).im = τ / 2 := by simp [zof]
    rw [hre, him]; ring
  -- each far-band term `d n = 1/(¼+n) − Re((z+n)⁻¹) ≥ 0`
  have hd_nonneg : ∀ (τ : ℝ) (n : ℕ), 0 ≤ 1 / (1 / 4 + (n : ℝ)) - ((zof τ + (n : ℂ))⁻¹).re := by
    intro τ n
    rw [hReeq τ n, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (τ / 2), (by positivity : (0 : ℝ) < 1 / 4 + (n : ℝ))]
  -- `k(τ) = −γ − log π + Σ (1/(n+1) − Re((z+n)⁻¹))` from Euler's digamma series
  have hstageA : ∀ τ, archKernel τ = -Real.eulerMascheroniConstant - Real.log Real.pi
      + ∑' n : ℕ, (1 / ((n : ℝ) + 1) - ((zof τ + (n : ℂ))⁻¹).re) := by
    intro τ
    have hre : (zof τ).re = 1 / 4 := by simp [zof]
    have hzre : 0 < (zof τ).re := by rw [hre]; norm_num
    have harch : archKernel τ = (Complex.digamma (zof τ)).re - Real.log Real.pi := rfl
    rw [harch, digamma_eq_neg_gamma_add_tail_series hzre, Complex.add_re,
      Complex.re_tsum (tail_summable (zof τ) hre),
      show (-(Real.eulerMascheroniConstant : ℂ)).re = -Real.eulerMascheroniConstant by simp]
    rw [tsum_congr (fun n => by rw [Complex.sub_re, hinvre n] :
      ∀ n : ℕ, (((n : ℂ) + 1)⁻¹ - (zof τ + n)⁻¹).re = 1 / ((n : ℝ) + 1) - ((zof τ + n)⁻¹).re)]
    ring
  have hb_sum : ∀ τ, Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) - ((zof τ + (n : ℂ))⁻¹).re) := by
    intro τ
    have hre : (zof τ).re = 1 / 4 := by simp [zof]
    refine ((Complex.hasSum_re (tail_summable (zof τ) hre).hasSum).summable).congr (fun n => ?_)
    rw [Complex.sub_re, hinvre n]
  have hd_sum : ∀ τ, Summable (fun n : ℕ => 1 / (1 / 4 + (n : ℝ)) - ((zof τ + (n : ℂ))⁻¹).re) := by
    intro τ
    refine ((hb_sum τ).sub hc_sum).congr (fun n => ?_)
    rw [hc]; ring
  -- split the tail into the constant `C` plus the nonnegative far-band tail
  have hsplit : ∀ τ, (∑' n : ℕ, (1 / ((n : ℝ) + 1) - ((zof τ + (n : ℂ))⁻¹).re))
      = C + ∑' n : ℕ, (1 / (1 / 4 + (n : ℝ)) - ((zof τ + (n : ℂ))⁻¹).re) := by
    intro τ
    rw [tsum_congr (fun n => by rw [hc]; ring :
        ∀ n : ℕ, (1 / ((n : ℝ) + 1) - ((zof τ + n)⁻¹).re)
          = c n + (1 / (1 / 4 + (n : ℝ)) - ((zof τ + n)⁻¹).re)),
      hc_sum.tsum_add (hd_sum τ), ← hC]
  set K : ℝ := -Real.eulerMascheroniConstant - Real.log Real.pi + C with hK
  -- `k(τ) ≥ K + (finite far-band head)`, since the tail is nonnegative
  have hbd : ∀ (τ : ℝ) (N : ℕ), K + ∑ n ∈ Finset.range N,
      (1 / (1 / 4 + (n : ℝ)) - ((zof τ + (n : ℂ))⁻¹).re) ≤ archKernel τ := by
    intro τ N
    rw [hstageA τ, hsplit τ,
      show -Real.eulerMascheroniConstant - Real.log Real.pi
        + (C + ∑' n : ℕ, (1 / (1 / 4 + (n : ℝ)) - ((zof τ + (n : ℂ))⁻¹).re))
        = K + ∑' n : ℕ, (1 / (1 / 4 + (n : ℝ)) - ((zof τ + (n : ℂ))⁻¹).re) by rw [hK]; ring]
    have := (hd_sum τ).sum_le_tsum (Finset.range N) (fun i _ => hd_nonneg τ i)
    linarith
  -- the finite far-band head converges to `Σ_{n<N} 1/(¼+n)` as `τ → ∞`
  have hfin : ∀ N : ℕ, Tendsto (fun τ => ∑ n ∈ Finset.range N,
      (1 / (1 / 4 + (n : ℝ)) - ((zof τ + (n : ℂ))⁻¹).re)) atTop
      (nhds (∑ n ∈ Finset.range N, 1 / (1 / 4 + (n : ℝ)))) := by
    intro N
    rw [show (∑ n ∈ Finset.range N, 1 / (1 / 4 + (n : ℝ)))
        = ∑ n ∈ Finset.range N, (1 / (1 / 4 + (n : ℝ)) - 0) by simp]
    exact tendsto_finset_sum _ (fun n _ => tendsto_const_nhds.sub (hreterm n))
  -- `Σ_{n<N} 1/(¼+n)` is unbounded in `N` (dominates the harmonic series)
  have hLN : ∀ M : ℝ, ∃ N : ℕ, M < ∑ n ∈ Finset.range N, 1 / (1 / 4 + (n : ℝ)) := by
    intro M
    obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop M).exists
    refine ⟨N, lt_of_lt_of_le hN (Finset.sum_le_sum (fun n _ => ?_))⟩
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [tendsto_atTop]
  intro M
  obtain ⟨N, hN⟩ := hLN (M - K + 1)
  filter_upwards [(hfin N).eventually (eventually_gt_nhds hN)] with τ hτ
  linarith [hbd τ N, hτ]

/-- **τ₀ exists and is unique**: exactly one crossing of the arch kernel on
`(0, ∞)` — the seam of the near/far split (receipt 159: `τ₀ = 6.2898…`,
asymptotically `2π`). Composes the sign anchors, continuity (IVT), and
strict monotonicity. -/
theorem existsUnique_archKernel_root :
    ∃! τ : ℝ, 0 < τ ∧ archKernel τ = 0 := by
  -- a point where the kernel is positive (from the far-band limit)
  obtain ⟨T, hTpos_k, hTpos⟩ : ∃ T : ℝ, 0 < archKernel T ∧ 0 < T := by
    have h := (archKernel_tendsto_atTop.eventually_gt_atTop 0).and
      (Filter.eventually_gt_atTop (0 : ℝ))
    exact h.exists
  -- intermediate value on `[0, T]`: `k(0) < 0 < k(T)` yields a root
  have hmem : (0 : ℝ) ∈ Set.Icc (archKernel 0) (archKernel T) :=
    ⟨le_of_lt archKernel_neg_at_zero, le_of_lt hTpos_k⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc (le_of_lt hTpos) archKernel_continuous.continuousOn hmem
  have hc0 : 0 < c := by
    rcases eq_or_lt_of_le hc_mem.1 with h | h
    · exfalso; rw [← h] at hc_eq; exact (ne_of_lt archKernel_neg_at_zero) hc_eq
    · exact h
  refine ⟨c, ⟨hc0, hc_eq⟩, ?_⟩
  rintro y ⟨hy0, hy_eq⟩
  exact archKernel_root_unique (le_of_lt hy0) (le_of_lt hc0) hy_eq hc_eq

end RiemannHypothesis.ArchKernel
