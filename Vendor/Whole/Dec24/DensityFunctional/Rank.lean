import Vendor.Whole.Dec24.DensityFunctional.HohenbergKohn
import Theorems.Thm_RH_Hammer_WeilCohnElkies_hasSum_tower
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The rank is the residue of the density's excess at the centre

Tom, 2026-12-24: "now do rank as the integral of the density". In chemistry the number of particles is the integral of the density. Tom's
measurement of 2026-08-23 (`intake/raw/thesis_rh/rank_dft_writeup.md`) was that the rank of an elliptic curve is the mean deficit of its
Frobenius traces. Here that is a theorem about the densities of `HohenbergKohn.lean`: the logarithmic derivative of a tempered Euler product
is minus the sum over the primes of `log p` times the excess of the prime's density over the uniform density at the photon's angle `0`, and
the order of vanishing at the centre is minus the residue there of that sum's continuation.

**The excess of a prime.** `P_x(θ) − 1`, the kernel less the uniform density.
* `poissonK_sub_one`: it is `(c x − 2x²)/(1 − c x + x²)`, `c = 2 cos θ`. `excess_tower`: it is the whole tower of the prime,
  `2 ∑_{k ≥ 1} x^k cos kθ` (`RH.Hammer.WeilCohnElkies.hasSum_tower`). `abs_excess_le`: it is at most `16x` for `x ≤ ½`.
* **`hasDerivAt_lag`**: the lag of a prime (`RH.PrimeLayer.matterLag`) falls in `σ` at the rate `log p` times the excess.

**The sum over the primes.** `logL c σ` is the sum of the lags, the logarithm of the Euler product (`RH.PrimeLayer.tempered_euler`);
`excess c σ = ∑_p log p · (P_{p^{−σ}}(θ_p) − 1)`.
* **`hasDerivAt_logL`**: for `σ > 1` the derivative of `logL c` is `−excess c σ`, term by term.
* **`logDeriv_density`**: if `Λ = G · (Euler product)` on the real points right of `a ≥ 1`, shifted by `δ`, then there
  `logDeriv G − logDeriv Λ = excess c`.

**The residue.**
* `tendsto_sub_mul_logDeriv_of_order`: at a point where a meromorphic `f` has order `n`, `(z − z₀) f′(z)/f(z) → n`. It is
  `RH.TailsLandau.tendsto_sub_mul_logDeriv` with poles allowed.
* `Continues c a δ E`: `E` is meromorphic on the plane and is `excess c σ` at the real points `σ + δ`, `σ > a`.
  `continues_unique`: two such functions agree near every point.
* **`rank_residue`**: with `G` analytic and nonzero at `u₀` and `Λ` of order `n` there, `logDeriv G − logDeriv Λ` continues the excess,
  and every continuation `E` of the excess has `(u − u₀) E(u) → −n`. The order at the centre is minus the residue of the excess, and it is
  a function of the densities alone.

What is a reading and what is not. That the sum over the primes with the weight `log p` plays the integral is a reading. The sum itself
converges only for `σ > 1`; the residue is taken on its meromorphic continuation, which exists because `Λ` does, and nothing is said about
the sum between the centre and `1`. The first moment alone, `∑_p log p · 2 p^{−σ} cos θ_p`, is not here: its residue differs from the
rank by the pole of the squares. The waves and the elliptic curves are in `RankJoins.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFunctional

open Real Filter Topology RH.PrimeLayer
open RH.Hammer.WeilCohnElkies (poissonK)

/-! ## 1. The excess of a prime -/

theorem two_cos_arccos {c : ℝ} (hc : |c| ≤ 2) : 2 * cos (arccos (c / 2)) = c := by
  obtain ⟨a1, a2⟩ := abs_le.1 hc
  rw [cos_arccos (by linarith) (by linarith)]
  ring

/-- **The excess in closed form**: `P_x(θ) − 1 = (c x − 2x²)/(1 − c x + x²)`, `c = 2 cos θ`. -/
theorem poissonK_sub_one {c x : ℝ} (hc : |c| ≤ 2) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    poissonK x (arccos (c / 2)) - 1 = (c * x - 2 * x ^ 2) / (1 - c * x + x ^ 2) := by
  have hd := den_pos hc hx0 hx1
  unfold poissonK
  rw [show 1 - 2 * x * cos (arccos (c / 2)) + x ^ 2 = 1 - c * x + x ^ 2 by
    rw [show 2 * x * cos (arccos (c / 2)) = x * (2 * cos (arccos (c / 2))) by ring, two_cos_arccos hc]; ring,
    div_sub_one hd.ne']
  congr 1
  ring

/-- **The excess is the tower of the prime**: `P_x(θ) − 1 = 2 ∑_{k ≥ 1} x^k cos kθ`. -/
theorem excess_tower {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => 2 * (x ^ (k + 1) * cos ((k + 1 : ℕ) * θ))) (poissonK x θ - 1) := by
  have h := (RH.Hammer.WeilCohnElkies.hasSum_tower h0 h1 θ).mul_left 2
  convert h using 1
  ring

theorem abs_excess_le {c x : ℝ} (hc : |c| ≤ 2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |poissonK x (arccos (c / 2)) - 1| ≤ 16 * x := by
  have hd := (den_bounds hc hx0).1
  have hpos := den_pos hc hx0 (show x < 1 by linarith)
  obtain ⟨a1, a2⟩ := abs_le.1 hc
  have h1 : |c * x - 2 * x ^ 2| ≤ 4 * x := by
    rw [abs_le]
    constructor <;>
      nlinarith [mul_nonneg hx0 (show (0 : ℝ) ≤ c + 2 by linarith), mul_nonneg hx0 (show (0 : ℝ) ≤ 2 - c by linarith),
        mul_nonneg hx0 hx0, mul_nonneg hx0 (show (0 : ℝ) ≤ 1 / 2 - x by linarith)]
  have h2 : (1 : ℝ) / 4 ≤ 1 - c * x + x ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - x by linarith) (show (0 : ℝ) ≤ 3 / 2 - x by linarith)]
  rw [poissonK_sub_one hc hx0 (by linarith), abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |c * x - 2 * x ^ 2| ≤ 4 * x := h1
    _ = 16 * x * (1 / 4) := by ring
    _ ≤ 16 * x * (1 - c * x + x ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)

/-- **The lag of a prime falls at the rate `log p` times the excess of its density.** -/
theorem hasDerivAt_lag {c p : ℝ} (hc : |c| ≤ 2) (hp : 1 < p) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun τ : ℝ => matterLag c (p ^ (-τ)))
      (-(Real.log p * (poissonK (p ^ (-σ)) (arccos (c / 2)) - 1))) σ := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < p ^ (-σ) := rpow_pos_of_pos hp0 _
  have hx1 : p ^ (-σ) < 1 := rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hd := den_pos hc hx0.le hx1
  have hne := hd.ne'
  have d1 : HasDerivAt (fun τ : ℝ => p ^ (-τ)) (-(Real.log p * p ^ (-σ))) σ :=
    ((hasDerivAt_neg' σ).const_rpow hp0).congr_deriv (by ring)
  have d2 : HasDerivAt (fun τ : ℝ => 1 - c * p ^ (-τ) + (p ^ (-τ)) ^ 2)
      (0 - c * -(Real.log p * p ^ (-σ)) + ((2 : ℕ) : ℝ) * (p ^ (-σ)) ^ (2 - 1) * -(Real.log p * p ^ (-σ))) σ :=
    ((hasDerivAt_const σ (1 : ℝ)).sub (d1.const_mul c)).add (d1.pow 2)
  have d3 : HasDerivAt (fun τ : ℝ => -Real.log (1 - c * p ^ (-τ) + (p ^ (-τ)) ^ 2))
      (-((0 - c * -(Real.log p * p ^ (-σ)) + ((2 : ℕ) : ℝ) * (p ^ (-σ)) ^ (2 - 1) * -(Real.log p * p ^ (-σ))) /
        (1 - c * p ^ (-σ) + (p ^ (-σ)) ^ 2))) σ := (d2.log hne).neg
  show HasDerivAt (fun τ : ℝ => -Real.log (1 - c * p ^ (-τ) + (p ^ (-τ)) ^ 2)) _ σ
  refine d3.congr_deriv ?_
  rw [poissonK_sub_one hc hx0.le hx1]
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

/-! ## 2. The sum over the primes -/

/-- The logarithm of the tempered Euler product: the sum of the lags of the primes. -/
def logL (c : Nat.Primes → ℝ) (σ : ℝ) : ℝ := ∑' p : Nat.Primes, matterLag (c p) (((p : ℕ) : ℝ) ^ (-σ))

/-- **The excess of the densities**: the sum over the primes of `log p` times the density at the photon's angle less the uniform
density. -/
def excess (c : Nat.Primes → ℝ) (σ : ℝ) : ℝ :=
  ∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) * (poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (c p / 2)) - 1)

theorem summable_log_mul_rpow {σ₀ : ℝ} (h : 1 < σ₀) :
    Summable fun p : Nat.Primes => Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-σ₀) := by
  have hδ0 : 0 < (σ₀ - 1) / 2 := by linarith
  have hs : Summable fun p : Nat.Primes => 1 / ((σ₀ - 1) / 2) * ((p : ℕ) : ℝ) ^ ((σ₀ - 1) / 2 - σ₀) :=
    ((Real.summable_nat_rpow.2 (by linarith : (σ₀ - 1) / 2 - σ₀ < -1)).comp_injective Subtype.val_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hs
  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)) (rpow_nonneg (Nat.cast_nonneg _) _)
  · have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hl := Real.log_le_rpow_div hp0.le hδ0
    have hr : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ₀) := rpow_nonneg hp0.le _
    rw [show (σ₀ - 1) / 2 - σ₀ = (σ₀ - 1) / 2 + -σ₀ by ring, rpow_add hp0]
    calc Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-σ₀)
        ≤ ((p : ℕ) : ℝ) ^ ((σ₀ - 1) / 2) / ((σ₀ - 1) / 2) * ((p : ℕ) : ℝ) ^ (-σ₀) := mul_le_mul_of_nonneg_right hl hr
      _ = 1 / ((σ₀ - 1) / 2) * (((p : ℕ) : ℝ) ^ ((σ₀ - 1) / 2) * ((p : ℕ) : ℝ) ^ (-σ₀)) := by ring

theorem summable_matterLag {c : Nat.Primes → ℝ} (hc : ∀ p, |c p| ≤ 2) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : Nat.Primes => matterLag (c p) (((p : ℕ) : ℝ) ^ (-σ)) := by
  refine Summable.of_norm_bounded ((summable_lag hσ).mul_left 2) fun p => ?_
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) := rpow_nonneg (by linarith) _
  have hx1 : ((p : ℕ) : ℝ) ^ (-σ) < 1 := rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have h := abs_matterLag_le (hc p) hx0 hx1
  rw [Real.norm_eq_abs, lag_prime hp1 (by linarith)]
  linarith

/-- **The sum of the lags falls at the rate of the excess**: for `σ > 1`, `d/dσ logL c = −excess c σ`, term by term. -/
theorem hasDerivAt_logL {c : Nat.Primes → ℝ} (hc : ∀ p, |c p| ≤ 2) {σ : ℝ} (hσ : 1 < σ) :
    HasDerivAt (logL c) (-excess c σ) σ := by
  have h1 : 1 < (1 + σ) / 2 := by linarith
  have h2 : (1 + σ) / 2 < σ := by linarith
  have hu : Summable fun p : Nat.Primes => 16 * (Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-((1 + σ) / 2))) :=
    (summable_log_mul_rpow h1).mul_left 16
  have hb : ∀ (p : Nat.Primes) (τ : ℝ), τ ∈ Set.Ioi ((1 + σ) / 2) →
      ‖-(Real.log ((p : ℕ) : ℝ) * (poissonK (((p : ℕ) : ℝ) ^ (-τ)) (arccos (c p / 2)) - 1))‖ ≤
        16 * (Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-((1 + σ) / 2))) := by
    intro p τ hτ
    have hτ' : (1 + σ) / 2 < τ := hτ
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hl : 0 ≤ Real.log ((p : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-τ) := rpow_nonneg (by linarith) _
    have hxle : ((p : ℕ) : ℝ) ^ (-τ) ≤ ((p : ℕ) : ℝ) ^ (-((1 + σ) / 2)) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hhalf : ((p : ℕ) : ℝ) ^ (-τ) ≤ 1 / 2 := by
      calc ((p : ℕ) : ℝ) ^ (-τ) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 / ((p : ℕ) : ℝ) := by rw [rpow_neg_one, one_div]
        _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hl]
    calc Real.log ((p : ℕ) : ℝ) * |poissonK (((p : ℕ) : ℝ) ^ (-τ)) (arccos (c p / 2)) - 1|
        ≤ Real.log ((p : ℕ) : ℝ) * (16 * ((p : ℕ) : ℝ) ^ (-((1 + σ) / 2))) :=
          mul_le_mul_of_nonneg_left ((abs_excess_le (hc p) hx0 hhalf).trans (by linarith)) hl
      _ = 16 * (Real.log ((p : ℕ) : ℝ) * ((p : ℕ) : ℝ) ^ (-((1 + σ) / 2))) := by ring
  have hmain := hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : Nat.Primes) (τ : ℝ) => matterLag (c p) (((p : ℕ) : ℝ) ^ (-τ)))
    (g' := fun (p : Nat.Primes) (τ : ℝ) =>
      -(Real.log ((p : ℕ) : ℝ) * (poissonK (((p : ℕ) : ℝ) ^ (-τ)) (arccos (c p / 2)) - 1)))
    hu isOpen_Ioi (convex_Ioi ((1 + σ) / 2)).isPreconnected
    (fun p τ hτ => hasDerivAt_lag (hc p) (by exact_mod_cast p.2.one_lt)
      (show 0 < τ by have hτ' : (1 + σ) / 2 < τ := hτ; linarith))
    hb (show σ ∈ Set.Ioi ((1 + σ) / 2) from h2) (summable_matterLag hc hσ) (show σ ∈ Set.Ioi ((1 + σ) / 2) from h2)
  have e : (∑' p : Nat.Primes, -(Real.log ((p : ℕ) : ℝ) * (poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (c p / 2)) - 1))) =
      -excess c σ := by
    rw [tsum_neg]
    rfl
  rw [← e]
  exact hmain

/-- A tempered Euler product is the exponential of the sum of the lags. -/
theorem euler_eq_exp_logL {c : Nat.Primes → ℝ} (hc : ∀ p, |c p| ≤ 2) {σ : ℝ} (hσ : 1 < σ) {L : ℂ}
    (hL : HasProd (fun p : Nat.Primes => (1 - (c p : ℂ) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) + (((p : ℕ) : ℂ) ^ (-(σ : ℂ))) ^ 2)⁻¹) L) :
    L = Complex.exp ((logL c σ : ℝ) : ℂ) := by
  rw [← (tempered_euler hc hσ hL).2]
  unfold logL
  rw [Complex.ofReal_tsum]

/-! ## 3. The logarithmic derivative on the real points -/

/-- If `F` is `exp ∘ S` along the real line shifted by `δ`, its logarithmic derivative there is the derivative of `S`. -/
theorem logDeriv_of_real {F : ℂ → ℂ} {S : ℝ → ℝ} {S' σ δ : ℝ} (hF : DifferentiableAt ℂ F ((σ + δ : ℝ) : ℂ))
    (hS : HasDerivAt S S' σ) (h : ∀ᶠ τ in 𝓝 σ, F ((τ + δ : ℝ) : ℂ) = Complex.exp ((S τ : ℝ) : ℂ)) :
    logDeriv F ((σ + δ : ℝ) : ℂ) = ((S' : ℝ) : ℂ) := by
  have d1 : HasDerivAt (fun x : ℝ => F (x : ℂ)) (deriv F ((σ + δ : ℝ) : ℂ)) (σ + δ) := hF.hasDerivAt.comp_ofReal
  have d2 : HasDerivAt (fun τ : ℝ => F ((τ + δ : ℝ) : ℂ)) (deriv F ((σ + δ : ℝ) : ℂ)) σ := HasDerivAt.comp_add_const σ δ d1
  have d3 : HasDerivAt (fun τ : ℝ => Complex.exp ((S τ : ℝ) : ℂ)) (Complex.exp ((S σ : ℝ) : ℂ) * ((S' : ℝ) : ℂ)) σ :=
    hS.ofReal_comp.cexp
  have e := d2.unique (d3.congr_of_eventuallyEq h)
  rw [logDeriv_apply, e, h.self_of_nhds, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- **The logarithmic derivative is the excess of the densities.** If `Λ = G · ∏_p (1 − c_p p^{−σ} + p^{−2σ})⁻¹` at the real points
`σ + δ`, `σ > a ≥ 1`, then there `logDeriv G − logDeriv Λ = excess c σ`. -/
theorem logDeriv_density {c : Nat.Primes → ℝ} (hc : ∀ p, |c p| ≤ 2) {Λ G : ℂ → ℂ} {a δ : ℝ} (ha : 1 ≤ a) {σ : ℝ} (hσ : a < σ)
    (hΛ : DifferentiableAt ℂ Λ ((σ + δ : ℝ) : ℂ)) (hG : DifferentiableAt ℂ G ((σ + δ : ℝ) : ℂ))
    (hG0 : G ((σ + δ : ℝ) : ℂ) ≠ 0)
    (h : ∀ τ : ℝ, a < τ → Λ ((τ + δ : ℝ) : ℂ) = G ((τ + δ : ℝ) : ℂ) * Complex.exp ((logL c τ : ℝ) : ℂ)) :
    logDeriv G ((σ + δ : ℝ) : ℂ) - logDeriv Λ ((σ + δ : ℝ) : ℂ) = ((excess c σ : ℝ) : ℂ) := by
  have hΛ0 : Λ ((σ + δ : ℝ) : ℂ) ≠ 0 := by
    rw [h σ hσ]
    exact mul_ne_zero hG0 (Complex.exp_ne_zero _)
  have hGc : ContinuousAt (fun τ : ℝ => G ((τ + δ : ℝ) : ℂ)) σ :=
    (HasDerivAt.comp_add_const σ δ hG.hasDerivAt.comp_ofReal).continuousAt
  have hev : ∀ᶠ τ in 𝓝 σ, (fun z => Λ z / G z) ((τ + δ : ℝ) : ℂ) = Complex.exp ((logL c τ : ℝ) : ℂ) := by
    filter_upwards [hGc.eventually_ne hG0, eventually_gt_nhds hσ] with τ hτ1 hτ2
    show Λ ((τ + δ : ℝ) : ℂ) / G ((τ + δ : ℝ) : ℂ) = _
    rw [h τ hτ2, mul_div_cancel_left₀ _ hτ1]
  have hFd : DifferentiableAt ℂ (fun z => Λ z / G z) ((σ + δ : ℝ) : ℂ) := hΛ.div hG hG0
  have key := logDeriv_of_real hFd (hasDerivAt_logL hc (lt_of_le_of_lt ha hσ)) hev
  rw [logDeriv_div _ hΛ0 hG0 hΛ hG, Complex.ofReal_neg] at key
  linear_combination -key

/-! ## 4. The residue at a zero or a pole -/

/-- **The order is the residue of the logarithmic derivative.** At a point where the meromorphic `f` has order `n`,
`(z − z₀) f′(z)/f(z) → n` on the punctured neighbourhood. -/
theorem tendsto_sub_mul_logDeriv_of_order {f : ℂ → ℂ} {z₀ : ℂ} {n : ℤ} (hf : MeromorphicAt f z₀)
    (hn : meromorphicOrderAt f z₀ = n) :
    Tendsto (fun z => (z - z₀) * logDeriv f z) (𝓝[≠] z₀) (𝓝 (n : ℂ)) := by
  obtain ⟨g, hga, hg0, hfac⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn
  have hfac' : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → f z = (z - z₀) ^ n • g z := eventually_nhdsWithin_iff.1 hfac
  have hderiv : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ →
      deriv f z = (n : ℂ) * (z - z₀) ^ (n - 1) * g z + (z - z₀) ^ n * deriv g z := by
    filter_upwards [hfac'.eventually_nhds, hga.eventually_analyticAt] with z hz hgz hzne
    have hzf : f =ᶠ[𝓝 z] fun w => (w - z₀) ^ n * g w := by
      filter_upwards [hz, isOpen_compl_singleton.mem_nhds hzne] with w hw hwne
      simpa using hw hwne
    rw [hzf.deriv_eq]
    have h2 : HasDerivAt (fun w : ℂ => (w - z₀) ^ n) ((n : ℂ) * (z - z₀) ^ (n - 1)) z := by
      have h3 := HasDerivAt.comp z (hasDerivAt_zpow n (z - z₀) (Or.inl (sub_ne_zero.2 hzne)))
        ((hasDerivAt_id' z).sub_const z₀)
      exact h3.congr_deriv (mul_one _)
    exact (h2.mul hgz.differentiableAt.hasDerivAt).deriv
  have hgne : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hga.continuousAt.eventually_ne hg0
  have hlim : Tendsto (fun z => (n : ℂ) + (z - z₀) * (deriv g z / g z)) (𝓝[≠] z₀) (𝓝 (n : ℂ)) := by
    have hc : ContinuousAt (fun z => (n : ℂ) + (z - z₀) * (deriv g z / g z)) z₀ :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
        (hga.deriv.continuousAt.div hga.continuousAt hg0))
    have h4 := hc.tendsto
    simp only [sub_self, zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [hfac, nhdsWithin_le_nhds hderiv, nhdsWithin_le_nhds hgne, self_mem_nhdsWithin] with z hfz hdz hgz hzne
  have hz0 : z - z₀ ≠ 0 := sub_ne_zero.2 hzne
  have hpow : (z - z₀) ^ n = (z - z₀) ^ (n - 1) * (z - z₀) := by
    rw [← zpow_add_one₀ hz0, sub_add_cancel]
  have hA : (z - z₀) ^ (n - 1) ≠ 0 := zpow_ne_zero _ hz0
  rw [logDeriv_apply, hdz hzne, hfz, smul_eq_mul, hpow]
  field_simp

/-! ## 5. Continuations of the excess -/

/-- `E` continues the excess of the densities: it is meromorphic on the plane, and at the real points `σ + δ`, `σ > a`, it is
`excess c σ`. -/
def Continues (c : Nat.Primes → ℝ) (a δ : ℝ) (E : ℂ → ℂ) : Prop :=
  Meromorphic E ∧ ∀ σ : ℝ, a < σ → E ((σ + δ : ℝ) : ℂ) = ((excess c σ : ℝ) : ℂ)

/-- **Two continuations of the excess agree near every point.** -/
theorem continues_unique {c : Nat.Primes → ℝ} {a δ : ℝ} {E₁ E₂ : ℂ → ℂ} (h₁ : Continues c a δ E₁)
    (h₂ : Continues c a δ E₂) (u₀ : ℂ) : E₁ =ᶠ[𝓝[≠] u₀] E₂ := by
  have hf : Meromorphic (E₁ - E₂) := fun x => (h₁.1 x).sub (h₂.1 x)
  have htop : meromorphicOrderAt (E₁ - E₂) ((a + 1 + δ : ℝ) : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    rcases (hf ((a + 1 + δ : ℝ) : ℂ)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact h0
    · exfalso
      have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (a + 1 + δ)) (𝓝[≠] ((a + 1 + δ : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t (ht : a + 1 + δ < t) h => ht.ne' (Complex.ofReal_injective h))
      obtain ⟨t, ht1, ht2⟩ := ((ht.eventually hne).and self_mem_nhdsWithin).exists
      have ht3 : a < t - δ := by
        have ht4 : a + 1 + δ < t := ht2
        linarith
      have e1 := h₁.2 (t - δ) ht3
      have e2 := h₂.2 (t - δ) ht3
      rw [sub_add_cancel] at e1 e2
      exact ht1 (by simp [e1, e2])
  have htop0 : meromorphicOrderAt (E₁ - E₂) u₀ = ⊤ := by
    by_contra h
    exact (hf.exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨u₀, h⟩) _ htop
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop0] with z hz
  simpa [sub_eq_zero] using hz

/-- **The order at the centre is minus the residue of the excess of the densities.** Let `Λ` and `G` be meromorphic on the plane with
`Λ = G · ∏_p (1 − c_p p^{−σ} + p^{−2σ})⁻¹` at the real points `σ + δ`, `σ > a ≥ 1`, `|c_p| ≤ 2`, both differentiable there and `G`
nonzero. If `G` is analytic and nonzero at `u₀` and `Λ` has order `n` at `u₀`, then `logDeriv G − logDeriv Λ` continues the excess, and
every continuation `E` of the excess has `(u − u₀) E(u) → −n` at `u₀`. -/
theorem rank_residue {c : Nat.Primes → ℝ} (hc : ∀ p, |c p| ≤ 2) {Λ G : ℂ → ℂ} {a δ : ℝ} (ha : 1 ≤ a)
    (hΛm : Meromorphic Λ) (hGm : Meromorphic G)
    (hΛd : ∀ σ : ℝ, a < σ → DifferentiableAt ℂ Λ ((σ + δ : ℝ) : ℂ))
    (hGd : ∀ σ : ℝ, a < σ → DifferentiableAt ℂ G ((σ + δ : ℝ) : ℂ))
    (hG0 : ∀ σ : ℝ, a < σ → G ((σ + δ : ℝ) : ℂ) ≠ 0)
    (h : ∀ σ : ℝ, a < σ → Λ ((σ + δ : ℝ) : ℂ) = G ((σ + δ : ℝ) : ℂ) * Complex.exp ((logL c σ : ℝ) : ℂ))
    {u₀ : ℂ} (hGu : AnalyticAt ℂ G u₀) (hGu0 : G u₀ ≠ 0) {n : ℤ} (hn : meromorphicOrderAt Λ u₀ = n) :
    Continues c a δ (fun u => logDeriv G u - logDeriv Λ u) ∧
      ∀ E : ℂ → ℂ, Continues c a δ E → Tendsto (fun u => (u - u₀) * E u) (𝓝[≠] u₀) (𝓝 (-(n : ℂ))) := by
  have hcont : Continues c a δ (fun u => logDeriv G u - logDeriv Λ u) :=
    ⟨fun x => ((hGm x).deriv.div (hGm x)).sub ((hΛm x).deriv.div (hΛm x)), fun σ hσ =>
      logDeriv_density hc ha hσ (hΛd σ hσ) (hGd σ hσ) (hG0 σ hσ) h⟩
  have hG' : Tendsto (fun u => (u - u₀) * logDeriv G u) (𝓝[≠] u₀) (𝓝 ((0 : ℤ) : ℂ)) :=
    tendsto_sub_mul_logDeriv_of_order hGu.meromorphicAt
      ((meromorphicOrderAt_eq_int_iff hGu.meromorphicAt).2 ⟨G, hGu, hGu0, Filter.Eventually.of_forall fun z => by simp⟩)
  have hΛ' := tendsto_sub_mul_logDeriv_of_order (hΛm u₀) hn
  have hlim : Tendsto (fun u => (u - u₀) * (logDeriv G u - logDeriv Λ u)) (𝓝[≠] u₀) (𝓝 (-(n : ℂ))) := by
    have h5 := hG'.sub hΛ'
    simp only [Int.cast_zero, zero_sub] at h5
    exact h5.congr fun u => by ring
  refine ⟨hcont, fun E hE => hlim.congr' ?_⟩
  filter_upwards [continues_unique hcont hE u₀] with u hu
  rw [hu]

end RH.DensityFunctional
