import Vendor.Whole.Dec29.ThroatNodes.ThroatLadder
import Mathlib.Analysis.Analytic.Binomial

/-!
# ThroatResidues: the throat is the sum of its residues

Tom 2026-12-29: "Contour shift. Prove the throat equals its residue sum: the full level expansion with alternating weights".

At every rank `n ≥ 1` and every `x > 0`, with `a = n/2`:

* **`throat_levels`**: `cosh(x)^{−a} = Σₖ 2ᵃ C(−a, k) e^{−(a + 2k)x}`, the full level expansion. The levels are the heights of the ladder,
  `a + 2k = Im(ladder n k)`, and the weights alternate: **`level_weight_eq`**, `2ᵃ C(−a, k) = 2ᵃ (−1)ᵏ Γ(a + k)/(Γ(a) k!)`, and
  **`level_weight_sign`**, `(−1)ᵏ · weight > 0`.
* **`Gc_residue_neg`**: at the lower rung `−i(a + 2k)` the density `G` has the residue `resLow n k = 2i (−1)ᵏ Γ(a + k)/k!`.
* **`residue_weight`**: `cN · (−2πi) · resLow n k = 2ᵃ C(−a, k)`: each weight is the residue times `−2πi` times the Plancherel constant.
* **`throat_residue_sum`**: `cosh(x)^{−a} = cN · (−2πi) Σₖ Res_{z = −i(a+2k)} (e^{−ixz} G(z))`: the throat is the sum of the residues of its Fourier
  integrand at the lower ladder.
* **`fourier_eq_residue_sum`**: `∫ e^{−ixt} G(t) dt = −2πi Σₖ Res_{z = −i(a+2k)} (e^{−ixz} G(z))`, the identity a contour shift to `Im z → −∞` gives.

**How it is proved.** Not by moving the line of integration. The left side is the throat, by the rank-`n` Plancherel identity
(`throatN_spectral_exp`); the right side is the binomial series of `(1 + u)^{−a}` at `u = e^{−2x} < 1` (Mathlib's
`Real.one_add_rpow_hasFPowerSeriesOnBall_zero`), whose coefficients are matched term by term with the residues from `ThroatLadder`
(`CohnElkies.complexGamma_residue_neg_nat` underneath). The contour argument itself, the bounds of `G` on far horizontal lines, is not formalized; the
tree's pattern for it is the residue expansion of the sphere-packing saddle profiles in `Def_SpherePacking.lean`.

**What it teaches.** The throat is a signed sum over the oscillator's rotation-invariant levels `n/2 + 2k`, with weights `2^{n/2} C(−n/2, k)` that
alternate in sign. So it is positive definite (its density `|Γ|²` is positive) and not completely monotone: it has GapStrip's pole structure, with
the gap `n/2` and the spacing `2` of `ThroatLadder`, but no positive spectral measure in Euclidean time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Real Filter Topology

variable {n : ℕ}

/-! ## 1. The residues at the lower ladder -/

/-- The residue of `G` at `−i(n/2 + 2k)`. -/
def resLow (n k : ℕ) : ℂ := 2 * Complex.I * (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) * Complex.Gamma ((((n : ℝ) / 2 + k : ℝ)) : ℂ)

theorem tendsto_neg_ladder (k : ℕ) : Tendsto (fun z : ℂ => -z) (𝓝[≠] (-ladder n k)) (𝓝[≠] (ladder n k)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have := (continuous_neg (G := ℂ)).tendsto (-ladder n k)
    rw [neg_neg] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    intro h0
    apply hz
    rw [Set.mem_singleton_iff] at h0 ⊢
    rw [← h0, neg_neg]

/-- **The residue at the lower rung `−i(n/2 + 2k)`** is `2i (−1)ᵏ Γ(n/2 + k)/k!`. -/
theorem Gc_residue_neg (hn : 1 ≤ n) (k : ℕ) :
    Tendsto (fun z => (z - -ladder n k) * Gc n z) (𝓝[≠] (-ladder n k)) (𝓝 (resLow n k)) := by
  have h := ((Gc_residue hn k).comp (tendsto_neg_ladder k)).neg
  have e2 : -(-2 * Complex.I * (((-1 : ℂ) ^ k) / (k.factorial : ℂ)) * Complex.Gamma ((((n : ℝ) / 2 + k : ℝ)) : ℂ)) = resLow n k := by
    unfold resLow; ring
  rw [e2] at h
  refine Tendsto.congr (fun z => ?_) h
  simp only [Function.comp_apply, Gc_even]
  ring

/-! ## 2. The binomial coefficients through `Γ` -/

theorem ascPochhammer_mul_Gamma {a : ℝ} (ha : 0 < a) (k : ℕ) : (ascPochhammer ℝ k).eval a * Real.Gamma a = Real.Gamma (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)]
    ring

/-- **`C(−a, k) = (−1)ᵏ Γ(a + k)/(Γ(a) k!)`.** -/
theorem choose_neg_eq_gamma {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Ring.choose (-a) k = (-1) ^ k * Real.Gamma (a + k) / (Real.Gamma a * k.factorial) := by
  have hG : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    show -a - (k : ℝ) + 1 = -(a + k - 1) by ring, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer,
    show a + (k : ℝ) - 1 - k + 1 = a by ring, ← ascPochhammer_mul_Gamma ha k, smul_eq_mul]
  field_simp

/-! ## 3. The level expansion -/

/-- The binomial series on `[0, 1)`. -/
theorem one_add_rpow_hasSum {a u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : HasSum (fun k : ℕ => Ring.choose a k * u ^ k) ((1 + u) ^ a) := by
  have hmem : u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal hu0]
    exact ENNReal.ofReal_lt_one.2 hu1
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hmem
  rw [zero_add] at h
  refine h.congr_fun fun k => ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

theorem cosh_eq_exp_mul (x : ℝ) : Real.cosh x = Real.exp x * (1 + Real.exp (-2 * x)) / 2 := by
  rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
  ring_nf

/-- **The full level expansion**: for `x > 0`, `cosh(x)^{−a} = Σₖ 2ᵃ C(−a, k) e^{−(a + 2k)x}`. -/
theorem throat_levels_real {a x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 ^ a * Ring.choose (-a) k * Real.exp (-(a + 2 * k) * x)) (Real.cosh x ^ (-a)) := by
  have hu0 : 0 ≤ Real.exp (-2 * x) := (Real.exp_pos _).le
  have hu1 : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h := (one_add_rpow_hasSum hu0 hu1 (a := -a)).mul_left (2 ^ a * Real.exp (-a * x))
  have hc : Real.cosh x ^ (-a) = 2 ^ a * Real.exp (-a * x) * (1 + Real.exp (-2 * x)) ^ (-a) := by
    rw [cosh_eq_exp_mul, Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (0 : ℝ) < 2 ^ a := by positivity
    field_simp
  rw [hc]
  refine h.congr_fun fun k => ?_
  have e : Real.exp (-(a + 2 * k) * x) = Real.exp (-a * x) * Real.exp (-2 * x) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [e]; ring

/-- **The throat over the ladder**: `cosh(x)^{−n/2} = Σₖ 2^{n/2} C(−n/2, k) e^{−Im(ladder n k) x}`. -/
theorem throat_levels (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 ^ ((n : ℝ) / 2) * Ring.choose (-((n : ℝ) / 2)) k * Real.exp (-(ladder n k).im * x))
      (Real.cosh x ^ (-((n : ℝ) / 2))) := by
  refine (throat_levels_real (a := (n : ℝ) / 2) hx).congr_fun fun k => ?_
  rw [ladder_im]

/-- **The weights alternate**: `2ᵃ C(−a, k) = 2ᵃ (−1)ᵏ Γ(a + k)/(Γ(a) k!)`. -/
theorem level_weight_eq (hn : 1 ≤ n) (k : ℕ) :
    2 ^ ((n : ℝ) / 2) * Ring.choose (-((n : ℝ) / 2)) k =
      2 ^ ((n : ℝ) / 2) * ((-1) ^ k * Real.Gamma ((n : ℝ) / 2 + k) / (Real.Gamma ((n : ℝ) / 2) * k.factorial)) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [choose_neg_eq_gamma (by positivity)]

theorem level_weight_sign (hn : 1 ≤ n) (k : ℕ) : 0 < (-1) ^ k * (2 ^ ((n : ℝ) / 2) * Ring.choose (-((n : ℝ) / 2)) k) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < Real.Gamma ((n : ℝ) / 2 + k) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [level_weight_eq hn, ← mul_assoc, mul_comm ((-1 : ℝ) ^ k), mul_assoc, mul_div_assoc', ← mul_assoc ((-1 : ℝ) ^ k), ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  positivity

/-! ## 4. The throat is the sum of its residues -/

/-- **Each weight is a residue**: `cN · (−2πi) · resLow n k = 2^{n/2} C(−n/2, k)`. -/
theorem residue_weight (hn : 1 ≤ n) (k : ℕ) :
    ((cN n : ℝ) : ℂ) * (-2 * π * Complex.I) * resLow n k = ((2 ^ ((n : ℝ) / 2) * Ring.choose (-((n : ℝ) / 2)) k : ℝ) : ℂ) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hG : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [choose_neg_eq_gamma (by positivity), resLow, cN, Complex.Gamma_ofReal]
  generalize Real.Gamma ((n : ℝ) / 2 + k) = g
  generalize hT : (2 : ℝ) ^ ((n : ℝ) / 2) = T
  generalize Real.Gamma ((n : ℝ) / 2) = G0 at hG ⊢
  have hG' : (G0 : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have hf' : ((k.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (-4 * (T : ℂ) * (g : ℂ)) * Complex.I_sq

theorem exp_at_lower (n k : ℕ) (x : ℝ) :
    Complex.exp (-Complex.I * x * -ladder n k) = ((Real.exp (-(ladder n k).im * x) : ℝ) : ℂ) := by
  rw [ladder_im, Complex.ofReal_exp]
  congr 1
  simp only [ladder]; push_cast
  linear_combination ((x : ℂ) * ((n : ℂ) / 2 + 2 * k)) * Complex.I_sq

/-- **The throat is the sum of its residues**: for `x > 0`,
`cosh(x)^{−n/2} = cN · (−2πi) Σₖ Res_{z = −i(n/2+2k)} (e^{−ixz} G(z))`. -/
theorem throat_residue_sum (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => ((cN n : ℝ) : ℂ) * (-2 * π * Complex.I) * (Complex.exp (-Complex.I * x * -ladder n k) * resLow n k))
      ((Real.cosh x ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) := by
  refine (Complex.hasSum_ofReal.2 (throat_levels n hx)).congr_fun fun k => ?_
  rw [exp_at_lower, show ∀ A B C D : ℂ, A * B * (C * D) = C * (A * B * D) by intros; ring, residue_weight hn]
  push_cast; ring

/-- **The Fourier integral of the density is `−2πi` times its residues at the lower ladder**: for `x > 0`,
`∫ e^{−ixt} G(t) dt = −2πi Σₖ Res_{z = −i(n/2+2k)} (e^{−ixz} G(z))`, the identity a contour shift to `Im z → −∞` gives. -/
theorem fourier_eq_residue_sum (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (-2 * π * Complex.I) * (Complex.exp (-Complex.I * x * -ladder n k) * resLow n k))
      (∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * Gc n t) := by
  have hc : ((cN n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (cN_pos hn).ne'
  have h := (throat_residue_sum hn hx).mul_left (((cN n : ℝ) : ℂ))⁻¹
  have hval : (((cN n : ℝ) : ℂ))⁻¹ * ((Real.cosh x ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) =
      ∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((gN n t : ℝ) : ℂ) := by
    rw [throatN_spectral_exp hn x, inv_mul_cancel_left₀ hc]
  rw [hval] at h
  have e : (∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * Gc n t) =
      ∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * ((gN n t : ℝ) : ℂ) := by
    congr 1; funext t; rw [Gc_real]
  rw [e]
  refine h.congr_fun fun k => ?_
  field_simp

/-- **Assembled**: at every rank `n ≥ 1` and every `x > 0`, the throat is its level expansion with alternating weights, and each term is a residue
of its Fourier integrand at the lower ladder. -/
theorem throat_is_residue_sum (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 ^ ((n : ℝ) / 2) * Ring.choose (-((n : ℝ) / 2)) k * Real.exp (-(ladder n k).im * x))
        (Real.cosh x ^ (-((n : ℝ) / 2))) ∧
      (∀ k : ℕ, 0 < (-1) ^ k * (2 ^ ((n : ℝ) / 2) * Ring.choose (-((n : ℝ) / 2)) k)) ∧
      (∀ k : ℕ, Tendsto (fun z => (z - -ladder n k) * Gc n z) (𝓝[≠] (-ladder n k)) (𝓝 (resLow n k))) ∧
      (∀ k : ℕ, ((cN n : ℝ) : ℂ) * (-2 * π * Complex.I) * resLow n k = ((2 ^ ((n : ℝ) / 2) * Ring.choose (-((n : ℝ) / 2)) k : ℝ) : ℂ)) ∧
      HasSum (fun k : ℕ => (-2 * π * Complex.I) * (Complex.exp (-Complex.I * x * -ladder n k) * resLow n k))
        (∫ t : ℝ, Complex.exp (-((x * t : ℝ) : ℂ) * Complex.I) * Gc n t) :=
  ⟨throat_levels n hx, level_weight_sign hn, Gc_residue_neg hn, residue_weight hn, fourier_eq_residue_sum hn hx⟩

end RH.ThroatNodes
