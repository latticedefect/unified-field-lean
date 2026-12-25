import Vendor.Whole.Dec25.HurwitzGauge.HurwitzPlaquette
import Vendor.Whole.Dec25.HurwitzGauge.WeightGap

/-!
# A Hecke object in the 4D lattice gauge theory: the plaquette weight of `k` Hurwitz steps, and its volume-uniform gap

`hurwitzWeight p k` is the density of `k` steps of the Hurwitz quaternions of norm `p` on `SU(2)` (`ClassStep.dens`, whose
coefficients are `κ_n(p)^k`, the Hecke eigenvalues of level 2 by `hurwitzKappa_forms`), divided by `1 + ε`,
`ε = r^{k-4}/σ⁴ < 1`, `σ² = 3/(4p)`. It is a plaquette weight in the sense of `WeightKernel.lean`, so it defines the 4D lattice
theory on `(ℤ/L)⁴` with gauge group `SU(2)`: product Haar measure on the links, this weight on every plaquette, and the time
transfer operator `transferW`.

* `hurwitzWeight_coef`: `∫ w χ_n = (n + 1) κ_n(p)^k/(1 + ε)`: the weight's character coefficients.
* **`hurwitz_fourD_hasRatio`**: the ratio of the 4D transfer operator is at most `160 ε` at every side `L`.
* **`hurwitz_fourD_gap`**: for every odd prime `p` there is `k₀` such that for every `k ≥ k₀` the 4D theory with the weight of `k`
  Hurwitz steps has a volume-uniform gap. No hypothesis.
* **`hurwitz_fourD_gap_ramanujan`**: under Deligne's bound at level 2 (`FormsRamanujan`), ten steps are enough at every prime
  `p ≥ 20000`: the number of steps does not grow with `p`.

**What the proof of the 4D gap uses.** A pointwise bound of the plaquette density, `c ≤ w ≤ 1`, not an operator bound. The
single step has no density, so it is outside the argument at every `p`, however close to Haar its coefficients are; four or
more steps have one, since `|κ_n| = O(1/n)`.

**What it is not.** These weights are close to the constant weight, so this is the strong-coupling end, as `uniformGap_small`
is. `SmallBox N β` at weak coupling, link 5 of the live proof, is about Wilson's weight at large `β` and is not touched.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter Topology YMCentre.Toy2D
open RH.EichlerHurwitz RH.DLadder.Four RH.SpinCharacters RH.HurwitzWalk
open RH.TransferOperator (HasRatio)

/-- **The plaquette weight of `k ≥ 4` Hurwitz steps**, `dens_k/(1 + ε)`, for any bound `ε < 1` of `|dens_k - 1|`. -/
def hurwitzWeight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hk : 4 ≤ k) {ε : ℝ} (hε1 : ε < 1)
    (hε : ∀ U, |dens (S p) (hurwitzPoint p) k U - 1| ≤ ε) : PlaqWeight 2 where
  w U := dens (S p) (hurwitzPoint p) k U / (1 + ε)
  cont := (continuous_dens (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) hk).div_const _
  conj g h := by rw [dens_conj]
  inv g := by rw [dens_inv]
  c := (1 - ε) / (1 + ε)
  c_pos := div_pos (by linarith) (by linarith [(abs_nonneg _).trans (hε 1)])
  lo U := by
    have h0 := (abs_nonneg _).trans (hε 1)
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.1 (hε U)).1]) (by linarith)
  hi U := by
    have h0 := (abs_nonneg _).trans (hε 1)
    rw [div_le_one (by linarith)]
    linarith [(abs_le.1 (hε U)).2]

section

variable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hk : 4 ≤ k) {ε : ℝ} (hε1 : ε < 1)
  (hε : ∀ U, |dens (S p) (hurwitzPoint p) k U - 1| ≤ ε)

/-- **The character coefficients of the weight are the powers of the Hecke coefficients.** -/
theorem hurwitzWeight_coef (n : ℕ) :
    ∫ U, (hurwitzWeight hp hp2 hk hε1 hε).w U * chiK n U ∂(sunHaar 2) =
      ((n : ℝ) + 1) * hurwitzKappa p n ^ k / (1 + ε) := by
  have h := integral_dens_mul_chiK (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) hk n
  rw [coef_eq_hurwitzKappa hp.pos] at h
  rw [← h, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show dens (S p) (hurwitzPoint p) k U / (1 + ε) * chiK n U = _
  ring

/-- **The 4D transfer operator with the weight of `k` Hurwitz steps has the ratio `160 ε` at every side of the lattice.** -/
theorem hurwitz_fourD_hasRatio (L : ℕ) [NeZero L] :
    HasRatio (transferW (hurwitzWeight hp hp2 hk hε1 hε) L) (160 * ε) := by
  refine (weight_hasRatio _ L).mono ?_
  have h0 := (abs_nonneg _).trans (hε 1)
  show 40 * (1 - ((1 - ε) / (1 + ε)) ^ 2) ≤ 160 * ε
  have e : 1 - ((1 - ε) / (1 + ε)) ^ 2 = 4 * ε / (1 + ε) ^ 2 := by
    have : (1 : ℝ) + ε ≠ 0 := by linarith
    field_simp; ring
  rw [e]
  have h1 : 4 * ε / (1 + ε) ^ 2 ≤ 4 * ε := div_le_self (by linarith) (by nlinarith)
  linarith

theorem hurwitz_uniformGapW (h : 160 * ε < 1) : UniformGapW (hurwitzWeight hp hp2 hk hε1 hε) := by
  have h0 := (abs_nonneg _).trans (hε 1)
  have hm : max (160 * ε) (1 / 2) < 1 := max_lt h (by norm_num)
  have hq : 0 < max (160 * ε) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨-Real.log (max (160 * ε) (1 / 2)), neg_pos.2 (Real.log_neg hq hm), 0, fun L _ _ => ?_⟩
  rw [neg_neg, Real.exp_log hq]
  exact (hurwitz_fourD_hasRatio hp hp2 hk hε1 hε L).mono (le_max_left _ _)

end

/-- The defect of `k` steps from any bound `r` of the coefficients: `r^{k-4} · 16p²/9`. -/
theorem abs_dens_hurwitz_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hk : 4 ≤ k) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ n, 1 ≤ n → |hurwitzKappa p n| ≤ r) (U : SUN 2) :
    |dens (S p) (hurwitzPoint p) k U - 1| ≤ r ^ (k - 4) * (16 * (p : ℝ) ^ 2 / 9) := by
  have h := abs_dens_sub_one_le (S_prime_nonempty hp hp2) (sig_pos hp.pos) (hurwitzPoint_off_centre hp) hk hr0
    (fun n hn => by rw [coef_eq_hurwitzKappa hp.pos]; exact hr n hn) U
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : sig p ^ 4 = 9 / (16 * (p : ℝ) ^ 2) := by
    rw [show sig p ^ 4 = (sig p ^ 2) ^ 2 by ring, sig_sq]; field_simp; ring
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  field_simp

/-- **A Hecke object in a 4D gauge theory with a volume-uniform gap.** For every odd prime `p` there is `k₀ ≥ 4` such that, for
every `k ≥ k₀`, the density of `k` steps of the Hurwitz quaternions of norm `p` on `SU(2)`, over a constant `1 + ε`, is a plaquette
weight whose theory on `(ℤ/L)⁴` has one spectral gap for every side `L`. Its coefficient at spin `n/2` is
`(n + 1) κ_n(p)^k/(1 + ε)`. -/
theorem hurwitz_fourD_gap {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ k₀ : ℕ, 4 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∃ (ω : PlaqWeight 2) (ε : ℝ), 0 ≤ ε ∧ 160 * ε < 1 ∧
      (∀ U, ω.w U = dens (S p) (hurwitzPoint p) k U / (1 + ε)) ∧
      (∀ n : ℕ, ∫ U, ω.w U * chiK n U ∂(sunHaar 2) = ((n : ℝ) + 1) * hurwitzKappa p n ^ k / (1 + ε)) ∧
      UniformGapW ω := by
  have hr0 := (gapR_pos (sig p)).le
  have hr1 := gapR_lt_one (sig_pos hp.pos)
  have ht : Tendsto (fun j : ℕ => gapR (sig p) ^ j * (16 * (p : ℝ) ^ 2 / 9)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (16 * (p : ℝ) ^ 2 / 9)
    simpa using this
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 160 by norm_num)))
  refine ⟨J + 4, by omega, fun k hk => ?_⟩
  have hk4 : 4 ≤ k := by omega
  have hlt := hJ (k - 4) (by omega)
  have hε := abs_dens_hurwitz_le hp hp2 hk4 hr0 fun n hn => (abs_hurwitzKappa_le_gap hn hp hp2).1
  have h160 : 160 * (gapR (sig p) ^ (k - 4) * (16 * (p : ℝ) ^ 2 / 9)) < 1 := by linarith
  have hε1 : gapR (sig p) ^ (k - 4) * (16 * (p : ℝ) ^ 2 / 9) < 1 := by linarith
  exact ⟨hurwitzWeight hp hp2 hk4 hε1 hε, _, by positivity, h160, fun U => rfl,
    hurwitzWeight_coef hp hp2 hk4 hε1 hε, hurwitz_uniformGapW hp hp2 hk4 hε1 hε h160⟩

/-- **Under Deligne's bound at level 2, ten steps are enough at every prime `p ≥ 20000`.** -/
theorem hurwitz_fourD_gap_ramanujan (h : FormsRamanujan) {p : ℕ} (hp : p.Prime) (hP : 20000 ≤ p) :
    ∃ (ω : PlaqWeight 2) (ε : ℝ), 0 ≤ ε ∧ ε ≤ 1024 / (9 * p) ∧
      (∀ U, ω.w U = dens (S p) (hurwitzPoint p) 10 U / (1 + ε)) ∧
      (∀ n : ℕ, ∫ U, ω.w U * chiK n U ∂(sunHaar 2) = ((n : ℝ) + 1) * hurwitzKappa p n ^ 10 / (1 + ε)) ∧
      UniformGapW ω := by
  have hp2 : p ≠ 2 := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hP' : (20000 : ℝ) ≤ p := by exact_mod_cast hP
  have hε := abs_dens_hurwitz_le hp hp2 (k := 10) (by norm_num) (r := 2 * Real.sqrt p / ((p : ℝ) + 1)) (by positivity)
    fun n hn => abs_hurwitzKappa_le_walk hp hp2 (ramanujanAtTwo_of_forms h hn hp hp2)
  have hb : (2 * Real.sqrt p / ((p : ℝ) + 1)) ^ (10 - 4) * (16 * (p : ℝ) ^ 2 / 9) ≤ 1024 / (9 * p) := by
    have e : (2 * Real.sqrt (p : ℝ) / ((p : ℝ) + 1)) ^ (10 - 4) = 64 * (p : ℝ) ^ 3 / ((p : ℝ) + 1) ^ 6 := by
      rw [show (10 - 4 : ℕ) = 6 by norm_num, div_pow, mul_pow,
        show Real.sqrt (p : ℝ) ^ 6 = (Real.sqrt (p : ℝ) ^ 2) ^ 3 by ring, Real.sq_sqrt hp0.le]
      norm_num
    have h6 : (p : ℝ) ^ 6 ≤ ((p : ℝ) + 1) ^ 6 := pow_le_pow_left₀ hp0.le (by linarith) 6
    rw [e, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 64 * (p : ℝ) ^ 3 * (16 * (p : ℝ) ^ 2) * (9 * p) = 9216 * (p : ℝ) ^ 6 := by ring
      _ ≤ 9216 * ((p : ℝ) + 1) ^ 6 := by linarith
      _ = _ := by ring
  have hs : 1024 / (9 * (p : ℝ)) < 1 / 160 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h160 : 160 * ((2 * Real.sqrt p / ((p : ℝ) + 1)) ^ (10 - 4) * (16 * (p : ℝ) ^ 2 / 9)) < 1 := by linarith
  have hε1 : (2 * Real.sqrt p / ((p : ℝ) + 1)) ^ (10 - 4) * (16 * (p : ℝ) ^ 2 / 9) < 1 := by linarith
  exact ⟨hurwitzWeight hp hp2 (by norm_num) hε1 hε, _, by positivity, hb, fun U => rfl,
    hurwitzWeight_coef hp hp2 (by norm_num) hε1 hε, hurwitz_uniformGapW hp hp2 (by norm_num) hε1 hε h160⟩

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.hurwitzWeight_coef
#print axioms RH.HurwitzGauge.hurwitz_fourD_hasRatio
#print axioms RH.HurwitzGauge.hurwitz_fourD_gap
#print axioms RH.HurwitzGauge.hurwitz_fourD_gap_ramanujan
