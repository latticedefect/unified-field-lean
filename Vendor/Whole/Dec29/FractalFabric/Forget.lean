import Vendor.Whole.Dec29.FractalFabric.Cell
import Vendor.Whole.Dec28.CurvatureBite.SharpStep
import Vendor.Whole.Dec28.CurvatureBite.Flat
import Vendor.Whole.Dec29.YMLight.Collapse

/-!
# The fabric of flips forgets its edge at every stiffness; light on a line never does

Tom, 2026-12-29: "gluons are those flip exchanges .. when they clog up they defect and take on the mass"; "its fractally invariant"; "see the consecturive flip work"; "and thermo picturae".

On the self-similar lattice of `Cell.lean`, with Wilson's weight at the stiffness `β`:

* **`flip_heat`**: a shared link under a weight of stiffness `K` wanders off the axis of any turn by at least `1/(K + 4)` in the mean. The stiffness times that wander is at least `K/(K + 4)`: a number, whatever `K` is. This is `RH.CurvatureBite.least_spread`, and it is why the coupling falls by the same amount at every doubling (`drift`): what is lost is stiffness times temperature.
* **`forgets`**: for `β ≥ 1` there is `k ≤ 4β + 8 log β + 59` such that a cell of size `2^(m+k)` has the same partition function for any two edges up to the share `(1/2)^(4^m)`. **`forgets_all`**: some `k` for every `β ≥ 0`. There is no stiffness at which the fabric remembers.
* **`area_law`**: with `σ = log 2 / 4^k`, the share is at most `e^{−σ A}`, `A = 4ⁿ` the area inside the edge: the cost of a clog for each unit of area is not zero, at any `β`.
* **`light_remembers`**: light, whose turns lie on a line and commute, comes back from every doubling with the same weight up to a constant. A turn `x` of the edge costs `K x²/2` at every size.

**What it is not.** The lattice `ℤ⁴`. There cubes close, and by one loop, on paper, a doubling takes `0.2575` and not `1/4`, with a part given back by the screening. That the fabric does not forget sooner than `k` is not proved, so `4^(−k)` is a lower bound for the cost and not its size. Light here is on a line and not wound round a circle.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FractalFabric

open MeasureTheory StatementsV3 Function RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling RH.CurvatureBite

/-! ## The heat of a flip, and the drift -/

/-- **Stiffness times wander is a number.** -/
theorem flip_heat {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) (x : SUN 2) :
    K / (K + 4) ≤ K * ((∫ g, aside g * glued ω x g ∂sunHaar 2) / ∫ g, glued ω x g ∂sunHaar 2) := by
  have h := least_spread hK hP x
  have h0 : 0 < ∫ g, glued ω x g ∂sunHaar 2 := (convW ω).w_pos x
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [div_le_div_iff₀ (by linarith) h0]
  linarith

/-- **The drift of one doubling**: at least `K/(4(K + 2))`, a quarter of a unit however stiff the fabric is. -/
theorem drift {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (hP : Peak K ω) : Peak (K - K / (4 * (K + 2))) (mkStep ω) := peak_step_sharp hK hP

/-! ## Forgetting -/

theorem near_of_peak {K : ℝ} (hK : 0 ≤ K) {ω : PlaqWeight 2} (h : Peak K ω) : Near (K * Real.pi ^ 2) ω := fun x y =>
  le_trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(K * Real.pi ^ 2))]) (ω.w_pos y).le) (peak_osc hK h x y)

/-- Soft enough: the weight is within `2⁻⁷` of constant. -/
theorem near_soft {K : ℝ} (hK : 0 ≤ K) (hK1 : K ≤ 1 / 1280) {ω : PlaqWeight 2} (h : Peak K ω) : Near (1 / 2 ^ 7) ω := by
  refine RH.YMLight.near_mono ?_ (near_of_peak hK h)
  have a1 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc K * Real.pi ^ 2 ≤ 1 / 1280 * 10 := mul_le_mul hK1 a1.le (sq_nonneg _) (by norm_num)
    _ = 1 / 2 ^ 7 := by norm_num

/-- From there on every doubling raises the closeness to the fourth power. -/
theorem collapse {ω : PlaqWeight 2} (h : Near (1 / 2 ^ 7) ω) (m : ℕ) : Near ((1 / 2) ^ (4 ^ m) / 2 ^ 6) (mkStep^[m] ω) := by
  have := RH.YMLight.near_mkIter (by norm_num) (by norm_num) h m
  norm_num at this ⊢
  exact this

theorem clock_soft : -58 < clock (1 / 1280) := by
  have h5 : Real.log 5 ≤ 7 / 3 * Real.log 2 := by
    have h : Real.log ((5 : ℝ) ^ 3) ≤ Real.log ((2 : ℝ) ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have h1 : Real.log 1280 = 8 * Real.log 2 + Real.log 5 := by
    rw [show (1280 : ℝ) = 2 ^ 8 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  have h2 := Real.log_two_lt_d9
  unfold clock
  rw [one_div, Real.log_inv, h1]
  linarith

/-- **The number of doublings until the fabric is soft.** -/
theorem soft_after {β : ℝ} (hβ : 1 ≤ β) : ∃ k : ℕ, (k : ℝ) ≤ 4 * β + 8 * Real.log β + 59 ∧ Near (1 / 2 ^ 7) (mkStep^[k] (wilson 2 (by linarith : 0 ≤ β))) := by
  have b0 : 0 < β := by linarith
  have hc : 0 ≤ clock β + 58 := by unfold clock; linarith [Real.log_nonneg hβ]
  refine ⟨⌈clock β + 58⌉₊, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one hc
    unfold clock at this ⊢
    linarith
  · obtain ⟨h1, h2, h3⟩ := falls b0 ⌈clock β + 58⌉₊
    refine near_soft h1.le ?_ h3
    by_contra hx
    push Not at hx
    have h4 := clock_mono (by norm_num) hx
    linarith [clock_soft, Nat.le_ceil (clock β + 58)]

theorem soft_after_all {β : ℝ} (hβ : 0 ≤ β) : ∃ k : ℕ, Near (1 / 2 ^ 7) (mkStep^[k] (wilson 2 hβ)) := by
  have hg := gain_le_half (by linarith : 0 ≤ 4 * β)
  have hg0 := gain_pos (by linarith : 0 ≤ 4 * β)
  have ht : Filter.Tendsto (fun k : ℕ => β * (1 - gain (4 * β)) ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - gain (4 * β)) (by linarith)).const_mul β
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1280 by norm_num))).exists
  exact ⟨k, near_soft (mul_nonneg hβ (pow_nonneg (by linarith) k)) hk.le (peak_iterate hβ k)⟩

theorem Zc_pos (ω : PlaqWeight 2) (n : ℕ) (e : Edge n) : 0 < Zc ω n e := by rw [cell_exact]; exact PlaqWeight.w_pos _ _

/-- Close weights give close partition functions, whatever the two edges are. -/
theorem same_edges {ω : PlaqWeight 2} {k : ℕ} (h : Near (1 / 2 ^ 7) (mkStep^[k] ω)) (m : ℕ) (e e' : Edge (m + k)) :
    |Zc ω (m + k) e / Zc ω (m + k) e' - 1| ≤ (1 / 2) ^ (4 ^ m) := by
  have hc := collapse h m
  rw [← iterate_add_apply] at hc
  set ε : ℝ := (1 / 2) ^ (4 ^ m) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 := hc (round (m + k) e) (round (m + k) e')
  have h2 := hc (round (m + k) e') (round (m + k) e)
  rw [← cell_exact, ← cell_exact] at h1 h2
  have p := Zc_pos ω (m + k) e
  have p' := Zc_pos ω (m + k) e'
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ p', div_le_iff₀ p']
  constructor
  · nlinarith [mul_pos ε0 p']
  · have h3 : Zc ω (m + k) e ≤ Zc ω (m + k) e' / (1 - ε / 2 ^ 6) := by
      rw [le_div_iff₀ (by norm_num; linarith)]; linarith
    refine h3.trans ?_
    rw [div_le_iff₀ (by norm_num; linarith)]
    have h4 : 1 ≤ (ε + 1) * (1 - ε / 2 ^ 6) := by norm_num; nlinarith
    calc Zc ω (m + k) e' = Zc ω (m + k) e' * 1 := (mul_one _).symm
      _ ≤ Zc ω (m + k) e' * ((ε + 1) * (1 - ε / 2 ^ 6)) := mul_le_mul_of_nonneg_left h4 p'.le
      _ = _ := by ring

/-- **The fabric of flips forgets its edge**, at every stiffness, after a counted number of doublings. -/
theorem forgets {β : ℝ} (hβ : 1 ≤ β) : ∃ k : ℕ, (k : ℝ) ≤ 4 * β + 8 * Real.log β + 59 ∧ ∀ (m : ℕ) (e e' : Edge (m + k)),
    |Zc (wilson 2 (by linarith : 0 ≤ β)) (m + k) e / Zc (wilson 2 (by linarith : 0 ≤ β)) (m + k) e' - 1| ≤ (1 / 2) ^ (4 ^ m) := by
  obtain ⟨k, h1, h2⟩ := soft_after hβ
  exact ⟨k, h1, fun m e e' => same_edges h2 m e e'⟩

/-- **There is no stiffness at which it remembers.** -/
theorem forgets_all {β : ℝ} (hβ : 0 ≤ β) : ∃ k : ℕ, ∀ (m : ℕ) (e e' : Edge (m + k)), |Zc (wilson 2 hβ) (m + k) e / Zc (wilson 2 hβ) (m + k) e' - 1| ≤ (1 / 2) ^ (4 ^ m) := by
  obtain ⟨k, h⟩ := soft_after_all hβ
  exact ⟨k, fun m e e' => same_edges h m e e'⟩

/-- **The cost of a clog is not zero, at any stiffness**: what an edge of area `A = 4ⁿ` can still tell is at most `e^{−σA}`, `σ = log 2/4^k`, with the `k` of `forgets`. -/
theorem area_law {β : ℝ} (hβ : 1 ≤ β) : ∃ (k : ℕ) (σ : ℝ), (k : ℝ) ≤ 4 * β + 8 * Real.log β + 59 ∧ σ = Real.log 2 / 4 ^ k ∧ 0 < σ ∧ ∀ n, k ≤ n → ∀ e e' : Edge n,
    |Zc (wilson 2 (by linarith : 0 ≤ β)) n e / Zc (wilson 2 (by linarith : 0 ≤ β)) n e' - 1| ≤ Real.exp (-(σ * 4 ^ n)) := by
  obtain ⟨k, h1, h2⟩ := forgets hβ
  refine ⟨k, _, h1, rfl, div_pos (Real.log_pos one_lt_two) (by positivity), fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro e e'
  refine (h2 m e e').trans (le_of_eq ?_)
  have h3 : Real.log 2 / 4 ^ k * 4 ^ (m + k) = ((4 ^ m : ℕ) : ℝ) * Real.log 2 := by push_cast; rw [pow_add]; field_simp
  rw [h3, ← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]

/-! ## Light -/

/-- The same doubling for turns on a line. -/
def flatStep (f : ℝ → ℝ) : ℝ → ℝ := flatGlue (flatGlue fun y => f y ^ 4)

theorem flatGlue_mul (c : ℝ) (f : ℝ → ℝ) : flatGlue (fun y => c * f y) = fun x => c ^ 2 * flatGlue f x := by
  funext x
  unfold flatGlue
  rw [← integral_const_mul]
  congr 1; funext g; ring

theorem flatStep_mul (c : ℝ) (f : ℝ → ℝ) : flatStep (fun y => c * f y) = fun x => c ^ 16 * flatStep f x := by
  unfold flatStep
  have e : (fun y => (c * f y) ^ 4) = fun y => c ^ 4 * f y ^ 4 := by funext y; ring
  rw [e, flatGlue_mul, flatGlue_mul]
  funext x; ring

/-- **Light comes back from every doubling the same.** -/
theorem light_same {K : ℝ} (hK : 0 < K) : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ flatStep^[n] (flatW K) = fun x => C * flatW K x
  | 0 => ⟨1, one_pos, by funext x; simp⟩
  | n + 1 => by
    obtain ⟨C, hC, h⟩ := light_same hK n
    obtain ⟨D, hD, h2⟩ := light_stays hK
    refine ⟨C ^ 16 * D, by positivity, ?_⟩
    rw [iterate_succ_apply', h, flatStep_mul]
    funext x
    show C ^ 16 * flatGlue (flatGlue fun y => flatW K y ^ 4) x = _
    rw [h2, mul_assoc]

/-- **Light never forgets**: a turn `x` of the edge costs `K x²/2` at every size. -/
theorem light_remembers {K : ℝ} (hK : 0 < K) (n : ℕ) (x : ℝ) : flatStep^[n] (flatW K) x / flatStep^[n] (flatW K) 0 = Real.exp (-(K * x ^ 2 / 2)) := by
  obtain ⟨C, hC, h⟩ := light_same hK n
  rw [h]
  show C * flatW K x / (C * flatW K 0) = _
  rw [mul_div_mul_left _ _ hC.ne']
  unfold flatW
  simp

end RH.FractalFabric

end

#print axioms RH.FractalFabric.flip_heat
#print axioms RH.FractalFabric.forgets
#print axioms RH.FractalFabric.forgets_all
#print axioms RH.FractalFabric.area_law
#print axioms RH.FractalFabric.light_remembers
