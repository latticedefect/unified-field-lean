import Vendor.Whole.Jan01.AlmostEveryGap.Defs
import Vendor.Whole.Jan01.AlmostEveryGap.Fringes
import Vendor.Whole.Jan01.AlmostEveryGap.BrightFringes
import Vendor.Whole.Jan01.AlmostEveryGap.SingularSeries

/-!
# Prime pairs at almost every gap, part A4: the bright fringes' share of each gap

Tom, 2027-01-01: "Almost-every-gap pairs", "I think you're not seeing the heck waves and interference".

* **`bright_integral`**: the bright fringes carry, at gap `h`, `Σ_{q ≤ Q} μ(q)² c_q(h)/φ(q)² · (x − h)`, up to
  `C x^{11/4} log¹⁶ x` in mean square over `h ≤ x`.

On `[0, 1]` the bright set is the disjoint union of the closed arcs `A(q, a) = {|α − a/q| ≤ Q/(qx)}` at the reduced fractions
`a/q`, `1 ≤ q ≤ Q`, `0 ≤ a ≤ q` (`mem_arc_of_bright`, `arcs_disjoint`: two reduced fractions with denominators `≤ Q` are
`≥ 1/(qq')` apart, and `2Q² < x`). On `A(q, a)` the model is `M = μ(q)/φ(q) · T(α − a/q)` (`mdl`), so
`1_bright |S|² = f + G` on `[0, 1]`, `f = Σ 1_A (|S|² − |M|²)` (`fD`), `G = Σ 1_A |M|²` (`G`).

* The fringe error. `bessel` spreads `f` over the gaps: `Σ_h |∫ f e(−hα)|² ≤ ∫ |f|²`, and on each arc `bright_fringe` gives
  `||S|² − |M|²| ≤ E_q (E_q + 2x/φ(q))`, `E_q = 2C √(qx) log⁴ x · Q/q`; the arcs at `q` are at most `2φ(q)` of width `2Q/(qx)`,
  and `Σ 1/q² ≤ 2`: `∫ |f|² ≤ 256 (C⁴ + C²) x^{11/4} log¹⁶ x` (`energy_integral`, `energy_sum`).
* The model. `∫₀¹ G e(−hα) = Σ_q μ(q)² c_q(h)/φ(q)² · J_q(h)` (`model_integral`), by Hölder's formula
  `Σ_{(a,q)=1} e(−ah/q) = c_q(h)` (`holder`) and `J_q(h) = ∫_{|β| ≤ Q/(qx)} |T(β)|² e(−hβ) dβ`. The flat wave has
  `∫_{−1/2}^{1/2} |T|² e(−hβ) = x − h` and `|T(β)| ≤ 1/(2|β|)`, so `|J_q(h) − (x − h)| ≤ qx/(2Q)` (`tail_bound`); with A3's
  Rankin bound `Σ_q |μ² c_q(h)/φ²| √q ≤ e^S A(h)` and `Σ_{h ≤ x} A(h)² ≤ e^S x` the model's error has mean square
  `≤ e^{3S} x³/(4Q)` (`error_sum`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlmostEveryGap

open Complex

namespace MajorArcs

open MeasureTheory

/-! ### The wave `e(t)` -/

theorem ee_int (n : ℤ) : ee n = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * I * ((n : ℝ) : ℂ) = n * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem ee_natCast (n : ℕ) : ee n = 1 := by
  simpa using ee_int n

theorem ee_nat_mul (m : ℕ) (t : ℝ) : ee (m * t) = ee t ^ m := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exists_int_of_ee_eq_one {t : ℝ} (h : ee t = 1) : ∃ n : ℤ, t = n := by
  unfold ee at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) I_ne_zero
  have h3 : ((t : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    have e : (2 * (Real.pi : ℂ) * I) * (t : ℂ) = (2 * Real.pi * I) * ((n : ℝ) : ℂ) := by
      rw [hn]; push_cast; ring
    exact mul_left_cancel₀ h2 e
  exact_mod_cast h3

theorem continuous_ee_neg (c : ℝ) : Continuous fun α : ℝ => ee (-(c * α)) := by
  unfold ee
  fun_prop

/-! ### The flat wave -/

theorem continuous_flatWave (x : ℕ) : Continuous (flatWave x) := by
  unfold flatWave
  exact continuous_finsetSum _ fun n _ => Fringes.continuous_ee_mul _

theorem continuous_primeWave (x : ℕ) : Continuous (primeWave x) := by
  unfold primeWave
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (Fringes.continuous_ee_mul _)

theorem flatWave_add_one (x : ℕ) (β : ℝ) : flatWave x (β + 1) = flatWave x β := by
  unfold flatWave
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_add, mul_one, BrightFringes.ee_add, ee_natCast, mul_one]

theorem norm_flatWave_le (x : ℕ) (β : ℝ) : ‖flatWave x β‖ ≤ x := by
  refine (norm_sum_le _ _).trans ?_
  simp only [BrightFringes.norm_ee, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  simp

/-- The geometric sum: `T(β)(e(β) − 1) = e((x + 1)β) − e(β)`. -/
theorem flatWave_mul_sub (x : ℕ) (β : ℝ) :
    flatWave x β * (ee β - 1) = ee (((x + 1 : ℕ) : ℝ) * β) - ee β := by
  induction x with
  | zero => simp [flatWave]
  | succ m ih =>
    have h1 : flatWave (m + 1) β = flatWave m β + ee (((m + 1 : ℕ) : ℝ) * β) := by
      unfold flatWave
      rw [Finset.sum_Icc_succ_top (by omega)]
    have h2 : ee (((m + 1 + 1 : ℕ) : ℝ) * β) = ee (((m + 1 : ℕ) : ℝ) * β) * ee β := by
      rw [← BrightFringes.ee_add]
      congr 1
      push_cast
      ring
    rw [h1, add_mul, ih, h2]
    ring

/-- `2|β| ≤ |sin(πβ)|` for `|β| ≤ 1/2` (Jordan). -/
theorem two_abs_le_abs_sin {β : ℝ} (hβ : |β| ≤ 1 / 2) : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
  have hs : |Real.sin (Real.pi * β)| = |Real.sin (Real.pi * |β|)| := by
    rcases le_total 0 β with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_neg]
  rw [hs]
  have hpi := Real.pi_pos
  have h0 : 0 ≤ |β| := abs_nonneg β
  have h1 : Real.pi * |β| ≤ Real.pi / 2 := by nlinarith
  have h2 := Real.mul_le_sin (by positivity) h1
  have h3 : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by field_simp
  rw [h3] at h2
  rw [abs_of_nonneg (show 0 ≤ Real.sin (Real.pi * |β|) by linarith)]
  exact h2

/-- `|e(β) − 1| = 2|sin(πβ)| ≥ 4|β|` for `|β| ≤ 1/2`. -/
theorem four_abs_le_norm_ee_sub_one {β : ℝ} (hβ : |β| ≤ 1 / 2) : 4 * |β| ≤ ‖ee β - 1‖ := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * I * (β : ℂ) = I * ((2 * Real.pi * β : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * β / 2 = Real.pi * β by ring]
  linarith [two_abs_le_abs_sin hβ]

/-- **The flat wave off its peak**: `|T(β)| ≤ 1/(2|β|)` for `0 < |β| ≤ 1/2`. -/
theorem norm_flatWave_le_inv (x : ℕ) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖flatWave x β‖ ≤ 1 / (2 * |β|) := by
  have hb : 0 < |β| := abs_pos.mpr hβ0
  have h1 := congrArg (‖·‖) (flatWave_mul_sub x β)
  simp only [norm_mul] at h1
  have h2 : ‖ee (((x + 1 : ℕ) : ℝ) * β) - ee β‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [BrightFringes.norm_ee, BrightFringes.norm_ee]
    norm_num
  have h3 := four_abs_le_norm_ee_sub_one hβ
  have h4 : ‖flatWave x β‖ * (4 * |β|) ≤ 2 := by
    calc ‖flatWave x β‖ * (4 * |β|) ≤ ‖flatWave x β‖ * ‖ee β - 1‖ :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖ee (((x + 1 : ℕ) : ℝ) * β) - ee β‖ := h1
      _ ≤ 2 := h2
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem sq_norm_flatWave_le (x : ℕ) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖flatWave x β‖ ^ 2 ≤ 1 / 4 * β ^ (-2 : ℤ) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_flatWave_le_inv x hβ0 hβ) 2
  refine h.trans (le_of_eq ?_)
  rw [zpow_neg, zpow_ofNat, div_pow, mul_pow, sq_abs]
  ring

/-! ### The harmonics of the flat wave -/

theorem sq_norm_flatWave_mul (x h : ℕ) (α : ℝ) :
    ((‖flatWave x α‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α)) =
      ∑ m ∈ Finset.Icc 1 x, ∑ n ∈ Finset.Icc 1 x, ee ((((m : ℤ) - n - h : ℤ) : ℝ) * α) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', flatWave, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Fringes.conj_ee, ← Fringes.ee_add, ← Fringes.ee_add]
  congr 1
  push_cast
  ring

/-- **The `h`-th harmonic of the flat wave's intensity**: `∫₀¹ |T|² e(−hα) dα = x − h`. -/
theorem flat_harmonic (x h : ℕ) (hh : h ≤ x) :
    ∫ α in (0:ℝ)..1, ((‖flatWave x α‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α)) = (x : ℂ) - h := by
  have hterm : ∀ k : ℤ, Continuous fun α : ℝ => ee (k * α) := fun k => Fringes.continuous_ee_mul _
  simp_rw [sq_norm_flatWave_mul]
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    (continuous_finsetSum _ fun n _ => hterm _).intervalIntegrable 0 1]
  have inner : ∀ m : ℕ,
      ∫ α in (0:ℝ)..1, ∑ n ∈ Finset.Icc 1 x, ee ((((m : ℤ) - n - h : ℤ) : ℝ) * α)
        = ∑ n ∈ Finset.Icc 1 x, if m = n + h then (1 : ℂ) else 0 := by
    intro m
    rw [intervalIntegral.integral_finsetSum fun n _ => (hterm _).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fringes.integral_ee_int]
    by_cases hmn : m = n + h
    · simp [hmn]
    · have h0 : ((m : ℤ) - n - h) ≠ 0 := by omega
      simp [h0, hmn]
  simp_rw [inner]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq']
  have hfilter : (Finset.Icc 1 x).filter (fun n => n + h ∈ Finset.Icc 1 x) = Finset.Icc 1 (x - h) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hfilter]
  simp [Nat.cast_sub hh]

theorem continuous_flatIntegrand (x h : ℕ) :
    Continuous fun β : ℝ => ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β)) :=
  (Complex.continuous_ofReal.comp ((continuous_norm.comp (continuous_flatWave x)).pow 2)).mul
    (continuous_ee_neg _)

theorem flat_harmonic_half (x h : ℕ) (hh : h ≤ x) :
    ∫ β in (-(1 / 2) : ℝ)..(1 / 2), ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β)) = (x : ℂ) - h := by
  have hper : Function.Periodic
      (fun β : ℝ => ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β))) 1 := by
    intro β
    simp only
    rw [flatWave_add_one, show -((h : ℝ) * (β + 1)) = -(h * β) + ((-(h : ℤ) : ℤ) : ℝ) by push_cast; ring,
      BrightFringes.ee_add, ee_int, mul_one]
  have := hper.intervalIntegral_add_eq (-(1 / 2)) 0
  rw [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at this
  rw [this, flat_harmonic x h hh]

/-- `J_δ(h) = ∫_{−δ}^{δ} |T(β)|² e(−hβ) dβ`: the flat wave's `h`-th harmonic seen through a window of half-width `δ`. -/
def Jq (x : ℕ) (δ : ℝ) (h : ℕ) : ℂ :=
  ∫ β in (-δ)..δ, ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β))

theorem norm_flatIntegrand (x h : ℕ) (β : ℝ) :
    ‖((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β))‖ = ‖flatWave x β‖ ^ 2 := by
  rw [norm_mul, BrightFringes.norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

theorem integral_inv_sq_right {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∫ t in δ..(1 / 2), 1 / 4 * t ^ (-2 : ℤ) = 1 / 4 * (1 / δ - 2) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc δ (1 / 2) := by
    rw [Set.uIcc_of_le hδ2]
    intro h
    exact absurd h.1 (not_le.mpr hδ)
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num
  ring

theorem integral_inv_sq_left {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∫ t in (-(1 / 2) : ℝ)..(-δ), 1 / 4 * t ^ (-2 : ℤ) = 1 / 4 * (1 / δ - 2) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (-(1 / 2)) (-δ) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.2]
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  norm_num
  ring

/-- **The window's tail**: `|J_δ(h) − (x − h)| ≤ 1/(2δ)`, from `|T(β)|² ≤ 1/(4β²)` off the window. -/
theorem tail_bound (x h : ℕ) (hh : h ≤ x) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ‖Jq x δ h - ((x : ℂ) - h)‖ ≤ 1 / (2 * δ) := by
  have hc := continuous_flatIntegrand x h
  have hii : ∀ a b : ℝ, IntervalIntegrable
      (fun β : ℝ => ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β))) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hsplit : ((x : ℂ) - h) =
      (∫ β in (-(1 / 2) : ℝ)..(-δ), ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β))) + Jq x δ h +
        ∫ β in δ..(1 / 2), ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β)) := by
    rw [← flat_harmonic_half x h hh, Jq, intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  rw [hsplit]
  set P := ∫ β in (-(1 / 2) : ℝ)..(-δ), ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β)) with hP
  set R := ∫ β in δ..(1 / 2), ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β)) with hR
  have e : Jq x δ h - (P + Jq x δ h + R) = -(P + R) := by ring
  rw [e, norm_neg]
  have hPb : ‖P‖ ≤ 1 / 4 * (1 / δ - 2) := by
    rw [hP, ← integral_inv_sq_left hδ hδ2]
    have h0 : (0 : ℝ) ∉ Set.uIcc (-(1 / 2)) (-δ) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro h
      linarith [h.2]
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun t ht => ?_) ((intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul _)
    rw [norm_flatIntegrand]
    refine sq_norm_flatWave_le x ?_ ?_
    · exact ne_of_lt (by linarith [ht.2])
    · rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
  have hRb : ‖R‖ ≤ 1 / 4 * (1 / δ - 2) := by
    rw [hR, ← integral_inv_sq_right hδ hδ2]
    have h0 : (0 : ℝ) ∉ Set.uIcc δ (1 / 2) := by
      rw [Set.uIcc_of_le hδ2]
      intro h
      exact absurd h.1 (not_le.mpr hδ)
    refine intervalIntegral.norm_integral_le_of_norm_le hδ2
      (Filter.Eventually.of_forall fun t ht => ?_) ((intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul _)
    rw [norm_flatIntegrand]
    refine sq_norm_flatWave_le x ?_ ?_
    · exact ne_of_gt (by linarith [ht.1])
    · rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
  have hsum : 1 / 4 * (1 / δ - 2) + 1 / 4 * (1 / δ - 2) = 1 / (2 * δ) - 1 := by
    field_simp
    ring
  calc ‖P + R‖ ≤ ‖P‖ + ‖R‖ := norm_add_le _ _
    _ ≤ 1 / 4 * (1 / δ - 2) + 1 / 4 * (1 / δ - 2) := add_le_add hPb hRb
    _ ≤ 1 / (2 * δ) := by linarith

/-! ### The arcs -/

/-- The half-width of the arcs at denominator `q`: `Q/(qx)`. -/
def δq (x q : ℕ) : ℝ := (arcQ x : ℝ) / (q * x)

/-- The closed arc `|α − a/q| ≤ Q/(qx)`. -/
def arc (x q a : ℕ) : Set ℝ := Set.Icc ((a : ℝ) / q - δq x q) ((a : ℝ) / q + δq x q)

/-- The model on the arc at `a/q`: `μ(q)/φ(q) · T(α − a/q)`. -/
def mdl (x q a : ℕ) (α : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * flatWave x (α - a / q)

/-- The numerators `0 ≤ a ≤ q` prime to `q` (at `q = 1`: `0` and `1`, the two ends of `[0, 1]`). -/
def Aq (q : ℕ) : Finset ℕ := (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q)

/-- The reduced fractions `a/q` with `1 ≤ q ≤ Q` and `0 ≤ a ≤ q`. -/
def idx (x : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 (arcQ x)).sigma fun q => Aq q

theorem mem_idx {x : ℕ} {p : Σ _ : ℕ, ℕ} :
    p ∈ idx x ↔ (1 ≤ p.1 ∧ p.1 ≤ arcQ x) ∧ p.2 ≤ p.1 ∧ Nat.Coprime p.2 p.1 := by
  simp only [idx, Aq, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range,
    Nat.lt_add_one_iff]

theorem sixteen_le {x : ℕ} (hx : 16 ≤ x) : (16 : ℝ) ≤ x := by exact_mod_cast hx

theorem rpow_quarter_pow (x : ℕ) : ((x : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
  norm_num

theorem arcQ_le_rpow (x : ℕ) : (arcQ x : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) :=
  Nat.floor_le (by positivity)

theorem rpow_lt_arcQ_add_one (x : ℕ) : (x : ℝ) ^ (1 / 4 : ℝ) < arcQ x + 1 :=
  Nat.lt_floor_add_one _

theorem two_le_rpow_quarter {x : ℕ} (hx : 16 ≤ x) : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
  have h : (2 : ℝ) ^ 4 ≤ ((x : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [rpow_quarter_pow]
    have : (16 : ℝ) ≤ x := by exact_mod_cast hx
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h

theorem two_le_arcQ {x : ℕ} (hx : 16 ≤ x) : 2 ≤ arcQ x :=
  Nat.le_floor (by exact_mod_cast two_le_rpow_quarter hx)

theorem arcQ_pow_four_le (x : ℕ) : (arcQ x : ℝ) ^ 4 ≤ x := by
  rw [← rpow_quarter_pow x]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (arcQ_le_rpow x) 4

/-- `2Q² < x` and `2Q ≤ x`. -/
theorem arcQ_sep {x : ℕ} (hx : 16 ≤ x) : 2 * (arcQ x : ℝ) ^ 2 < x ∧ 2 * (arcQ x : ℝ) ≤ x := by
  have h2 : (2 : ℝ) ≤ arcQ x := by exact_mod_cast two_le_arcQ hx
  have h4 := arcQ_pow_four_le x
  have hsq : (4 : ℝ) ≤ (arcQ x : ℝ) ^ 2 := by nlinarith
  have h44 : 4 * (arcQ x : ℝ) ^ 2 ≤ (arcQ x : ℝ) ^ 4 := by nlinarith
  constructor <;> nlinarith

theorem bright_of_mem_arc {x : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ idx x) {α : ℝ} (hα : α ∈ arc x p.1 p.2) :
    IsBright x α := by
  rw [mem_idx] at hp
  refine ⟨p.1, (p.2 : ℤ), hp.1.1, hp.1.2, ?_⟩
  simp only [arc, δq, Set.mem_Icc] at hα
  rw [abs_le]
  push_cast
  constructor <;> linarith [hα.1, hα.2]

/-- **Bright means on a reduced arc**: for `α ∈ [0, 1]` bright, `α` is on the arc of a reduced `a/q`, `0 ≤ a ≤ q`. -/
theorem mem_arc_of_bright {x : ℕ} (hx : 16 ≤ x) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hb : IsBright x α) :
    ∃ p ∈ idx x, α ∈ arc x p.1 p.2 := by
  obtain ⟨q, a, hq1, hqQ, habs⟩ := hb
  obtain ⟨-, hQx⟩ := arcQ_sep hx
  have hQ2 : (2 : ℝ) ≤ arcQ x := by exact_mod_cast two_le_arcQ hx
  have hxr : (0 : ℝ) < x := by linarith
  have hQ0 : (0 : ℝ) ≤ arcQ x := Nat.cast_nonneg _
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  obtain ⟨g, a', n', hg0, hgcd, ha, hq⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right a hq0)
  have hn'0 : 0 < n' := by
    have : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
    rw [hq] at this
    exact pos_of_mul_pos_left this (by exact_mod_cast hg0.le)
  obtain ⟨q', rfl⟩ : ∃ q' : ℕ, n' = q' := ⟨n'.toNat, (Int.toNat_of_nonneg hn'0.le).symm⟩
  have hq'1 : 1 ≤ q' := by exact_mod_cast hn'0
  have hq'q : q' ≤ q := by
    have h1 : (q' : ℤ) ≤ q := by
      rw [hq]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hg0)
    exact_mod_cast h1
  have hq'r : (0 : ℝ) < q' := by exact_mod_cast hq'1
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have hfrac : (a : ℝ) / q = (a' : ℝ) / q' := by
    have h1 : (a : ℝ) = a' * g := by rw [ha]; push_cast; ring
    have h2 : (q : ℝ) = q' * g := by
      have := congrArg (Int.cast : ℤ → ℝ) hq
      push_cast at this
      exact this
    rw [h1, h2, mul_div_mul_right _ _ hgr.ne']
  have hδ : (arcQ x : ℝ) / (q * x) ≤ (arcQ x : ℝ) / (q' * x) := by
    apply div_le_div_of_nonneg_left hQ0 (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq'q) hxr.le
  rw [hfrac] at habs
  have habs' := abs_le.mp (habs.trans hδ)
  obtain ⟨hα0, hα1⟩ := hα
  have hQq : (arcQ x : ℝ) / (q' * x) < 1 / q' := by
    rw [div_lt_div_iff₀ (by positivity) hq'r]
    nlinarith
  have hlo : -(1 : ℝ) / q' < (a' : ℝ) / q' := by
    have : -(1 : ℝ) / q' = -(1 / q') := by ring
    rw [this]
    linarith [habs'.2]
  have hhi : (a' : ℝ) / q' < ((q' : ℝ) + 1) / q' := by
    have : ((q' : ℝ) + 1) / q' = 1 + 1 / q' := by field_simp
    rw [this]
    linarith [habs'.1]
  rw [div_lt_div_iff_of_pos_right hq'r] at hlo hhi
  have ha'0 : 0 ≤ a' := by
    have : (-1 : ℤ) < a' := by exact_mod_cast hlo
    omega
  have ha'q : a' ≤ q' := by
    have : a' < (q' : ℤ) + 1 := by exact_mod_cast hhi
    omega
  obtain ⟨a'', rfl⟩ : ∃ a'' : ℕ, a' = a'' := ⟨a'.toNat, (Int.toNat_of_nonneg ha'0).symm⟩
  refine ⟨⟨q', a''⟩, ?_, ?_⟩
  · rw [mem_idx]
    refine ⟨⟨hq'1, hq'q.trans hqQ⟩, by exact_mod_cast ha'q, ?_⟩
    have h := hgcd
    rw [Int.gcd_natCast_natCast] at h
    exact h
  · simp only [arc, δq, Set.mem_Icc]
    push_cast at habs'
    constructor <;> linarith [habs'.1, habs'.2]

/-- Two fractions with `a q' < a' q` and denominators `≤ Q` are too far apart to share a point of their arcs when `2Q² < x`. -/
theorem sep_false {x Q q q' a a' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (hqQ : q ≤ Q) (hq'Q : q' ≤ Q)
    (hsep : 2 * (Q : ℝ) ^ 2 < x) (hlt : a * q' < a' * q) {α : ℝ}
    (h1 : α ≤ (a : ℝ) / q + (Q : ℝ) / (q * x)) (h2 : (a' : ℝ) / q' - (Q : ℝ) / (q' * x) ≤ α) : False := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'r : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hxr : (0 : ℝ) < x := by nlinarith [sq_nonneg (Q : ℝ)]
  have hq0 : (q : ℝ) ≠ 0 := hqr.ne'
  have hq'0 : (q' : ℝ) ≠ 0 := hq'r.ne'
  have hx0 : (x : ℝ) ≠ 0 := hxr.ne'
  have hlt' : (a : ℝ) * q' + 1 ≤ a' * q := by exact_mod_cast hlt
  have key : (a' : ℝ) / q' - (a : ℝ) / q ≤ (Q : ℝ) / (q * x) + (Q : ℝ) / (q' * x) := by linarith
  have e1 : ((a' : ℝ) / q' - (a : ℝ) / q) * (q * q' * x) = (a' * q - a * q') * x := by
    field_simp
  have e2 : ((Q : ℝ) / (q * x) + (Q : ℝ) / (q' * x)) * (q * q' * x) = Q * q' + Q * q := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ q * q' * x)
  rw [e1, e2] at h3
  have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hq'Qr : (q' : ℝ) ≤ Q := by exact_mod_cast hq'Q
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQq : (Q : ℝ) * q' + Q * q ≤ 2 * Q ^ 2 := by nlinarith
  have h4 : (x : ℝ) ≤ ((a' : ℝ) * q - a * q') * x := le_mul_of_one_le_left hxr.le (by linarith)
  linarith

/-- **The arcs are disjoint**: a point on the arcs of two reduced fractions `a/q`, `a'/q'` (`q, q' ≤ Q`) has `a/q = a'/q'`. -/
theorem arcs_disjoint {x : ℕ} (hx : 16 ≤ x) {p p' : Σ _ : ℕ, ℕ} (hp : p ∈ idx x) (hp' : p' ∈ idx x)
    {α : ℝ} (h1 : α ∈ arc x p.1 p.2) (h2 : α ∈ arc x p'.1 p'.2) : p = p' := by
  obtain ⟨q, a⟩ := p
  obtain ⟨q', a'⟩ := p'
  rw [mem_idx] at hp hp'
  dsimp only at hp hp' h1 h2
  obtain ⟨⟨hq1, hqQ⟩, -, hcop⟩ := hp
  obtain ⟨⟨hq1', hqQ'⟩, -, hcop'⟩ := hp'
  have hsep := (arcQ_sep hx).1
  simp only [arc, δq, Set.mem_Icc] at h1 h2
  have key : a * q' = a' * q := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact sep_false hq1 hq1' hqQ hqQ' hsep hlt h1.2 h2.1
    · exact sep_false hq1' hq1 hqQ' hqQ hsep hlt h2.2 h1.1
  have hdvd1 : q ∣ q' := by
    have : q ∣ q' * a := ⟨a', by rw [mul_comm q' a, key, mul_comm]⟩
    exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right this
  have hdvd2 : q' ∣ q := by
    have : q' ∣ q * a' := ⟨a, by rw [mul_comm q a', ← key, mul_comm]⟩
    exact (Nat.Coprime.symm hcop').dvd_of_dvd_mul_right this
  have hqq : q = q' := Nat.dvd_antisymm hdvd1 hdvd2
  subst hqq
  have haa : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) key
  subst haa
  rfl

theorem sum_indicator_single {x : ℕ} (hx : 16 ≤ x) {p : Σ _ : ℕ, ℕ} (hp : p ∈ idx x) {α : ℝ}
    (hα : α ∈ arc x p.1 p.2) {E : Type*} [AddCommMonoid E] (F : (Σ _ : ℕ, ℕ) → ℝ → E) :
    ∑ p' ∈ idx x, (arc x p'.1 p'.2).indicator (F p') α = F p α := by
  rw [Finset.sum_eq_single p]
  · exact Set.indicator_of_mem hα _
  · intro p' hp' hne
    exact Set.indicator_of_notMem (fun h => hne (arcs_disjoint hx hp' hp h hα)) _
  · intro h
    exact absurd hp h

theorem sum_indicator_zero {x : ℕ} {α : ℝ} (hα : ∀ p ∈ idx x, α ∉ arc x p.1 p.2)
    {E : Type*} [AddCommMonoid E] (F : (Σ _ : ℕ, ℕ) → ℝ → E) :
    ∑ p' ∈ idx x, (arc x p'.1 p'.2).indicator (F p') α = 0 :=
  Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (hα p hp) _

/-! ### The decomposition `1_bright |S|² = f + G` on `[0, 1]` -/

/-- `f = Σ_arcs 1_A (|S|² − |M|²)`: the prime wave's intensity minus the model's, on the bright fringes. -/
def fD (x : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ idx x, (arc x p.1 p.2).indicator
    (fun α => ((‖primeWave x α‖ ^ 2 - ‖mdl x p.1 p.2 α‖ ^ 2 : ℝ) : ℂ)) α

/-- `G = Σ_arcs 1_A |M|²`: the model's intensity on the bright fringes. -/
def G (x : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ idx x, (arc x p.1 p.2).indicator (fun α => ((‖mdl x p.1 p.2 α‖ ^ 2 : ℝ) : ℂ)) α

theorem continuous_mdl (x q a : ℕ) : Continuous (mdl x q a) := by
  unfold mdl
  exact continuous_const.mul ((continuous_flatWave x).comp (continuous_id.sub continuous_const))

theorem continuous_fDterm (x q a : ℕ) :
    Continuous fun α => ((‖primeWave x α‖ ^ 2 - ‖mdl x q a α‖ ^ 2 : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp
    (((continuous_norm.comp (continuous_primeWave x)).pow 2).sub
      ((continuous_norm.comp (continuous_mdl x q a)).pow 2))

theorem continuous_Gterm (x q a : ℕ) : Continuous fun α => ((‖mdl x q a α‖ ^ 2 : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp ((continuous_norm.comp (continuous_mdl x q a)).pow 2)

open Classical in
theorem integrand_eq {x : ℕ} (hx : 16 ≤ x) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (if IsBright x α then ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) else 0) = fD x α + G x α := by
  by_cases hex : ∃ p ∈ idx x, α ∈ arc x p.1 p.2
  · obtain ⟨p, hp, hαp⟩ := hex
    rw [if_pos (bright_of_mem_arc hp hαp), fD, G,
      sum_indicator_single hx hp hαp
        (fun p α => ((‖primeWave x α‖ ^ 2 - ‖mdl x p.1 p.2 α‖ ^ 2 : ℝ) : ℂ)),
      sum_indicator_single hx hp hαp (fun p α => ((‖mdl x p.1 p.2 α‖ ^ 2 : ℝ) : ℂ))]
    push_cast
    ring
  · push Not at hex
    have hb : ¬ IsBright x α := fun hb => by
      obtain ⟨p, hp, h⟩ := mem_arc_of_bright hx hα hb
      exact hex p hp h
    rw [if_neg hb, fD, G, sum_indicator_zero hex, sum_indicator_zero hex, add_zero]

theorem ii_indicator {g : ℝ → ℂ} (hg : Continuous g) {s : Set ℝ} (hs : MeasurableSet s) (a b : ℝ) :
    IntervalIntegrable (s.indicator g) volume a b := by
  have h := hg.intervalIntegrable (μ := volume) a b
  exact ⟨h.1.indicator hs, h.2.indicator hs⟩

theorem ii_sum_indicator {x : ℕ} (F : (Σ _ : ℕ, ℕ) → ℝ → ℂ) (hF : ∀ p, Continuous (F p)) (a b : ℝ) :
    IntervalIntegrable (fun α => ∑ p ∈ idx x, (arc x p.1 p.2).indicator (F p) α) volume a b := by
  have := IntervalIntegrable.sum (idx x) (f := fun p => (arc x p.1 p.2).indicator (F p)) (μ := volume)
    (a := a) (b := b) (fun p _ => ii_indicator (hF p) measurableSet_Icc a b)
  convert this using 1
  ext α
  simp [Finset.sum_apply]

open Classical in
theorem integral_split {x : ℕ} (hx : 16 ≤ x) (h : ℕ) :
    ∫ α in (0:ℝ)..1, (if IsBright x α then ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) else 0) * ee (-(h * α)) =
      (∫ α in (0:ℝ)..1, fD x α * ee (-(h * α))) + ∫ α in (0:ℝ)..1, G x α * ee (-(h * α)) := by
  have hf : IntervalIntegrable (fun α => fD x α * ee (-(h * α))) volume 0 1 :=
    (ii_sum_indicator _ (fun p => continuous_fDterm x p.1 p.2) 0 1).mul_continuousOn
      (continuous_ee_neg _).continuousOn
  have hg : IntervalIntegrable (fun α => G x α * ee (-(h * α))) volume 0 1 :=
    (ii_sum_indicator _ (fun p => continuous_Gterm x p.1 p.2) 0 1).mul_continuousOn
      (continuous_ee_neg _).continuousOn
  rw [← intervalIntegral.integral_add hf hg]
  refine intervalIntegral.integral_congr fun α hα => ?_
  rw [Set.uIcc_of_le zero_le_one] at hα
  rw [integrand_eq hx hα, add_mul]

/-! ### The model's share: Hölder's formula and the arcs' integrals -/

/-- `Σ_{1 ≤ m ≤ M} e(−hm/M) = M` if `M ∣ h`, else `0`. -/
theorem geom_ee {M : ℕ} (hM : M ≠ 0) (h : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ee (-(h * ((m : ℝ) / M))) = if M ∣ h then (M : ℂ) else 0 := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hpow : ∀ m : ℕ, ee (-(h * ((m : ℝ) / M))) = ee (-((h : ℝ) / M)) ^ m := by
    intro m
    rw [← ee_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have h1 : ee (-((h : ℝ) / M)) = 1 := by
      rw [show -((h : ℝ) / M) = ((-(k : ℤ) : ℤ) : ℝ) by rw [hk]; push_cast; field_simp]
      exact ee_int _
    simp [h1]
  · have hζ1 : ee (-((h : ℝ) / M)) ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := exists_int_of_ee_eq_one h1
      apply hdvd
      have h2 : (h : ℝ) = M * (-n) := by
        have : (h : ℝ) / M = -n := by linarith
        rw [div_eq_iff hMr] at this
        linarith
      have h3 : (h : ℤ) = M * (-n) := by exact_mod_cast h2
      exact Int.natCast_dvd_natCast.mp ⟨-n, h3⟩
    have hζM : ee (-((h : ℝ) / M)) ^ M = 1 := by
      rw [← ee_nat_mul, show (M : ℝ) * -((h : ℝ) / M) = ((-(h : ℤ) : ℤ) : ℝ) by push_cast; field_simp]
      exact ee_int _
    have hI : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hI, Finset.sum_Ico_eq_sum_range, show M + 1 - 1 = M by omega]
    simp_rw [pow_add, pow_one, ← Finset.mul_sum]
    rw [geom_sum_eq hζ1, hζM, sub_self, zero_div, mul_zero]

/-- **Hölder's formula**: `Σ_{1 ≤ a ≤ q, (a, q) = 1} e(−ah/q) = Σ_{d ∣ (q, h)} μ(q/d) d = c_q(h)`. -/
theorem holder (q h : ℕ) (hq : q ≠ 0) :
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), ee (-(h * ((a : ℝ) / q))) =
      (ramanujanSum q h : ℂ) := by
  rw [Finset.sum_filter]
  have h1 : ∀ n ∈ Finset.Icc 1 q, (if Nat.Coprime n q then ee (-(h * ((n : ℝ) / q))) else 0) =
      ∑ d ∈ (Nat.gcd n q).divisors, (ArithmeticFunction.moebius d : ℂ) * ee (-(h * ((n : ℝ) / q))) := by
    intro n _
    rw [← Finset.sum_mul, BrightFringes.sum_moebius_gcd_divisors]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, BrightFringes.sum_Icc_gcd_divisors_comm hq]
  have h2 : ∀ d ∈ q.divisors, ∑ k ∈ Finset.Icc 1 q with d ∣ k,
      (ArithmeticFunction.moebius d : ℂ) * ee (-(h * ((k : ℝ) / q))) =
        (ArithmeticFunction.moebius d : ℂ) * (if q / d ∣ h then ((q / d : ℕ) : ℂ) else 0) := by
    intro d hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    obtain ⟨M, hM⟩ := Nat.dvd_of_mem_divisors hd
    have hM0 : M ≠ 0 := by
      rintro rfl
      simp at hM
      exact hq hM
    rw [BrightFringes.sum_filter_dvd_Icc hd0, ← Finset.mul_sum]
    have hqd : q / d = M := by rw [hM, Nat.mul_div_cancel_left M (Nat.pos_of_ne_zero hd0)]
    have h3 : ∀ m : ℕ, ee (-(h * (((d * m : ℕ) : ℝ) / q))) = ee (-(h * ((m : ℝ) / M))) := by
      intro m
      congr 1
      have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM0
      rw [hM]
      push_cast
      field_simp
    simp_rw [hqd, h3, geom_ee hM0]
  rw [Finset.sum_congr rfl h2]
  have h4 : ∀ d ∈ q.divisors,
      (ArithmeticFunction.moebius d : ℂ) * (if q / d ∣ h then ((q / d : ℕ) : ℂ) else 0) =
        (fun e => (ArithmeticFunction.moebius (q / e) : ℂ) * (if e ∣ h then (e : ℂ) else 0)) (q / d) := by
    intro d hd
    simp only
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq]
  rw [Finset.sum_congr rfl h4,
    Nat.sum_div_divisors q (fun e => (ArithmeticFunction.moebius (q / e) : ℂ) * (if e ∣ h then (e : ℂ) else 0))]
  rw [ramanujanSum]
  push_cast
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff, hq,
    false_and, not_false_eq_true, and_true]

theorem Aq_eq {q : ℕ} (hq : 2 ≤ q) : Aq q = (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q) := by
  ext a
  simp only [Aq, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, by omega⟩, h2⟩
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · rw [Nat.coprime_zero_left] at h2
      omega
    · exact hpos
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨by omega, h3⟩

/-- The integral over `[0, 1]` of `g` on a closed interval `[l, u]` meeting `[0, 1]`. -/
theorem integral01_indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) {l u : ℝ}
    (hlu : l ≤ u) (hl1 : l ≤ 1) (hu0 : 0 ≤ u) :
    ∫ α in (0:ℝ)..1, (Set.Icc l u).indicator g α = ∫ α in (max 0 l)..(min 1 u), g α := by
  have hLU : max 0 l ≤ min 1 u := max_le (le_min zero_le_one hu0) (le_min hl1 hlu)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, intervalIntegral.integral_of_le hLU]
  rcases le_or_gt l 0 with hl | hl
  · have hs : Set.Icc l u ∩ Set.Ioc 0 1 = Set.Ioc (max 0 l) (min 1 u) := by
      rw [max_eq_left hl]
      ext α
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, le_min_iff]
      constructor
      · rintro ⟨⟨_, h2⟩, h3, h4⟩
        exact ⟨h3, h4, h2⟩
      · rintro ⟨h3, h4, h2⟩
        exact ⟨⟨by linarith, h2⟩, h3, h4⟩
    rw [hs]
  · have hs : Set.Icc l u ∩ Set.Ioc 0 1 = Set.Icc (max 0 l) (min 1 u) := by
      rw [max_eq_right hl.le]
      ext α
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, le_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, _, h4⟩
        exact ⟨h1, h4, h2⟩
      · rintro ⟨h1, h4, h2⟩
        exact ⟨⟨h1, h2⟩, by linarith, h4⟩
    rw [hs, integral_Icc_eq_integral_Ioc]

/-- **The model on one arc**: `∫_{c−δ}^{c+δ} |κ T(α − c)|² e(−hα) dα = |κ|² e(−hc) J_δ(h)`. -/
theorem shift_integral (x h : ℕ) (κ : ℂ) (c δ : ℝ) :
    ∫ α in (c - δ)..(c + δ), ((‖κ * flatWave x (α - c)‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α)) =
      ((‖κ‖ ^ 2 : ℝ) : ℂ) * ee (-(h * c)) * Jq x δ h := by
  have hs := intervalIntegral.integral_comp_add_right
    (fun α => ((‖κ * flatWave x (α - c)‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α))) (a := -δ) (b := δ) c
  beta_reduce at hs
  rw [show -δ + c = c - δ by ring, show δ + c = c + δ by ring] at hs
  rw [← hs, Jq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun β _ => ?_
  simp only [add_sub_cancel_right]
  rw [norm_mul, mul_pow, show -((h : ℝ) * (β + c)) = -(h * β) + -(h * c) by ring, BrightFringes.ee_add]
  push_cast
  ring

/-- **The arcs at denominator `q`**: together they carry `μ(q)² c_q(h)/φ(q)² · J_q(h)` of the `h`-th harmonic. -/
theorem arcs_at_q {x : ℕ} (hx : 16 ≤ x) {q : ℕ} (hq : q ∈ Finset.Icc 1 (arcQ x)) (h : ℕ) :
    ∑ a ∈ Aq q, ∫ α in (0:ℝ)..1, (arc x q a).indicator
      (fun α => ((‖mdl x q a α‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α))) α =
      (fringeTerm q h : ℂ) * Jq x (δq x q) h := by
  rw [Finset.mem_Icc] at hq
  obtain ⟨-, hQx⟩ := arcQ_sep hx
  have hQ2 : (2 : ℝ) ≤ arcQ x := by exact_mod_cast two_le_arcQ hx
  have hxr : (0 : ℝ) < x := by linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq.1
  have hδ0 : 0 < δq x q := by
    unfold δq
    have : (0 : ℝ) < arcQ x := by linarith
    positivity
  have hδq : δq x q ≤ 1 / q := by
    unfold δq
    rw [div_le_div_iff₀ (by positivity) hqr]
    nlinarith
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · -- `q = 1`: the two ends of `[0, 1]`
    have hq1 : q = 1 := by omega
    subst hq1
    have hδ1 : δq x 1 ≤ 1 := by simpa using hδq
    have hA : Aq 1 = {0, 1} := by decide
    have hm : ∀ (a : ℕ) (α : ℝ), mdl x 1 a α = flatWave x (α - a) := by
      intro a α
      simp [mdl]
    rw [hA, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp only [hm, arc, Nat.cast_zero, Nat.cast_one, div_one, zero_sub, zero_add, sub_zero]
    have hlu0 : -δq x 1 ≤ δq x 1 := by linarith
    have hl0 : -δq x 1 ≤ 1 := by linarith
    have hlu1 : 1 - δq x 1 ≤ 1 + δq x 1 := by linarith
    have hl1 : 1 - δq x 1 ≤ 1 := by linarith
    have hu1 : (0 : ℝ) ≤ 1 + δq x 1 := by linarith
    rw [integral01_indicator _ hlu0 hl0 hδ0.le, integral01_indicator _ hlu1 hl1 hu1,
      max_eq_left (show -δq x 1 ≤ 0 by linarith), min_eq_right hδ1,
      max_eq_right (show (0 : ℝ) ≤ 1 - δq x 1 by linarith), min_eq_left (show (1 : ℝ) ≤ 1 + δq x 1 by linarith)]
    have hshift : ∫ α in (1 - δq x 1)..1, ((‖flatWave x (α - 1)‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α)) =
        ∫ β in (-δq x 1)..0, ((‖flatWave x β‖ ^ 2 : ℝ) : ℂ) * ee (-(h * β)) := by
      have hs := intervalIntegral.integral_comp_add_right
        (fun α => ((‖flatWave x (α - 1)‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α))) (a := -δq x 1) (b := 0) 1
      beta_reduce at hs
      rw [show -δq x 1 + 1 = 1 - δq x 1 by ring, zero_add] at hs
      rw [← hs]
      refine intervalIntegral.integral_congr fun β _ => ?_
      simp only [add_sub_cancel_right]
      rw [show -((h : ℝ) * (β + 1)) = -(h * β) + ((-(h : ℤ) : ℤ) : ℝ) by push_cast; ring,
        BrightFringes.ee_add, ee_int, mul_one]
    have hc := continuous_flatIntegrand x h
    rw [hshift, SingularSeries.fringeTerm_one, Complex.ofReal_one, one_mul, Jq, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  · -- `q ≥ 2`: every arc inside `[0, 1]`
    have hterm : ∀ a ∈ Aq q, ∫ α in (0:ℝ)..1, (arc x q a).indicator
        (fun α => ((‖mdl x q a α‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α))) α =
        ((‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          ee (-(h * ((a : ℝ) / q))) * Jq x (δq x q) h := by
      intro a ha
      rw [Aq_eq hq2, Finset.mem_filter, Finset.mem_Icc] at ha
      have haq : a ≠ q := by
        rintro rfl
        rw [Nat.coprime_self] at ha
        omega
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1.1
      have haq' : (a : ℝ) + 1 ≤ q := by exact_mod_cast (show a + 1 ≤ q by omega)
      have hl : 0 ≤ (a : ℝ) / q - δq x q := by
        have : (a : ℝ) / q - 1 / q = (a - 1) / q := by ring
        have h0 : 0 ≤ ((a : ℝ) - 1) / q := div_nonneg (by linarith) hqr.le
        linarith
      have hu : (a : ℝ) / q + δq x q ≤ 1 := by
        have : (a : ℝ) / q + 1 / q = (a + 1) / q := by ring
        have h0 : ((a : ℝ) + 1) / q ≤ 1 := (div_le_one hqr).mpr haq'
        linarith
      have hlu : (a : ℝ) / q - δq x q ≤ (a : ℝ) / q + δq x q := by linarith
      unfold arc
      rw [integral01_indicator _ hlu (by linarith) (by linarith), max_eq_right hl, min_eq_right hu]
      unfold mdl
      exact shift_integral x h _ _ _
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum, Aq_eq hq2, holder q h (by omega)]
    have hκ : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ^ 2 =
        ((ArithmeticFunction.moebius q : ℝ)) ^ 2 / (q.totient : ℝ) ^ 2 := by
      rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, div_pow, sq_abs]
    rw [hκ, fringeTerm]
    push_cast
    ring

/-- **The model's share of gap `h`**: `∫₀¹ G e(−hα) dα = Σ_{q ≤ Q} μ(q)² c_q(h)/φ(q)² · J_q(h)`. -/
theorem model_integral {x : ℕ} (hx : 16 ≤ x) (h : ℕ) :
    ∫ α in (0:ℝ)..1, G x α * ee (-(h * α)) =
      ∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * Jq x (δq x q) h := by
  have e : ∀ α, G x α * ee (-(h * α)) = ∑ p ∈ idx x, (arc x p.1 p.2).indicator
      (fun α => ((‖mdl x p.1 p.2 α‖ ^ 2 : ℝ) : ℂ) * ee (-(h * α))) α := by
    intro α
    rw [G, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hα : α ∈ arc x p.1 p.2
    · rw [Set.indicator_of_mem hα, Set.indicator_of_mem hα]
    · rw [Set.indicator_of_notMem hα, Set.indicator_of_notMem hα, zero_mul]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun p _ =>
    ii_indicator ((continuous_Gterm x p.1 p.2).mul (continuous_ee_neg _)) measurableSet_Icc 0 1]
  rw [idx, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q hq => ?_
  exact arcs_at_q hx hq h

/-! ### The fringe error in mean square -/

/-- The bound in `bright_fringe`, for a constant `C`. -/
def FringeBound (C : ℝ) : Prop :=
  ∀ (x q : ℕ) (a : ℤ) (β : ℝ), 16 ≤ x → 1 ≤ q → q ≤ x → IsCoprime a (q : ℤ) →
    ‖primeWave x (a / q + β) - ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * flatWave x β‖ ≤
      C * Real.sqrt (q * x) * Real.log x ^ 4 * (1 + |β| * x)

/-- `E_q = 2C √(qx) log⁴ x · Q/q`: the fringe's error on the arcs at denominator `q`. -/
def Eq_ (C : ℝ) (x q : ℕ) : ℝ := 2 * C * Real.sqrt (q * x) * Real.log x ^ 4 * ((arcQ x : ℝ) / q)

/-- `B_q = E_q (E_q + 2x/φ(q))`: the bound for `||S|² − |M|²|` on those arcs. -/
def Bq (C : ℝ) (x q : ℕ) : ℝ := Eq_ C x q * (Eq_ C x q + 2 * x / q.totient)

theorem Eq_nonneg {C : ℝ} (hC : 0 ≤ C) (x q : ℕ) : 0 ≤ Eq_ C x q := by
  unfold Eq_
  have h1 : 0 ≤ 2 * C := by linarith
  have h2 : 0 ≤ Real.log x ^ 4 := by positivity
  have h3 : 0 ≤ (arcQ x : ℝ) / q := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 (Real.sqrt_nonneg _)) h2) h3

/-- **On each arc**: `||S|² − |M|²| ≤ B_q`. -/
theorem arc_bound {C : ℝ} (hC : 0 ≤ C) (hbf : FringeBound C) {x : ℕ} (hx : 16 ≤ x) {p : Σ _ : ℕ, ℕ}
    (hp : p ∈ idx x) {α : ℝ} (hα : α ∈ arc x p.1 p.2) :
    |‖primeWave x α‖ ^ 2 - ‖mdl x p.1 p.2 α‖ ^ 2| ≤ Bq C x p.1 := by
  obtain ⟨q, a⟩ := p
  rw [mem_idx] at hp
  dsimp only at hp hα ⊢
  obtain ⟨⟨hq1, hqQ⟩, -, hcop⟩ := hp
  obtain ⟨-, hQx⟩ := arcQ_sep hx
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqQr : (q : ℝ) ≤ arcQ x := by exact_mod_cast hqQ
  have hxr : (0 : ℝ) < x := by linarith [sixteen_le hx]
  have hqx : q ≤ x := by
    have : (q : ℝ) ≤ x := by
      have : (0 : ℝ) ≤ arcQ x := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  have hβabs : |α - (a : ℝ) / q| ≤ (arcQ x : ℝ) / (q * x) := by
    simp only [arc, δq, Set.mem_Icc] at hα
    rw [abs_le]
    constructor <;> linarith [hα.1, hα.2]
  have hcop' : IsCoprime ((a : ℕ) : ℤ) ((q : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hb := hbf x q a (α - (a : ℝ) / q) hx hq1 hqx hcop'
  have hαeq : (((a : ℕ) : ℤ) : ℝ) / q + (α - (a : ℝ) / q) = α := by push_cast; ring
  rw [hαeq] at hb
  have hM : mdl x q a α =
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * flatWave x (α - (a : ℝ) / q) := rfl
  have hE : ‖primeWave x α - mdl x q a α‖ ≤ Eq_ C x q := by
    rw [hM]
    refine hb.trans ?_
    unfold Eq_
    have h1 : |α - (a : ℝ) / q| * x ≤ (arcQ x : ℝ) / q := by
      calc |α - (a : ℝ) / q| * x ≤ (arcQ x : ℝ) / (q * x) * x :=
            mul_le_mul_of_nonneg_right hβabs hxr.le
        _ = (arcQ x : ℝ) / q := by field_simp
    have h2 : 1 + |α - (a : ℝ) / q| * x ≤ 2 * ((arcQ x : ℝ) / q) := by
      have : 1 ≤ (arcQ x : ℝ) / q := by rw [le_div_iff₀ hqr]; linarith
      linarith
    have hnn : 0 ≤ C * Real.sqrt (q * x) * Real.log x ^ 4 := by
      have : 0 ≤ Real.log x ^ 4 := by positivity
      exact mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) this
    calc C * Real.sqrt (q * x) * Real.log x ^ 4 * (1 + |α - (a : ℝ) / q| * x)
        ≤ C * Real.sqrt (q * x) * Real.log x ^ 4 * (2 * ((arcQ x : ℝ) / q)) :=
          mul_le_mul_of_nonneg_left h2 hnn
      _ = 2 * C * Real.sqrt (q * x) * Real.log x ^ 4 * ((arcQ x : ℝ) / q) := by ring
  have hMn : ‖mdl x q a α‖ ≤ x / q.totient := by
    rw [hM, norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hμ : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    calc |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (q.totient : ℝ) * ‖flatWave x (α - (a : ℝ) / q)‖
        ≤ 1 / (q.totient : ℝ) * x := by
          gcongr
          exact norm_flatWave_le x _
      _ = x / q.totient := by ring
  have hE0 := Eq_nonneg hC x q
  set s := ‖primeWave x α‖ with hs
  set m := ‖mdl x q a α‖ with hm
  set d := ‖primeWave x α - mdl x q a α‖ with hd
  have hsm : |s - m| ≤ d := abs_norm_sub_norm_le _ _
  have hs_le : s ≤ d + m := by
    have := norm_add_le (primeWave x α - mdl x q a α) (mdl x q a α)
    rw [sub_add_cancel] at this
    linarith
  have hm0 : 0 ≤ m := norm_nonneg _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have e : s ^ 2 - m ^ 2 = (s - m) * (s + m) := by ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ s + m)]
  unfold Bq
  calc |s - m| * (s + m) ≤ d * (d + 2 * m) := mul_le_mul hsm (by linarith) (by linarith) hd0
    _ ≤ Eq_ C x q * (Eq_ C x q + 2 * x / q.totient) := by
        have : 2 * m ≤ 2 * x / q.totient := by
          have := mul_le_mul_of_nonneg_left hMn (by norm_num : (0 : ℝ) ≤ 2)
          rw [mul_div_assoc]
          exact this
        exact mul_le_mul hE (by linarith) (by linarith) hE0

theorem fD_sq_le {C : ℝ} (hC : 0 ≤ C) (hbf : FringeBound C) {x : ℕ} (hx : 16 ≤ x) (α : ℝ) :
    ‖fD x α‖ ^ 2 ≤ ∑ p ∈ idx x, (arc x p.1 p.2).indicator (fun _ => Bq C x p.1 ^ 2) α := by
  have hnn : ∀ p ∈ idx x, 0 ≤ (arc x p.1 p.2).indicator (fun _ => Bq C x p.1 ^ 2) α :=
    fun p _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) α
  by_cases hex : ∃ p ∈ idx x, α ∈ arc x p.1 p.2
  · obtain ⟨p, hp, hαp⟩ := hex
    rw [fD, sum_indicator_single hx hp hαp
      (fun p α => ((‖primeWave x α‖ ^ 2 - ‖mdl x p.1 p.2 α‖ ^ 2 : ℝ) : ℂ))]
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |‖primeWave x α‖ ^ 2 - ‖mdl x p.1 p.2 α‖ ^ 2| ^ 2 ≤ Bq C x p.1 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (arc_bound hC hbf hx hp hαp) 2
      _ = (arc x p.1 p.2).indicator (fun _ => Bq C x p.1 ^ 2) α :=
          (Set.indicator_of_mem hαp (fun _ => Bq C x p.1 ^ 2)).symm
      _ ≤ _ := Finset.single_le_sum hnn hp
  · push Not at hex
    rw [fD, sum_indicator_zero hex, norm_zero]
    rw [zero_pow two_ne_zero]
    exact Finset.sum_nonneg hnn

theorem memLp_fD {C : ℝ} (hC : 0 ≤ C) (hbf : FringeBound C) {x : ℕ} (hx : 16 ≤ x) :
    MemLp (fD x) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hmeas : Measurable (fD x) := by
    unfold fD
    exact Finset.measurable_sum _ fun p _ =>
      (continuous_fDterm x p.1 p.2).measurable.indicator measurableSet_Icc
  refine MemLp.of_bound hmeas.aestronglyMeasurable (Real.sqrt (∑ p ∈ idx x, Bq C x p.1 ^ 2))
    (Filter.Eventually.of_forall fun α => ?_)
  rw [← abs_norm]
  refine Real.abs_le_sqrt ((fD_sq_le hC hbf hx α).trans (Finset.sum_le_sum fun p _ => ?_))
  exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) α

theorem arc_ends {x : ℕ} (hx : 16 ≤ x) {p : Σ _ : ℕ, ℕ} (hp : p ∈ idx x) :
    0 < δq x p.1 ∧ (p.2 : ℝ) / p.1 - δq x p.1 ≤ 1 ∧ 0 ≤ (p.2 : ℝ) / p.1 + δq x p.1 := by
  rw [mem_idx] at hp
  obtain ⟨⟨hq1, -⟩, haq, -⟩ := hp
  have hQ2 : (2 : ℝ) ≤ arcQ x := by exact_mod_cast two_le_arcQ hx
  have hqr : (0 : ℝ) < p.1 := by exact_mod_cast hq1
  have hxr : (0 : ℝ) < x := by linarith [sixteen_le hx]
  have hδ : 0 < δq x p.1 := by
    unfold δq
    have : (0 : ℝ) < arcQ x := by linarith
    positivity
  have h1 : (p.2 : ℝ) / p.1 ≤ 1 := (div_le_one hqr).mpr (by exact_mod_cast haq)
  have h0 : 0 ≤ (p.2 : ℝ) / p.1 := by positivity
  exact ⟨hδ, by linarith, by linarith⟩

/-- **The energy of the fringe error**: `∫₀¹ |f|² ≤ Σ_arcs 2δ_q B_q²`. -/
theorem energy_integral {C : ℝ} (hC : 0 ≤ C) (hbf : FringeBound C) {x : ℕ} (hx : 16 ≤ x) :
    ∫ α in (0:ℝ)..1, ‖fD x α‖ ^ 2 ≤ ∑ p ∈ idx x, 2 * δq x p.1 * Bq C x p.1 ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hint : ∀ p ∈ idx x, Integrable (fun α => (arc x p.1 p.2).indicator (fun _ => Bq C x p.1 ^ 2) α)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun p _ =>
    (integrableOn_const (C := Bq C x p.1 ^ 2) measure_Ioc_lt_top.ne).indicator measurableSet_Icc
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun α => sq_nonneg _)
    (integrable_finsetSum _ hint) (Filter.Eventually.of_forall fun α => fD_sq_le hC hbf hx α)).trans ?_
  rw [integral_finsetSum _ hint]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← intervalIntegral.integral_of_le zero_le_one]
  obtain ⟨hδ, hl1, hu0⟩ := arc_ends hx hp
  have hlu : (p.2 : ℝ) / p.1 - δq x p.1 ≤ (p.2 : ℝ) / p.1 + δq x p.1 := by linarith
  unfold arc
  rw [integral01_indicator _ hlu hl1 hu0, intervalIntegral.integral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have := min_le_right (1 : ℝ) ((p.2 : ℝ) / p.1 + δq x p.1)
  have := le_max_right (0 : ℝ) ((p.2 : ℝ) / p.1 - δq x p.1)
  linarith

theorem card_Aq_le {q : ℕ} (hq : 1 ≤ q) : ((Aq q).card : ℝ) ≤ 2 * q.totient := by
  have hφ : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp [Nat.coprime_comm]
  have h1 : (Aq q).card ≤ q.totient + 1 := by
    unfold Aq
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (by rw [hφ])
    · rw [hφ]
      omega
  have h2 : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
  have : (Aq q).card ≤ 2 * q.totient := by omega
  exact_mod_cast this

/-- The arithmetic of one denominator. -/
theorem per_q_alg {C x Q q φ L s : ℝ} (hx : 0 < x) (hq : 0 < q) (hφ1 : 1 ≤ φ) (hφq : φ ≤ q)
    (hQ : 0 ≤ Q) (hs : s ^ 2 = q * x) :
    2 * φ * (2 * (Q / (q * x)) *
      ((2 * C * s * L ^ 4 * (Q / q)) * ((2 * C * s * L ^ 4 * (Q / q)) + 2 * x / φ)) ^ 2)
      ≤ 128 * (C ^ 4 * x * L ^ 16 * Q ^ 5 + C ^ 2 * x ^ 2 * L ^ 8 * Q ^ 3) / q ^ 2 := by
  have hφ0 : 0 < φ := by linarith
  set E := 2 * C * s * L ^ 4 * (Q / q) with hE
  have hE2 : E ^ 2 = 4 * C ^ 2 * L ^ 8 * x * Q ^ 2 / q := by
    have : E ^ 2 = 4 * C ^ 2 * s ^ 2 * L ^ 8 * Q ^ 2 / q ^ 2 := by rw [hE]; ring
    rw [this, hs]
    field_simp
  have ht0 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v => by
    nlinarith [sq_nonneg (u - v)]
  have ht : (E + 2 * x / φ) ^ 2 ≤ 2 * E ^ 2 + 8 * x ^ 2 / φ ^ 2 := by
    have h1 := ht0 E (2 * x / φ)
    have h2 : 2 * (2 * x / φ) ^ 2 = 8 * x ^ 2 / φ ^ 2 := by ring
    linarith
  have hB : (E * (E + 2 * x / φ)) ^ 2 ≤ E ^ 2 * (2 * E ^ 2 + 8 * x ^ 2 / φ ^ 2) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  have hw : 0 ≤ 2 * φ * (2 * (Q / (q * x))) := by positivity
  have he0 : 0 ≤ E ^ 2 := sq_nonneg _
  have h1 : 2 * φ * (E ^ 2) ^ 2 ≤ 2 * q * (E ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hφq (sq_nonneg (E ^ 2))
    linarith
  have h2 : 8 * x ^ 2 * E ^ 2 / φ ≤ 8 * x ^ 2 * E ^ 2 := div_le_self (by positivity) hφ1
  calc 2 * φ * (2 * (Q / (q * x)) * (E * (E + 2 * x / φ)) ^ 2)
      = 2 * φ * (2 * (Q / (q * x))) * (E * (E + 2 * x / φ)) ^ 2 := by ring
    _ ≤ 2 * φ * (2 * (Q / (q * x))) * (E ^ 2 * (2 * E ^ 2 + 8 * x ^ 2 / φ ^ 2)) :=
        mul_le_mul_of_nonneg_left hB hw
    _ = 4 * (Q / (q * x)) * (2 * φ * (E ^ 2) ^ 2 + 8 * x ^ 2 * E ^ 2 / φ) := by
        field_simp
        ring
    _ ≤ 4 * (Q / (q * x)) * (2 * q * (E ^ 2) ^ 2 + 8 * x ^ 2 * E ^ 2) := by
        have : 0 ≤ 4 * (Q / (q * x)) := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) this
    _ = 128 * (C ^ 4 * x * L ^ 16 * Q ^ 5 + C ^ 2 * x ^ 2 * L ^ 8 * Q ^ 3) / q ^ 2 := by
        rw [hE2]
        field_simp
        ring

/-- **The energy of the fringe error, summed**: `Σ_arcs 2δ_q B_q² ≤ 256 (C⁴ x Q⁵ log¹⁶ x + C² x² Q³ log⁸ x)`. -/
theorem energy_sum (C : ℝ) {x : ℕ} (hx : 16 ≤ x) :
    ∑ p ∈ idx x, 2 * δq x p.1 * Bq C x p.1 ^ 2 ≤
      256 * (C ^ 4 * x * Real.log x ^ 16 * (arcQ x : ℝ) ^ 5 +
        C ^ 2 * x ^ 2 * Real.log x ^ 8 * (arcQ x : ℝ) ^ 3) := by
  rw [idx, Finset.sum_sigma]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hxr : (0 : ℝ) < x := by linarith [sixteen_le hx]
  set K := C ^ 4 * x * Real.log x ^ 16 * (arcQ x : ℝ) ^ 5 +
    C ^ 2 * x ^ 2 * Real.log x ^ 8 * (arcQ x : ℝ) ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hper : ∀ q ∈ Finset.Icc 1 (arcQ x),
      ((Aq q).card : ℝ) * (2 * δq x q * Bq C x q ^ 2) ≤ 128 * K * ((q : ℝ) ^ 2)⁻¹ := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq.1
    have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    calc ((Aq q).card : ℝ) * (2 * δq x q * Bq C x q ^ 2)
        ≤ 2 * q.totient * (2 * δq x q * Bq C x q ^ 2) :=
          mul_le_mul_of_nonneg_right (card_Aq_le hq.1) (by unfold δq; positivity)
      _ ≤ 128 * K / q ^ 2 := by
          unfold δq Bq Eq_
          exact per_q_alg hxr hqr hφ1 hφq (Nat.cast_nonneg _) (Real.sq_sqrt (by positivity))
      _ = 128 * K * ((q : ℝ) ^ 2)⁻¹ := by ring
  have hI : Finset.Icc 1 (arcQ x) = Finset.Ioo 0 (arcQ x + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioo]
    omega
  have hsq : ∑ q ∈ Finset.Icc 1 (arcQ x), ((q : ℝ) ^ 2)⁻¹ ≤ 2 := by
    rw [hI]
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 (arcQ x + 1)
    norm_num at this
    exact this
  calc ∑ q ∈ Finset.Icc 1 (arcQ x), ((Aq q).card : ℝ) * (2 * δq x q * Bq C x q ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 (arcQ x), 128 * K * ((q : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hper
    _ = 128 * K * ∑ q ∈ Finset.Icc 1 (arcQ x), ((q : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 128 * K * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 256 * K := by ring

/-! ### The model's error in mean square -/

/-- **At one gap**: `|Σ_q μ² c_q(h)/φ² · (J_q(h) − (x − h))| ≤ x/(2√Q) · e^S A(h)`. -/
theorem error_at_h {x : ℕ} (hx : 16 ≤ x) {h : ℕ} (hh : h ∈ Finset.Icc 1 x) :
    ‖∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖ ≤
      x / (2 * Real.sqrt (arcQ x)) * (Real.exp SingularSeries.Ssum * SingularSeries.Afac h) := by
  rw [Finset.mem_Icc] at hh
  obtain ⟨-, hQx⟩ := arcQ_sep hx
  have hQ2 : (2 : ℝ) ≤ arcQ x := by exact_mod_cast two_le_arcQ hx
  have hxr : (0 : ℝ) < x := by linarith
  have hsQ : 0 < Real.sqrt (arcQ x) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hsum, htsum⟩ := SingularSeries.rankin h hh.1
  have hper : ∀ q ∈ Finset.Icc 1 (arcQ x),
      ‖(fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖ ≤
        x / (2 * Real.sqrt (arcQ x)) * SingularSeries.uh h q := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq.1
    have hqQ : (q : ℝ) ≤ arcQ x := by exact_mod_cast hq.2
    have hδ0 : 0 < δq x q := by
      unfold δq
      have : (0 : ℝ) < arcQ x := by linarith
      positivity
    have hδ1 : δq x q ≤ 1 / 2 := by
      unfold δq
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (x : ℝ) ≤ q * x := le_mul_of_one_le_left hxr.le (by exact_mod_cast hq.1)
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have ht := tail_bound x h hh.2 hδ0 hδ1
    have h2 : 1 / (2 * δq x q) = q * x / (2 * arcQ x) := by
      unfold δq
      have : (arcQ x : ℝ) ≠ 0 := by linarith
      field_simp
    rw [h2] at ht
    have hA : 0 ≤ |fringeTerm q h| := abs_nonneg _
    set a := Real.sqrt q with ha
    set b := Real.sqrt (arcQ x) with hb
    have ha0 : 0 < a := Real.sqrt_pos.mpr hqr
    have haa : a * a = q := Real.mul_self_sqrt hqr.le
    have hbb : b * b = arcQ x := Real.mul_self_sqrt (by linarith)
    have hab : a ≤ b := Real.sqrt_le_sqrt hqQ
    have key : (q : ℝ) * x / (2 * arcQ x) ≤ x / (2 * b) * a := by
      rw [← haa, ← hbb, div_le_iff₀ (by positivity)]
      have : x / (2 * b) * a * (2 * (b * b)) = a * b * x := by
        field_simp
      rw [this]
      have : a * a * x ≤ a * b * x := by
        have := mul_le_mul_of_nonneg_left hab ha0.le
        exact mul_le_mul_of_nonneg_right this hxr.le
      exact this
    unfold SingularSeries.uh
    calc |fringeTerm q h| * ‖Jq x (δq x q) h - ((x : ℂ) - h)‖
        ≤ |fringeTerm q h| * ((q : ℝ) * x / (2 * arcQ x)) := mul_le_mul_of_nonneg_left ht hA
      _ ≤ |fringeTerm q h| * (x / (2 * b) * a) := mul_le_mul_of_nonneg_left key hA
      _ = x / (2 * b) * (|fringeTerm q h| * a) := by ring
  have hc : 0 ≤ x / (2 * Real.sqrt (arcQ x)) := by positivity
  calc ‖∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖
      ≤ ∑ q ∈ Finset.Icc 1 (arcQ x), ‖(fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 (arcQ x), x / (2 * Real.sqrt (arcQ x)) * SingularSeries.uh h q :=
        Finset.sum_le_sum hper
    _ = x / (2 * Real.sqrt (arcQ x)) * ∑ q ∈ Finset.Icc 1 (arcQ x), SingularSeries.uh h q := by
        rw [Finset.mul_sum]
    _ ≤ x / (2 * Real.sqrt (arcQ x)) * ∑' q, SingularSeries.uh h q :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ fun q _ => SingularSeries.uh_nonneg h q) hc
    _ ≤ x / (2 * Real.sqrt (arcQ x)) * (Real.exp SingularSeries.Ssum * SingularSeries.Afac h) :=
        mul_le_mul_of_nonneg_left htsum hc

/-- **The model's error in mean square**: `Σ_{h ≤ x} |Σ_q μ² c_q(h)/φ² (J_q(h) − (x − h))|² ≤ e^{3S} x³/(4Q)`. -/
theorem error_sum {x : ℕ} (hx : 16 ≤ x) :
    ∑ h ∈ Finset.Icc 1 x,
        ‖∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖ ^ 2 ≤
      Real.exp SingularSeries.Ssum ^ 3 * (x : ℝ) ^ 3 / (4 * arcQ x) := by
  have hQ2 : (2 : ℝ) ≤ arcQ x := by exact_mod_cast two_le_arcQ hx
  have hsQ2 : Real.sqrt (arcQ x) ^ 2 = arcQ x := Real.sq_sqrt (by linarith)
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  calc ∑ h ∈ Finset.Icc 1 x,
        ‖∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖ ^ 2
      ≤ ∑ h ∈ Finset.Icc 1 x,
          (x / (2 * Real.sqrt (arcQ x)) * (Real.exp SingularSeries.Ssum * SingularSeries.Afac h)) ^ 2 :=
        Finset.sum_le_sum fun h hh => pow_le_pow_left₀ (norm_nonneg _) (error_at_h hx hh) 2
    _ = (x : ℝ) ^ 2 * Real.exp SingularSeries.Ssum ^ 2 / (4 * arcQ x) *
          ∑ h ∈ Finset.Icc 1 x, SingularSeries.Afac h ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [mul_pow, div_pow, mul_pow, mul_pow, hsQ2]
        ring
    _ ≤ (x : ℝ) ^ 2 * Real.exp SingularSeries.Ssum ^ 2 / (4 * arcQ x) *
          (Real.exp SingularSeries.Ssum * x) :=
        mul_le_mul_of_nonneg_left (SingularSeries.sum_Afac_sq_le x) (by positivity)
    _ = Real.exp SingularSeries.Ssum ^ 3 * (x : ℝ) ^ 3 / (4 * arcQ x) := by ring

end MajorArcs

open MajorArcs

open Classical in
/-- **The bright fringes' share of each gap**: at gap `h` the bright fringes carry
`Σ_{q ≤ Q} μ(q)² c_q(h)/φ(q)² · (x − h)` of the pair count, up to `C x^{11/4} log¹⁶ x` in mean square over `h ≤ x`.
The fringe error is spread over the gaps by Bessel's inequality (`bessel`, `bright_fringe`: `energy_integral`, `energy_sum`);
the model is Hölder's formula times the flat wave's windowed harmonic (`model_integral`), and its error is A3's Rankin bound
(`error_sum`). -/
theorem bright_integral : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 16 ≤ x →
    ∑ h ∈ Finset.Icc 1 x, ‖(∫ α in (0:ℝ)..1,
        (if IsBright x α then ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) else 0) * ee (-(h * α))) -
        ((∑ q ∈ Finset.Icc 1 (arcQ x), fringeTerm q h) * ((x : ℝ) - h) : ℝ)‖ ^ 2 ≤
      C * (x : ℝ) ^ (11 / 4 : ℝ) * Real.log x ^ 16 := by
  obtain ⟨Cb, hCb, hbf⟩ := bright_fringe
  refine ⟨2 * (256 * (Cb ^ 4 + Cb ^ 2)) + 2 * Real.exp SingularSeries.Ssum ^ 3, by positivity,
    fun x hx => ?_⟩
  have hy4 : ((x : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = x := rpow_quarter_pow x
  have hy2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := two_le_rpow_quarter hx
  have hQy : (arcQ x : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := arcQ_le_rpow x
  have hyQ : (x : ℝ) ^ (1 / 4 : ℝ) < arcQ x + 1 := rpow_lt_arcQ_add_one x
  have hQ2 : (2 : ℝ) ≤ arcQ x := by exact_mod_cast two_le_arcQ hx
  have h11 : (x : ℝ) ^ (11 / 4 : ℝ) = ((x : ℝ) ^ (1 / 4 : ℝ)) ^ 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
    norm_num
  have hL1 : 1 ≤ Real.log x := by
    have := BrightFringes.log_ge_two (by exact_mod_cast hx : (16 : ℝ) ≤ x)
    linarith
  rw [h11]
  set y := (x : ℝ) ^ (1 / 4 : ℝ) with hy
  set L := Real.log x with hL
  -- the decomposition at each gap
  have hdec : ∀ h ∈ Finset.Icc 1 x, (∫ α in (0:ℝ)..1,
        (if IsBright x α then ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) else 0) * ee (-(h * α))) -
        (((∑ q ∈ Finset.Icc 1 (arcQ x), fringeTerm q h) * ((x : ℝ) - h) : ℝ) : ℂ) =
      (∫ α in (0:ℝ)..1, fD x α * ee (-(h * α))) +
        ∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h)) := by
    intro h _
    rw [integral_split hx h, model_integral hx h]
    push_cast
    rw [Finset.sum_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  -- Bessel for the fringe error
  have hBes := bessel (fD x) (memLp_fD hCb hbf hx) ((Finset.Icc 1 x).map Nat.castEmbedding)
  rw [Finset.sum_map] at hBes
  simp only [Nat.castEmbedding_apply, Int.cast_natCast] at hBes
  have hEn := (hBes.trans (energy_integral hCb hbf hx)).trans (energy_sum Cb hx)
  have hK : Cb ^ 4 * x * L ^ 16 * (arcQ x : ℝ) ^ 5 + Cb ^ 2 * x ^ 2 * L ^ 8 * (arcQ x : ℝ) ^ 3 ≤
      (Cb ^ 4 + Cb ^ 2) * y ^ 11 * L ^ 16 := by
    have hy1 : 1 ≤ y := by linarith
    have hQ0 : (0 : ℝ) ≤ arcQ x := Nat.cast_nonneg _
    have hy9 : y ^ 9 ≤ y ^ 11 := pow_le_pow_right₀ hy1 (by norm_num)
    have hL8 : L ^ 8 ≤ L ^ 16 := pow_le_pow_right₀ hL1 (by norm_num)
    have h1 : (x : ℝ) * (arcQ x : ℝ) ^ 5 ≤ y ^ 11 := by
      rw [← hy4]
      calc y ^ 4 * (arcQ x : ℝ) ^ 5 ≤ y ^ 4 * y ^ 5 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0 hQy 5) (by positivity)
        _ = y ^ 9 := by ring
        _ ≤ y ^ 11 := hy9
    have h2 : (x : ℝ) ^ 2 * (arcQ x : ℝ) ^ 3 ≤ y ^ 11 := by
      rw [← hy4]
      calc (y ^ 4) ^ 2 * (arcQ x : ℝ) ^ 3 ≤ (y ^ 4) ^ 2 * y ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0 hQy 3) (by positivity)
        _ = y ^ 11 := by ring
    have hL16 : 0 ≤ L ^ 16 := by positivity
    have hC4 : 0 ≤ Cb ^ 4 := by positivity
    have hC2 : 0 ≤ Cb ^ 2 := by positivity
    calc Cb ^ 4 * x * L ^ 16 * (arcQ x : ℝ) ^ 5 + Cb ^ 2 * x ^ 2 * L ^ 8 * (arcQ x : ℝ) ^ 3
        = Cb ^ 4 * L ^ 16 * ((x : ℝ) * (arcQ x : ℝ) ^ 5) + Cb ^ 2 * ((x : ℝ) ^ 2 * (arcQ x : ℝ) ^ 3) * L ^ 8 := by
          ring
      _ ≤ Cb ^ 4 * L ^ 16 * y ^ 11 + Cb ^ 2 * y ^ 11 * L ^ 16 := by
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC4 hL16)
          have h2' : Cb ^ 2 * ((x : ℝ) ^ 2 * (arcQ x : ℝ) ^ 3) * L ^ 8 ≤ Cb ^ 2 * y ^ 11 * L ^ 16 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 hC2) hL8 (by positivity) (by positivity)
          linarith
      _ = (Cb ^ 4 + Cb ^ 2) * y ^ 11 * L ^ 16 := by ring
  have hErr := error_sum hx
  have hx3 : (x : ℝ) ^ 3 / (4 * arcQ x) ≤ y ^ 11 := by
    rw [div_le_iff₀ (by positivity), ← hy4]
    calc (y ^ 4) ^ 3 = y ^ 11 * y := by ring
      _ ≤ y ^ 11 * (4 * arcQ x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hErr' : ∑ h ∈ Finset.Icc 1 x,
        ‖∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖ ^ 2 ≤
      Real.exp SingularSeries.Ssum ^ 3 * y ^ 11 * L ^ 16 := by
    refine hErr.trans ?_
    have he : 0 ≤ Real.exp SingularSeries.Ssum ^ 3 := by positivity
    have hL16 : 1 ≤ L ^ 16 := one_le_pow₀ hL1
    calc Real.exp SingularSeries.Ssum ^ 3 * (x : ℝ) ^ 3 / (4 * arcQ x)
        = Real.exp SingularSeries.Ssum ^ 3 * ((x : ℝ) ^ 3 / (4 * arcQ x)) := by ring
      _ ≤ Real.exp SingularSeries.Ssum ^ 3 * y ^ 11 := mul_le_mul_of_nonneg_left hx3 he
      _ ≤ Real.exp SingularSeries.Ssum ^ 3 * y ^ 11 * L ^ 16 :=
          le_mul_of_one_le_right (by positivity) hL16
  calc ∑ h ∈ Finset.Icc 1 x, ‖(∫ α in (0:ℝ)..1,
        (if IsBright x α then ((‖primeWave x α‖ ^ 2 : ℝ) : ℂ) else 0) * ee (-(h * α))) -
        (((∑ q ∈ Finset.Icc 1 (arcQ x), fringeTerm q h) * ((x : ℝ) - h) : ℝ) : ℂ)‖ ^ 2
      = ∑ h ∈ Finset.Icc 1 x, ‖(∫ α in (0:ℝ)..1, fD x α * ee (-(h * α))) +
          ∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖ ^ 2 :=
        Finset.sum_congr rfl fun h hh => by rw [hdec h hh]
    _ ≤ ∑ h ∈ Finset.Icc 1 x, (2 * ‖∫ α in (0:ℝ)..1, fD x α * ee (-(h * α))‖ ^ 2 +
          2 * ‖∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖ ^ 2) := by
        refine Finset.sum_le_sum fun h _ => ?_
        have := norm_add_le (∫ α in (0:ℝ)..1, fD x α * ee (-(h * α)))
          (∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h)))
        have h0 := norm_nonneg ((∫ α in (0:ℝ)..1, fD x α * ee (-(h * α))) +
          ∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h)))
        nlinarith [sq_nonneg (‖∫ α in (0:ℝ)..1, fD x α * ee (-(h * α))‖ -
          ‖∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖)]
    _ = 2 * ∑ h ∈ Finset.Icc 1 x, ‖∫ α in (0:ℝ)..1, fD x α * ee (-(h * α))‖ ^ 2 +
          2 * ∑ h ∈ Finset.Icc 1 x,
            ‖∑ q ∈ Finset.Icc 1 (arcQ x), (fringeTerm q h : ℂ) * (Jq x (δq x q) h - ((x : ℂ) - h))‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (256 * ((Cb ^ 4 + Cb ^ 2) * y ^ 11 * L ^ 16)) +
          2 * (Real.exp SingularSeries.Ssum ^ 3 * y ^ 11 * L ^ 16) := by
        have h1 : ∑ h ∈ Finset.Icc 1 x, ‖∫ α in (0:ℝ)..1, fD x α * ee (-(h * α))‖ ^ 2 ≤
            256 * ((Cb ^ 4 + Cb ^ 2) * y ^ 11 * L ^ 16) := by
          refine hEn.trans ?_
          exact mul_le_mul_of_nonneg_left hK (by norm_num)
        linarith
    _ = (2 * (256 * (Cb ^ 4 + Cb ^ 2)) + 2 * Real.exp SingularSeries.Ssum ^ 3) * y ^ 11 * L ^ 16 := by
        ring

end RH.AlmostEveryGap

#print axioms RH.AlmostEveryGap.bright_integral
