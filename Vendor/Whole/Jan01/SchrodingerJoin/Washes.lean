import Vendor.Whole.Jan01.SchrodingerJoin.Interference
import Vendor.Whole.Jan01.Snap.Snap

/-!
# A slow detector sees the chances and not the fringes: the mean over time is the readout

**In plain words.** The link between two levels of different energy turns round and round. Look for a long time and its mean is zero. So the mean over time of any state, in any world, keeps the weight of each level and loses every link between levels of different energy. What is left of two ways that turn against each other is the sum of the two chances.

This is the step that `docs/DERIVATION_CHAIN_CLEAN.md` §4.2.6–4.2.7 needs ("the detector averages over about 10⁵ turns, and so it sees `|ψ|²`") and that `dag/plans/2027-01-01_derivation_chain_work_list.md` lists first under measurement.

* `phase_mean`: `(1/T) ∫₀ᵀ e^{iωt} dt → 0` for `ω ≠ 0`, at most `2/(|ω| T)` (`phase_mean_le`).
* **`fringes_wash`**: the mean over time of `‖a + b e^{iωt}‖²` is `‖a‖² + ‖b‖²`.
* **`time_reads`**: in every world, for every state, the mean over time of the link between two levels is the link itself if their energies agree and zero if they do not.
* **`time_is_snap`**: when the energies differ by whole numbers it is the tree's `RH.Snap.snap`: measurement as snapping to whole numbers is the mean over time.

**What it teaches.** There are two ways to lose the fringes, and they give one answer: something else keeps a record (`no_fringes`), or the clock itself runs on while one looks. Both leave the weights.

**What it is not.** The choice of one outcome. Levels of one energy keep their links: gravity's twins (`RH.LeadJoins.twins_infinite`) do.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SchrodingerJoin

open Filter Topology intervalIntegral RH.ThermalFlow RH.FrontPage

theorem phase_int {ω : ℝ} (h : ω ≠ 0) (T : ℝ) : ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t) = (Complex.exp (Complex.I * ω * T) - 1) / (Complex.I * ω) := by
  have hc : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
  rw [integral_exp_mul_complex hc]; simp

/-- The mean of a turning phase is at most `2/(|ω| T)`. -/
theorem phase_mean_le {ω : ℝ} (h : ω ≠ 0) {T : ℝ} (hT : 0 < T) : ‖((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)‖ ≤ 2 / (|ω| * T) := by
  have e : ‖Complex.exp (Complex.I * ω * T)‖ = 1 := by
    rw [show Complex.I * (ω : ℂ) * T = ((ω * T : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have n : ‖Complex.exp (Complex.I * ω * T) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [e, norm_one]; norm_num)
  rw [phase_int h, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have w : 0 < |ω| := abs_pos.2 h
  calc 1 / T * (‖Complex.exp (Complex.I * ω * T) - 1‖ / |ω|) ≤ 1 / T * (2 / |ω|) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right n w.le) (by positivity)
    _ = _ := by field_simp

/-- **A phase that turns has the mean zero.** -/
theorem phase_mean {ω : ℝ} (h : ω ≠ 0) : Tendsto (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun T => 2 / |ω| * T⁻¹) ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (2 / |ω|))
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (phase_mean_le h hT).trans (le_of_eq (by have := (abs_pos.2 h).ne'; field_simp))

theorem const_mean (z : ℂ) : Tendsto (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ _t in (0 : ℝ)..T, z) atTop (𝓝 z) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]; push_cast; field_simp

/-- **The mean over time has no fringes**: two ways that turn against each other are seen as the sum of their chances. -/
theorem fringes_wash (a b : ℂ) {ω : ℝ} (h : ω ≠ 0) : Tendsto (fun T : ℝ => 1 / T * ∫ t in (0 : ℝ)..T, ‖a + b * Complex.exp (Complex.I * ω * t)‖ ^ 2) atTop (𝓝 (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
  have nb : ∀ t : ℝ, ‖b * Complex.exp (Complex.I * ω * t)‖ = ‖b‖ := fun t => by
    rw [norm_mul, show Complex.I * (ω : ℂ) * t = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have e : ∀ t : ℝ, ‖a + b * Complex.exp (Complex.I * ω * t)‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (star a * b * Complex.exp (Complex.I * ω * t)).re := fun t => by
    rw [two_ways, nb]; congr 2
    rw [← Complex.conj_re]; congr 1; simp only [Complex.star_def, map_mul, Complex.conj_conj]; ring
  have cE : Continuous fun t : ℝ => Complex.exp (Complex.I * ω * t) := by fun_prop
  have i1 : ∀ T : ℝ, IntervalIntegrable (fun t : ℝ => star a * b * Complex.exp (Complex.I * ω * t)) MeasureTheory.volume 0 T := fun T => (continuous_const.mul cE).intervalIntegrable _ _
  have i2 : ∀ T : ℝ, IntervalIntegrable (fun t : ℝ => 2 * (star a * b * Complex.exp (Complex.I * ω * t)).re) MeasureTheory.volume 0 T := fun T => (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul cE))).intervalIntegrable _ _
  have key : ∀ T : ℝ, 0 < T → 1 / T * ∫ t in (0 : ℝ)..T, ‖a + b * Complex.exp (Complex.I * ω * t)‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * (star a * b * (((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t))).re := fun T hT => by
    have r : ∫ t in (0 : ℝ)..T, (star a * b * Complex.exp (Complex.I * ω * t)).re = (star a * b * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)).re := by
      rw [← intervalIntegral.integral_const_mul]
      exact Complex.reCLM.intervalIntegral_comp_comm (i1 T)
    simp only [e]
    rw [intervalIntegral.integral_add intervalIntegrable_const (i2 T), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, r, sub_zero, smul_eq_mul,
      show star a * b * (((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)) = ((1 / T : ℝ) : ℂ) * (star a * b * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ω * t)) by ring, Complex.re_ofReal_mul]
    field_simp
  have l := ((Complex.continuous_re.tendsto _).comp ((phase_mean h).const_mul (star a * b))).const_mul 2 |>.const_add (‖a‖ ^ 2 + ‖b‖ ^ 2)
  rw [mul_zero, Complex.zero_re, mul_zero, add_zero] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (key T hT).symm

/-- The mean over time of one link that turns at the rate `δ`. -/
theorem link_mean (z : ℂ) (δ : ℝ) : Tendsto (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, z * Complex.exp (Complex.I * δ * t)) atTop (𝓝 (if δ = 0 then z else 0)) := by
  split_ifs with h
  · simpa [h] using const_mean z
  · have l := (phase_mean h).const_mul z
    rw [mul_zero] at l
    refine l.congr fun T => ?_
    rw [intervalIntegral.integral_const_mul]; ring

/-- **The mean over time reads the levels**, in every world and every state: the link between two levels stays if their energies agree and is gone if they do not. -/
theorem time_reads (W : World) (φ : W.State) (i j : W.Level) :
    Tendsto (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, φ.mean (W.later t (jump W.level i j))) atTop (𝓝 (if W.energy i - W.energy j = 0 then φ.mean (jump W.level i j) else 0)) := by
  refine (link_mean (φ.mean (jump W.level i j)) (W.energy i - W.energy j)).congr fun T => ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  show _ = φ.mean (flow W.clock t (jump W.level i j))
  rw [W.turns.flow_jump, map_smul, smul_eq_mul, mul_comm]; congr 2; push_cast; ring

/-- **The mean over time is the snap.** If the energies differ by whole numbers, the mean over a long time of a state `ρ` that runs on its clock is the tree's readout `RH.Snap.snap`, entry by entry: the weights, and the links inside one energy. -/
theorem time_is_snap {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} (h : ∀ i j, ∃ n : ℤ, w i - w j = n) (ρ : Matrix ι ι ℂ) (i j : ι) :
    Tendsto (fun T : ℝ => ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T, ρ i j * Complex.exp (Complex.I * ((w i - w j : ℝ) : ℂ) * t)) atTop (𝓝 (RH.Snap.snap w ρ i j)) := by
  have l := link_mean (ρ i j) (w i - w j)
  rw [RH.Snap.snap_of_int h]
  simpa only [sub_eq_zero] using l

end RH.SchrodingerJoin

#print axioms RH.SchrodingerJoin.fringes_wash
#print axioms RH.SchrodingerJoin.time_reads
#print axioms RH.SchrodingerJoin.time_is_snap
