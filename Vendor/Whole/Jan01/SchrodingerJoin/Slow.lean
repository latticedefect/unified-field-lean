import Vendor.Whole.Jan01.SchrodingerJoin.Free
import Vendor.Whole.Dec30.ThesisDirac.RestClock

/-!
# A slow electron obeys Schrödinger's equation: Dirac's equation as the speed of light grows

**In plain words.** Take a packet of electrons that are at rest in the sense of Dirac's matrix `γ⁰`, and let it run by Dirac's equation with the speed of light `c`. Take off the fast clock `e^{−i m c² t}` of its rest mass. What is left is Schrödinger's packet up to `C (1 + |t|)/c`, at every place and time, with one `C` for all `c ≥ 1`.

* `hc c m k = c · ham (m c) k`: the tree's Dirac energy (`RH.SpinSlip.ham`, `H² = E²` by `ham_sq`) with `c` in it: `m c² γ⁰ + c γ⁰ γ·k`.
* `electron c m Φ`: the packet. **`electron_solves`**: it solves Dirac's equation `i ∂_t Ψ = m c² γ⁰ Ψ − i c Σ γ⁰ γⁱ ∂_i Ψ`.
* `slow_wave`: the error for one wave. **`dirac_to_schrodinger`**: the theorem.

The tree had the turn of Foldy and Wouthuysen for one wave (`turn_to_rest`), which brings Dirac's energy to `E γ⁰`; here `E = m c² + k²/2m − …` is put to work on whole packets.

**What it teaches.** The mass does two things. It is the fast clock `m c²` that no one sees, and it is the slowness `1/2m` of what is left. Dirac's `m` and the `m` of the hop (`hop_to_schrodinger`) are the same letter in the same equation.

**What it is not.** No field acts on the electron. The limit is classical (Foldy and Wouthuysen 1950; Pauli).
-/

set_option autoImplicit false

noncomputable section

namespace RH.SchrodingerJoin

open MeasureTheory Filter Topology Matrix RH.ThesisCh10.Continuum RH.SpinSlip RH.DiracTwistor

/-- A spinor. -/
abbrev Sp := Fin 4 → ℂ

/-- **Dirac's energy with the speed of light `c`**: `m c² γ⁰ + c γ⁰ γ·k`. -/
def hc (c m : ℝ) (k : K) : Matrix (Fin 4) (Fin 4) ℂ := (c : ℂ) • ham (m * c) k

/-- The energy `√(m² c⁴ + c² k²)`. -/
def ec (c m : ℝ) (k : K) : ℝ := c * energy (m * c) k

theorem dot_nsq (k : K) : dot k k = nsq k := by simp [dot, nsq, dotProduct, Fin.sum_univ_three]

theorem ec_sq {c m : ℝ} (k : K) : ec c m k ^ 2 = (m * c ^ 2) ^ 2 + c ^ 2 * nsq k := by
  rw [ec, mul_pow, energy, Real.sq_sqrt (by have := nsq_nonneg k; rw [dot_nsq]; positivity), dot_nsq]; ring

theorem ec_ge {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (k : K) : m * c ^ 2 ≤ ec c m k ∧ c * √(nsq k) ≤ ec c m k := by
  have h0 : 0 ≤ ec c m k := mul_nonneg hc.le (Real.sqrt_nonneg _)
  have n := nsq_nonneg k
  refine ⟨abs_le_of_sq_le_sq' ?_ h0 |>.2, abs_le_of_sq_le_sq' ?_ h0 |>.2⟩ <;> rw [ec_sq]
  · nlinarith [mul_nonneg (sq_nonneg c) n]
  · rw [mul_pow, Real.sq_sqrt n]; nlinarith [sq_nonneg (m * c ^ 2)]

theorem ec_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (k : K) : 0 < ec c m k := lt_of_lt_of_le (by positivity) (ec_ge hc hm k).1

theorem ec_cont (c m : ℝ) : Continuous (ec c m) := by unfold ec energy dot; fun_prop

theorem hc_sq (c m : ℝ) (k : K) (u : Sp) : hc c m k *ᵥ (hc c m k *ᵥ u) = ((ec c m k : ℂ) ^ 2) • u := by
  rw [mulVec_mulVec, hc, smul_mul_smul_comm, ham_sq, smul_smul, smul_mulVec, one_mulVec, ec]
  congr 1; push_cast; ring

/-- Each of Dirac's matrices only moves the components and turns their phases. -/
theorem gam_le (μ : Fin 4) (u : Sp) : ‖gam μ *ᵥ u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  fin_cases μ <;> fin_cases i <;> simp [gam, mulVec, dotProduct, Fin.sum_univ_four] <;> exact norm_le_pi_norm u _

/-- The part of the energy that moves. -/
def mov (k : K) (u : Sp) : Sp := ∑ i : Fin 3, (k i : ℂ) • (gam 0 *ᵥ (gam i.succ *ᵥ u))

theorem hc_apply (c m : ℝ) (k : K) (u : Sp) : hc c m k *ᵥ u = ((m * c ^ 2 : ℝ) : ℂ) • (gam 0 *ᵥ u) + (c : ℂ) • mov k u := by
  have e : ham (m * c) k = ((m * c : ℝ) : ℂ) • gam 0 + ∑ i : Fin 3, (k i : ℂ) • (gam 0 * gam i.succ) := by
    rw [ham, Fin.sum_univ_three, mul_add, mul_smul_comm, mul_one, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm]; rfl
  rw [hc, e, smul_mulVec, add_mulVec, smul_add, smul_mulVec, smul_smul, sum_mulVec, mov]
  congr 2
  · push_cast; ring
  · exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, mulVec_mulVec]

theorem mov_le (k : K) (u : Sp) : ‖mov k u‖ ≤ 2 * √(nsq k) * ‖u‖ := by
  have h1 : ‖mov k u‖ ≤ ∑ i : Fin 3, |k i| * ‖u‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
    rw [norm_smul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left ((gam_le _ _).trans (gam_le _ _)) (abs_nonneg _)
  rw [← Finset.sum_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h2 : (∑ i : Fin 3, |k i|) ^ 2 ≤ 3 * nsq k := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3))) (f := fun i => |k i|)
    simpa [nsq, dotProduct, sq] using this
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (nsq_nonneg k)]; linarith [nsq_nonneg k]

theorem hc_le {c m : ℝ} (hc0 : 0 < c) (hm : 0 < m) (k : K) (u : Sp) : ‖hc c m k *ᵥ u‖ ≤ 3 * ec c m k * ‖u‖ := by
  rw [hc_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hc0.le]
  have h1 := mul_le_mul_of_nonneg_left (gam_le 0 u) (by positivity : 0 ≤ m * c ^ 2)
  have h2 := mul_le_mul_of_nonneg_left (mov_le k u) hc0.le
  have h3 := ec_ge hc0 hm k
  nlinarith [mul_le_mul_of_nonneg_right h3.1 (norm_nonneg u), mul_le_mul_of_nonneg_right h3.2 (norm_nonneg u)]

/-! ## The electron -/

/-- One wave of the electron after the time `t`. -/
def ev (c m t : ℝ) (k : K) (u : Sp) : Sp := ((Real.cos (ec c m k * t) : ℝ) : ℂ) • u - (Complex.I * ((Real.sin (ec c m k * t) / ec c m k : ℝ) : ℂ)) • (hc c m k *ᵥ u)

theorem ev_zero (c m : ℝ) (k : K) (u : Sp) : ev c m 0 k u = u := by simp [ev]

theorem ev_deriv {c m : ℝ} (hc0 : 0 < c) (hm : 0 < m) (t : ℝ) (k : K) (u : Sp) : HasDerivAt (fun t => ev c m t k u) (-Complex.I • (hc c m k *ᵥ ev c m t k u)) t := by
  have hE := (ec_pos hc0 hm k).ne'
  have hE' : (ec c m k : ℂ) ≠ 0 := by exact_mod_cast hE
  have l : HasDerivAt (fun t : ℝ => ec c m k * t) (ec c m k) t := by simpa using (hasDerivAt_id t).const_mul (ec c m k)
  have h1 := (l.cos.ofReal_comp.smul_const u).sub ((((l.sin.div_const (ec c m k)).ofReal_comp).const_mul Complex.I).smul_const (hc c m k *ᵥ u))
  refine h1.congr_deriv ?_
  rw [ev, mulVec_sub, mulVec_smul, mulVec_smul, hc_sq, smul_sub, smul_smul, smul_smul, smul_smul, sub_eq_add_neg, sub_eq_add_neg, add_comm, ← neg_smul, ← neg_smul]
  congr 2
  · push_cast; field_simp
  · push_cast; field_simp; rw [Complex.I_sq]; ring

theorem ev_le {c m : ℝ} (hc0 : 0 < c) (hm : 0 < m) (t : ℝ) (k : K) (u : Sp) : ‖ev c m t k u‖ ≤ 4 * ‖u‖ := by
  have hE := ec_pos hc0 hm k
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hE]
  have h1 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (ec c m k * t)) (norm_nonneg u)
  have h2 : |Real.sin (ec c m k * t)| / ec c m k * ‖hc c m k *ᵥ u‖ ≤ 1 / ec c m k * (3 * ec c m k * ‖u‖) :=
    mul_le_mul (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hE.le) (hc_le hc0 hm k u) (norm_nonneg _) (by positivity)
  have h3 : 1 / ec c m k * (3 * ec c m k * ‖u‖) = 3 * ‖u‖ := by field_simp
  linarith

theorem hc_cont (c m : ℝ) : Continuous fun p : K × Sp => hc c m p.1 *ᵥ p.2 := by
  simp only [hc_apply, mov]
  have g : ∀ μ, Continuous fun u : Sp => gam μ *ᵥ u := fun μ => continuous_const.matrix_mulVec continuous_id
  have h1 : Continuous fun p : K × Sp => gam 0 *ᵥ p.2 := (g 0).comp continuous_snd
  have h2 : ∀ i : Fin 3, Continuous fun p : K × Sp => gam 0 *ᵥ (gam i.succ *ᵥ p.2) := fun i => (g 0).comp ((g _).comp continuous_snd)
  have h3 : Continuous fun p : K × Sp => ∑ i : Fin 3, ((p.1 i : ℝ) : ℂ) • (gam 0 *ᵥ (gam i.succ *ᵥ p.2)) :=
    continuous_finset_sum _ fun i _ => Continuous.smul (f := fun p : K × Sp => ((p.1 i : ℝ) : ℂ)) (by fun_prop) (h2 i)
  have h4 : Continuous fun p : K × Sp => ((m * c ^ 2 : ℝ) : ℂ) • (gam 0 *ᵥ p.2) := h1.const_smul ((m * c ^ 2 : ℝ) : ℂ)
  have h5 : Continuous fun p : K × Sp => (c : ℂ) • ∑ i : Fin 3, ((p.1 i : ℝ) : ℂ) • (gam 0 *ᵥ (gam i.succ *ᵥ p.2)) := h3.const_smul (c : ℂ)
  exact h4.add h5

theorem joint_meas {g : K × Sp → Sp} (hg : Continuous g) {Φ : K → Sp} (h : AEStronglyMeasurable Φ volume) : AEStronglyMeasurable (fun k => g (k, Φ k)) volume :=
  hg.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk h)

theorem ev_cont {c m : ℝ} (hc0 : 0 < c) (hm : 0 < m) (t : ℝ) : Continuous fun p : K × Sp => ev c m t p.1 p.2 := by
  have e : Continuous fun p : K × Sp => ec c m p.1 := (ec_cont c m).comp continuous_fst
  have d : Continuous fun p : K × Sp => Real.sin (ec c m p.1 * t) / ec c m p.1 := (Real.continuous_sin.comp (e.mul continuous_const)).div e fun p => (ec_pos hc0 hm p.1).ne'
  unfold ev
  exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (e.mul continuous_const))).smul continuous_snd).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp d)).smul (hc_cont c m))

theorem tame_ev {Φ : K → Sp} (h : Tame Φ) {c m : ℝ} (hc0 : 0 < c) (hm : 0 < m) (t : ℝ) : Tame fun k => ev c m t k (Φ k) := by
  have me : AEStronglyMeasurable (fun k => ev c m t k (Φ k)) volume := joint_meas (g := fun p => ev c m t p.1 p.2) (ev_cont hc0 hm t) h.meas
  have cn : Continuous fun k => 1 + nsq k ^ 2 := by have := nsq_cont; fun_prop
  have m0 : AEStronglyMeasurable (fun k => (1 + nsq k ^ 2) * ‖ev c m t k (Φ k)‖) volume := cn.aestronglyMeasurable.mul me.norm
  refine ⟨me, (h.int.const_mul 4).mono' m0 (.of_forall fun k => ?_)⟩
  have b0 : 0 ≤ 1 + nsq k ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg b0 (norm_nonneg _))]
  have := mul_le_mul_of_nonneg_left (ev_le hc0 hm t k (Φ k)) b0
  linarith

/-- **The packet of electrons** with the waves `Φ`. -/
def electron (c m : ℝ) (Φ : K → Sp) (t : ℝ) (x : K) : Sp := packet (fun _ => 0) (fun k => ev c m t k (Φ k)) 0 x

/-- **Dirac's operator in space**, with the speed of light `c`: `m c² γ⁰ − i c Σ γ⁰ γⁱ ∂_i`. -/
def diracx (c m : ℝ) (f : K → Sp) (x : K) : Sp :=
  ((m * c ^ 2 : ℝ) : ℂ) • (gam 0 *ᵥ f x) + (c : ℂ) • ∑ i : Fin 3, (-Complex.I) • (gam 0 *ᵥ (gam i.succ *ᵥ deriv (fun s : ℝ => f (x + s • (Pi.single i 1 : K))) 0))

/-- The slope of a packet. -/
theorem packet_slope {φ : K → Sp} (h : Tame φ) (x : K) (i : Fin 3) : deriv (fun s : ℝ => packet (fun _ => 0) φ 0 (x + s • (Pi.single i 1 : K))) 0 = ∫ k, (Complex.I * (k i : ℂ) * wave (fun _ => 0) 0 x k) • φ k := by
  have c0 : Continuous fun _ : K => (0 : ℝ) := continuous_const
  have m1 : Mild fun k : K => Complex.I * ((k ⬝ᵥ (Pi.single i 1 : K) : ℝ) : ℂ) := ⟨by fun_prop, 1, zero_le_one, fun k => by
    rw [norm_mul, Complex.norm_I, one_mul, one_mul, Complex.norm_real, dotProduct_single_one]; exact comp_le k i⟩
  obtain ⟨C, _, hC⟩ := m1.bound
  have := (pk_deriv h (p := fun s k => wave (fun _ => 0) 0 (x + s • (Pi.single i 1 : K)) k) (fun s => by simpa using mild_one.wave c0 0 _) (fun s => m1.wave c0 0 _)
      (fun s k => by rw [norm_mul, norm_wave, mul_one]; exact hC k) (fun s k => wave_line (fun _ => 0) 0 x _ k s) 0).deriv
  simpa only [packet, zero_smul, add_zero, dotProduct_single_one] using this

theorem gam_integral (μ : Fin 4) {f : K → Sp} (hf : Integrable f) : gam μ *ᵥ ∫ k, f k = ∫ k, gam μ *ᵥ f k :=
  ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gam μ))).integral_comp_comm hf).symm

/-- **The packet solves Dirac's equation.** -/
theorem electron_solves {Φ : K → Sp} (h : Tame Φ) {c m : ℝ} (hc0 : 0 < c) (hm : 0 < m) (t : ℝ) (x : K) :
    HasDerivAt (fun t => electron c m Φ t x) (-Complex.I • diracx c m (electron c m Φ t) x) t := by
  have c0 : Continuous fun _ : K => (0 : ℝ) := continuous_const
  have hT := tame_ev h hc0 hm
  have W : ∀ t, Integrable fun k => wave (fun _ => 0) 0 x k • ev c m t k (Φ k) := fun t => by simpa using (hT t).integrable (mild_one.wave c0 0 x)
  have mi : ∀ i : Fin 3, Mild fun k : K => Complex.I * (k i : ℂ) := fun i => ⟨by fun_prop, 1, zero_le_one, fun k => by
    rw [norm_mul, Complex.norm_I, one_mul, one_mul, Complex.norm_real]; exact comp_le k i⟩
  have Wi : ∀ i : Fin 3, Integrable fun k => (Complex.I * (k i : ℂ) * wave (fun _ => 0) 0 x k) • ev c m t k (Φ k) := fun i => (hT t).integrable ((mi i).wave c0 0 x)
  have eE : ∀ k, ec c m k ≤ (m * c ^ 2 + c) * (1 + nsq k ^ 2) := fun k => by
    have n := nsq_nonneg k
    have h1 : ec c m k ≤ m * c ^ 2 + c * √(nsq k) := abs_le_of_sq_le_sq' (by rw [ec_sq, add_sq, mul_pow c, Real.sq_sqrt n]; have : 0 ≤ 2 * (m * c ^ 2) * (c * √(nsq k)) := by positivity
                                                                             linarith) (by positivity) |>.2
    have h2 : √(nsq k) ≤ 1 + nsq k ^ 2 := by nlinarith [Real.sq_sqrt n, sq_nonneg (√(nsq k) - 1), nsq_le k, Real.sqrt_nonneg (nsq k), sq_nonneg (nsq k - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le, mul_nonneg (by positivity : 0 ≤ m * c ^ 2) (sq_nonneg (nsq k))]
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t) (F := fun t k => wave (fun _ => 0) 0 x k • ev c m t k (Φ k)) (F' := fun t k => wave (fun _ => 0) 0 x k • (-Complex.I • (hc c m k *ᵥ ev c m t k (Φ k))))
    (bound := fun k => 12 * (m * c ^ 2 + c) * ((1 + nsq k ^ 2) * ‖Φ k‖)) univ_mem (.of_forall fun t => (W t).aestronglyMeasurable) (W t)
    (((wave_cont c0 0 x).aestronglyMeasurable).smul ((joint_meas (g := fun p => hc c m p.1 *ᵥ p.2) (hc_cont c m) (hT t).meas).const_smul (-Complex.I)))
    (.of_forall fun k t _ => by
      rw [norm_smul, norm_wave, one_mul, norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (hc_le hc0 hm k _).trans ?_
      have h1 := ev_le hc0 hm t k (Φ k)
      have h2 := mul_le_mul (eE k) h1 (norm_nonneg _) (by positivity)
      nlinarith) (h.int.const_mul _) (.of_forall fun k t _ => by have := (ev_deriv hc0 hm t k (Φ k)).const_smul (wave (fun _ => 0) 0 x k); exact this)).2
  refine d.congr_deriv ?_
  have g1 := W t
  rw [diracx]
  have s1 : ∀ i : Fin 3, deriv (fun s : ℝ => electron c m Φ t (x + s • (Pi.single i 1 : K))) 0 = ∫ k, (Complex.I * (k i : ℂ) * wave (fun _ => 0) 0 x k) • ev c m t k (Φ k) := fun i => packet_slope (hT t) x i
  simp only [s1]
  have gi : ∀ (μ : Fin 4) {f : K → Sp}, Integrable f → Integrable fun k => gam μ *ᵥ f k := fun μ f hf => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (gam μ))).integrable_comp hf
  have e2 : ∀ i : Fin 3, (-Complex.I) • (gam 0 *ᵥ (gam i.succ *ᵥ ∫ k, (Complex.I * (k i : ℂ) * wave (fun _ => 0) 0 x k) • ev c m t k (Φ k))) =
      ∫ k, (-Complex.I) • (gam 0 *ᵥ (gam i.succ *ᵥ ((Complex.I * (k i : ℂ) * wave (fun _ => 0) 0 x k) • ev c m t k (Φ k)))) := fun i => by
    rw [gam_integral _ (Wi i), gam_integral _ (gi _ (Wi i)), integral_smul]
  have e1 : electron c m Φ t x = ∫ k, wave (fun _ => 0) 0 x k • ev c m t k (Φ k) := rfl
  have I1 : Integrable fun k => ((m * c ^ 2 : ℝ) : ℂ) • (gam 0 *ᵥ (wave (fun _ => 0) 0 x k • ev c m t k (Φ k))) := (gi 0 g1).smul ((m * c ^ 2 : ℝ) : ℂ)
  have I2 : ∀ i : Fin 3, Integrable fun k => (-Complex.I) • (gam 0 *ᵥ (gam i.succ *ᵥ ((Complex.I * (k i : ℂ) * wave (fun _ => 0) 0 x k) • ev c m t k (Φ k)))) := fun i => (gi 0 (gi i.succ (Wi i))).smul (-Complex.I)
  have I3 : Integrable fun k => ∑ i : Fin 3, (-Complex.I) • (gam 0 *ᵥ (gam i.succ *ᵥ ((Complex.I * (k i : ℂ) * wave (fun _ => 0) 0 x k) • ev c m t k (Φ k)))) := integrable_finset_sum _ fun i _ => I2 i
  have I4 : Integrable fun k => (c : ℂ) • ∑ i : Fin 3, (-Complex.I) • (gam 0 *ᵥ (gam i.succ *ᵥ ((Complex.I * (k i : ℂ) * wave (fun _ => 0) 0 x k) • ev c m t k (Φ k)))) := I3.smul (c : ℂ)
  rw [e1, gam_integral _ g1, Finset.sum_congr rfl fun i _ => e2 i, ← integral_finset_sum _ fun i _ => I2 i, ← integral_smul, ← integral_smul, ← integral_add I1 I4, ← integral_smul]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [mulVec_smul, smul_smul]
  rw [hc_apply, mov]
  simp only [smul_add, smul_smul, Finset.smul_sum]
  congr 1
  · congr 1; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    linear_combination (-Complex.I * (c : ℂ) * k i * wave (fun _ => 0) 0 x k) * Complex.I_mul_I

/-! ## The limit -/

/-- The energy beyond `m c²` is `k²/2m`, up to `k⁴/(8 m³ c²)`. -/
theorem ec_near {c m : ℝ} (hc0 : 0 < c) (hm : 0 < m) (k : K) : ec c m k - m * c ^ 2 ≤ nsq k / (2 * m) ∧ |ec c m k - m * c ^ 2 - nsq k / (2 * m)| ≤ nsq k ^ 2 / (8 * m ^ 3 * c ^ 2) := by
  have n := nsq_nonneg k
  have hE := ec_ge hc0 hm k
  have hE0 := ec_pos hc0 hm k
  obtain ⟨A, hA⟩ : ∃ A, A = m * c ^ 2 + nsq k / (2 * m) := ⟨_, rfl⟩
  have A0 : m * c ^ 2 ≤ A := by rw [hA]; have : 0 ≤ nsq k / (2 * m) := by positivity
                                linarith
  have As : A ^ 2 = ec c m k ^ 2 + nsq k ^ 2 / (4 * m ^ 2) := by rw [hA, ec_sq]; field_simp; ring
  have le : ec c m k ≤ A := abs_le_of_sq_le_sq' (by rw [As]; have : 0 ≤ nsq k ^ 2 / (4 * m ^ 2) := by positivity
                                                    linarith) (by linarith [show 0 < m * c ^ 2 by positivity]) |>.2
  refine ⟨by rw [hA] at le; linarith, ?_⟩
  have e : ec c m k - m * c ^ 2 - nsq k / (2 * m) = -(A - ec c m k) := by rw [hA]; ring
  rw [e, abs_neg, abs_of_nonneg (by linarith)]
  have p : (A - ec c m k) * (2 * (m * c ^ 2)) ≤ nsq k ^ 2 / (4 * m ^ 2) := by
    have : (A - ec c m k) * (A + ec c m k) = nsq k ^ 2 / (4 * m ^ 2) := by linear_combination As
    rw [← this]; exact mul_le_mul_of_nonneg_left (by linarith [hE.1]) (by linarith)
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at p
  nlinarith

/-- **One slow wave.** -/
theorem slow_wave {c m : ℝ} (hc0 : 0 < c) (hm : 0 < m) (t : ℝ) (k : K) {u : Sp} (hu : gam 0 *ᵥ u = u) :
    ‖Complex.exp (Complex.I * ((m * c ^ 2 * t : ℝ) : ℂ)) • ev c m t k u - Complex.exp (Complex.I * ((-(t * (nsq k / (2 * m))) : ℝ) : ℂ)) • u‖ ≤
      (|t| * (nsq k ^ 2 / (8 * m ^ 3 * c ^ 2)) + (nsq k / (2 * m) + 2 * c * √(nsq k)) / (m * c ^ 2)) * ‖u‖ := by
  have hE := ec_pos hc0 hm k
  have hE' : (ec c m k : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  obtain ⟨n1, n2⟩ := ec_near hc0 hm k
  have n3 := ec_ge hc0 hm k
  obtain ⟨w, hw⟩ : ∃ w, w = hc c m k *ᵥ u - (ec c m k : ℂ) • u := ⟨_, rfl⟩
  have wn : ‖w‖ ≤ (nsq k / (2 * m) + 2 * c * √(nsq k)) * ‖u‖ := by
    have e : w = ((m * c ^ 2 - ec c m k : ℝ) : ℂ) • u + (c : ℂ) • mov k u := by rw [hw, hc_apply, hu]; push_cast; rw [sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc0.le, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [n3.1])]
    have h1 := mul_le_mul_of_nonneg_right n1 (norm_nonneg u)
    have h2 := mul_le_mul_of_nonneg_left (mov_le k u) hc0.le
    nlinarith
  have e1 : ev c m t k u = Complex.exp (Complex.I * ((-(ec c m k * t) : ℝ) : ℂ)) • u - (Complex.I * ((Real.sin (ec c m k * t) / ec c m k : ℝ) : ℂ)) • w := by
    have : Complex.exp (Complex.I * ((-(ec c m k * t) : ℝ) : ℂ)) = ((Real.cos (ec c m k * t) : ℝ) : ℂ) - ((Real.sin (ec c m k * t) : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [this, ev, hw, smul_sub, smul_smul, sub_smul]
    have : Complex.I * ((Real.sin (ec c m k * t) / ec c m k : ℝ) : ℂ) * (ec c m k : ℂ) = ((Real.sin (ec c m k * t) : ℝ) : ℂ) * Complex.I := by push_cast; field_simp
    rw [this]; abel
  have e2 : Complex.exp (Complex.I * ((m * c ^ 2 * t : ℝ) : ℂ)) • ev c m t k u - Complex.exp (Complex.I * ((-(t * (nsq k / (2 * m))) : ℝ) : ℂ)) • u =
      (Complex.exp (Complex.I * ((m * c ^ 2 * t - ec c m k * t : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(t * (nsq k / (2 * m))) : ℝ) : ℂ))) • u -
        (Complex.exp (Complex.I * ((m * c ^ 2 * t : ℝ) : ℂ)) * (Complex.I * ((Real.sin (ec c m k * t) / ec c m k : ℝ) : ℂ))) • w := by
    rw [e1, smul_sub, smul_smul, smul_smul, ← Complex.exp_add, sub_smul]
    have : Complex.I * ((m * c ^ 2 * t : ℝ) : ℂ) + Complex.I * ((-(ec c m k * t) : ℝ) : ℂ) = Complex.I * ((m * c ^ 2 * t - ec c m k * t : ℝ) : ℂ) := by push_cast; ring
    rw [this]; abel
  rw [e2, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ((phase_near _ _).trans ?_) (norm_nonneg _)
    rw [show m * c ^ 2 * t - ec c m k * t - -(t * (nsq k / (2 * m))) = -(t * (ec c m k - m * c ^ 2 - nsq k / (2 * m))) by ring, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left n2 (abs_nonneg _)
  · rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hE]
    have h1 : |Real.sin (ec c m k * t)| / ec c m k ≤ 1 / (m * c ^ 2) := div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) n3.1
    calc _ ≤ 1 / (m * c ^ 2) * ((nsq k / (2 * m) + 2 * c * √(nsq k)) * ‖u‖) := mul_le_mul h1 wn (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- **Dirac's equation becomes Schrödinger's as the speed of light grows.** A packet of electrons at rest in the sense of `γ⁰`, run by Dirac's equation with the speed of light `c`, its fast clock `e^{−i m c² t}` taken off, is Schrödinger's packet with the same start and the same mass,
up to `C (1 + |t|)/c` at every place and time, with one `C` for all `c ≥ 1`. -/
theorem dirac_to_schrodinger {Φ : K → Sp} (h : Tame Φ) (rest : ∀ k, gam 0 *ᵥ Φ k = Φ k) {m : ℝ} (hm : 0 < m) :
    (∀ c x, electron c m Φ 0 x = packet (fun k => nsq k / (2 * m)) Φ 0 x) ∧
    ∃ C, 0 ≤ C ∧ ∀ c, 1 ≤ c → ∀ t x, ‖Complex.exp (Complex.I * ((m * c ^ 2 * t : ℝ) : ℂ)) • electron c m Φ t x - packet (fun k => nsq k / (2 * m)) Φ t x‖ ≤ C * (1 + |t|) / c := by
  have c0 : Continuous fun _ : K => (0 : ℝ) := continuous_const
  refine ⟨fun c x => by simp [electron, packet, wave, ev_zero], (1 / (8 * m ^ 3) + 1 / (2 * m ^ 2) + 2 / m) * ∫ k, (1 + nsq k ^ 2) * ‖Φ k‖,
    mul_nonneg (by positivity) (integral_nonneg fun k => by positivity), fun c hc1 t x => ?_⟩
  have hc0 : 0 < c := by linarith
  have i1 : Integrable fun k => wave (fun _ => 0) 0 x k • ev c m t k (Φ k) := by simpa using (tame_ev h hc0 hm t).integrable (mild_one.wave c0 0 x)
  have i2 : Integrable fun k => wave (fun k => nsq k / (2 * m)) t x k • Φ k := by simpa using h.integrable (mild_one.wave (nsq_cont.div_const _) t x)
  have i3 : Integrable fun k => Complex.exp (Complex.I * ((m * c ^ 2 * t : ℝ) : ℂ)) • wave (fun _ => 0) 0 x k • ev c m t k (Φ k) := by
    have := i1.smul (Complex.exp (Complex.I * ((m * c ^ 2 * t : ℝ) : ℂ))); exact this
  rw [electron, packet, packet, ← integral_smul, ← integral_sub i3 i2,
    show (1 / (8 * m ^ 3) + 1 / (2 * m ^ 2) + 2 / m) * (∫ k, (1 + nsq k ^ 2) * ‖Φ k‖) * (1 + |t|) / c = ((1 / (8 * m ^ 3) + 1 / (2 * m ^ 2) + 2 / m) * (1 + |t|) / c) * ∫ k, (1 + nsq k ^ 2) * ‖Φ k‖ by ring, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h.int.const_mul _) (.of_forall fun k => ?_)
  have n := nsq_nonneg k
  have e : Complex.exp (Complex.I * ((m * c ^ 2 * t : ℝ) : ℂ)) • wave (fun _ => 0) 0 x k • ev c m t k (Φ k) - wave (fun k => nsq k / (2 * m)) t x k • Φ k =
      wave (fun _ => 0) 0 x k • (Complex.exp (Complex.I * ((m * c ^ 2 * t : ℝ) : ℂ)) • ev c m t k (Φ k) - Complex.exp (Complex.I * ((-(t * (nsq k / (2 * m))) : ℝ) : ℂ)) • Φ k) := by
    rw [smul_sub, smul_comm, smul_smul (wave _ _ _ _) (Complex.exp _) (Φ k), wave, wave, ← Complex.exp_add]
    congr 3; push_cast; ring
  rw [e, norm_smul, norm_wave, one_mul, ← mul_assoc]
  refine (slow_wave hc0 hm t k (rest k)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have q1 : nsq k ^ 2 ≤ 1 + nsq k ^ 2 := by linarith
  have q2 := nsq_le k
  have q3 : √(nsq k) ≤ 1 + nsq k ^ 2 := by nlinarith [Real.sq_sqrt n, sq_nonneg (√(nsq k) - 1), Real.sqrt_nonneg (nsq k), sq_nonneg (nsq k - 1)]
  have cc : 1 / c ^ 2 ≤ 1 / c := one_div_le_one_div_of_le hc0 (by nlinarith)
  have t0 := abs_nonneg t
  have a1 : |t| * (nsq k ^ 2 / (8 * m ^ 3 * c ^ 2)) ≤ (1 + |t|) * (1 / (8 * m ^ 3)) * (1 / c) * (1 + nsq k ^ 2) := by
    calc _ = |t| * (1 / (8 * m ^ 3)) * (1 / c ^ 2) * nsq k ^ 2 := by field_simp
      _ ≤ _ := by gcongr; linarith
  have a2 : nsq k / (2 * m) / (m * c ^ 2) ≤ (1 + |t|) * (1 / (2 * m ^ 2)) * (1 / c) * (1 + nsq k ^ 2) := by
    calc _ = 1 * (1 / (2 * m ^ 2)) * (1 / c ^ 2) * nsq k := by field_simp
      _ ≤ _ := by gcongr; linarith
  have a3 : 2 * c * √(nsq k) / (m * c ^ 2) ≤ (1 + |t|) * (2 / m) * (1 / c) * (1 + nsq k ^ 2) := by
    calc _ = 1 * (2 / m) * (1 / c) * √(nsq k) := by field_simp
      _ ≤ _ := by gcongr; linarith
  calc _ = |t| * (nsq k ^ 2 / (8 * m ^ 3 * c ^ 2)) + nsq k / (2 * m) / (m * c ^ 2) + 2 * c * √(nsq k) / (m * c ^ 2) := by rw [add_div]; ring
    _ ≤ _ := add_le_add (add_le_add a1 a2) a3
    _ = _ := by ring

end RH.SchrodingerJoin

#print axioms RH.SchrodingerJoin.electron_solves
#print axioms RH.SchrodingerJoin.dirac_to_schrodinger
