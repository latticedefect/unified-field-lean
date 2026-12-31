import Vendor.Whole.Dec30.FreeString.Vertex
import Vendor.Whole.Dec30.FreeString.Green
import Vendor.Whole.Dec30.FreeString.Height

/-!
# Every word is a finite combination of kicks, uniformly in the number of points

The insertions: `insA g n v = e^{θ_v G(0)/2} cos(p_v · log height / g_n)`, `p_v = 1/(v + 1)`, `θ_v = p_v²`, `G = circ (n + 1) covF`; the couplings `Tuned` with the errors `errN`.

* `smear_eq_vtx`: the smeared field is the vertex operator `vtx` with unit weights, almost everywhere on the tables.
* `vop_size`, `vop_smooth`: on the vacuum it is bounded by the bound of the test function, uniformly in `n`, and close to the vertex operator averaged over a small arc, uniformly in large `n`.
* `FinApprox`: up to any `ε`, for all large `n`, a combination of kicks of total weight at most `B`, with `(n + 1)|c|² ≤ Q` and total momentum in `(1/D)ℤ`.
* **`finApprox_word`**: every word is `FinApprox`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. The insertions -/

/-- The momentum of the field number `v`. -/
def pv (v : ℕ) : ℝ := 1 / ((v : ℝ) + 1)

theorem pv_pos (v : ℕ) : 0 < pv v := by unfold pv; positivity

theorem pv_le (v : ℕ) : pv v ≤ 1 := by
  unfold pv
  rw [div_le_one (by positivity)]
  have := Nat.cast_nonneg (α := ℝ) v
  linarith

theorem pv_sq_nonneg (v : ℕ) : 0 ≤ pv v ^ 2 := sq_nonneg _

theorem pv_sq_le (v : ℕ) : pv v ^ 2 ≤ 1 := pow_le_one₀ (pv_pos v).le (pv_le v)

/-- One point. -/
def pt {N : ℕ} (i : Fin N) : Fin N → ℝ := Pi.single i 1

theorem sum_pt {N : ℕ} (i : Fin N) : ∑ j, pt i j = 1 := by simp [pt]

theorem abs_pt_le {N : ℕ} (i j : Fin N) : |pt i j| ≤ 1 := by
  unfold pt
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The renormalisation of the vertex operator of one point. -/
def renN (n v : ℕ) : ℝ := Real.exp (pv v ^ 2 * circ (n + 1) covF 0 / 2)

theorem quad_pt {N : ℕ} (i : Fin N) : quad covF (pt i) (pt i) = circ N covF 0 := by
  rw [pt, quad_single, sub_self]

/-- **The insertions**: the renormalised cosine of the logarithm of the height in units of the coupling. -/
def insA (g : ℕ → ℝ) (n v : ℕ) : Obs := cosObs (renN n v) (pv v / g n)

/-- The errors allowed on `n + 1` tables. -/
def errN (n : ℕ) : ℝ := (((n : ℝ) + 1) * Real.exp |circ (n + 1) covF 0|)⁻¹

theorem errN_pos (n : ℕ) : 0 < errN n := by unfold errN; positivity

theorem errN_le (n : ℕ) : errN n ≤ ((n : ℝ) + 1)⁻¹ := by
  unfold errN
  refine inv_anti₀ (by positivity) ?_
  have : (1 : ℝ) ≤ Real.exp |circ (n + 1) covF 0| := Real.one_le_exp (abs_nonneg _)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem errN_tendsto : Tendsto errN atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact squeeze_zero (fun n => (errN_pos n).le) errN_le h

theorem ren_sq_err_le (n v : ℕ) : renN n v ^ 2 * errN n ≤ ((n : ℝ) + 1)⁻¹ := by
  have h1 : renN n v ^ 2 ≤ Real.exp |circ (n + 1) covF 0| := by
    rw [renN, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_left (le_abs_self (circ (n + 1) covF 0)) (pv_sq_nonneg v)
    have h' := mul_le_of_le_one_left (abs_nonneg (circ (n + 1) covF 0)) (pv_sq_le v)
    push_cast
    linarith
  have h2 := Real.exp_pos |circ (n + 1) covF 0|
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [errN, mul_inv, mul_comm ((n : ℝ) + 1)⁻¹, ← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [← div_eq_mul_inv, div_le_one h2]
  exact h1

section words

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) {g : ℕ → ℝ}

/-- The vacuum on `n + 1` tables. -/
abbrev Om (g : ℕ → ℝ) (n : ℕ) : HN (n + 1) := vac T (n + 1) (cpl_nonneg (g n))

/-- **The smeared field is the vertex operator of the string**, on the tables. -/
theorem smear_eq_vtx (n v : ℕ) (h : Test L) : ∀ᵐ z ∂muN (n + 1), smear L (insA g) n v h z = vtx (g n) (pv v) pt (wgt L n h) z := by
  filter_upwards [ae_mem_tile (n + 1)] with z hz
  rw [smear_apply, vtx_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [insA, cosObs_apply, height_of_tile (hz i), amp, quad_pt, strPhase_apply]
  have e : ∑ j, (pv v • pt i) j / g n * Real.log (z j).im = pv v / g n * Real.log (z i).im := by
    rw [Finset.sum_eq_single i]
    · simp [pt]
    · intro j _ hj; simp [pt, hj]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [e, wgt, renN]
  ring

/-! ## 2. The vertex operators on the vacuum -/

variable {T} (hg : Tuned T errN g)
include hg

/-- The points and the arcs are averages. -/
structure Avg {N : ℕ} (ρ : Fin N → Fin N → ℝ) : Prop where
  sum : ∀ i, ∑ j, ρ i j = 1
  le : ∀ i j, |ρ i j| ≤ 1

omit hg in
theorem avg_pt {N : ℕ} : Avg (pt (N := N)) := ⟨sum_pt, abs_pt_le⟩

omit hg in
theorem avg_box {N : ℕ} [NeZero N] (m : ℕ) : Avg (box (N := N) m) := ⟨fun i => sum_box m i, fun i j => by
  rw [abs_of_nonneg (box_nonneg m i j), ← sum_box m i]
  exact Finset.single_le_sum (f := fun j => box m i j) (fun j _ => box_nonneg m i j) (Finset.mem_univ j)⟩

omit hg in
theorem momentum_ok {v n : ℕ} (hn : v + 1 ≤ n) : 2 * |pv v| ≤ sz n ∧ (sz n)⁻¹ ≤ 2 * |pv v| := by
  rw [abs_of_pos (pv_pos v)]
  have h1 := pv_le v
  have h2 : (4 : ℝ) ≤ sz n := by unfold sz; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨by linarith, ?_⟩
  have h3 : ((v : ℝ) + 1) ≤ sz n := by
    have : ((v : ℝ) + 1) ≤ n := by exact_mod_cast hn
    unfold sz; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h4 : (sz n)⁻¹ ≤ pv v := by rw [pv, one_div]; exact inv_anti₀ (by positivity) h3
  have := pv_pos v
  linarith

/-- The difference of two vertex operators on the vacuum. -/
theorem vop_sub_sq {v n : ℕ} (hn : v + 1 ≤ n) {ρ : Fin (n + 1) → Fin (n + 1) → ℝ} (hρ : Avg ρ) (w w' : Fin (n + 1) → ℝ) {W W' : ℝ}
    (hW : ∑ i, |amp (pv v) pt w i| ≤ W) (hW' : ∑ i, |amp (pv v) ρ w' i| ≤ W') :
    ‖vop (g n) (pv v) pt w (Om T g n) - vop (g n) (pv v) ρ w' (Om T g n)‖ ^ 2 ≤
      (∑ i, ∑ j, (w i * w j * Real.exp (pv v ^ 2 * quad covF (pt i) (pt j)) - w i * w' j * Real.exp (pv v ^ 2 * quad covF (pt i) (ρ j)) -
        w' i * w j * Real.exp (pv v ^ 2 * quad covF (ρ i) (pt j)) + w' i * w' j * Real.exp (pv v ^ 2 * quad covF (ρ i) (ρ j)))) / 2 + (W + W') ^ 2 * errN n := by
  obtain ⟨p1, p2⟩ := momentum_ok hn
  have her := er_nonneg T hg n
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hW
  have hW0' : 0 ≤ W' := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hW'
  set x := vop (g n) (pv v) pt w (Om T g n)
  set y := vop (g n) (pv v) ρ w' (Om T g n)
  have a1 := vop_pair T hg (p := pv v) w w sum_pt sum_pt abs_pt_le abs_pt_le p1 p2
  have a2 := vop_pair T hg (p := pv v) w w' sum_pt hρ.sum abs_pt_le hρ.le p1 p2
  have a3 := vop_pair T hg (p := pv v) w' w hρ.sum sum_pt hρ.le abs_pt_le p1 p2
  have a4 := vop_pair T hg (p := pv v) w' w' hρ.sum hρ.sum hρ.le hρ.le p1 p2
  have re : ∀ {a : ℂ} {b c : ℝ}, ‖a - (b : ℂ)‖ ≤ c → |a.re - b| ≤ c := fun {a b c} h => by
    have := (Complex.abs_re_le_norm (a - (b : ℂ))).trans h
    rwa [Complex.sub_re, Complex.ofReal_re] at this
  have b1 := re (a1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hW hW (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW0) her))
  have b2 := re (a2.trans (mul_le_mul_of_nonneg_right (mul_le_mul hW hW' (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW0) her))
  have b3 := re (a3.trans (mul_le_mul_of_nonneg_right (mul_le_mul hW' hW (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW0') her))
  have b4 := re (a4.trans (mul_le_mul_of_nonneg_right (mul_le_mul hW' hW' (Finset.sum_nonneg fun _ _ => abs_nonneg _) hW0') her))
  have e : ‖x - y‖ ^ 2 = (⟪x, x⟫_ℂ).re - (⟪x, y⟫_ℂ).re - (⟪y, x⟫_ℂ).re + (⟪y, y⟫_ℂ).re := by
    rw [← re_inner_self', inner_sub_left, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re, Complex.sub_re]; ring
  rw [e]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [abs_le] at b1 b2 b3 b4
  nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- The weights of a bounded test function. -/
def Wb (H : ℝ) {n : ℕ} (w : Fin (n + 1) → ℝ) : Prop := ∀ i, |w i| ≤ H / ((n : ℝ) + 1)

omit hg in
theorem Wb.sum_le {H : ℝ} {n : ℕ} {w : Fin (n + 1) → ℝ} (h : Wb H w) : ∑ i, |w i| ≤ H := by
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp

omit hg in
theorem Wb.nonneg {H : ℝ} {n : ℕ} {w : Fin (n + 1) → ℝ} (h : Wb H w) : 0 ≤ H := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h.sum_le

omit hg in
theorem sum_amp_pt {H : ℝ} {n : ℕ} {w : Fin (n + 1) → ℝ} (h : Wb H w) (v : ℕ) : ∑ i, |amp (pv v) pt w i| ≤ H * renN n v := by
  have e : ∀ i, |amp (pv v) pt w i| = |w i| * renN n v := fun i => by rw [amp, quad_pt, abs_mul, Real.abs_exp, renN]
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h.sum_le (Real.exp_pos _).le

omit hg in
theorem sum_amp_box {H Bd : ℝ} {n m : ℕ} {w : Fin (n + 1) → ℝ} (h : Wb H w) (v : ℕ) (hB0 : 0 ≤ Bd) (hB : ∀ i : Fin (n + 1), quad covF (box m i) (box m i) ≤ Bd) :
    ∑ i, |amp (pv v) (box m) w i| ≤ H * Real.exp Bd := by
  have e : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), |amp (pv v) (box m) w i| ≤ |w i| * Real.exp Bd := fun i _ => by
    rw [amp, abs_mul, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    have h0 : 0 ≤ quad covF (box m i) (box m i) := quad_nonneg (fun k hk => covF_nonneg (nu_nonneg hk)) _
    have h1 := mul_le_of_le_one_left h0 (pv_sq_le v)
    have h2 := hB i
    linarith
  refine (Finset.sum_le_sum e).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h.sum_le (Real.exp_pos _).le

omit hg in
/-- Two bounded weights against a kernel with a bounded mean. -/
theorem double_sum_le {H C : ℝ} {n : ℕ} {w w' : Fin (n + 1) → ℝ} (hw : Wb H w) (hw' : Wb H w') {F : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hF : ∀ i, ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j, |F i j| ≤ C) : |∑ i, ∑ j, w i * w' j * F i j| ≤ H ^ 2 * C := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hH := hw.nonneg
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), |∑ j, w i * w' j * F i j| ≤ H / ((n : ℝ) + 1) * (H * C) := fun i _ => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), |w i * w' j * F i j| ≤ H / ((n : ℝ) + 1) * (H / ((n : ℝ) + 1) * |F i j|) := fun j _ => by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul (hw i) (mul_le_mul_of_nonneg_right (hw' j) (abs_nonneg _)) (by positivity) (by positivity)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (hF i) hH
    push_cast at h3
    refine le_trans (le_of_eq ?_) h3
    rw [div_eq_mul_inv]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

/-- **The vertex operators on the vacuum are bounded by the weights, uniformly in the number of points.** -/
theorem vop_size : ∃ C : ℝ, 0 < C ∧ ∀ (v n : ℕ) (H : ℝ) (w : Fin (n + 1) → ℝ), v + 1 ≤ n → Wb H w → ‖vop (g n) (pv v) pt w (Om T g n)‖ ≤ C * H := by
  obtain ⟨C, hC, h2⟩ := second_moment
  refine ⟨√(C + 1), by positivity, fun v n H w hn hw => ?_⟩
  obtain ⟨p1, p2⟩ := momentum_ok hn
  have hH := hw.nonneg
  have a1 := vop_pair T hg (p := pv v) w w sum_pt sum_pt abs_pt_le abs_pt_le p1 p2
  have hW := sum_amp_pt hw v
  have her := er_nonneg T hg n
  have hb := double_sum_le hw hw (F := fun i j => Real.exp (pv v ^ 2 * quad covF (pt i) (pt j))) (C := C) fun i => by
    have := h2 (n + 1) (pv v ^ 2) (pv_sq_nonneg v) (pv_sq_le v) i
    refine le_trans (le_of_eq ?_) this
    exact congrArg _ (Finset.sum_congr rfl fun j _ => abs_of_pos (Real.exp_pos _))
  have a2 := (Complex.abs_re_le_norm _).trans (a1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hW hW (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hW)) her))
  rw [Complex.sub_re, Complex.ofReal_re, re_inner_self'] at a2
  have a3 : H * renN n v * (H * renN n v) * errN n ≤ H ^ 2 * 1 := by
    have h3 := (ren_sq_err_le n v).trans (inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg H)
    refine le_trans (le_of_eq ?_) h4; ring
  have a4 := (abs_le.1 (a2.trans a3)).2
  have a5 := (abs_le.1 hb).2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have : 0 ≤ H ^ 2 * C := by positivity
  linarith

/-- **The vertex operators are close to those averaged over a small arc, uniformly in the number of points.** -/
theorem vop_smooth (H ε : ℝ) (hH : 0 ≤ H) (hε : 0 < ε) : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → ∀ v : ℕ, ∀ᶠ n : ℕ in atTop, ∀ w : Fin (n + 1) → ℝ, Wb H w →
    ‖vop (g n) (pv v) pt w (Om T g n) - vop (g n) (pv v) (box ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊) w (Om T g n)‖ ≤ ε := by
  have hη : 0 < ε ^ 2 / (H ^ 2 + 1) := by positivity
  obtain ⟨r₀, hr₀, h1⟩ := mollify _ hη
  refine ⟨min r₀ (1 / 2), lt_min hr₀ (by norm_num), fun r hr hrr v => ?_⟩
  obtain ⟨N₀, h1⟩ := h1 r hr (hrr.trans_le (min_le_left _ _))
  obtain ⟨Bd, N₁, hBd, h2⟩ := box_bound r hr (hrr.trans_le (min_le_right _ _))
  -- the error of the couplings
  have hE : Tendsto (fun n : ℕ => 2 * (H ^ 2 * ((n : ℝ) + 1)⁻¹ + (H * Real.exp Bd) ^ 2 * errN n)) atTop (𝓝 (2 * (H ^ 2 * 0 + (H * Real.exp Bd) ^ 2 * 0))) := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact ((h.const_mul _).add (errN_tendsto.const_mul _)).const_mul 2
  rw [mul_zero, mul_zero, add_zero, mul_zero] at hE
  filter_upwards [eventually_ge_atTop (max N₀ (max N₁ (v + 1))), hE.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 2 by positivity))] with n hn hEn w hw
  have hn0 : N₀ ≤ n + 1 := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
  have hn1 : N₁ ≤ n + 1 := (((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
  have hnv : v + 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  set m := ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊
  have k1 := vop_sub_sq hg hnv (avg_box m) w w (sum_amp_pt hw v) (sum_amp_box hw v hBd.le fun i => (h2 (n + 1) hn1 i).1)
  have k2 := double_sum_le hw hw (F := fun i j => Real.exp (pv v ^ 2 * quad covF (pt i) (pt j)) - Real.exp (pv v ^ 2 * quad covF (pt i) (box m j)) -
    Real.exp (pv v ^ 2 * quad covF (box m i) (pt j)) + Real.exp (pv v ^ 2 * quad covF (box m i) (box m j))) (C := ε ^ 2 / (H ^ 2 + 1)) fun i =>
      h1 (n + 1) hn0 (pv v ^ 2) (pv_sq_nonneg v) (pv_sq_le v) i
  have e : (∑ i, ∑ j, (w i * w j * Real.exp (pv v ^ 2 * quad covF (pt i) (pt j)) - w i * w j * Real.exp (pv v ^ 2 * quad covF (pt i) (box m j)) -
        w i * w j * Real.exp (pv v ^ 2 * quad covF (box m i) (pt j)) + w i * w j * Real.exp (pv v ^ 2 * quad covF (box m i) (box m j)))) =
      ∑ i, ∑ j, w i * w j * (Real.exp (pv v ^ 2 * quad covF (pt i) (pt j)) - Real.exp (pv v ^ 2 * quad covF (pt i) (box m j)) -
        Real.exp (pv v ^ 2 * quad covF (box m i) (pt j)) + Real.exp (pv v ^ 2 * quad covF (box m i) (box m j))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e] at k1
  have k3 : H ^ 2 * (ε ^ 2 / (H ^ 2 + 1)) ≤ ε ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg H, sq_nonneg ε]
  have k4 := (abs_le.1 k2).2
  have k5 : (H * renN n v + H * Real.exp Bd) ^ 2 * errN n ≤ 2 * (H ^ 2 * ((n : ℝ) + 1)⁻¹ + (H * Real.exp Bd) ^ 2 * errN n) := by
    have h3 := mul_le_mul_of_nonneg_left (ren_sq_err_le n v) (sq_nonneg H)
    have h4 := (errN_pos n).le
    have h5 : (H * renN n v + H * Real.exp Bd) ^ 2 ≤ 2 * ((H * renN n v) ^ 2 + (H * Real.exp Bd) ^ 2) := by nlinarith [sq_nonneg (H * renN n v - H * Real.exp Bd)]
    have h6 := mul_le_mul_of_nonneg_right h5 h4
    have h7 : (H * renN n v) ^ 2 * errN n = H ^ 2 * (renN n v ^ 2 * errN n) := by ring
    nlinarith
  refine le_of_sq_le_sq ?_ hε.le
  linarith

/-! ## 3. Finite combinations of kicks, uniformly -/

omit hg in
/-- The kicks allowed: `(n + 1)|c|² ≤ Q`, total momentum in `(1/D)ℤ`. -/
def Adm (Q : ℝ) (D n : ℕ) (c : Fin (n + 1) → ℝ) : Prop := ((n : ℝ) + 1) * ∑ i, c i ^ 2 ≤ Q ∧ ∃ k : ℤ, ∑ i, c i = k / (D : ℝ)

omit hg in
theorem Adm.mono {Q Q' : ℝ} {D n : ℕ} {c : Fin (n + 1) → ℝ} (h : Adm Q D n c) (hQ : Q ≤ Q') : Adm Q' D n c := ⟨h.1.trans hQ, h.2⟩

omit hg in
theorem Adm.mul {Q : ℝ} {D n : ℕ} {c : Fin (n + 1) → ℝ} (h : Adm Q D n c) {E : ℕ} (hE : 0 < E) : Adm Q (D * E) n c := by
  refine ⟨h.1, ?_⟩
  obtain ⟨k, hk⟩ := h.2
  refine ⟨k * E, ?_⟩
  have : (E : ℝ) ≠ 0 := by positivity
  rw [hk]; push_cast
  rcases eq_or_ne (D : ℝ) 0 with hD | hD
  · rw [hD]; simp
  · field_simp

omit hg in
theorem Adm.sum_sq {Q : ℝ} {D n : ℕ} {c : Fin (n + 1) → ℝ} (h : Adm Q D n c) : ∑ i, c i ^ 2 ≤ Q := by
  refine le_trans ?_ h.1
  have h0 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

omit hg in
theorem Adm.abs_le {Q : ℝ} {D n : ℕ} {c : Fin (n + 1) → ℝ} (h : Adm Q D n c) (hn : √Q ≤ sz n) (j : Fin (n + 1)) : |c j| ≤ sz n :=
  (Real.abs_le_sqrt ((Finset.single_le_sum (f := fun i => c i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans h.sum_sq)).trans hn

omit hg in
theorem sz_tendsto : Tendsto sz atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun n => ?_) h
  unfold sz; nlinarith [Nat.cast_nonneg (α := ℝ) n]

variable (T g) in
/-- **`x_n` is, up to any `ε` and for all large `n`, a combination of allowed kicks of bounded total weight.** -/
def FinApprox (x : ∀ n, HN (n + 1)) : Prop := ∀ ε : ℝ, 0 < ε → ∃ (Q B : ℝ) (D : ℕ), 0 ≤ Q ∧ 0 ≤ B ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
  ∃ y, InComb T (g n) (Adm Q D n) B y ∧ ‖x n - y‖ ≤ ε

omit hg in
theorem finApprox_vac : FinApprox T g fun n => Om T g n := fun ε hε => by
  refine ⟨0, 1, 1, le_rfl, zero_le_one, one_pos, Eventually.of_forall fun n => ⟨kick T (n + 1) (g n) 0, InComb.single ⟨by simp, 0, by simp⟩, ?_⟩⟩
  rw [kick_zero, sub_self, norm_zero]; exact hε.le

omit hg in
theorem Adm.act_damp {Q : ℝ} {D n : ℕ} {c : Fin (n + 1) → ℝ} (h : Adm Q D n c) {s : ℝ} (hs : 0 ≤ s) : Adm Q D n (act (dampF s) c) := by
  refine ⟨(mul_le_mul_of_nonneg_left (sum_sq_act_damp_le hs c) (by positivity)).trans h.1, ?_⟩
  obtain ⟨k, hk⟩ := h.2
  refine ⟨k, ?_⟩
  rw [sum_act, hk, dampF, mul_zero, neg_zero, Real.exp_zero, one_mul]

omit hg in
/-- The evolution depends on the product of the rate and the time. -/
theorem heat_time {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) {b b' s s' : ℝ≥0} (h : (s : ℝ) * b = s' * b') : heat T N hε b s = heat T N hε b' s' := by
  refine ContinuousLinearMap.ext fun x => Evolution.ext_coef (eigB T N hε) fun k => ?_
  rw [heat, heat, Evolution.repr_diag, Evolution.repr_diag, decay, decay, h]

variable {L} in
/-- The time of the string: `t (n + 1)/(2L)`. -/
def tst (hL : 0 < L) (n : ℕ) (t : ℝ≥0) : ℝ≥0 := t * ⟨((n : ℝ) + 1) / (2 * L), by positivity⟩

omit hg in
theorem tst_coe {L : ℝ} (hL : 0 < L) (n : ℕ) (t : ℝ≥0) : (tst hL n t : ℝ) = t * (((n : ℝ) + 1) / (2 * L)) := rfl

omit hg in
theorem tst_le {L : ℝ} (hL : 0 < L) (t : ℝ≥0) : ∀ᶠ n : ℕ in atTop, (tst hL n t : ℝ) ≤ sz n := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop ((t : ℝ) / (2 * L))] with n hn
  have h0 : (0 : ℝ) ≤ t / (2 * L) := by positivity
  rw [tst_coe, sz, show (t : ℝ) * (((n : ℝ) + 1) / (2 * L)) = t / (2 * L) * ((n : ℝ) + 1) by ring]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

omit hg in
/-- The lattice evolution in the time of the string. -/
theorem heat_scale {L : ℝ} (hL : 0 < L) (n : ℕ) (t : ℝ≥0) :
    heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t = heat T (n + 1) (cpl_nonneg (g n)) (Real.toNNReal (g n ^ 2)) (tst hL n t) := by
  refine heat_time (T := T) (epsL_nonneg g n) ?_
  rw [tst_coe, scaleL, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  field_simp

/-- **The evolution of a kick on the lattice.** -/
theorem heat_kick {L : ℝ} (hL : 0 < L) (t : ℝ≥0) (Q : ℝ) (D : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ c : Fin (n + 1) → ℝ, Adm Q D n c →
    ‖heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (kick T (n + 1) (g n) c) -
      ((Real.exp (-quad (costF (tst hL n t)) c c) : ℝ) : ℂ) • kick T (n + 1) (g n) (act (dampF (tst hL n t)) c)‖ ≤ errN n := by
  filter_upwards [tst_le hL t, sz_tendsto.eventually_ge_atTop (√Q)] with n h1 h2 c hc
  rw [heat_scale hL]
  exact hg.step n c (hc.abs_le h2) _ h1

theorem FinApprox.heat {L : ℝ} (hL : 0 < L) {x : ∀ n, HN (n + 1)} (hx : FinApprox T g x) (t : ℝ≥0) :
    FinApprox T g fun n => ManyPoints.heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (x n) := fun ε hε => by
  obtain ⟨Q, B, D, hQ, hB, hD, h1⟩ := hx (ε / 2) (by positivity)
  refine ⟨Q, B, D, hQ, hB, hD, ?_⟩
  have h2 : Tendsto (fun n => B * errN n) atTop (𝓝 (B * 0)) := errN_tendsto.const_mul B
  rw [mul_zero] at h2
  filter_upwards [h1, heat_kick hg hL t Q D, h2.eventually (gt_mem_nhds (half_pos hε))] with n ⟨y, ⟨ι, i, β, c, c1, c2, c3⟩, hy⟩ h3 h4
  set U := ManyPoints.heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t
  set s := (tst hL n t : ℝ)
  refine ⟨∑ j, (β j * ((Real.exp (-quad (costF s) (c j) (c j)) : ℝ) : ℂ)) • kick T (n + 1) (g n) (act (dampF s) (c j)),
    ⟨ι, i, _, _, fun j => (c1 j).act_damp (tst hL n t).2, ?_, rfl⟩, ?_⟩
  · refine (Finset.sum_le_sum fun j _ => ?_).trans c2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
    exact quad_nonneg (fun k hk => costF_nonneg (tst hL n t).2 (nu_nonneg hk)) _
  · have e : U (x n) - ∑ j, (β j * ((Real.exp (-quad (costF s) (c j) (c j)) : ℝ) : ℂ)) • kick T (n + 1) (g n) (act (dampF s) (c j)) =
        U (x n - y) + ∑ j, β j • (U (kick T (n + 1) (g n) (c j)) - ((Real.exp (-quad (costF s) (c j) (c j)) : ℝ) : ℂ) • kick T (n + 1) (g n) (act (dampF s) (c j))) := by
      rw [map_sub, c3, map_sum]
      simp only [map_smul, smul_sub, smul_smul, Finset.sum_sub_distrib]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖U (x n - y)‖ ≤ ε / 2 := (norm_heat_le _ _ _ _ _ _).trans hy
    have a2 : ‖∑ j, β j • (U (kick T (n + 1) (g n) (c j)) - ((Real.exp (-quad (costF s) (c j) (c j)) : ℝ) : ℂ) • kick T (n + 1) (g n) (act (dampF s) (c j)))‖ ≤ B * errN n := by
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) (le_trans (le_of_eq (Finset.sum_mul _ _ _).symm)
        (mul_le_mul_of_nonneg_right c2 (errN_pos n).le)))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (h3 (c j) (c1 j)) (norm_nonneg _)
    linarith

/-! ## 4. The insertions -/

omit hg in
/-- One more kick by a vertex operator averaged over an arc is allowed again. -/
theorem Step.adm {Q q : ℝ} {D n m v : ℕ} (hD : 0 < D) {w c' : Fin (n + 1) → ℝ} (hb : ∀ i : Fin (n + 1), ((n + 1 : ℕ) : ℝ) * ∑ j, box m i j ^ 2 ≤ q)
    (h : Step (pv v) (box m) w (Adm Q (D * (v + 1)) n) c') : Adm (2 * Q + 2 * q) (D * (v + 1)) n c' := by
  obtain ⟨c, i, hc, -, h⟩ := h
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → ((n : ℝ) + 1) * ∑ j, (σ * (pv v * box m i j) + c j) ^ 2 ≤ 2 * Q + 2 * q := fun σ hσ => by
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), (σ * (pv v * box m i j) + c j) ^ 2 ≤ 2 * box m i j ^ 2 + 2 * c j ^ 2 := fun j _ => by
      have h2 : (σ * (pv v * box m i j)) ^ 2 ≤ box m i j ^ 2 := by
        rw [mul_pow, hσ, one_mul, mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pv_sq_le v)
      nlinarith [sq_nonneg (σ * (pv v * box m i j) - c j)]
    have h3 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
    have h4 := hb i
    have h5 := hc.1
    push_cast at h4
    linarith
  obtain ⟨k, hk⟩ := hc.2
  have hv : ((v : ℝ) + 1) ≠ 0 := by positivity
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have fin : ∀ σ : ℤ, (σ : ℝ) ^ 2 = 1 → c' = (fun j => (σ : ℝ) * (pv v * box m i j) + c j) → Adm (2 * Q + 2 * q) (D * (v + 1)) n c' := fun σ hσ e => by
    subst e
    refine ⟨key σ hσ, σ * D + k, ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_box, hk, pv]
    push_cast; field_simp
  rcases h with h | h
  · exact fin 1 (by norm_num) (by rw [h]; funext j; simp)
  · exact fin (-1) (by norm_num) (by rw [h]; funext j; simp)

omit hg in
/-- The size of the kicks after `k` insertions. -/
def Qk (Q q : ℝ) : ℕ → ℝ
  | 0 => Q
  | k + 1 => 2 * Qk Q q k + 2 * q

omit hg in
theorem Qk_nonneg {Q q : ℝ} (hQ : 0 ≤ Q) (hq : 0 ≤ q) (k : ℕ) : 0 ≤ Qk Q q k := by
  induction k with
  | zero => exact hQ
  | succ k ih => rw [Qk]; positivity

omit hg in
theorem Qk_mono {Q q : ℝ} (hQ : 0 ≤ Q) (hq : 0 ≤ q) : Monotone (Qk Q q) := monotone_nat_of_le_succ fun k => by
  have := Qk_nonneg hQ hq k
  rw [Qk]; linarith

omit hg in
theorem Reach.adm {Q q : ℝ} {D n m v : ℕ} (hD : 0 < D) {w : Fin (n + 1) → ℝ} (hb : ∀ i : Fin (n + 1), ((n + 1 : ℕ) : ℝ) * ∑ j, box m i j ^ 2 ≤ q) (k : ℕ) :
    ∀ {c : Fin (n + 1) → ℝ}, Reach (pv v) (box m) w (Adm Q (D * (v + 1)) n) k c → Adm (Qk Q q k) (D * (v + 1)) n c := by
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    rintro c ⟨c₀, i, h1, h2, h3⟩
    exact Step.adm (w := w) hD hb ⟨c₀, i, ih h1, h2, h3⟩

omit hg in
/-- The weights of the smeared field. -/
theorem wb_wgt {L b : ℝ} (hL : 0 < L) {h : Test L} (hb : ∀ x, |h.1 x| ≤ b) (n : ℕ) : Wb (L * b) (wgt L n h) := fun i => by
  rw [wgt, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _) hL.le) (by positivity)

omit hg in
theorem norm_le_one_of_dom {n : ℕ} {x : HN (n + 1)} (h : ∀ᵐ z ∂muN (n + 1), ‖x z‖ ≤ ‖Om T g n z‖) : ‖x‖ ≤ 1 :=
  (Lp.norm_le_norm_of_ae_le h).trans (norm_vac _ _ _).le

/-- **An insertion on a state below the vacuum keeps finite combinations of kicks.** -/
theorem FinApprox.weyl {L : ℝ} (hL : 0 < L) {x : ∀ n, HN (n + 1)} (hx : FinApprox T g x) (hd : ∀ n, ∀ᵐ z ∂muN (n + 1), ‖x n z‖ ≤ ‖Om T g n z‖) (v : ℕ) (h : Test L) :
    FinApprox T g fun n => phaseOp (smear L (insA g) n v h) (x n) := fun ε hε => by
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  have hH : 0 ≤ L * b := by positivity
  obtain ⟨r₁, hr₁, h1⟩ := vop_smooth hg (L * b) (ε / 3) hH (by positivity)
  set r := min (r₁ / 2) (1 / 4) with hr
  have hr0 : 0 < r := lt_min (half_pos hr₁) (by norm_num)
  have hr1 : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hr2 : r < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨Bd, N₁, hBd, h2⟩ := box_bound r hr0 hr2
  obtain ⟨Q, B, D, hQ, hB, hD, h3⟩ := hx (ε / 3) (by positivity)
  set S := L * b * Real.exp Bd with hS
  have hK : Tendsto (fun K => tl S K * B) atTop (𝓝 (0 * B)) := (tl_tendsto S).mul_const B
  rw [zero_mul] at hK
  obtain ⟨K, hK⟩ := (hK.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).exists
  refine ⟨Qk Q Bd K, Real.exp S * B, D * (v + 1), Qk_nonneg hQ hBd.le K, by positivity, by positivity, ?_⟩
  filter_upwards [h1 r hr0 hr1 v, h3, eventually_ge_atTop N₁] with n k1 ⟨y, hy, hxy⟩ hn
  have hn1 : N₁ ≤ n + 1 := hn.trans (Nat.le_succ n)
  set m := ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊
  set w := wgt L n h
  have hw : Wb (L * b) w := wb_wgt hL hb n
  have hSw : ∑ i, |amp (pv v) (box m) w i| ≤ S := sum_amp_box hw v hBd.le fun i => (h2 (n + 1) hn1 i).1
  have hy' : InComb T (g n) (Adm Q (D * (v + 1)) n) B y := hy.mono (fun c hc => hc.mul (Nat.succ_pos v)) le_rfl
  refine ⟨tay (g n) (pv v) (box m) w K y, (hy'.tay hSw K).mono ?_ le_rfl, ?_⟩
  · rintro c ⟨k, hk, hc⟩
    exact (Reach.adm hD (fun i => (h2 (n + 1) hn1 i).2) k hc).mono (Qk_mono hQ hBd.le hk.le)
  · set Ψ := phaseOp (vtx (g n) (pv v) (box m) w)
    have a1 : ‖phaseOp (smear L (insA g) n v h) (x n) - Ψ (x n)‖ ≤ ε / 3 := by
      refine (phase_sub_le _ _ (hd n) (d := vop (g n) (pv v) pt w (Om T g n) - vop (g n) (pv v) (box m) w (Om T g n)) ?_).trans (k1 w hw)
      filter_upwards [Lp.coeFn_sub (vop (g n) (pv v) pt w (Om T g n)) (vop (g n) (pv v) (box m) w (Om T g n)), vop_ae (g n) (pv v) pt w (Om T g n),
        vop_ae (g n) (pv v) (box m) w (Om T g n), smear_eq_vtx L (g := g) n v h] with z e1 e2 e3 e4
      rw [e1, Pi.sub_apply, e2, e3, e4]; push_cast; ring
    have a2 : ‖Ψ (x n) - Ψ y‖ ≤ ε / 3 := by rw [← map_sub]; exact (norm_phaseOp_le _ _).trans hxy
    have a3 : ‖Ψ y - tay (g n) (pv v) (box m) w K y‖ ≤ ε / 3 := by
      refine (phase_taylor (g n) (pv v) (box m) w hSw K y).trans (le_trans (mul_le_mul_of_nonneg_left hy.norm_le ?_) hK.le)
      rw [tl_eq]; exact tsum_nonneg fun j => by positivity
    calc _ = ‖(phaseOp (smear L (insA g) n v h) (x n) - Ψ (x n)) + (Ψ (x n) - Ψ y) + (Ψ y - tay (g n) (pv v) (box m) w K y)‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
      _ ≤ ε := by linarith

/-- **Every word is, uniformly in the number of points, a finite combination of kicks.** -/
theorem finApprox_word {L : ℝ} (hL : 0 < L) (w : List (Letter L)) : FinApprox T g fun n => word T L g (insA g) n w := by
  induction w with
  | nil => exact finApprox_vac
  | cons a w ih =>
    cases a with
    | evolve t => exact ih.heat hg hL t
    | weyl v h => exact ih.weyl hg hL (fun n => word_le_vac T L g (insA g) n w) v h

end words

end RH.GravityLaw.FreeString
