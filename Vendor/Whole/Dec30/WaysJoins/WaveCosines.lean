import Vendor.Whole.Dec30.WaysJoins.CellWaves

/-!
# The condition for a wave in the three crosses

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics".

* **`along_cos`**, **`meanPhase_cos`**: what a cross measures of the wave number, `2 − cos K₀ cos K₁ − cos K₂ cos K₃` for the first, and the three mean phases, `¼ Σ cos Kᵢ` and `Π cos(Kᵢ/2) ± Π sin(Kᵢ/2)`.
* **`cubic_is_crosses`**: 16 times Cayley's cubic is `σ₀σ₁ + σ₁σ₂ + σ₂σ₀`, `σ` the measures of the three crosses. **`wave_iff`**: so if some `σ` is not 0, there is a wave that strains a cell exactly if that is 0; where no `σ` is 0, `1/σ₀ + 1/σ₁ + 1/σ₂ = 0`.
* `inTime`, `cro`, `disp`, **`free_iff`**: the same with `e^(−ω t)` along the first direction and real wave numbers along the other three, again if some `σ` is not 0. For real numbers that leaves out `ω = 0 = k` and the diagonals of the cube.
* **`real_wave`**: then there is such a field of real lengths, `e^(−ω t)` times a cosine and a sine, and Regge's equation of every link holds for it to first order.

**What it teaches.** Each cross is a square grid of its own, four lines at right angles, and each measures the wave number with its own error. In smooth space the three agree, and the condition is three times one square: two waves with one speed. On the lattice they differ in the fourth power of the wave number, and the double root opens.

**Triviality check.** Identities between cosines.
**What it is not.** All four directions of this lattice have one sign, and for real `K` every `σ` is at least 0, so there is no undamped wave on it but at `K = 0` and its like. `ω` is the rate at which the wave falls off along the first direction. It is a frequency after the sign of time is turned, and `ω/q` a speed in that sense.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix RH.ThesisDirac RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

/-- `e^{iK_i/2}`. -/
def halfStep (K : Fin 4 → ℂ) (i : Fin 4) : ℂ := Complex.exp (Complex.I * (K i / 2))

theorem halfStep_eq (K : Fin 4 → ℂ) (i : Fin 4) : halfStep K i = Complex.cos (K i / 2) + Complex.sin (K i / 2) * Complex.I ∧ (halfStep K i)⁻¹ = Complex.cos (K i / 2) - Complex.sin (K i / 2) * Complex.I := by
  refine ⟨by rw [halfStep, mul_comm, Complex.exp_mul_I], ?_⟩
  rw [halfStep, ← Complex.exp_neg, show -(Complex.I * (K i / 2)) = (-(K i / 2)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

theorem phase_four (K : Fin 4 → ℂ) (a b c d : ℤ) : phase K ![a, b, c, d] = halfStep K 0 ^ a * halfStep K 1 ^ b * halfStep K 2 ^ c * halfStep K 3 ^ d := by
  simp only [halfStep]
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, phase, Fin.sum_univ_four]
  congr 1; simp; ring

theorem cos_half (z : ℂ) : Complex.cos z = Complex.cos (z / 2) ^ 2 - Complex.sin (z / 2) ^ 2 ∧ Complex.cos (z / 2) ^ 2 + Complex.sin (z / 2) ^ 2 = 1 := by
  refine ⟨?_, Complex.cos_sq_add_sin_sq _⟩
  have h := Complex.cos_two_mul (z / 2); rw [mul_div_cancel₀ z (two_ne_zero)] at h
  linear_combination h + Complex.cos_sq_add_sin_sq (z / 2)

theorem ways_cross : (ways.filter fun r => cross r = 0) = ([![1, 1, 0, 0], ![-1, -1, 0, 0], ![1, -1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, -1, -1], ![0, 0, 1, -1], ![0, 0, -1, 1]] : List V4).toFinset ∧
    (ways.filter fun r => cross r = 1) = ([![1, 0, 1, 0], ![-1, 0, -1, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![0, 1, 0, 1], ![0, -1, 0, -1], ![0, 1, 0, -1], ![0, -1, 0, 1]] : List V4).toFinset ∧
    (ways.filter fun r => cross r = 2) = ([![1, 0, 0, 1], ![-1, 0, 0, -1], ![1, 0, 0, -1], ![-1, 0, 0, 1], ![0, 1, 1, 0], ![0, -1, -1, 0], ![0, 1, -1, 0], ![0, -1, 1, 0]] : List V4).toFinset := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem phase_twice (K : Fin 4 → ℂ) (a b c d : ℤ) : phase K (![a, b, c, d] + ![a, b, c, d]) = (halfStep K 0 ^ a) ^ 2 * (halfStep K 1 ^ b) ^ 2 * (halfStep K 2 ^ c) ^ 2 * (halfStep K 3 ^ d) ^ 2 := by
  rw [phase_add, phase_four]; ring

/-- **The square of the wave number along a cross, in cosines.** -/
theorem along_cos (K : Fin 4 → ℂ) : along K 0 = 2 - Complex.cos (K 0) * Complex.cos (K 1) - Complex.cos (K 2) * Complex.cos (K 3) ∧
    along K 1 = 2 - Complex.cos (K 0) * Complex.cos (K 2) - Complex.cos (K 1) * Complex.cos (K 3) ∧ along K 2 = 2 - Complex.cos (K 0) * Complex.cos (K 3) - Complex.cos (K 1) * Complex.cos (K 2) := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have p : ∀ i, halfStep K i ^ 2 = Complex.cos (K i) + 2 * Complex.cos (K i / 2) * Complex.sin (K i / 2) * Complex.I := fun i => by
    rw [(halfStep_eq K i).1, (cos_half (K i)).1]; linear_combination Complex.sin (K i / 2) ^ 2 * I2
  have m : ∀ i, (halfStep K i)⁻¹ ^ 2 = Complex.cos (K i) - 2 * Complex.cos (K i / 2) * Complex.sin (K i / 2) * Complex.I := fun i => by
    rw [(halfStep_eq K i).2, (cos_half (K i)).1]; linear_combination Complex.sin (K i / 2) ^ 2 * I2
  refine ⟨?_, ?_, ?_⟩
  · rw [along, ← Finset.sum_filter, ways_cross.1, List.sum_toFinset _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, phase_twice, _root_.zpow_neg, zpow_one, zpow_zero, one_pow, mul_one, one_mul, m, p]; ring
  · rw [along, ← Finset.sum_filter, ways_cross.2.1, List.sum_toFinset _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, phase_twice, _root_.zpow_neg, zpow_one, zpow_zero, one_pow, mul_one, one_mul, m, p]; ring
  · rw [along, ← Finset.sum_filter, ways_cross.2.2, List.sum_toFinset _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, phase_twice, _root_.zpow_neg, zpow_one, zpow_zero, one_pow, mul_one, one_mul, m, p]; ring

theorem eight_lists : q8 = ([![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2]] : List V4).toFinset ∧
    spinE = ([![1, 1, 1, 1], ![-1, -1, -1, -1], ![1, 1, -1, -1], ![-1, -1, 1, 1], ![1, -1, 1, -1], ![-1, 1, -1, 1], ![1, -1, -1, 1], ![-1, 1, 1, -1]] : List V4).toFinset ∧
    spinO = ([![1, 1, 1, -1], ![-1, -1, -1, 1], ![1, 1, -1, 1], ![-1, -1, 1, -1], ![1, -1, 1, 1], ![-1, 1, -1, -1], ![-1, 1, 1, 1], ![1, -1, -1, -1]] : List V4).toFinset := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The three mean phases**: the mean of the four cosines, and the product of the cosines of the halves with the product of the sines added or taken away. -/
theorem meanPhase_cos (K : Fin 4 → ℂ) : meanPhase K 0 = (Complex.cos (K 0) + Complex.cos (K 1) + Complex.cos (K 2) + Complex.cos (K 3)) / 4 ∧
    meanPhase K 1 = Complex.cos (K 0 / 2) * Complex.cos (K 1 / 2) * Complex.cos (K 2 / 2) * Complex.cos (K 3 / 2) + Complex.sin (K 0 / 2) * Complex.sin (K 1 / 2) * Complex.sin (K 2 / 2) * Complex.sin (K 3 / 2) ∧
    meanPhase K 2 = Complex.cos (K 0 / 2) * Complex.cos (K 1 / 2) * Complex.cos (K 2 / 2) * Complex.cos (K 3 / 2) - Complex.sin (K 0 / 2) * Complex.sin (K 1 / 2) * Complex.sin (K 2 / 2) * Complex.sin (K 3 / 2) := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have p2 : ∀ z : ℂ, z ^ (2 : ℤ) = z ^ 2 := fun z => by norm_cast
  refine ⟨?_, ?_, ?_⟩
  · rw [meanPhase, show eight 0 = q8 from rfl, eight_lists.1, List.sum_toFinset _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, phase_four, _root_.zpow_neg, p2, ← inv_pow, zpow_zero, mul_one, one_mul, (halfStep_eq K _).2]
    simp only [(halfStep_eq K _).1, (cos_half (K _)).1]
    linear_combination (Complex.sin (K 0 / 2) ^ 2 + Complex.sin (K 1 / 2) ^ 2 + Complex.sin (K 2 / 2) ^ 2 + Complex.sin (K 3 / 2) ^ 2) / 4 * I2
  · rw [meanPhase, show eight 1 = spinE from rfl, eight_lists.2.1, List.sum_toFinset _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, phase_four, _root_.zpow_neg, zpow_one, (halfStep_eq K _).2]
    simp only [(halfStep_eq K _).1]
    linear_combination (Complex.sin (K 0 / 2) * Complex.sin (K 1 / 2) * Complex.sin (K 2 / 2) * Complex.sin (K 3 / 2)) * (Complex.I ^ 2 - 1) * I2
  · rw [meanPhase, show eight 2 = spinO from rfl, eight_lists.2.2, List.sum_toFinset _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, phase_four, _root_.zpow_neg, zpow_one, (halfStep_eq K _).2]
    simp only [(halfStep_eq K _).1]
    linear_combination -(Complex.sin (K 0 / 2) * Complex.sin (K 1 / 2) * Complex.sin (K 2 / 2) * Complex.sin (K 3 / 2)) * (Complex.I ^ 2 - 1) * I2

/-- **Cayley's cubic in the mean phases of the three classes is the second symmetric function of the squares of the wave number along the three crosses.** -/
theorem cubic_is_crosses (K : Fin 4 → ℂ) : 16 * cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2) = along K 0 * along K 1 + along K 1 * along K 2 + along K 2 * along K 0 := by
  obtain ⟨m0, m1, m2⟩ := meanPhase_cos K
  obtain ⟨a0, a1, a2⟩ := along_cos K
  have c : ∀ i, Complex.cos (K i / 2) ^ 2 = (1 + Complex.cos (K i)) / 2 := fun i => by linear_combination (1 / 2 : ℂ) * (cos_half (K i)).2 - (1 / 2 : ℂ) * (cos_half (K i)).1
  have s : ∀ i, Complex.sin (K i / 2) ^ 2 = (1 - Complex.cos (K i)) / 2 := fun i => by linear_combination (1 / 2 : ℂ) * (cos_half (K i)).2 + (1 / 2 : ℂ) * (cos_half (K i)).1
  have hc : (Complex.cos (K 0 / 2) * Complex.cos (K 1 / 2) * Complex.cos (K 2 / 2) * Complex.cos (K 3 / 2)) ^ 2 = (1 + Complex.cos (K 0)) * (1 + Complex.cos (K 1)) * (1 + Complex.cos (K 2)) * (1 + Complex.cos (K 3)) / 16 := by
    rw [mul_pow, mul_pow, mul_pow, c, c, c, c]; ring
  have hs : (Complex.sin (K 0 / 2) * Complex.sin (K 1 / 2) * Complex.sin (K 2 / 2) * Complex.sin (K 3 / 2)) ^ 2 = (1 - Complex.cos (K 0)) * (1 - Complex.cos (K 1)) * (1 - Complex.cos (K 2)) * (1 - Complex.cos (K 3)) / 16 := by
    rw [mul_pow, mul_pow, mul_pow, s, s, s, s]; ring
  rw [m0, m1, m2, a0, a1, a2, cayley]
  linear_combination (8 * (Complex.cos (K 0) + Complex.cos (K 1) + Complex.cos (K 2) + Complex.cos (K 3)) - 32) * hc - (8 * (Complex.cos (K 0) + Complex.cos (K 1) + Complex.cos (K 2) + Complex.cos (K 3)) + 32) * hs

/-- **When there is a gravitational wave on the lattice, in the three crosses.** -/
theorem wave_iff {K : Fin 4 → ℂ} (hK : ∃ k, along K k ≠ 0) : (∃ ψ, IsWave K ψ ∧ BothWays ψ ∧ Vacuum ψ ∧ Strained ψ) ↔ along K 0 * along K 1 + along K 1 * along K 2 + along K 2 * along K 0 = 0 := by
  rw [wave_iff_cubic hK, ← cubic_is_crosses]; simp

/-! ## A frequency along the fourth direction -/

/-- The wave that goes with `e^{−ω t}` along the first of the four directions and with the wave numbers `k` along the other three. -/
def inTime (ω : ℝ) (k : Fin 3 → ℝ) : Fin 4 → ℂ := ![ω * Complex.I, k 0, k 1, k 2]

/-- The square of the wave number along a cross for such a wave. -/
def cro (ω : ℝ) (k : Fin 3 → ℝ) : Fin 3 → ℝ := ![2 - Real.cosh ω * Real.cos (k 0) - Real.cos (k 1) * Real.cos (k 2), 2 - Real.cosh ω * Real.cos (k 1) - Real.cos (k 0) * Real.cos (k 2), 2 - Real.cosh ω * Real.cos (k 2) - Real.cos (k 0) * Real.cos (k 1)]

def disp (ω : ℝ) (k : Fin 3 → ℝ) : ℝ := cro ω k 0 * cro ω k 1 + cro ω k 1 * cro ω k 2 + cro ω k 2 * cro ω k 0

theorem along_inTime (ω : ℝ) (k : Fin 3 → ℝ) (a : Fin 3) : along (inTime ω k) a = cro ω k a := by
  obtain ⟨a0, a1, a2⟩ := along_cos (inTime ω k)
  have h : Complex.cos (ω * Complex.I) = Complex.cosh ω := Complex.cos_mul_I _
  fin_cases a
  · simp only [Fin.zero_eta, a0]; simp [inTime, cro, h]
  · simp only [Fin.mk_one, a1]; simp [inTime, cro, h]
  · simp only [Fin.reduceFinMk, a2]; simp [inTime, cro, h]

/-- A wave of empty space with this frequency and these wave numbers, that strains a cell. -/
def FreeWave (ω : ℝ) (k : Fin 3 → ℝ) : Prop := ∃ ψ, IsWave (inTime ω k) ψ ∧ BothWays ψ ∧ Vacuum ψ ∧ Strained ψ

theorem disp_of_free {ω : ℝ} {k : Fin 3 → ℝ} (h : FreeWave ω k) : disp ω k = 0 := by
  obtain ⟨ψ, w, -, v, s⟩ := h
  have := cubic_is_crosses (inTime ω k)
  rw [cubic_of_wave w v s, along_inTime, along_inTime, along_inTime] at this
  rw [disp]; exact_mod_cast (by linear_combination -this : (cro ω k 0 : ℂ) * cro ω k 1 + cro ω k 1 * cro ω k 2 + cro ω k 2 * cro ω k 0 = 0)

theorem free_iff {ω : ℝ} {k : Fin 3 → ℝ} (h : ∃ a, cro ω k a ≠ 0) : FreeWave ω k ↔ disp ω k = 0 := by
  refine ⟨disp_of_free, fun d => (wave_iff ?_).2 ?_⟩
  · obtain ⟨a, ha⟩ := h; exact ⟨a, by rw [along_inTime]; exact_mod_cast ha⟩
  · rw [along_inTime, along_inTime, along_inTime]; rw [disp] at d; exact_mod_cast d

theorem phase_inTime (ω : ℝ) (k : Fin 3 → ℝ) (x : V4) : phase (inTime ω k) (x + x) = Real.exp (-ω * x 0) * (Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3) + Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3) * Complex.I) := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast; rw [← Complex.exp_mul_I, ← Complex.exp_add, phase, Fin.sum_univ_four]; congr 1
  simp only [inTime, Pi.add_apply]; simp; linear_combination (ω : ℂ) * x 0 * I2

theorem strain_congr {ψ χ : V4 → V4 → ℝ} (h : ∀ x, ∀ v ∈ ways, ψ x v = χ x v) (Y : V4) (k : Fin 3) : strain ψ Y k = strain χ Y k := by
  rw [strain, strain]; refine Finset.sum_congr rfl fun w hw => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun z _ => by split_ifs; exacts [h _ w hw, rfl]
  · rfl

/-- **The wave as real lengths, for Regge's equation.** Then there is a field of real numbers, `e^{−ω t}` times a cosine and a sine of `k·x`, the same for a way and its reverse, that strains a cell, for which no way has a curvature, and Regge's equation of every link holds to first order. -/
theorem real_wave {ω : ℝ} {k : Fin 3 → ℝ} (h : FreeWave ω k) : ∃ (ψ : V4 → V4 → ℝ) (A B : V4 → ℝ), (∀ x v, ψ x v = Real.exp (-ω * x 0) * (A v * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3) + B v * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3))) ∧
    (∀ x v, ψ (x + v) (-v) = ψ x v) ∧ (∀ x, ∀ v ∈ ways, wayCurv ψ x v = 0) ∧ (∀ x, ∀ v ∈ ways, HasDerivAt (regge ψ x v) 0 0) ∧ ∃ Y, isHole Y ∧ ∃ i j, strain ψ Y i ≠ strain ψ Y j := by
  obtain ⟨ψ, w, b, v, Y, hY, i, j, ne⟩ := h
  have f : ∀ x v, ψ x v = _ := fun x v => by rw [w x v, phase_inTime]
  -- a real part `g` of the wave, put to 0 off the ways
  have go : ∀ (g : ℂ → ℝ) (A B : V4 → ℝ), (∀ x v, g (ψ x v) = Real.exp (-ω * x 0) * (A v * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3) + B v * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3))) → (∀ x, ∀ v ∈ ways, wayCurv (fun x v => g (ψ x v)) x v = 0) →
      strain (fun x v => g (ψ x v)) Y i ≠ strain (fun x v => g (ψ x v)) Y j → ∃ (ψ : V4 → V4 → ℝ) (A B : V4 → ℝ), (∀ x v, ψ x v = Real.exp (-ω * x 0) * (A v * Real.cos (k 0 * x 1 + k 1 * x 2 + k 2 * x 3) + B v * Real.sin (k 0 * x 1 + k 1 * x 2 + k 2 * x 3))) ∧
    (∀ x v, ψ (x + v) (-v) = ψ x v) ∧ (∀ x, ∀ v ∈ ways, wayCurv ψ x v = 0) ∧ (∀ x, ∀ v ∈ ways, HasDerivAt (regge ψ x v) 0 0) ∧ ∃ Y, isHole Y ∧ ∃ i j, strain ψ Y i ≠ strain ψ Y j := fun g A B e c s => by
    let φ : V4 → V4 → ℝ := fun x v => if v ∈ ways then g (ψ x v) else 0
    have on : ∀ x, ∀ v ∈ ways, φ x v = g (ψ x v) := fun x v hv => if_pos hv
    have back : ∀ x v, φ (x + v) (-v) = φ x v := fun x v => by
      by_cases hv : v ∈ ways
      · rw [on _ _ (ways_neg v hv), on _ _ hv, b x v hv]
      · have hn : -v ∉ ways := fun h => hv (by have := ways_neg _ h; rwa [neg_neg] at this)
        simp only [φ, if_neg hv, if_neg hn]
    have zero : ∀ x, ∀ v ∈ ways, wayCurv φ x v = 0 := fun x v hv => by rw [wayCurv_congr on, c x v hv]
    refine ⟨φ, fun v => if v ∈ ways then A v else 0, fun v => if v ∈ ways then B v else 0, fun x v => ?_, back, zero, fun x v hv => ?_, Y, hY, i, j, ?_⟩
    · by_cases hv : v ∈ ways
      · simp only [φ, if_pos hv]; exact e x v
      · simp only [φ, if_neg hv]; ring
    · have := regge_is_wayCurv back x hv; rwa [zero x v hv, mul_zero] at this
    · rw [strain_congr on, strain_congr on]; exact s
  by_cases r : (strainC ψ Y i).re = (strainC ψ Y j).re
  · refine go Complex.im (fun v => (ψ 0 v).im) (fun v => (ψ 0 v).re) (fun x v => ?_) (fun x u hu => by rw [← curvC_im, v x u hu]; rfl) fun e => ne (Complex.ext r ?_)
    · rw [f, mul_assoc, Complex.im_ofReal_mul, Complex.mul_im]; congr 1
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    · rw [strainC_im, strainC_im]; exact e
  · refine go Complex.re (fun v => (ψ 0 v).re) (fun v => -(ψ 0 v).im) (fun x v => ?_) (fun x u hu => by rw [← curvC_re, v x u hu]; rfl) fun e => r ?_
    · rw [f, mul_assoc, Complex.re_ofReal_mul, Complex.mul_re]; congr 1
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    · rw [strainC_re, strainC_re]; exact e

end RH.WaysJoins
