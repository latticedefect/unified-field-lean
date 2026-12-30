import Vendor.Whole.Dec29.KerrPhase.KerrPhase
import Vendor.Whole.Dec29.FractalFabric.Drain

/-!
# The clog's turn is a Kerr phase: the pull, the step, one orbit, and the tail the walls cut

Tom, 2026-12-29: "its going to be gravities pull I bet", "its the word contraction the pull back, you start making mass and gravity is
going to pull you back likely what gives us pi", "do yu want to read the reader to get some ideas", "Build it".

**What the reader had**, used here by name. `RH.KerrPhase.complex_surface_gravity_rap`: at a Kerr horizon the surface gravity (the boost)
and the turning (the twist) are one number on the unit circle, `(κ + iΩ)·2r = tanh y + i sech y`, `y` the rapidity at which the
ergosurfaces touch. `RH.KerrPhase.gd_conjRap`: the involution `x ↦ x*` reflects the angle, `gd x* = π/2 − gd x`. `WickAngle.gd`,
`WickAngle.wickAngle`: the dilation of a step of rapidity `½ log q` read as a turn, `gd(½ log q)`. `RH.GlugRest.cs_cast`: the centre
element is the half turn `R π`.

**What goes in.** A clog on a tile, its short sheet of side `l` closed and twisted, its long plane open: its turn across the tile, the
holonomy of a row of links along `3` read from wall to wall, unwrapped at the clog's row by the centre's sign.

* **The pull.** `pull l = 2 arsinh(sin(π/2l))`. **`pull_balance`**: `cosh m − 1 = 1 − cos(π/l)`: a boost against the rotation by `π/l`, the
  half turn of the twist shared out over the `l` sites of the sheet. **`tail_quadratic`**: `e^{m}` is a root of `X² − λX + 1` with
  `λ = 4 − 2cos(π/l) > 2`: the tail's quadratic is outside the band by the rotation's deficit, so the tail is real and dies. `pull_lt`:
  `m < π/l`; **`pull_tendsto`**: `l·m → π`. That is the `π` of the pull.
* **The turn.** `kturn m d = π/2 + gd(m d)`. **`cos_kturn`**, **`sin_kturn`**: its trace is `−tanh(m d)` and its twist `sech(m d)`.
  **`kturn_kerr`**: it is the phase `(κ + iΩ)·2r` of the Kerr hole of rapidity `m d`, at both horizons. **`kturn_wick`**: at `n` places it
  is the Wick angle of the `n`-th power of one step `q = e^{2m}`.
* **The step.** **`tan_half_kturn`**: `tan(θ/2) = e^{m d}`; **`kturn_step`**: each place multiplies `tan(θ/2)` by `e^{m}`, the boost of
  rapidity `m` acting on the half angle as a dilation. The two rests, `θ = 0` and `θ = π`, are its fixed points.
* **One orbit.** **`kturn_deriv`**: `θ' = m sin θ`. **`flow_unique`**: every turn in `(0, π)` that obeys the pull is the Kerr turn, up to
  where it is centred. **`kturn_mem`**: it is strictly inside `(0, π)` at every place; **`kturn_tendsto_top`**, **`kturn_tendsto_bot`**:
  it reaches the two rests only in the limit, as `RH.SpinSlip.one_value`'s start reaches rest only for ever. **`total_turn`**,
  **`total_turn_tendsto`**: the turns of the rows add up to a half turn, and the half turn is the centre (`half_turn_centre`).
* **The walls.** **`twist_left`**: walls `D` places off leave the twist `2 arctan(e^{−mD})`; **`twist_left_le`**: at most `2e^{−mD}`;
  **`twist_left_kerr`**: it is the angle of the conjugate rapidity, `gd((mD)*)`.

**Computed, not proved** (`compute/thick_clog.py`'s cheapest field between walls at rest, with rest added round the tile, forces converged).
Writing the turn of each row as `cos θ = tanh y`, the step in `y` from row to row is `1.31730, 1.31698, 1.31693, 1.31687` at `l = 2`, against
`pull 2 = 1.31696`; it falls to `0.965` at `l = 3` (`pull 3 = 0.96242`) and to `0.751` at `l = 4` (`pull 4 = 0.74777`), and at `l = 4` the clog's
own row steps by `0.78`. The turn runs from `−1` at one wall to `+1` at the other. So the cheapest clog's turn is `kturn (pull l)`, to four
digits at `l = 2`. The walls at `5l` cut off a tail worth `3·10⁻⁵` at `l = 2` and `1·10⁻⁵` at `l = 3` (join 390), of the size of
`twist_left` squared.

**Not here.** The clog's field itself: only its turn is the Kerr phase. The short sheet, flat with anticommuting lines at the walls, is not
described, and no field with this turn is built or costed; the one-handed field has no closed form. That the cheapest clog's turn is
`kturn (pull l)` is computed, not proved. The price `π²` is not proved to be the limit.

**What it teaches.** The clog's half turn is a Kerr phase run through every rapidity: at the clog the turn is pure twist, the corner `i`; going
out, the boost `tanh y` takes over and the twist `sech y` dies, and what it adds up to is `gd(∞) − gd(−∞) = π`. The rapidity per place is the
pull, a boost that balances the twist's rotation `π/l`, so `l·m → π`: the pull gives the `π`, and the walls cost what the involution
returns, `gd((mD)*)`. The clog is one orbit of the step between its two fixed points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.KerrClog

open Real Filter Topology RH.KerrComplexTime

/-! ## The pull -/

/-- **The pull** of the flat twisted sheet of side `l`: the rapidity per place of its lowest mode. -/
def pull (l : ℝ) : ℝ := 2 * arsinh (sin (π / (2 * l)))

lemma two_halves (l : ℝ) : π / l = 2 * (π / (2 * l)) := by
  rw [← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero' ℝ)]

/-- **A boost against the half turn**: `cosh m − 1 = 1 − cos(π/l)`. -/
theorem pull_balance (l : ℝ) : cosh (pull l) - 1 = 1 - cos (π / l) := by
  unfold pull
  rw [two_halves l, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, Real.cos_two_mul]
  linear_combination 2 * Real.sin_sq_add_cos_sq (π / (2 * l))

lemma half_mem {l : ℝ} (hl : 1 ≤ l) : 0 < π / (2 * l) ∧ π / (2 * l) ≤ π / 2 := by
  have h0 : 0 < l := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos]

lemma sin_half_pos {l : ℝ} (hl : 1 ≤ l) : 0 < sin (π / (2 * l)) := by
  obtain ⟨h1, h2⟩ := half_mem hl
  exact sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos])

theorem pull_pos {l : ℝ} (hl : 1 ≤ l) : 0 < pull l := by
  have h : 0 < arsinh (sin (π / (2 * l))) := Real.sinh_lt_sinh.1 (by rw [Real.sinh_zero, Real.sinh_arsinh]; exact sin_half_pos hl)
  unfold pull; linarith

/-- The pull is less than the rotation it balances. -/
theorem pull_lt {l : ℝ} (hl : 1 ≤ l) : pull l < π / l := by
  have hs := sin_half_pos hl
  have h1 : arsinh (sin (π / (2 * l))) < sin (π / (2 * l)) :=
    Real.sinh_lt_sinh.1 (by rw [Real.sinh_arsinh]; exact Real.self_lt_sinh_iff.2 hs)
  have h2 : sin (π / (2 * l)) < π / (2 * l) := Real.sin_lt (half_mem hl).1
  unfold pull
  rw [two_halves l]
  linarith

/-- **The tail is outside the band**: `e^{m}` is a root of `X² − λX + 1` with `λ = 4 − 2 cos(π/l) > 2`. -/
theorem tail_quadratic {l : ℝ} (hl : 1 ≤ l) :
    exp (pull l) ^ 2 - (4 - 2 * cos (π / l)) * exp (pull l) + 1 = 0 ∧ 2 < 4 - 2 * cos (π / l) := by
  have hb := pull_balance l
  have hc : cosh (pull l) = (exp (pull l) + exp (-pull l)) / 2 := Real.cosh_eq _
  have he : exp (pull l) * exp (-pull l) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine ⟨?_, ?_⟩
  · have : 4 - 2 * cos (π / l) = exp (pull l) + exp (-pull l) := by linarith
    rw [this]; linear_combination (-1 : ℝ) * he
  · have h1 : 1 < cosh (pull l) := Real.one_lt_cosh.2 (pull_pos hl).ne'
    linarith

lemma arsinh_ge {s : ℝ} (hs : 0 ≤ s) : s / (1 + s) ≤ arsinh s := by
  have h1 : 1 + s ≤ s + √(1 + s ^ 2) := by
    have : (1 : ℝ) ≤ √(1 + s ^ 2) := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + s ^ 2 by nlinarith)
      rwa [Real.sqrt_one] at h
    linarith
  have h2 : Real.log (1 + s) ≤ arsinh s := by
    rw [Real.arsinh]; exact Real.log_le_log (by linarith) h1
  have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + s by linarith)
  have e : 1 - (1 + s)⁻¹ = s / (1 + s) := by field_simp; ring
  linarith

/-- **The pull gives `π`**: `l · m → π` as the sheet grows. -/
theorem pull_tendsto : Tendsto (fun l : ℝ => l * pull l) atTop (𝓝 π) := by
  set g : ℝ → ℝ := fun t => (π - π ^ 3 / 24 * t ^ 2) / (1 + π / 2 * t) with hg
  have hlow : Tendsto (fun l : ℝ => g l⁻¹) atTop (𝓝 π) := by
    have h0 : Tendsto (fun l : ℝ => l⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun l : ℝ => π - π ^ 3 / 24 * l⁻¹ ^ 2) atTop (𝓝 (π - π ^ 3 / 24 * 0 ^ 2)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (h0.pow 2))
    have h2 : Tendsto (fun l : ℝ => 1 + π / 2 * l⁻¹) atTop (𝓝 (1 + π / 2 * 0)) := tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
    have := h1.div h2 (by simp)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, add_zero, div_one] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with l hl
    have hl0 : 0 < l := by linarith
    set x := π / (2 * l) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one (by positivity)]; nlinarith [pi_lt_four]
    have hx3 : x ^ 3 ≤ x := by
      have : x ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hs0 : 0 ≤ x - x ^ 3 / 6 := by linarith
    have hs1 : x - x ^ 3 / 6 < sin x := Real.sin_gt_sub_cube hx0
    have hs2 : sin x ≤ x := Real.sin_le hx0.le
    have hsin : 0 ≤ sin x := by linarith
    have ha := arsinh_ge hsin
    have hq : (x - x ^ 3 / 6) / (1 + x) ≤ sin x / (1 + sin x) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hgl : g l⁻¹ = l * (2 * ((x - x ^ 3 / 6) / (1 + x))) := by
      rw [hg, hx]; field_simp; ring
    rw [hgl]
    unfold pull
    have : 2 * ((x - x ^ 3 / 6) / (1 + x)) ≤ 2 * arsinh (sin x) := by linarith
    exact mul_le_mul_of_nonneg_left this hl0.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with l hl
    have hl0 : 0 < l := by linarith
    have := mul_lt_mul_of_pos_left (pull_lt hl) hl0
    rw [mul_div_cancel₀ _ hl0.ne'] at this
    exact this.le

/-! ## The turn -/

/-- **The turn** of a clog of pull `m`, `d` places from it: `π/2 + gd(m d)`. -/
def kturn (m d : ℝ) : ℝ := π / 2 + WickAngle.gd (m * d)

theorem cos_kturn (m d : ℝ) : cos (kturn m d) = -tanh (m * d) := by
  unfold kturn; rw [cos_add, cos_pi_div_two, sin_pi_div_two, WickAngle.sin_gd]; ring

theorem sin_kturn (m d : ℝ) : sin (kturn m d) = (cosh (m * d))⁻¹ := by
  unfold kturn; rw [sin_add, cos_pi_div_two, sin_pi_div_two, WickAngle.cos_gd]; ring

/-- **Strictly between the two rests**, at every place. -/
theorem kturn_mem (m d : ℝ) : kturn m d ∈ Set.Ioo 0 π := by
  obtain ⟨h1, h2⟩ := WickAngle.gd_mem (m * d)
  unfold kturn; constructor <;> linarith

/-- **At `n` places the turn is the Wick angle of the `n`-th power of one step** `q = e^{2m}`. -/
theorem kturn_wick (m : ℝ) (n : ℕ) : kturn m n = π / 2 + WickAngle.wickAngle (exp (2 * m) ^ n) := by
  unfold kturn WickAngle.wickAngle
  rw [← Real.exp_nat_mul, Real.log_exp]
  congr 2; ring

/-- **The half angle is `e^{m d}`.** -/
theorem tan_half_kturn (m d : ℝ) : tan (kturn m d / 2) = exp (m * d) := by
  have hm := kturn_mem m d
  have hc : cos (kturn m d / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hm.1, pi_pos], by linarith [hm.2]⟩).ne'
  rw [WickAngle.tan_half _ hc, sin_kturn, cos_kturn, Real.tanh_eq_sinh_div_cosh]
  have h1 : 0 < cosh (m * d) := Real.cosh_pos _
  have h2 : cosh (m * d) - sinh (m * d) = exp (-(m * d)) := Real.cosh_sub_sinh _
  have e : 1 + -(sinh (m * d) / cosh (m * d)) = exp (-(m * d)) / cosh (m * d) := by
    rw [← h2, sub_div, div_self h1.ne']; ring
  have hne : 1 + -(sinh (m * d) / cosh (m * d)) ≠ 0 := by rw [e]; positivity
  rw [div_eq_iff hne, e, mul_div_assoc', ← exp_add, add_neg_cancel, exp_zero, one_div]

/-- **The step**: each place multiplies the half angle by `e^{m}`, the boost of rapidity `m` as a dilation. -/
theorem kturn_step (m d : ℝ) : tan (kturn m (d + 1) / 2) = exp m * tan (kturn m d / 2) := by
  rw [tan_half_kturn, tan_half_kturn, mul_add, mul_one, exp_add, mul_comm]

/-- **It is the phase of a Kerr hole**: the hole of mass `cosh(m d)` and spin `1` has rapidity `m d`, and its `(κ + iΩ)·2r` at both
horizons is `−cos θ + i sin θ`, `θ` the turn. -/
theorem kturn_kerr {m d : ℝ} (h : 0 < m * d) :
    RH.KerrPhase.rap (cosh (m * d)) 1 = m * d ∧
      ((kp (cosh (m * d)) 1 : ℂ) + Complex.I * omp (cosh (m * d)) 1) * (2 * rp (cosh (m * d)) 1) =
          ((-cos (kturn m d) : ℝ) : ℂ) + Complex.I * ((sin (kturn m d) : ℝ) : ℂ) ∧
      ((km (cosh (m * d)) 1 : ℂ) + Complex.I * omm (cosh (m * d)) 1) * (2 * rm (cosh (m * d)) 1) =
          ((-cos (kturn m d) : ℝ) : ℂ) + Complex.I * ((sin (kturn m d) : ℝ) : ℂ) := by
  set y := m * d with hy
  have hs : 0 < sinh y := Real.sinh_pos_iff.2 h
  have hD : RH.KerrComplexTime.D (cosh y) 1 = sinh y := by
    unfold RH.KerrComplexTime.D
    rw [show cosh y ^ 2 - 1 ^ 2 = sinh y ^ 2 by rw [Real.cosh_sq]; ring, Real.sqrt_sq hs.le]
  have hrap : RH.KerrPhase.rap (cosh y) 1 = y := by
    unfold RH.KerrPhase.rap rp rm
    rw [hD, Real.cosh_add_sinh, Real.cosh_sub_sinh, ← exp_sub, Real.log_exp]; ring
  have hlt : (1 : ℝ) < cosh y := Real.one_lt_cosh.2 h.ne'
  obtain ⟨h1, h2⟩ := RH.KerrPhase.complex_surface_gravity_rap hlt one_pos
  rw [hrap] at h1 h2
  have e : ((-cos (kturn m d) : ℝ) : ℂ) + Complex.I * ((sin (kturn m d) : ℝ) : ℂ) =
      (Real.tanh y : ℂ) + Complex.I * ((Real.cosh y)⁻¹ : ℝ) := by
    rw [cos_kturn, sin_kturn, neg_neg]
  exact ⟨hrap, h1.trans e.symm, h2.trans e.symm⟩

/-! ## One orbit -/

/-- **The pull**: `θ' = m sin θ`. -/
theorem kturn_deriv (m d : ℝ) : HasDerivAt (kturn m) (m * sin (kturn m d)) d := by
  have h1 : HasDerivAt (fun d => m * d) m d := by simpa using (hasDerivAt_id d).const_mul m
  have h2 := (Real.hasDerivAt_sinh (m * d)).comp d h1
  have h3 := (Real.hasDerivAt_arctan (sinh (m * d))).comp d h2
  have h4 := h3.const_add (π / 2)
  refine h4.congr_deriv ?_
  rw [sin_kturn]
  have hc : 0 < cosh (m * d) := Real.cosh_pos _
  have e : 1 + sinh (m * d) ^ 2 = cosh (m * d) ^ 2 := by rw [Real.cosh_sq]; ring
  rw [e]; field_simp

/-- **One orbit**: every turn in `(0, π)` that obeys the pull is the Kerr turn, centred somewhere. -/
theorem flow_unique {m : ℝ} (hm : m ≠ 0) {θ : ℝ → ℝ} (hθ : ∀ d, θ d ∈ Set.Ioo 0 π) (h : ∀ d, HasDerivAt θ (m * sin (θ d)) d) :
    ∃ c, ∀ d, θ d = kturn m (d - c) := by
  have hc : ∀ d, 0 < cos (θ d / 2) := fun d => cos_pos_of_mem_Ioo ⟨by linarith [(hθ d).1, pi_pos], by linarith [(hθ d).2]⟩
  have hs : ∀ d, 0 < sin (θ d / 2) := fun d => sin_pos_of_pos_of_lt_pi (by linarith [(hθ d).1]) (by linarith [(hθ d).2, pi_pos])
  have ht : ∀ d, 0 < tan (θ d / 2) := fun d => by rw [tan_eq_sin_div_cos]; exact div_pos (hs d) (hc d)
  have hd : ∀ d, HasDerivAt (fun d => Real.log (tan (θ d / 2)) - m * d) 0 d := fun d => by
    have k1 : HasDerivAt (fun d => θ d / 2) (m * sin (θ d) / 2) d := (h d).div_const 2
    have k2 := (Real.hasDerivAt_tan (hc d).ne').comp d k1
    have k3 := (Real.hasDerivAt_log (ht d).ne').comp d k2
    have k4 := k3.sub ((hasDerivAt_id d).const_mul m)
    refine k4.congr_deriv ?_
    have e2 : sin (θ d) = 2 * sin (θ d / 2) * cos (θ d / 2) := by rw [← Real.sin_two_mul]; ring_nf
    rw [e2, tan_eq_sin_div_cos]
    have := (hs d).ne'; have := (hc d).ne'
    field_simp; ring
  obtain ⟨K, hK⟩ : ∃ K, ∀ d, Real.log (tan (θ d / 2)) - m * d = K :=
    ⟨_, fun d => is_const_of_deriv_eq_zero (fun d => (hd d).differentiableAt) (fun d => (hd d).deriv) d 0⟩
  refine ⟨-K / m, fun d => ?_⟩
  have e1 : tan (θ d / 2) = exp (m * (d - -K / m)) := by
    rw [show m * (d - -K / m) = m * d + K by field_simp; ring, ← hK d, add_sub_cancel, Real.exp_log (ht d)]
  have e2 := tan_half_kturn m (d - -K / m)
  have hk := kturn_mem m (d - -K / m)
  have a1 : arctan (tan (θ d / 2)) = θ d / 2 := Real.arctan_tan (by linarith [(hθ d).1, pi_pos]) (by linarith [(hθ d).2])
  have a2 : arctan (tan (kturn m (d - -K / m) / 2)) = kturn m (d - -K / m) / 2 :=
    Real.arctan_tan (by linarith [hk.1, pi_pos]) (by linarith [hk.2])
  rw [e1] at a1; rw [e2] at a2
  linarith

lemma gd_tendsto_top : Tendsto WickAngle.gd atTop (𝓝 (π / 2)) := by
  have hs : Tendsto sinh atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨max b 1, fun x hx => ?_⟩
    have h1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have h2 : b ≤ x := le_trans (le_max_left _ _) hx
    linarith [Real.self_lt_sinh_iff.2 (show 0 < x by linarith)]
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hs

/-- **Rest only in the limit**, on the far side: the turn tends to `π`. -/
theorem kturn_tendsto_top {m : ℝ} (hm : 0 < m) : Tendsto (kturn m) atTop (𝓝 π) := by
  have h := (gd_tendsto_top.comp (tendsto_id.const_mul_atTop hm)).const_add (π / 2)
  rw [show π / 2 + π / 2 = π by ring] at h
  exact h

/-- **And on the near side** the turn tends to `0`. -/
theorem kturn_tendsto_bot {m : ℝ} (hm : 0 < m) : Tendsto (kturn m) atBot (𝓝 0) := by
  have e : ∀ d, kturn m d = π - kturn m (-d) := fun d => by
    unfold kturn WickAngle.gd; rw [mul_neg, Real.sinh_neg, Real.arctan_neg]; ring
  have h := (kturn_tendsto_top hm).comp tendsto_neg_atBot_atTop
  have h2 := h.const_sub π
  rw [sub_self] at h2
  exact h2.congr fun d => (e d).symm

/-- **The turns of the rows add up**: from `−N` to `N` places they make `θ(N) − θ(−N)`. -/
theorem total_turn (m : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), (kturn m ((i : ℝ) + 1 - N) - kturn m ((i : ℝ) - N)) = kturn m N - kturn m (-(N : ℝ)) := by
  have h := Finset.sum_range_sub (fun i : ℕ => kturn m ((i : ℝ) - N)) (2 * N)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_sub] at h
  rw [show (2 : ℝ) * N - N = N by ring] at h
  exact h

/-- **To a half turn.** -/
theorem total_turn_tendsto {m : ℝ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => kturn m N - kturn m (-(N : ℝ))) atTop (𝓝 π) := by
  have h1 := (kturn_tendsto_top hm).comp tendsto_natCast_atTop_atTop
  have h2 := (kturn_tendsto_bot hm).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have := h1.sub h2
  rw [sub_zero] at this
  exact this

/-- **The half turn is the centre**, the sign the clog leaves. -/
theorem half_turn_centre : RH.GlugRest.R π = YMCentre.Twist.ElectricRP.cs 1 := by
  have h := RH.GlugRest.cs_cast 1
  simp only [Nat.cast_one, one_mul] at h
  exact h.symm

/-! ## The walls -/

/-- **The twist the walls cut off**: walls `D` places away leave `2 arctan(e^{−mD})`. -/
theorem twist_left (m D : ℝ) : π - kturn m D = 2 * arctan (exp (-(m * D))) := by
  have hm := kturn_mem m D
  have e : tan (π / 2 - kturn m D / 2) = exp (-(m * D)) := by rw [Real.tan_pi_div_two_sub, tan_half_kturn, ← Real.exp_neg]
  have hr : arctan (tan (π / 2 - kturn m D / 2)) = π / 2 - kturn m D / 2 :=
    Real.arctan_tan (by linarith [hm.2, pi_pos]) (by linarith [hm.1])
  rw [e] at hr
  linarith

/-- **At most `2e^{−mD}`.** -/
theorem twist_left_le (m D : ℝ) : π - kturn m D ≤ 2 * exp (-(m * D)) := by
  rw [twist_left]
  have hx : 0 < exp (-(m * D)) := exp_pos _
  have h1 : arctan (exp (-(m * D))) ≤ exp (-(m * D)) := by
    have hr := arctan_lt_pi_div_two (exp (-(m * D)))
    have h0 : 0 ≤ arctan (exp (-(m * D))) := Real.arctan_nonneg.2 hx.le
    have := Real.le_tan h0 hr
    rwa [Real.tan_arctan] at this
  linarith

/-- **It is the angle of the conjugate rapidity**: `π − θ(D) = gd((mD)*)`. -/
theorem twist_left_kerr {m D : ℝ} (h : 0 < m * D) : π - kturn m D = WickAngle.gd (RH.KerrPhase.conjRap (m * D)) := by
  unfold kturn; rw [RH.KerrPhase.gd_conjRap h]; ring

end RH.KerrClog

end

#print axioms RH.KerrClog.pull_tendsto
#print axioms RH.KerrClog.tail_quadratic
#print axioms RH.KerrClog.kturn_kerr
#print axioms RH.KerrClog.flow_unique
#print axioms RH.KerrClog.twist_left_le
#print axioms RH.KerrClog.total_turn_tendsto
