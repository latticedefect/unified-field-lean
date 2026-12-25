import Vendor.Whole.Dec25.RootIILimit.HeatLate
import Vendor.Whole.Dec25.RootIILimit.HeatGas
import Vendor.Whole.Dec25.RootIILimit.ThermoFlip
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov
import Vendor.Whole.Dec23.ChemicalPotential.HawkingPotential

/-!
# The temperature of the modes and the temperature of the hole

* **`waveOp_gowdy`**: on functions of `(τ, θ)` the wave operator of a Gowdy metric is `e^{−(τ−λ)/2} (−e^{2τ} ∂_τ² + ∂_θ²)`: it does not see `P`, `Q`, and `λ` only as a factor. **`mode_wave`**: so
  a mode of `SpeedFree.lean` times `cos (ωθ + δ)` solves the wave equation of every Gowdy metric, in particular of the rotating hole's.
* **`occ_planck`**: the number of quanta of a mode is Planck's number at its own temperature, by the tree's `planck_of_bogoliubov` with `A = |α|²`, `B = |β|²`; **`occ_tail`**: it is the
  temperature times OpenAI's Bose occupation (`BoseMeasure.tail`).
* **`hole_temp`**: for the tree's Hawking computation (packets of the outgoing mode of horizon frequency `q`, in the vacuum of the Kruskal frequencies) the temperature by detailed balance tends to
  `κ₊/2π = FlipTemperature.temp κ₊`, for every `q > 0`.
* `temp_clock`: in a clock in which the frequencies are `c` times larger the temperature is `c` times larger. **`late_mode_temp_clock`**: so in the clock `x` with `dτ = κ dx` the fast modes of
  the linear field have, late in the Gowdy time, a temperature within `η` of `κ/2π`.
* **`hole_two_temperatures`**: for the numbers `κ, …, E, A` read off the hole's Gowdy metric (`GowdyReading`): along the hole's path `κ r* + τ` converges (`tort_outer`), so that clock is the tortoise
  coordinate; the fast Gowdy modes in that clock and Hawking's packets have the same temperature `T = κ/2π`, the flip rate `1/β`; and `E = 4TS` with that `T`.
* **`hole_gas`**: a gas of modes at the hole's temperature with the hole's entropy `A/4` has the energy `E/8`.

**What is computed and what is chosen.** The number `1/2π` of the late Gowdy modes is computed from the equation of the mode (`z(J₀² + J₁²) → 2/π`), and it is the same for every Gowdy metric: no
number of the hole is in it. The factor `κ` enters by the clock alone, and that the clock is the tortoise coordinate is `tort_outer`. The number `κ/2π` of the packets is computed from the Gamma integral of
`Bogoliubov/`. The two computations are independent and give the same temperature. **Not proved**: any relation between the two states (the vacuum of the Kruskal frequencies, and the lowest state at an early
Gowdy time). Without it this is an equality of two temperatures, not a derivation of one from the other. The Gowdy modes have the temperature only in the limit in which their frequency is small against it
(`W/T → 0`, the heat tends to `T`), Hawking's packets at every `q`. The Gowdy modes and the path are in the wedge between the horizons, the packets outside the outer horizon.

Used by name: the names above; `christoffel_gowdy`, `inverseMetric_gowdy` (`Gowdy/Metric.lean`), `meanNumber_tendsto`, `packet` (`Bogoliubov/Planck.lean`), `kp_pos` (`Bogoliubov/`), `outer_reading_iff`
(`ThermoFirstLaw.lean`), `tort_outer` (`ThermoFlip.lean`), `flipRate_eq_temp`, `beta`, `temp` (`Vendor/Whole/Nov08/FlipTemperature.lean`), `planck_of_bogoliubov` (`HawkingRungs.lean`). New: the statements above.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Filter Topology Set RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior RH.GravityLaw.RootIILimit RH.GravityLaw.RootIILimit.Free
open RH.KerrComplexTime (rp rm kp km omp omm)
open RH.GravityLaw.Bogoliubov (tort packet meanNumber meanNumber_tendsto kp_pos)

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ## 1. The wave operator of a Gowdy metric -/

theorem coordPartial_base4 {F : Coord 2 → ℝ} {p : Coord 4} (hF : DifferentiableAt ℝ F (base p)) (l : Fin 4) :
    coordPartial l (fun q => F (base q)) p = (![coordPartial 0 F (base p), coordPartial 1 F (base p), 0, 0] : Fin 4 → ℝ) l := by
  let L : Coord 4 →L[ℝ] Coord 2 := ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1]
  have hL : (base : Coord 4 → Coord 2) = L := by funext q; ext i; fin_cases i <;> rfl
  have hb : HasFDerivAt base L p := by rw [hL]; exact L.hasFDerivAt
  have h := hF.hasFDerivAt.comp p hb
  have e : coordPartial l (fun q => F (base q)) p = fderiv ℝ F (base p) (L (Pi.single l 1)) := congrArg (fun M : Coord 4 →L[ℝ] ℝ => M (Pi.single l 1)) h.fderiv
  rw [e]
  have k0 : L (Pi.single 0 1) = Pi.single 0 1 := by ext i; fin_cases i <;> simp [L]
  have k1 : L (Pi.single 1 1) = Pi.single 1 1 := by ext i; fin_cases i <;> simp [L]
  have k2 : L (Pi.single 2 1) = 0 := by ext i; fin_cases i <;> simp [L]
  have k3 : L (Pi.single 3 1) = 0 := by ext i; fin_cases i <;> simp [L]
  fin_cases l
  · exact congrArg _ k0
  · exact congrArg _ k1
  · exact (congrArg _ k2).trans (map_zero _)
  · exact (congrArg _ k3).trans (map_zero _)

/-- **The wave operator of a Gowdy metric on functions of `(τ, θ)`.** `F0`, `F1` are the first derivatives of `F`. -/
theorem waveOp_gowdy {P Q lam F F0 F1 : Coord 2 → ℝ} {p : Coord 4} (hP : DifferentiableAt ℝ P (base p)) (hQ : DifferentiableAt ℝ Q (base p)) (hl : DifferentiableAt ℝ lam (base p))
    (hF : Differentiable ℝ F) (h0 : coordPartial 0 F = F0) (h1 : coordPartial 1 F = F1) (d0 : Differentiable ℝ F0) (d1 : Differentiable ℝ F1) :
    waveOp (gowdy P Q lam) (fun q => F (base q)) p =
      (Real.exp ((p 0 - lam (base p)) / 2))⁻¹ * (-(Real.exp (-p 0))⁻¹ ^ 2 * coordPartial 0 F0 (base p) + coordPartial 1 F1 (base p)) := by
  have e : ∀ l : Fin 4, coordPartial l (fun q => F (base q)) = fun q => (![F0 (base q), F1 (base q), 0, 0] : Fin 4 → ℝ) l := fun l => by
    funext q; rw [coordPartial_base4 (hF _) l, h0, h1]
  have z : ∀ l : Fin 4, coordPartial l (fun _ : Coord 4 => (0 : ℝ)) p = 0 := fun l => by simp [coordPartial]
  have hE := jt_E_ne P Q lam p
  have hS := jt_S_ne P Q lam p
  have hW := jt_W_ne P Q lam p
  have a0 : coordPartial 0 (fun q => F0 (base q)) p = coordPartial 0 F0 (base p) := coordPartial_base4 (d0 _) 0
  have a1 : coordPartial 1 (fun q => F1 (base q)) p = coordPartial 1 F1 (base p) := coordPartial_base4 (d1 _) 1
  have a2 : coordPartial 1 (fun q => F0 (base q)) p = coordPartial 1 F0 (base p) := coordPartial_base4 (d0 _) 1
  have a3 : coordPartial 0 (fun q => F1 (base q)) p = coordPartial 0 F1 (base p) := coordPartial_base4 (d1 _) 0
  simp only [waveOp, inverseMetric_gowdy, christoffel_gowdy hP hQ hl, e]
  change _ = ((jt P Q lam p).W)⁻¹ * (-((jt P Q lam p).S)⁻¹ ^ 2 * _ + _)
  generalize jt P Q lam p = t at *
  simp [Fin.sum_univ_four, gmInv, gam, a0, a1]
  field_simp
  ring

theorem partials_mul {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x) :
    Differentiable ℝ (fun q : Coord 2 => f (q 0) * g (q 1)) ∧ coordPartial 0 (fun q : Coord 2 => f (q 0) * g (q 1)) = (fun q => f' (q 0) * g (q 1)) ∧
      coordPartial 1 (fun q : Coord 2 => f (q 0) * g (q 1)) = fun q => f (q 0) * g' (q 1) := by
  have h : ∀ q : Coord 2, HasFDerivAt (fun q : Coord 2 => f (q 0) * g (q 1))
      (f (q 0) • (g' (q 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) + g (q 1) • (f' (q 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)) q := fun q =>
    ((hf (q 0)).comp_hasFDerivAt q (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt).mul
      ((hg (q 1)).comp_hasFDerivAt q (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt)
  refine ⟨fun q => (h q).differentiableAt, funext fun q => ?_, funext fun q => ?_⟩
  · rw [coordPartial, (h q).fderiv]; simp; ring
  · rw [coordPartial, (h q).fderiv]; simp

/-- **The modes solve the wave equation of every Gowdy metric**: `a(τ) cos (ωθ + δ)` and `b(τ) cos (ωθ + δ)`. -/
theorem mode_wave {ω : ℝ} {a b p q : ℝ → ℝ} (H : Mode ω a b p q) (δ : ℝ) {P Q lam : Coord 2 → ℝ} {x : Coord 4} (hP : DifferentiableAt ℝ P (base x)) (hQ : DifferentiableAt ℝ Q (base x))
    (hl : DifferentiableAt ℝ lam (base x)) :
    waveOp (gowdy P Q lam) (fun y => a (y 0) * Real.cos (ω * y 1 + δ)) x = 0 ∧ waveOp (gowdy P Q lam) (fun y => b (y 0) * Real.cos (ω * y 1 + δ)) x = 0 := by
  have c1 : ∀ y, HasDerivAt (fun y => Real.cos (ω * y + δ)) (-(ω * Real.sin (ω * y + δ))) y := fun y =>
    ((((hasDerivAt_id y).const_mul ω).add_const δ).cos).congr_deriv (by simp; ring)
  have c2 : ∀ y, HasDerivAt (fun y => -(ω * Real.sin (ω * y + δ))) (-(ω ^ 2 * Real.cos (ω * y + δ))) y := fun y =>
    (((((hasDerivAt_id y).const_mul ω).add_const δ).sin.const_mul ω).neg).congr_deriv (by simp; ring)
  have key : ∀ f g : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) → (∀ t, HasDerivAt g (-(freq ω t) ^ 2 * f t) t) → waveOp (gowdy P Q lam) (fun y => f (y 0) * Real.cos (ω * y 1 + δ)) x = 0 := fun f g hf hg => by
    obtain ⟨F1, F2, F3⟩ := partials_mul hf c1
    obtain ⟨G1, G2, -⟩ := partials_mul hg c1
    obtain ⟨K1, -, K3⟩ := partials_mul hf c2
    have h := waveOp_gowdy (p := x) hP hQ hl F1 F2 F3 G1 K1
    have e : (fun y : Coord 4 => f (y 0) * Real.cos (ω * y 1 + δ)) = fun y => (fun q : Coord 2 => f (q 0) * Real.cos (ω * q 1 + δ)) (base y) := rfl
    rw [e, h, G2, K3]
    have b0 : base x 0 = x 0 := rfl
    have hs := (Real.exp_pos (-x 0)).ne'
    simp only [b0, freq]
    field_simp
    ring
  exact ⟨key a p H.da H.dp, key b q H.db H.dq⟩

/-! ## 2. Planck's number of a mode -/

/-- **The number of quanta of a mode is Planck's number at its own temperature**, by the tree's `planck_of_bogoliubov` with `A = |α|²` and `B = |β|²`. -/
theorem occ_planck {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q) {t : ℝ} (hB : 0 < occ ω a b p q t) :
    ‖al ω a b p q t‖ ^ 2 = Real.exp (2 * Real.pi * (freq ω t / (2 * Real.pi * temp (freq ω t) (occ ω a b p q t)))) * occ ω a b p q t ∧
    occ ω a b p q t = 1 / (Real.exp (freq ω t / temp (freq ω t) (occ ω a b p q t)) - 1) := by
  have hW := freq_pos hω t
  have hT := temp_pos hW hB
  have hpi := Real.pi_pos
  have h1 := bogoliubov hω H t
  have e : 2 * Real.pi * (freq ω t / (2 * Real.pi * temp (freq ω t) (occ ω a b p q t))) = freq ω t / temp (freq ω t) (occ ω a b p q t) := by field_simp
  have h2 : ‖al ω a b p q t‖ ^ 2 = Real.exp (freq ω t / temp (freq ω t) (occ ω a b p q t)) * occ ω a b p q t := by
    have := (detailed_balance hW hB).1 rfl
    rw [Real.exp_neg, div_eq_iff (by positivity)] at this
    have hE := Real.exp_pos (freq ω t / temp (freq ω t) (occ ω a b p q t))
    field_simp at this
    linarith
  rw [e]
  refine ⟨h2, ?_⟩
  have h3 := RH.HawkingRungs.planck_of_bogoliubov (y := freq ω t / (2 * Real.pi * temp (freq ω t) (occ ω a b p q t))) (by positivity) h1 (by rw [e]; exact h2)
  rwa [e] at h3

/-- It is the temperature times OpenAI's Bose occupation. -/
theorem occ_tail {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q) {t : ℝ} (hB : 0 < occ ω a b p q t) :
    occ ω a b p q t = temp (freq ω t) (occ ω a b p q t) *
      OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.tail (temp (freq ω t) (occ ω a b p q t)) (freq ω t) := by
  have hT := (temp_pos (freq_pos hω t) hB).ne'
  conv_lhs => rw [(occ_planck hω H hB).2]
  unfold OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.tail
  rw [mul_div_cancel₀ _ hT]

/-! ## 3. The hole -/

theorem temp_continuousAt (W : ℝ) {B : ℝ} (hB : 0 < B) : ContinuousAt (temp W) B := by
  unfold temp
  exact continuousAt_const.div (((continuousAt_const.add continuousAt_id).div continuousAt_id hB.ne').log (ne_of_gt (div_pos (add_pos one_pos hB) hB))) (log_ratio_pos hB).ne'

/-- **The temperature of Hawking's packets by detailed balance is `κ₊/2π`**, for every horizon frequency `q > 0`. -/
theorem hole_temp {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {q : ℝ} (hq : 0 < q) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => temp q (meanNumber (kp M a) (packet φ q δ))) (𝓝[>] 0) (𝓝 (RH.FlipTemperature.temp (kp M a))) := by
  have hk := kp_pos ha h
  have hT : 0 < kp M a / (2 * Real.pi) := by have := Real.pi_pos; positivity
  have h1 := meanNumber_tendsto hk hq hφ hc h0
  have h2 : 1 / (Real.exp (q / (kp M a / (2 * Real.pi))) - 1) = planck (q / (kp M a / (2 * Real.pi))) := rfl
  rw [h2] at h1
  have h3 := (temp_continuousAt q (planck_pos (div_pos hq hT))).tendsto.comp h1
  rwa [temp_planck hq hT] at h3

/-- In a clock in which the frequencies are `c` times larger the temperature is `c` times larger. -/
theorem temp_clock (c W B : ℝ) : temp (c * W) B = c * temp W B := by unfold temp; ring

/-- **The fast modes late in the Gowdy time, in the clock `x` with `dτ = κ dx`, have the temperature `κ/2π`.** -/
theorem late_mode_temp_clock {κ : ℝ} (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) : ∃ Ω : ℝ, 0 < Ω ∧ ∀ ω, Ω ≤ ω → ∀ a b p q : ℝ → ℝ, Mode ω a b p q →
    ∀ᶠ t in atTop, |temp (κ * freq ω t) (occ ω a b p q t) - RH.FlipTemperature.temp κ| < η := by
  obtain ⟨Ω, h0, h⟩ := late_mode_temp (div_pos hη hκ)
  refine ⟨Ω, h0, fun ω hω a b p q H => (h ω hω a b p q H).mono fun t ht => ?_⟩
  have e : temp (κ * freq ω t) (occ ω a b p q t) - RH.FlipTemperature.temp κ = κ * (temp (freq ω t) (occ ω a b p q t) - 1 / (2 * Real.pi)) := by
    rw [temp_clock, RH.FlipTemperature.temp]; ring
  rw [e, abs_mul, abs_of_pos hκ, mul_comm]
  exact (lt_div_iff₀ hκ).1 ht.1

/-- **One temperature.** For the rotating hole and the numbers read off its Gowdy metric at the outer horizon:
1. along the hole's path `κ r* + τ` has a limit: `τ` is the clock `−κ r*`;
2. the fast modes of the wave equation, in their lowest state at the time `0`, have in the clock of `r*`, late in the Gowdy time, a temperature within any `η > 0` of `T = κ/2π`;
3. Hawking's packets have the temperature `T` in the limit of narrow packets, for every horizon frequency;
4. `T` is the flip rate `1/β`, and the energy of the metric is `4 T S`, `S = A/4`. -/
theorem hole_two_temperatures {M a k Z₀ : ℝ} (ha : 0 ≤ a) (h : a < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) {κ Ω E A J μ : ℝ}
    (hR : GowdyReading (kerrP M a k) (kerrQ M a k) (kerrLam M a k) k κ Ω E A J μ) :
    (∃ C, Tendsto (fun t => κ * tort M a (rK M k (pt t Z₀)) + t) atTop (𝓝 C)) ∧
    (∀ η : ℝ, 0 < η → ∃ Ω₀ : ℝ, 0 < Ω₀ ∧ ∀ ω, Ω₀ ≤ ω → ∀ a b p q : ℝ → ℝ, Mode ω a b p q →
      ∀ᶠ t in atTop, |temp (κ * freq ω t) (occ ω a b p q t) - RH.FlipTemperature.temp κ| < η) ∧
    (∀ (q : ℝ) (φ : ℝ → ℂ), 0 < q → ContDiff ℝ ∞ φ → HasCompactSupport φ → φ ≠ 0 →
      Tendsto (fun δ => temp q (meanNumber κ (packet φ q δ))) (𝓝[>] 0) (𝓝 (RH.FlipTemperature.temp κ))) ∧
    1 / RH.FlipTemperature.beta κ = RH.FlipTemperature.temp κ ∧ E = 4 * (RH.FlipTemperature.temp κ * (A / 4)) := by
  have hM : 0 < M := lt_of_le_of_lt ha h
  obtain ⟨rfl, -, rfl, rfl, -, -⟩ := (outer_reading_iff hM hk hkM).1 hR
  refine ⟨tort_outer hM hk hkM hZ, fun η hη => late_mode_temp_clock (kp_pos ha h) hη, fun q φ hq hφ hc h0 => hole_temp ha h hq hφ hc h0, RH.FlipTemperature.flipRate_eq_temp _, ?_⟩
  obtain ⟨-, e1, -, e3⟩ := outer_numbers hk hkM
  have hpi := Real.pi_pos
  have hR : 0 < (M + k) ^ 2 + a ^ 2 := by positivity
  rw [← e1, ← e3]
  unfold RH.FlipTemperature.temp endKappa
  field_simp
  norm_num

/-- **The hole's energy is `8` times the heat of a gas of modes** in one dimension at its temperature and with its entropy. -/
theorem hole_gas {M a k : ℝ} (ha : 0 ≤ a) (h : a < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {κ Ω E A J μ ν : ℝ}
    (hR : GowdyReading (kerrP M a k) (kerrQ M a k) (kerrLam M a k) k κ Ω E A J μ)
    (hν : ν * ∫ W in Ioi (0 : ℝ), entr (planck (W / RH.FlipTemperature.temp κ)) = A / 4) :
    ν * ∫ W in Ioi (0 : ℝ), W * planck (W / RH.FlipTemperature.temp κ) = E / 8 := by
  have hκ : κ = kp M a := ((outer_reading_iff (lt_of_le_of_lt ha h) hk hkM).1 hR).1
  have hT : 0 < RH.FlipTemperature.temp κ := by rw [hκ, RH.FlipTemperature.temp]; have := kp_pos ha h; have := Real.pi_pos; positivity
  exact gas_not_hole hT hν (hole_two_temperatures (Z₀ := 0) ha h hk hkM (by simpa using hk) hR).2.2.2.2

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.waveOp_gowdy
#print axioms RH.GravityLaw.RootIILimit.Heat.mode_wave
#print axioms RH.GravityLaw.RootIILimit.Heat.occ_planck
#print axioms RH.GravityLaw.RootIILimit.Heat.occ_tail
#print axioms RH.GravityLaw.RootIILimit.Heat.hole_temp
#print axioms RH.GravityLaw.RootIILimit.Heat.late_mode_temp_clock
#print axioms RH.GravityLaw.RootIILimit.Heat.hole_two_temperatures
#print axioms RH.GravityLaw.RootIILimit.Heat.hole_gas
