import Vendor.Whole.Dec25.RootIILimit.ThermoFlip

/-!
# The left and right entropies of the rotating hole, read off its two horizons

**Used by name.** `outer_reading_iff`, `inner_reading`, `GowdyReading.unique`, `outer_numbers`, `inner_numbers` (`ThermoFirstLaw.lean`); `two_rates`,
`two_horizons_product` (`ThermoFlip.lean`); `FabricEntropy.cardy_eq_area`, `cardy_eq_add`, `entropyL_eq`, `entropyR_eq`, `entropyL_hole`, `entropyL_cosh`,
`entropyR_cosh`, `cardy_cosh`, `edge_entropy` (`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean`); `KerrCFT.tL`, `tR` (`Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean`).

**New here.**
* **`temps_of_readings`**: `T_R = κ₊/(2πΩ₊) = κ₋/(2πΩ₋)`, `T_L = T_R (κ₋ + κ₊)/(κ₋ − κ₊)`, from the readings of the two Gowdy metrics.
* **`sides_of_readings`**: `S_L = 2π μ²`, `S_R = π μ E = 2πJ κ₊/Ω₊`, `A₊/4 = S_L + S_R`, `A₋/4 = S_L − S_R`, `S_R² = S_L² − (2πJ)²`.
* **`heat_is_not_right_entropy`**: `E/4 = T (S_L + S_R)` and `0 < T S_R < E/4`: the heat `TS` is carried by both sides. `S_R` is `E` times `π μ`, so the two vanish
  together, but `T S_R` is not the heat.
* `sides_cosh`: with `M = a cosh ξ`: `E = 2a sinh ξ`, `S_L = 2πJ cosh ξ`, `S_R = 2πJ sinh ξ`, `A₊/4 = 2πJ e^ξ`.
* **`no_heat_iff_extremal`**: on `0 < a ≤ M`, `S_R = 0`, `T = 0` and `2√(M² − a²) = 0` are each the same as `a = M`; `extremal_entropy`: there `S = S_L = 2πJ`.
* **`extremal_limit`**: as `a → M`: `E → 0`, `T → 0`, `β → ∞`, `S_R → 0`, `S → 2πM²`, `S_L` is `2πM²` throughout.

**Triviality check.** `S_L`, `S_R` are the tree's definitions `(π²/3) c T_{L,R}` with `c = 12J`; all relations are algebra in `(M, a)` once the readings are known. There
is no Gowdy reading at `a = M` (the wedge `|Z| < k` is empty at `k = 0`), so the extremal hole is a limit of readings, and the clauses at `a = M` are on the tree's
closed forms.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior RH.GravityLaw.KerrMirror
open RH.KerrComplexTime (rp rm kp km omp omm)
open RH.FabricEntropy (area innerArea angMom cardy entropyL entropyR)
open RH.FlipTemperature (temp beta)
open RH.KerrCFT (tL tR)
open scoped Topology

variable {M a k κ Ω E A J μ κ' Ω' E' A' J' μ' : ℝ}

/-! ## 1. The closed forms at any mass and spin -/

/-- `S_L = 2πM²`, whatever the spin `a ≠ 0`. -/
theorem entropyL_mass (ha : a ≠ 0) : entropyL M a = 2 * π * M ^ 2 := by
  have := pi_pos.ne'
  rw [RH.FabricEntropy.entropyL_eq]
  unfold angMom tL rp rm
  field_simp
  ring

/-- `S_R = 2πM √(M² − a²)`, whatever the spin `a ≠ 0`. -/
theorem entropyR_mass (ha : a ≠ 0) : entropyR M a = 2 * π * M * RH.KerrComplexTime.D M a := by
  have := pi_pos.ne'
  rw [RH.FabricEntropy.entropyR_eq]
  unfold angMom tR rp rm
  field_simp
  ring

/-- `cardy_eq_area` at mass `M` and spin `0 < a ≤ M`. -/
theorem sides_add (ha : 0 < a) (h : a ≤ M) : entropyL M a + entropyR M a = area M a / 4 := by
  have e0 : √(4 * a ^ 2) / 2 = a := by
    rw [show 4 * a ^ 2 = (2 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  have h1 := (RH.FabricEntropy.cardy_eq_area (q := 4 * a ^ 2) (lam := 4 * M) (by positivity) (by nlinarith)).1
  rw [e0, show 4 * M / 4 = M by ring] at h1
  rw [← h1, RH.FabricEntropy.cardy_eq_add]

/-! ## 2. In the readings of the two horizons -/

theorem spin_lt (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) : a < M := by
  have := pow_pos hk 2
  exact lt_of_pow_lt_pow_left₀ 2 hM.le (by linarith)

/-- **The two temperatures from the surface gravities and angular velocities of the two horizons.** -/
theorem temps_of_readings (ha : 0 < a) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (h : GowdyReading (kerrP M a k) (kerrQ M a k) (kerrLam M a k) k κ Ω E A J μ)
    (h' : GowdyReading (kerrPin M a k) (kerrQin M a k) (kerrLamIn M a k) k κ' Ω' E' A' J' μ') :
    tR M a = κ / (2 * π * Ω) ∧ tR M a = κ' / (2 * π * Ω') ∧ κ < κ' ∧ tL M a = tR M a * ((κ' + κ) / (κ' - κ)) := by
  have haM := spin_lt hM hk hkM
  obtain ⟨rfl, rfl, -⟩ := (outer_reading_iff hM hk hkM).1 h
  obtain ⟨rfl, rfl, -⟩ := h'.unique hk (inner_reading hM ha.ne' hk hkM)
  obtain ⟨t1, t2, t3, -⟩ := two_rates ha haM
  have hm := RH.KerrComplexTime.rm_pos haM ha
  have hg := RH.KerrComplexTime.rp_gt_rm haM ha
  have hp := hm.trans hg
  have hpi := pi_pos
  have o1 : 0 < omp M a := by unfold omp; positivity
  have o2 : 0 < omm M a := by unfold omm; positivity
  have hlt : kp M a < km M a := by
    unfold kp km
    refine div_lt_div_of_pos_left (by linarith) (by positivity) ?_
    nlinarith
  refine ⟨?_, ?_, hlt, ?_⟩
  · unfold temp at t1
    rw [eq_div_iff (by positivity)]
    rw [div_eq_iff (by positivity)] at t1
    linarith
  · unfold temp at t2
    rw [eq_div_iff (by positivity)]
    rw [div_eq_iff (by positivity)] at t2
    linarith
  · rw [mul_div_assoc', eq_div_iff (by linarith)]
    exact t3

/-- **The left and the right entropy in the readings**: `S_L = 2πμ²`, `S_R = πμE = 2πJ κ₊/Ω₊`; their sum is the entropy of the outer horizon, their difference that
of the inner one, and `S_R² = S_L² − (2πJ)²`. -/
theorem sides_of_readings (ha : 0 < a) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (h : GowdyReading (kerrP M a k) (kerrQ M a k) (kerrLam M a k) k κ Ω E A J μ)
    (h' : GowdyReading (kerrPin M a k) (kerrQin M a k) (kerrLamIn M a k) k κ' Ω' E' A' J' μ') :
    entropyL M a = 2 * π * μ ^ 2 ∧ entropyR M a = π * μ * E ∧ entropyR M a = 2 * π * J * (κ / Ω) ∧
      A / 4 = entropyL M a + entropyR M a ∧ A' / 4 = entropyL M a - entropyR M a ∧
      entropyR M a ^ 2 = entropyL M a ^ 2 - (2 * π * J) ^ 2 := by
  have haM := spin_lt hM hk hkM
  obtain ⟨hD, -, -, -⟩ := outer_numbers hk hkM
  have t1 := (temps_of_readings ha hM hk hkM h h').1
  obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := (outer_reading_iff hM hk hkM).1 h
  obtain ⟨-, -, -, rfl, -, -⟩ := h'.unique hk (inner_reading hM ha.ne' hk hkM)
  have eL := entropyL_mass (M := μ) ha.ne'
  have eR := entropyR_mass (M := μ) ha.ne'
  rw [hD] at eR
  have hs := sides_add ha haM.le
  refine ⟨eL, by rw [eR]; ring, ?_, hs.symm, ?_, ?_⟩
  · have hpi := pi_pos.ne'
    rw [RH.FabricEntropy.entropyR_eq, t1]
    congr 1
    rw [mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
  · rw [eL, eR, ← (inner_numbers hk hkM).2.2]
    linear_combination π * hkM
  · rw [eL, eR]
    unfold angMom
    linear_combination (4 * π ^ 2 * μ ^ 2) * hkM

/-- **The heat is not the right side's alone.** `E/4 = T(S_L + S_R)` and `0 < T S_R < E/4`, while `E = S_R/(πμ)`. -/
theorem heat_is_not_right_entropy (ha : 0 < a) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (h : GowdyReading (kerrP M a k) (kerrQ M a k) (kerrLam M a k) k κ Ω E A J μ) :
    E = entropyR M a / (π * μ) ∧ E / 4 = temp κ * (entropyL M a + entropyR M a) ∧ 0 < temp κ * entropyR M a ∧
      temp κ * entropyR M a < E / 4 := by
  obtain ⟨-, r2, -, r4, -, -⟩ := sides_of_readings ha hM hk hkM h (inner_reading hM ha.ne' hk hkM)
  obtain ⟨-, p2, -, -⟩ := two_horizons_product ha hk hM hkM
  obtain ⟨-, e1, -, -⟩ := outer_numbers hk hkM
  have hκ : 0 < kp M a := by rw [← e1]; exact (HoleEnd.outer hM hk hkM).endKappa_pos
  obtain ⟨rfl, -, rfl, rfl, -, rfl⟩ := (outer_reading_iff hM hk hkM).1 h
  have hpi := pi_pos
  have hT : 0 < temp (kp μ a) := by unfold temp; positivity
  have hL : 0 < entropyL μ a := by rw [entropyL_mass ha.ne']; positivity
  have hS : 2 * k / 4 = temp (kp μ a) * (entropyL μ a + entropyR μ a) := by rw [← r4]; linarith
  refine ⟨by rw [r2]; field_simp, hS, mul_pos hT (by rw [r2]; positivity), ?_⟩
  rw [hS]
  nlinarith [mul_pos hT hL]

/-- **The rapidity of the hole**: `M = a cosh ξ`, `ξ > 0`, gives `E = 2a sinh ξ`, `S_L = 2πJ cosh ξ`, `S_R = 2πJ sinh ξ` and `S = 2πJ e^ξ`. -/
theorem sides_cosh (ha : 0 < a) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (h : GowdyReading (kerrP M a k) (kerrQ M a k) (kerrLam M a k) k κ Ω E A J μ) :
    ∃ ξ, 0 < ξ ∧ μ = a * cosh ξ ∧ E = 2 * a * sinh ξ ∧ entropyL M a = 2 * π * J * cosh ξ ∧ entropyR M a = 2 * π * J * sinh ξ ∧
      A / 4 = 2 * π * J * exp ξ := by
  obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := (outer_reading_iff hM hk hkM).1 h
  have hs : a * sinh (arsinh (k / a)) = k := by rw [sinh_arsinh]; field_simp
  have hc : a * cosh (arsinh (k / a)) = μ := by
    have h1 : 0 < a * cosh (arsinh (k / a)) := mul_pos ha (cosh_pos _)
    have h2 : (a * cosh (arsinh (k / a))) ^ 2 = μ ^ 2 := by
      rw [mul_pow, cosh_sq, mul_add, ← mul_pow, hs]; linarith
    exact (pow_left_inj₀ h1.le hM.le two_ne_zero).1 h2
  have hξ : 0 < arsinh (k / a) := arsinh_pos_iff.2 (div_pos hk ha)
  have e0 : √(4 * a ^ 2) = 2 * a := by rw [show 4 * a ^ 2 = (2 * a) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hL := RH.FabricEntropy.entropyL_cosh (q := 4 * a ^ 2) (ξ := arsinh (k / a)) (by positivity)
  have hR := RH.FabricEntropy.entropyR_cosh (q := 4 * a ^ 2) (by positivity) hξ.le
  have e1 : 2 * (2 * a) * cosh (arsinh (k / a)) / 4 = μ := by rw [← hc]; ring
  rw [e0, e1, show 2 * a / 2 = a by ring] at hL hR
  refine ⟨_, hξ, hc.symm, by linarith, hL, hR, ?_⟩
  rw [← sides_add ha (spin_lt hM hk hkM).le, hL, hR, ← cosh_add_sinh]
  ring

/-! ## 3. The extremal hole has no heat -/

/-- **No heat is extremal**: for `0 < a ≤ M` the right entropy, the temperature and `2√(M² − a²)` vanish exactly at `a = M`. -/
theorem no_heat_iff_extremal (ha : 0 < a) (h : a ≤ M) :
    (entropyR M a = 0 ↔ a = M) ∧ (temp (kp M a) = 0 ↔ a = M) ∧ (2 * RH.KerrComplexTime.D M a = 0 ↔ a = M) := by
  have hM := ha.trans_le h
  have hpi := pi_pos
  have hD : RH.KerrComplexTime.D M a = 0 ↔ a = M := by
    constructor
    · intro h0
      have h1 := RH.KerrComplexTime.D_sq h ha.le
      rw [h0] at h1
      exact (pow_left_inj₀ ha.le hM.le two_ne_zero).1 (by linarith)
    · rintro rfl
      unfold RH.KerrComplexTime.D; rw [sub_self, sqrt_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [entropyR_mass ha.ne', mul_eq_zero, hD]
    exact or_iff_right (by positivity)
  · have e : temp (kp M a) = RH.KerrComplexTime.D M a * (1 / (2 * π * (rp M a ^ 2 + a ^ 2))) := by
      unfold temp kp
      rw [show rp M a - rm M a = 2 * RH.KerrComplexTime.D M a by unfold rp rm; ring]
      field_simp
    rw [e, mul_eq_zero, hD]
    exact or_iff_left (by positivity)
  · rw [mul_eq_zero, hD]
    exact or_iff_right two_ne_zero

/-- **The extremal hole** (`edge_entropy` at `a = M`): no right entropy, the two horizons have one area, and the whole entropy is the left one, `2πJ = 2πM²`. -/
theorem extremal_entropy (hM : 0 < M) :
    entropyR M M = 0 ∧ area M M = innerArea M M ∧ area M M / 4 = entropyL M M ∧ entropyL M M = 2 * π * angMom M M := by
  have e0 : √(4 * M ^ 2) = 2 * M := by rw [show 4 * M ^ 2 = (2 * M) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  obtain ⟨-, h2, h3⟩ := RH.FabricEntropy.edge_entropy (q := 4 * M ^ 2) (by positivity)
  rw [e0, show 2 * (2 * M) / 4 = M by ring, show 2 * M / 2 = M by ring] at h2 h3
  refine ⟨h2, h3, ?_, ?_⟩
  · rw [← sides_add hM le_rfl, h2, add_zero]
  · rw [entropyL_mass hM.ne']; unfold angMom; ring

/-- **The extremal limit** at fixed mass: `E → 0`, `T → 0`, `β → ∞`, `S_R → 0`; the entropy goes to `2πM²`, the value `S_L` has at every spin. -/
theorem extremal_limit (hM : 0 < M) :
    Tendsto (fun a => 2 * RH.KerrComplexTime.D M a) (𝓝[<] M) (𝓝 0) ∧ Tendsto (fun a => temp (kp M a)) (𝓝[<] M) (𝓝 0) ∧
      Tendsto (fun a => beta (kp M a)) (𝓝[<] M) atTop ∧ Tendsto (fun a => entropyR M a) (𝓝[<] M) (𝓝 0) ∧
      Tendsto (fun a => area M a / 4) (𝓝[<] M) (𝓝 (2 * π * M ^ 2)) ∧ ∀ a, a ≠ 0 → entropyL M a = 2 * π * M ^ 2 := by
  have hpi := pi_pos
  have cD : Continuous fun a => RH.KerrComplexTime.D M a := by unfold RH.KerrComplexTime.D; fun_prop
  have D0 : RH.KerrComplexTime.D M M = 0 := by unfold RH.KerrComplexTime.D; rw [sub_self, sqrt_zero]
  have tD : Tendsto (fun a => RH.KerrComplexTime.D M a) (𝓝[<] M) (𝓝 0) := by
    have := (cD.tendsto M).mono_left (nhdsWithin_le_nhds (s := Iio M))
    rwa [D0] at this
  have ta : Tendsto (fun a : ℝ => a) (𝓝[<] M) (𝓝 M) := tendsto_id.mono_left nhdsWithin_le_nhds
  have near : ∀ᶠ a in 𝓝[<] M, 0 < a ∧ a < M := Ioo_mem_nhdsLT hM
  have tS : Tendsto (fun a => (M + RH.KerrComplexTime.D M a) ^ 2 + a ^ 2) (𝓝[<] M) (𝓝 (2 * M ^ 2)) := by
    have := ((tD.const_add M).pow 2).add (ta.pow 2)
    rwa [add_zero, show M ^ 2 + M ^ 2 = 2 * M ^ 2 by ring] at this
  have tT : Tendsto (fun a => temp (kp M a)) (𝓝[<] M) (𝓝 0) := by
    have := (tD.div (tS.const_mul (2 * π)) (by positivity))
    rw [zero_div] at this
    refine this.congr fun a => ?_
    show RH.KerrComplexTime.D M a / (2 * π * ((M + RH.KerrComplexTime.D M a) ^ 2 + a ^ 2)) = _
    unfold temp kp rp rm
    rw [show M + RH.KerrComplexTime.D M a - (M - RH.KerrComplexTime.D M a) = 2 * RH.KerrComplexTime.D M a by ring, mul_div_mul_left _ _ two_ne_zero,
      div_div]
    congr 1; ring
  refine ⟨by simpa using tD.const_mul 2, tT, ?_, ?_, ?_, fun a ha => entropyL_mass ha⟩
  · have hpos : ∀ᶠ a in 𝓝[<] M, temp (kp M a) ∈ Ioi (0 : ℝ) := by
      filter_upwards [near] with a ha
      have := RH.KerrComplexTime.rp_gt_rm ha.2 ha.1
      have h1 : 0 < rp M a ^ 2 + a ^ 2 := by have := ha.1; positivity
      have h2 : 0 < rp M a - rm M a := by linarith
      show 0 < temp (kp M a)
      unfold temp kp; positivity
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tT, hpos⟩)).congr fun a => ?_
    show (temp (kp M a))⁻¹ = _
    unfold temp beta; rw [inv_div]
  · have := tD.const_mul (2 * π * M)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [near] with a ha using (entropyR_mass ha.1.ne').symm
  · have := tS.const_mul π
    rw [show π * (2 * M ^ 2) = 2 * π * M ^ 2 by ring] at this
    exact this.congr fun a => (RH.FabricEntropy.area_div_four M a).symm

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.temps_of_readings
#print axioms RH.GravityLaw.RootIILimit.sides_of_readings
#print axioms RH.GravityLaw.RootIILimit.heat_is_not_right_entropy
#print axioms RH.GravityLaw.RootIILimit.sides_cosh
#print axioms RH.GravityLaw.RootIILimit.no_heat_iff_extremal
#print axioms RH.GravityLaw.RootIILimit.extremal_entropy
#print axioms RH.GravityLaw.RootIILimit.extremal_limit
