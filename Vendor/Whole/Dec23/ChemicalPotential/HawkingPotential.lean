import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas
import Vendor.Whole.Dec23.ChemicalPotential.RicciStep
import Vendor.Whole.Dec22.HartnollAdelic.ThermoHalf

/-!
# The horizon's rotation as the chemical potential, on the gas and on the Ricci step

`RH.HawkingRungs` puts Hawking's emission on the rungs: the rung `D` is a Kerr hole of surface gravity `kap D` and angular velocity
`omg D`, and in the factor `e^{2π(ω − mΩ)/κ}` the rotation is the chemical potential of the charge `m`.

**The gas.** The charged pair of `RH.ChemicalPotential`, at the energy `ω`, the potential `mΩ(D)` and Hawking's temperature
`hawkT D = κ(D)/2π`:
* `hawking_number`: Hawking's number is the temperature times OpenAI's Bose occupation at `ω − mΩ`; `hawking_charge`: the pair's mean
  charge is the difference of the numbers of the charges `m` and `−m`.
* `superradiance_threshold`: the gas converges exactly when no charge of the pair is superradiant, `|m|Ω < ω`.
* `cold_empty`: down at the rest rung every mode with `m < ω` is empty; with `RH.HawkingRungs.superradiance_survives` that leaves the
  superradiant ones (`cold_dichotomy`). `bps_number`: the mode `ω = m` at the edge keeps the number `1/(e^{4πm} − 1)`.
* `golden_number`: below the rest rung there is a rung where the mode `ω = m = 1` has the number `1/φ`.
* `potential_over_temperature`, `kap_tanh`: `Ω/κ = 1/sinh η` and `κ = tanh η/(D − 1)`, with `η` the photon's potential in Hartnoll's gas at
  the prime `D − 1`. `rung_charge`: the charge of that gas has the characteristic function `κ/(1/(D − 1) − Ω cos θ)` up to its constant.

**The Ricci step.** The Boltzmann law `boltz T C p ∝ p e^{−C/T}`:
* `boltz_eq_lawStep`: it is a Ricci step from `p`, with step `1/T` and curvatures `boltzCurv T C = T(1 − e^{−C/T})`; `lawStep_eq_boltz`:
  every Ricci step is the Boltzmann law of its cost at the temperature `1/h`, and so is each row of `ricciWalk` (`ricciWalk_row_boltz`).
* `boltz_unique_min`: it is the only minimiser of the mean cost plus `T` times the relative entropy.
* `hawking_unique_min`: **Hawking's emission from a hole of rotation `Ω` and electric potential `Φ` is the only minimiser of
  `⟨ω⟩ − Ω⟨m⟩ − Φ⟨e⟩ + T·(relative entropy)`**, and `hawking_eq_ricci`: it is a Ricci step.
* `superradiant_curvature`: in that step a mode has negative curvature exactly when it is superradiant, and curvature zero exactly at the
  threshold. `stepCost_neg_iff`: likewise the cost of an edge is negative exactly when its curvature is.

Why it is here: it joins the gas of `RH.ChemicalPotential` and the Ricci step to the rungs of `RH.HawkingRungs`. The rungs carry no
electric charge, so `Φ` is a free number here. The curvatures of `hawking_eq_ricci` are those that make the law a step; that they are
Ollivier's curvatures of a graph is not claimed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChemicalPotential

open Filter Topology
open RH.HawkingRungs (kap omg kap_inv_atTop omg_cont superradiance_survives compressed_rest compressed_low compressed_golden)
open RH.FabricEntropy (gas)
open RH.BoostRotation (rapidity)
open OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure (tail)

/-! ## 1. The rung's temperature and rotation -/

/-- Hawking's temperature of the rung, `κ(D)/2π`. -/
def hawkT (D : ℝ) : ℝ := kap D / (2 * Real.pi)

theorem kap_pos {D : ℝ} (hD : 2 < D) : 0 < kap D := by
  unfold kap; exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

theorem hawkT_pos {D : ℝ} (hD : 2 < D) : 0 < hawkT D := div_pos (kap_pos hD) (by positivity)

theorem omg_pos {D : ℝ} (hD : 2 < D) : 0 < omg D := by
  have : 0 < √(D - 1) := Real.sqrt_pos.2 (by linarith)
  unfold omg; exact div_pos two_pos (mul_pos (by linarith) this)

theorem div_hawkT (D x : ℝ) : x / hawkT D = 2 * Real.pi * x / kap D := by
  unfold hawkT; rw [div_div_eq_mul_div]; ring

/-- **Hawking's number is OpenAI's Bose occupation** at the energy `ω − mΩ(D)`, times the temperature. -/
theorem hawking_number {D : ℝ} (hD : 2 < D) (ω m : ℝ) :
    1 / (Real.exp (2 * Real.pi * (ω - m * omg D) / kap D) - 1) = hawkT D * tail (hawkT D) (ω - m * omg D) := by
  unfold tail
  rw [div_hawkT D (ω - m * omg D), mul_div_cancel₀ _ (hawkT_pos hD).ne']

/-- **The pair's mean charge is the difference of Hawking's numbers** of the charges `m` and `−m`. -/
theorem hawking_charge {D : ℝ} (hD : 2 < D) (ω m : ℝ) :
    hawkT D * meanCharge (hawkT D) ω (m * omg D) =
      1 / (Real.exp (2 * Real.pi * (ω - m * omg D) / kap D) - 1) - 1 / (Real.exp (2 * Real.pi * (ω - -m * omg D) / kap D) - 1) := by
  rw [hawking_number hD, hawking_number hD, meanCharge, mul_sub, show ω - -m * omg D = ω + m * omg D by ring]

/-- **The gas converges exactly when the pair is not superradiant**: at Hawking's temperature the charged pair of energy `ω` and potential
`mΩ(D)` converges iff `|m|Ω(D) < ω`. -/
theorem superradiance_threshold {D : ℝ} (hD : 2 < D) (ω m : ℝ) :
    Summable (gas (Real.exp (m * omg D / hawkT D)) (Real.exp (-(m * omg D / hawkT D))) (Real.exp (-(ω / hawkT D)))) ↔
      |m| * omg D < ω := by
  rw [pair_summable_iff (hawkT_pos hD), abs_mul, abs_of_pos (omg_pos hD)]

/-! ## 2. Down to the rest rung -/

/-- **At the rest rung a mode with `m < ω` is empty.** -/
theorem cold_empty {ω m : ℝ} (h : m < ω) :
    Tendsto (fun D => 1 / (Real.exp (2 * Real.pi * (ω - m * omg D) / kap D) - 1)) (𝓝[>] 2) (𝓝 0) := by
  have hf : Tendsto (fun D => 2 * Real.pi * (ω - m * omg D)) (𝓝[>] 2) (𝓝 (2 * Real.pi * (ω - m * 1))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul omg_cont)).const_mul _
  have hpos : 0 < 2 * Real.pi * (ω - m * 1) := mul_pos (by positivity) (by linarith)
  have h1 : Tendsto (fun D => 2 * Real.pi * (ω - m * omg D) * (kap D)⁻¹) (𝓝[>] 2) atTop := hf.pos_mul_atTop hpos kap_inv_atTop
  have h2 := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1 : ℝ) (Real.tendsto_exp_atTop.comp h1))
  refine h2.congr fun D => ?_
  simp [Function.comp, div_eq_mul_inv, sub_eq_add_neg]

/-- **Down the rungs the threshold is `ω = m`**: Hawking's number tends to `0` above it and to `−1`, the superradiant value, below. -/
theorem cold_dichotomy (ω m : ℝ) :
    (m < ω → Tendsto (fun D => 1 / (Real.exp (2 * Real.pi * (ω - m * omg D) / kap D) - 1)) (𝓝[>] 2) (𝓝 0)) ∧
      (ω < m → Tendsto (fun D => 1 / (Real.exp (2 * Real.pi * (ω - m * omg D) / kap D) - 1)) (𝓝[>] 2) (𝓝 (-1))) :=
  ⟨cold_empty, superradiance_survives⟩

/-- **The mode at the threshold stays warm**: for `ω = m > 0` the number tends to `1/(e^{4πm} − 1)`. -/
theorem bps_number {m : ℝ} (hm : 0 < m) :
    Tendsto (fun D => 1 / (Real.exp (2 * Real.pi * (m - m * omg D) / kap D) - 1)) (𝓝[>] 2) (𝓝 (1 / (Real.exp (4 * Real.pi * m) - 1))) := by
  have h1 : Tendsto (fun D => 2 * Real.pi * m * (kap D / (1 - omg D))⁻¹) (𝓝[>] 2) (𝓝 (2 * Real.pi * m * (1 / 2)⁻¹)) :=
    (compressed_rest.inv₀ (by norm_num)).const_mul _
  rw [show 2 * Real.pi * m * (1 / 2)⁻¹ = 4 * Real.pi * m by norm_num; ring] at h1
  have h2 := ((Real.continuous_exp.tendsto _).comp h1).sub_const 1
  have hne : Real.exp (4 * Real.pi * m) - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))).ne'
  have h3 := h2.inv₀ hne
  rw [← one_div] at h3
  refine h3.congr fun D => ?_
  simp only [Function.comp, one_div, inv_div]
  congr 3
  ring

/-- **A golden number**: below the rest rung, where the outer horizon is `½` with `κ₊ = (2 − D)/D` and `Ω₊ = 2√(D − 1)/D`, there is a rung at which
the mode `ω = m = 1` has the number `1/φ`. It is the rung of `RH.HawkingRungs.compressed_golden`, with weight `φ⁻²` per unit charge. -/
theorem golden_number :
    ∃ D : ℝ, 1 < D ∧ D < 2 ∧
      1 / (Real.exp (2 * Real.pi * (1 - 1 * (2 * √(D - 1) / D)) / ((2 - D) / D)) - 1) = Real.goldenRatio⁻¹ := by
  obtain ⟨-, hw, h0, h1⟩ := compressed_golden
  set t := (Real.pi - Real.log Real.goldenRatio) / (Real.pi + Real.log Real.goldenRatio) with ht
  have hD1 : 1 < 1 + t ^ 2 := by have := pow_pos h0 2; linarith
  have hD2 : 1 + t ^ 2 < 2 := by have := pow_lt_one₀ h0.le h1 two_ne_zero; linarith
  refine ⟨1 + t ^ 2, hD1, hD2, ?_⟩
  have hs : √(1 + t ^ 2 - 1) = t := by rw [add_sub_cancel_left, Real.sqrt_sq h0.le]
  have hc := (compressed_low hD1 hD2).1
  rw [hs] at hc
  have e1 : 2 * Real.pi * (1 - 1 * (2 * √(1 + t ^ 2 - 1) / (1 + t ^ 2))) / ((2 - (1 + t ^ 2)) / (1 + t ^ 2)) =
      2 * Real.pi * (1 - t) / (1 + t) := by
    rw [hs, one_mul, mul_div_assoc, ← inv_div ((2 - (1 + t ^ 2)) / (1 + t ^ 2)), hc, inv_div, mul_div_assoc]
  have hexp : Real.exp (2 * Real.pi * (1 - t) / (1 + t)) = Real.goldenRatio ^ 2 := by
    rw [← inv_inj, ← Real.exp_neg, hw, inv_pow]
  rw [e1, hexp, Real.goldenRatio_sq, add_sub_cancel_right, one_div]

/-! ## 3. The photon's potential and the rung -/

/-- **The potential over the temperature is `1/sinh η`**: `Ω(D)/κ(D) = 1/sinh η`, `η` the photon's potential in Hartnoll's gas at `q = D − 1`. -/
theorem potential_over_temperature {D : ℝ} (hD : 2 < D) : omg D / kap D = 1 / Real.sinh (rapidity (D - 1)) := by
  rw [RH.HawkingRungs.kap_eq_omg_mul_sinh hD.le, div_mul_eq_div_div, div_self (omg_pos hD).ne']

/-- **Hawking's temperature from the photon's potential**: `κ(D) = tanh η/(D − 1)`. -/
theorem kap_tanh {D : ℝ} (hD : 2 < D) : kap D = Real.tanh (rapidity (D - 1)) / (D - 1) := by
  have h1 := RH.HawkingRungs.omg_mul_cosh hD.le
  have hc := (Real.cosh_pos (rapidity (D - 1))).ne'
  rw [RH.HawkingRungs.kap_eq_omg_mul_sinh hD.le, Real.tanh_eq_sinh_div_cosh, eq_div_iff (show D - 1 ≠ 0 by linarith), eq_div_iff hc]
  have h2 : omg D * Real.cosh (rapidity (D - 1)) * (D - 1) = 1 := by rw [h1]; exact one_div_mul_cancel (by linarith)
  linear_combination Real.sinh (rapidity (D - 1)) * h2

/-- **The charge of Hartnoll's gas is read off the rung's hole**: at the radius `r = 1/√(D − 1)` its characteristic function is
`(1 − r)/(1 + r) · κ(D)/(1/(D − 1) − Ω(D) cos θ)`. -/
theorem rung_charge {D : ℝ} (hD : 2 < D) (θ : ℝ) :
    HasSum (fun Q : ℤ => ((chargeProb (1 / √(D - 1)) Q : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ^ Q)
      (((1 - 1 / √(D - 1)) / (1 + 1 / √(D - 1)) * (kap D / (1 / (D - 1) - omg D * Real.cos θ)) : ℝ) : ℂ) := by
  have hq : 1 < D - 1 := by linarith
  have hs : 0 < √(D - 1) := Real.sqrt_pos.2 (by linarith)
  have hss : √(D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hrp := (RH.Bootstrap.Kerr.rung_horizons hq).1
  rw [show D - 1 + 1 = D by ring] at hrp
  have ha : √(D - 1) / 2 < D / 4 := by nlinarith [sq_nonneg (√(D - 1) - 1), RH.HawkingPage.one_lt_sqrt hD]
  have H := kerr_charge ha (half_pos hs) θ
  have hr : √(D - 1) / 2 / RH.KerrComplexTime.rp (D / 4) (√(D - 1) / 2) = 1 / √(D - 1) := by
    rw [hrp, div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff (by linarith) hs.ne', one_mul, ← sq, hss]
  have ho : RH.KerrComplexTime.omp (D / 4) (√(D - 1) / 2) = omg D := RH.HawkingRungs.omg_eq_kerr hD
  rw [hr, (RH.HawkingRungs.kap_eq_kp hD).1, ho, hrp, show 2 * ((D - 1) / 2) = D - 1 by ring] at H
  exact H

/-! ## 4. The Boltzmann law is a Ricci step -/

section Boltzmann

variable {E : Type*} [Fintype E]

/-- The Boltzmann law of the cost `C` at the temperature `T`, from the law `p`. -/
def boltz (T : ℝ) (C p : E → ℝ) (e : E) : ℝ := p e * Real.exp (-(C e / T)) / ∑ f, p f * Real.exp (-(C f / T))

/-- The curvature whose step `1/T` is the Boltzmann factor of the cost `c`. -/
def boltzCurv (T c : ℝ) : ℝ := T * (1 - Real.exp (-(c / T)))

theorem one_sub_boltzCurv {T : ℝ} (hT : 0 < T) (c : ℝ) : 1 - 1 / T * boltzCurv T c = Real.exp (-(c / T)) := by
  unfold boltzCurv; rw [← mul_assoc, one_div_mul_cancel hT.ne']; ring

/-- **A Boltzmann law is a Ricci step**, with step `1/T`. -/
theorem boltz_eq_lawStep {T : ℝ} (hT : 0 < T) (C p : E → ℝ) : boltz T C p = lawStep (1 / T) (fun e => boltzCurv T (C e)) p := by
  funext e
  simp only [boltz, lawStep, RH.Thesis.RicciFlow.flowStep, one_sub_boltzCurv hT, mul_comm (p _)]

/-- The cost of that curvature is `c`. -/
theorem stepCost_boltzCurv {T : ℝ} (hT : 0 < T) (c : ℝ) : stepCost (1 / T) (boltzCurv T c) = c := by
  unfold stepCost
  rw [one_sub_boltzCurv hT, Real.log_exp]
  field_simp

/-- **A Ricci step is the Boltzmann law of its cost** at the temperature `1/h`. -/
theorem lawStep_eq_boltz {h : ℝ} (hh : 0 < h) {κ : E → ℝ} (hk : ∀ e, 0 < 1 - h * κ e) (p : E → ℝ) :
    lawStep h κ p = boltz (1 / h) (fun e => stepCost h (κ e)) p := by
  have e1 : ∀ e, Real.exp (-(stepCost h (κ e) / (1 / h))) = 1 - h * κ e := fun e => by
    have : -(stepCost h (κ e) / (1 / h)) = Real.log (1 - h * κ e) := by unfold stepCost; field_simp
    rw [this, Real.exp_log (hk e)]
  funext e
  simp only [boltz, lawStep, RH.Thesis.RicciFlow.flowStep, e1, mul_comm (p _)]

/-- **The Boltzmann law is the only minimiser** of the mean cost plus `T` times the relative entropy. -/
theorem boltz_unique_min {T : ℝ} (hT : 0 < T) (C : E → ℝ) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    IsLaw p (boltz T C p) ∧ ∀ x, IsLaw p x →
      ∑ e, C e * boltz T C p e + T * relEnt (boltz T C p) p ≤ ∑ e, C e * x e + T * relEnt x p ∧
        (∑ e, C e * x e + T * relEnt x p = ∑ e, C e * boltz T C p e + T * relEnt (boltz T C p) p ↔ x = boltz T C p) := by
  have hk : ∀ e, 0 < 1 - 1 / T * boltzCurv T (C e) := fun e => by rw [one_sub_boltzCurv hT]; exact Real.exp_pos _
  have H := lawStep_unique_min (one_div_pos.2 hT) hk hp hs
  have ea : ∀ x : E → ℝ, stepAction (1 / T) (fun e => boltzCurv T (C e)) p x = ∑ e, C e * x e + T * relEnt x p := fun x => by
    simp only [stepAction, stepCost_boltzCurv hT, div_div_eq_mul_div, div_one, mul_comm T]
  rw [← boltz_eq_lawStep hT] at H
  simp only [ea] at H
  exact H

/-- **The curvature has the sign of the cost.** -/
theorem boltzCurv_sign {T : ℝ} (hT : 0 < T) (c : ℝ) :
    (0 < boltzCurv T c ↔ 0 < c) ∧ (boltzCurv T c < 0 ↔ c < 0) ∧ (boltzCurv T c = 0 ↔ c = 0) := by
  unfold boltzCurv
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hT, sub_pos, Real.exp_lt_one_iff, neg_lt_zero, div_pos_iff_of_pos_right hT]
  · rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hT, neg_sub, sub_pos, Real.one_lt_exp_iff, neg_pos, div_lt_iff₀ hT, zero_mul]
  · rw [mul_eq_zero, or_iff_right hT.ne', sub_eq_zero, eq_comm, Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff, or_iff_left hT.ne']

/-- **The cost of an edge is negative exactly when its curvature is.** -/
theorem stepCost_neg_iff {h k : ℝ} (hh : 0 < h) (hk : 0 < 1 - h * k) : stepCost h k < 0 ↔ k < 0 := by
  unfold stepCost
  rw [neg_lt_zero, div_pos_iff_of_pos_right hh, Real.log_pos_iff hk.le]
  constructor
  · intro H; by_contra hc; nlinarith [mul_nonneg hh.le (not_lt.1 hc)]
  · intro H; nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.2 hh) H]

/-- **Each row of a walk after a Ricci step is a Boltzmann law** at the temperature `1/h`, with the cost of the curvature. -/
theorem ricciWalk_row_boltz {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ι → ℝ} (hd : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i)
    {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (w : YangMills.Walk ι) (i : ι) :
    (ricciWalk d hd hs h h0 h1 w).P i = boltz (1 / h) (fun j => stepCost h (ollivier d w.P i j)) (w.P i) :=
  lawStep_eq_boltz h0 (one_sub_pos hd w.P h0 h1 i) (w.P i)

/-! ## 5. Hawking's emission is a Ricci step -/

/-- The energy of a mode of frequency `ω`, angular momentum `m` and electric charge `c`, seen from the rung `D` with electric potential `Φ`. -/
def emission (D Φ : ℝ) (ω m c : E → ℝ) (e : E) : ℝ := ω e - m e * omg D - c e * Φ

/-- Hawking's emission law on a finite set of modes, from the law `p`. -/
def hawkingLaw (D Φ : ℝ) (ω m c p : E → ℝ) : E → ℝ := boltz (hawkT D) (emission D Φ ω m c) p

/-- It has Hawking's factor `e^{−2π(ω − mΩ − cΦ)/κ}`. -/
theorem hawkingLaw_apply (D Φ : ℝ) (ω m c p : E → ℝ) (e : E) :
    hawkingLaw D Φ ω m c p e = p e * Real.exp (-(2 * Real.pi * (ω e - m e * omg D - c e * Φ) / kap D)) /
      ∑ f, p f * Real.exp (-(2 * Real.pi * (ω f - m f * omg D - c f * Φ) / kap D)) := by
  simp only [hawkingLaw, boltz, emission, div_hawkT]

/-- **Hawking's emission is a Ricci step**, with step `2π/κ(D)`. -/
theorem hawking_eq_ricci {D : ℝ} (hD : 2 < D) (Φ : ℝ) (ω m c p : E → ℝ) :
    hawkingLaw D Φ ω m c p = lawStep (1 / hawkT D) (fun e => boltzCurv (hawkT D) (emission D Φ ω m c e)) p :=
  boltz_eq_lawStep (hawkT_pos hD) _ _

/-- The mean energy, angular momentum and charge weighed against the relative entropy. -/
def freeEnergy (D Φ : ℝ) (ω m c p x : E → ℝ) : ℝ :=
  ∑ e, ω e * x e - omg D * ∑ e, m e * x e - Φ * ∑ e, c e * x e + hawkT D * relEnt x p

/-- **Hawking's emission is the only minimiser of `⟨ω⟩ − Ω⟨m⟩ − Φ⟨c⟩ + T·(relative entropy)`**: the horizon's rotation and its electric
potential are the chemical potentials of the angular momentum and the charge. -/
theorem hawking_unique_min {D : ℝ} (hD : 2 < D) (Φ : ℝ) (ω m c : E → ℝ) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    IsLaw p (hawkingLaw D Φ ω m c p) ∧ ∀ x, IsLaw p x →
      freeEnergy D Φ ω m c p (hawkingLaw D Φ ω m c p) ≤ freeEnergy D Φ ω m c p x ∧
        (freeEnergy D Φ ω m c p x = freeEnergy D Φ ω m c p (hawkingLaw D Φ ω m c p) ↔ x = hawkingLaw D Φ ω m c p) := by
  have ea : ∀ x : E → ℝ, freeEnergy D Φ ω m c p x = ∑ e, emission D Φ ω m c e * x e + hawkT D * relEnt x p := fun x => by
    simp only [freeEnergy, emission, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 2
    · congr 1; exact Finset.sum_congr rfl fun e _ => by ring
    · exact Finset.sum_congr rfl fun e _ => by ring
  simp only [ea]
  exact boltz_unique_min (hawkT_pos hD) _ hp hs

omit [Fintype E] in
/-- **Superradiance is negative curvature**: in that step a mode has negative curvature exactly when `ω < mΩ + cΦ`, and curvature zero exactly
at the threshold. -/
theorem superradiant_curvature {D : ℝ} (hD : 2 < D) (Φ : ℝ) (ω m c : E → ℝ) (e : E) :
    (boltzCurv (hawkT D) (emission D Φ ω m c e) < 0 ↔ ω e < m e * omg D + c e * Φ) ∧
      (boltzCurv (hawkT D) (emission D Φ ω m c e) = 0 ↔ ω e = m e * omg D + c e * Φ) := by
  obtain ⟨-, h1, h2⟩ := boltzCurv_sign (hawkT_pos hD) (emission D Φ ω m c e)
  refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> unfold emission <;> constructor <;> intro h <;> linarith

end Boltzmann

end RH.ChemicalPotential
