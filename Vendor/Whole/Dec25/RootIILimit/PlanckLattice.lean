import Vendor.Whole.Dec25.RootIILimit.PlanckIntegral
import Vendor.Whole.Dec25.RootIILimit.HeatLattice
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The free lattice at a temperature: heat and entropy are bounded in the number of points, and their limits

The linear Gowdy lattice of `n + 1` points on a circle of length `L`, at the fixed time `τ`: the modes `k = 1, …, n` have the frequencies `W_k = freq (latFreq L n k) τ = 2 ((n+1)/L) sin (πk/(n+1)) e^{−τ}`
(the speed of the waves is `e^{−τ}`), and each is at the temperature `T` (`PlanckMode.lean`). `latHeat`, `latEnt`: the heat and the entropy. The mode `k = 0` has no frequency and is left out, as in
`HeatLattice.lean`.

* **`thermal_uniform`**: for every `n`, `latHeat ≤ (π²/12) L T² e^τ` and `latEnt ≤ (π²/6) L T e^τ`.
* **`thermal_limit`**: as `n → ∞` at a fixed length they tend to `contHeat`, `contEnt`, the sums over the frequencies `2πk e^{−τ}/L` of the circle, `k ≥ 1`, twice (two directions of motion).
* **`thermal_density`**: as the length grows, `contHeat/L → (π/6) T² e^τ` and `contEnt/L → (π/3) T e^τ`.
* **`thermal_lt`**: at every finite length the values are strictly below `L` times these densities. So **at a fixed length the limit `n → ∞` is not `L` times a constant times `T²`** (`not_extensive`): the
  length has to grow as well. The exact difference is in `PlanckFlip.lean`.
* **`thermal_not_flipped`**: at one lattice and one time, the thermal heat and entropy are bounded in `n`, the energy of the lowest state is at least `2n e^{−τ}/L`, and the heat of the evolved lowest
  state is at least `δ log (n+1) − K` (`heat_ge_log`).

**What it is about.** The temperature is put in by hand, mode by mode; that a state of the lattice becomes thermal is not proved. For any other `Nice` function in the place of Planck's the bounds hold with its
integral: the argument uses the frequencies (spacing and speed), and Planck's function only through `∫ = π²/6`, `π²/3`. Free modes; nothing here is about the table.

Used by name: `latFreq`, `latFreq_pos`, `latFreq_ge'`, `latFreq_symm`, `sum_dist`, `heat_ge_log` (`HeatLattice.lean`), `Free.freq` (`SpeedFree.lean`), `PlanckMode.lean`, `PlanckIntegral.lean`. New: the
statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Planck

open Set Filter Topology MeasureTheory RH.GravityLaw.RootIILimit.Heat RH.GravityLaw.RootIILimit.Free

/-- The frequency of the mode `k` at the time `τ`. -/
def latW (L τ : ℝ) (n k : ℕ) : ℝ := freq (latFreq L n k) τ

/-- The heat of the lattice of `n + 1` points at the time `τ` and the temperature `T`. -/
def latHeat (L τ T : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, latW L τ n k * bose (latW L τ n k / T)

/-- Its entropy. -/
def latEnt (L τ T : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, entr (bose (latW L τ n k / T))

/-- The frequencies of the circle of length `L` with waves of speed `e^{−τ}`: `2π(k+1) e^{−τ}/L`. -/
def contW (L τ : ℝ) (k : ℕ) : ℝ := 2 * Real.pi * ((k : ℝ) + 1) / L * Real.exp (-τ)

/-- The heat of the circle: two directions of motion. -/
def contHeat (L τ T : ℝ) : ℝ := 2 * ∑' k : ℕ, contW L τ k * bose (contW L τ k / T)

/-- The entropy of the circle. -/
def contEnt (L τ T : ℝ) : ℝ := 2 * ∑' k : ℕ, entr (bose (contW L τ k / T))

/-- The part of the modes with `2k ≤ n + 1`, moving one way (`sin (πk/(n+1))` rises with `k`). -/
def upSum (f : ℝ → ℝ) (L τ T : ℝ) (n : ℕ) : ℝ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 * k ≤ n + 1), f (latW L τ n k / T)

/-- The other modes, moving the other way. -/
def downSum (f : ℝ → ℝ) (L τ T : ℝ) (n : ℕ) : ℝ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ 2 * k ≤ n + 1), f (latW L τ n k / T)

theorem up_add_down (f : ℝ → ℝ) (L τ T : ℝ) (n : ℕ) : upSum f L τ T n + downSum f L τ T n = ∑ k ∈ Finset.Icc 1 n, f (latW L τ n k / T) :=
  Finset.sum_filter_add_sum_filter_not _ _ _

theorem sum_Icc_range (g : ℕ → ℝ) (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, g k = ∑ i ∈ Finset.range n, g (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem latHeat_eq {T : ℝ} (hT : T ≠ 0) (L τ : ℝ) (n : ℕ) : latHeat L τ T n = T * ∑ k ∈ Finset.Icc 1 n, heatF (latW L τ n k / T) := by
  rw [latHeat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [heatF]; field_simp

theorem contHeat_eq {T : ℝ} (hT : T ≠ 0) (L τ : ℝ) : contHeat L τ T = 2 * (T * ∑' k : ℕ, heatF (contW L τ k / T)) := by
  rw [contHeat, ← tsum_mul_left (a := T)]
  congr 1
  exact tsum_congr fun k => by rw [heatF]; field_simp

section fixed

variable {f : ℝ → ℝ} (hf : Nice f) {L : ℝ} (hL : 0 < L) (τ : ℝ) {T : ℝ} (hT : 0 < T)

/-! ## 1. A bound for every number of points -/

include hL hT in
theorem latW_pos {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) : 0 < latW L τ n k / T :=
  div_pos (mul_pos (latFreq_pos hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2) (Real.exp_pos _)) hT

/-- The spacing of the lower bound of the frequencies, over the temperature. -/
def low (L τ T : ℝ) : ℝ := 4 / L * Real.exp (-τ) / T

include hf hL hT in
theorem latW_dist {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) : ∃ m : ℕ, 1 ≤ m ∧ (m = k ∨ m = n + 1 - k) ∧ f (latW L τ n k / T) ≤ f (low L τ T * m) := by
  obtain ⟨m, h1, h2, h3⟩ := latFreq_ge' hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  have hm : (0 : ℝ) < m := by exact_mod_cast h1
  refine ⟨m, h1, h2, hf.anti.antitoneOn (show 0 < low L τ T * m by unfold low; positivity) (latW_pos hL τ hT hk) ?_⟩
  have e : low L τ T * m = 4 / L * m * Real.exp (-τ) / T := by rw [low]; ring
  rw [e, latW, freq]
  gcongr

include hf hL hT in
/-- **A bound with no number of points in it.** -/
theorem sum_uniform (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, f (latW L τ n k / T) ≤ L * T * Real.exp τ / 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hl : 0 < low L τ T := by unfold low; positivity
  have h1 := sum_dist (n := n) (f := fun k => f (latW L τ n k / T)) (g := fun m => if m = 0 then 0 else f (low L τ T * m))
    (fun m => by
      split_ifs with h
      · exact le_rfl
      · exact hf.nonneg _ (mul_pos hl (by exact_mod_cast Nat.pos_of_ne_zero h)))
    (fun k hk => by
      obtain ⟨m, h1, h2, h3⟩ := latW_dist hf hL τ hT hk
      exact ⟨m, h1, h2, by rwa [if_neg (by omega)]⟩)
  have h2 : ∑ k ∈ Finset.Icc 1 n, (if k = 0 then 0 else f (low L τ T * k)) ≤ ∑' k : ℕ, f (low L τ T * ((k : ℝ) + 1)) := by
    rw [sum_Icc_range]
    have e : ∀ i ∈ Finset.range n, (if i + 1 = 0 then 0 else f (low L τ T * ((i + 1 : ℕ) : ℝ))) = f (low L τ T * ((i : ℝ) + 1)) := fun i _ => by
      rw [if_neg (by omega)]; push_cast; rfl
    rw [Finset.sum_congr rfl e]
    exact (mesh_summable hf hl).sum_le_tsum _ fun i _ => hf.nonneg _ (mul_pos hl (by positivity))
  have h3 := mesh_le hf hl
  have h4 : L * T * Real.exp τ / 2 = 2 / low L τ T := by
    rw [low, Real.exp_neg]; field_simp; ring
  rw [h4, div_mul_eq_mul_div, le_div_iff₀ hl]
  nlinarith

/-! ## 2. The limit of many points -/

include hL in
theorem tendsto_latW (k : ℕ) : Tendsto (fun n => latW L τ n (k + 1)) atTop (𝓝 (contW L τ k)) := by
  have e : ∀ n : ℕ, latW L τ n (k + 1) = contW L τ k * Real.sinc (Real.pi * ((k : ℝ) + 1) / (n + 1)) := fun n => by
    have h : Real.pi * ((k : ℝ) + 1) / (n + 1) ≠ 0 := by positivity
    rw [latW, freq, latFreq, contW, Real.sinc_of_ne_zero h]
    push_cast
    field_simp
  simp_rw [e]
  have h1 : Tendsto (fun n : ℕ => Real.pi * ((k : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := ((Real.continuous_sinc.tendsto 0).comp h1).const_mul (contW L τ k)
  rw [Real.sinc_zero, mul_one] at h2
  exact h2

include hL hT in
theorem contW_pos (k : ℕ) : 0 < contW L τ k / T := by unfold contW; positivity

include hf hL hT in
/-- A sum over a part `P n` of the modes that contains every fixed mode in the end. -/
theorem tendsto_part (P : ℕ → ℕ → Prop) [∀ n k, Decidable (P n k)] (hP : ∀ n k, P n k → 2 * k ≤ n + 1) (hP' : ∀ k, ∀ᶠ n in atTop, P n k) :
    Tendsto (fun n => ∑ k ∈ Finset.Icc 1 n, if P n k then f (latW L τ n k / T) else 0) atTop (𝓝 (∑' k : ℕ, f (contW L τ k / T))) := by
  have hl : 0 < low L τ T := by unfold low; positivity
  have e : ∀ n, (∑ k ∈ Finset.Icc 1 n, if P n k then f (latW L τ n k / T) else 0) = ∑' i : ℕ, if P n (i + 1) then f (latW L τ n (i + 1) / T) else 0 := fun n => by
    rw [sum_Icc_range, tsum_eq_sum]
    intro i hi
    rw [Finset.mem_range] at hi
    exact if_neg fun h => by have := hP n _ h; omega
  simp_rw [e]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i : ℕ => f (low L τ T * ((i : ℝ) + 1))) (mesh_summable hf hl) (fun i => ?_) (Eventually.of_forall fun n i => ?_)
  · have h1 := (tendsto_latW hL τ i).div_const T
    have h2 := (hf.cont.continuousAt (Ioi_mem_nhds (contW_pos hL τ hT i))).tendsto.comp h1
    refine h2.congr' ?_
    filter_upwards [hP' (i + 1)] with n hn
    rw [if_pos hn]; rfl
  · have hp : 0 < low L τ T * ((i : ℝ) + 1) := by positivity
    split_ifs with h
    · have h2 := hP n _ h
      have hk : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hw := latW_pos hL τ hT hk
      rw [Real.norm_of_nonneg (hf.nonneg _ hw)]
      refine hf.anti.antitoneOn hp hw ?_
      have h3 := latFreq_ge hL h2
      have e : low L τ T * ((i : ℝ) + 1) = 4 / L * ((i + 1 : ℕ) : ℝ) * Real.exp (-τ) / T := by rw [low]; push_cast; ring
      rw [e, latW, freq]
      gcongr
    · rw [norm_zero]; exact hf.nonneg _ hp

include hf hL hT in
/-- **The modes that move one way, as the number of points grows.** -/
theorem tendsto_up : Tendsto (upSum f L τ T) atTop (𝓝 (∑' k : ℕ, f (contW L τ k / T))) := by
  have h := tendsto_part hf hL τ hT (fun n k => 2 * k ≤ n + 1) (fun _ _ h => h) fun k => by
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn; omega
  refine h.congr fun n => ?_
  rw [upSum, Finset.sum_filter]

omit hf hL hT in
theorem down_eq (f : ℝ → ℝ) (L τ T : ℝ) (n : ℕ) : downSum f L τ T n = ∑ k ∈ Finset.Icc 1 n, if 2 * k < n + 1 then f (latW L τ n k / T) else 0 := by
  rw [downSum, Finset.sum_filter]
  refine Finset.sum_bij' (fun k _ => n + 1 - k) (fun k _ => n + 1 - k) (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega) (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun k hk => by rw [Finset.mem_Icc] at hk; omega) (fun k hk => by rw [Finset.mem_Icc] at hk; omega) fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have e : latW L τ n (n + 1 - k) = latW L τ n k := by rw [latW, latW, latFreq_symm (by omega)]
  rw [e]
  by_cases h : 2 * k ≤ n + 1
  · rw [if_neg (not_not.2 h), if_neg (by omega)]
  · rw [if_pos h, if_pos (by omega)]

include hf hL hT in
/-- **The modes that move the other way.** -/
theorem tendsto_down : Tendsto (downSum f L τ T) atTop (𝓝 (∑' k : ℕ, f (contW L τ k / T))) := by
  have h := tendsto_part hf hL τ hT (fun n k => 2 * k < n + 1) (fun _ _ h => h.le) fun k => by
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn; omega
  exact h.congr fun n => (down_eq f L τ T n).symm

/-! ## 3. The limit of a long circle -/

/-- The spacing of the frequencies of the circle, over the temperature. -/
def sp (L τ T : ℝ) : ℝ := 2 * Real.pi / L * Real.exp (-τ) / T

theorem contW_eq (L τ T : ℝ) (k : ℕ) : contW L τ k / T = sp L τ T * ((k : ℝ) + 1) := by rw [contW, sp]; ring

include hL hT in
theorem sp_pos : 0 < sp L τ T := by unfold sp; positivity

include hL hT in
theorem inv_sp : L * (T * Real.exp τ / (2 * Real.pi)) = 1 / sp L τ T := by
  rw [sp, Real.exp_neg]; field_simp

include hf hL hT in
/-- At a finite length the sum is below its extensive value. -/
theorem cont_lt : ∑' k : ℕ, f (contW L τ k / T) < L * (T * Real.exp τ / (2 * Real.pi)) * ∫ x in Ioi (0 : ℝ), f x := by
  have hs := sp_pos hL τ hT
  simp_rw [contW_eq]
  rw [inv_sp hL τ hT, one_div_mul_eq_div, lt_div_iff₀ hs, mul_comm]
  exact mesh_lt hf hs

include hf hT in
/-- **The density of a long circle.** -/
theorem cont_density : Tendsto (fun L => (∑' k : ℕ, f (contW L τ k / T)) / L) atTop (𝓝 (T * Real.exp τ / (2 * Real.pi) * ∫ x in Ioi (0 : ℝ), f x)) := by
  have h1 : Tendsto (fun L => sp L τ T) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * Real.pi * Real.exp (-τ) / T)
      rw [mul_zero] at h
      exact h.congr fun L => by rw [sp]; ring
    · filter_upwards [eventually_gt_atTop 0] with L hL using sp_pos hL τ hT
  have h2 := ((tendsto_mesh hf).comp h1).const_mul (T * Real.exp τ / (2 * Real.pi))
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hs := (sp_pos hL τ hT).ne'
  have k := inv_sp hL τ hT
  simp_rw [contW_eq, Function.comp]
  rw [eq_div_iff hL.ne']
  linear_combination (sp L τ T * ∑' k : ℕ, f (sp L τ T * ((k : ℝ) + 1))) * k + (∑' k : ℕ, f (sp L τ T * ((k : ℝ) + 1))) * (one_div_mul_cancel hs)

end fixed

/-! ## 4. The heat and the entropy -/

/-- **The thermal heat and entropy of the lattice are bounded, for every number of points**, by a number times the length. -/
theorem thermal_uniform {L : ℝ} (hL : 0 < L) (τ : ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    latHeat L τ T n ≤ Real.pi ^ 2 / 12 * (L * T ^ 2 * Real.exp τ) ∧ latEnt L τ T n ≤ Real.pi ^ 2 / 6 * (L * T * Real.exp τ) := by
  have h1 := sum_uniform nice_heatF hL τ hT n
  have h2 := sum_uniform nice_entF hL τ hT n
  rw [integral_heatF.2] at h1
  rw [integral_entF.2] at h2
  constructor
  · rw [latHeat_eq hT.ne']
    calc _ ≤ T * (L * T * Real.exp τ / 2 * (Real.pi ^ 2 / 6)) := mul_le_mul_of_nonneg_left h1 hT.le
      _ = _ := by ring
  · refine h2.trans (le_of_eq ?_); ring

/-- **As the number of points grows, at a fixed length, the heat and the entropy tend to those of the circle.** -/
theorem thermal_limit {L : ℝ} (hL : 0 < L) (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (latHeat L τ T) atTop (𝓝 (contHeat L τ T)) ∧ Tendsto (latEnt L τ T) atTop (𝓝 (contEnt L τ T)) := by
  constructor
  · have h := ((tendsto_up nice_heatF hL τ hT).add (tendsto_down nice_heatF hL τ hT)).const_mul T
    rw [contHeat_eq hT.ne', two_mul, ← mul_add]
    exact h.congr fun n => by rw [up_add_down, latHeat_eq hT.ne']
  · have h := (tendsto_up nice_entF hL τ hT).add (tendsto_down nice_entF hL τ hT)
    rw [← two_mul] at h
    exact h.congr fun n => by rw [up_add_down]; rfl

/-- **The heat and the entropy per unit length of a long circle**: `(π/6) T²` and `(π/3) T` over the speed `e^{−τ}`, for the two directions of motion together. -/
theorem thermal_density (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun L => contHeat L τ T / L) atTop (𝓝 (Real.pi / 6 * T ^ 2 / Real.exp (-τ))) ∧ Tendsto (fun L => contEnt L τ T / L) atTop (𝓝 (Real.pi / 3 * T / Real.exp (-τ))) := by
  have hp := Real.pi_pos.ne'
  constructor
  · have h := (cont_density nice_heatF τ hT).const_mul (2 * T)
    rw [integral_heatF.2] at h
    refine (h.congr fun L => ?_).trans (le_of_eq ?_)
    · rw [contHeat_eq hT.ne']; ring
    · congr 1; rw [Real.exp_neg]; field_simp
  · have h := (cont_density nice_entF τ hT).const_mul 2
    rw [integral_entF.2] at h
    refine (h.congr fun L => ?_).trans (le_of_eq ?_)
    · rw [contEnt]; simp only [entF]; ring
    · congr 1; rw [Real.exp_neg]; field_simp

/-- **At every finite length they are strictly below the length times these densities.** -/
theorem thermal_lt {L : ℝ} (hL : 0 < L) (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    contHeat L τ T < L * (Real.pi / 6 * T ^ 2 / Real.exp (-τ)) ∧ contEnt L τ T < L * (Real.pi / 3 * T / Real.exp (-τ)) := by
  have hp := Real.pi_pos.ne'
  constructor
  · have h := cont_lt nice_heatF hL τ hT
    rw [integral_heatF.2] at h
    rw [contHeat_eq hT.ne']
    calc _ < 2 * (T * (L * (T * Real.exp τ / (2 * Real.pi)) * (Real.pi ^ 2 / 6))) := by gcongr
      _ = _ := by rw [Real.exp_neg]; field_simp
  · have h := cont_lt nice_entF hL τ hT
    rw [integral_entF.2] at h
    calc contEnt L τ T < 2 * (L * (T * Real.exp τ / (2 * Real.pi)) * (Real.pi ^ 2 / 3)) := mul_lt_mul_of_pos_left h two_pos
      _ = _ := by rw [Real.exp_neg]; field_simp

/-- **At a fixed length the limit of many points is not extensive**: the heat does not tend to `L (π/6) T² e^τ`, nor the entropy to `L (π/3) T e^τ`. -/
theorem not_extensive {L : ℝ} (hL : 0 < L) (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ Tendsto (latHeat L τ T) atTop (𝓝 (L * (Real.pi / 6 * T ^ 2 / Real.exp (-τ)))) ∧ ¬ Tendsto (latEnt L τ T) atTop (𝓝 (L * (Real.pi / 3 * T / Real.exp (-τ)))) :=
  ⟨fun h => (thermal_lt hL τ hT).1.ne (tendsto_nhds_unique (thermal_limit hL τ hT).1 h), fun h => (thermal_lt hL τ hT).2.ne (tendsto_nhds_unique (thermal_limit hL τ hT).2 h)⟩

/-- The energy of the lowest state of the lattice is at least `2n e^{−τ}/L`. -/
theorem zero_point_ge {L : ℝ} (hL : 0 < L) (τ : ℝ) (n : ℕ) : 2 * Real.exp (-τ) / L * n ≤ ∑ k ∈ Finset.Icc 1 n, latW L τ n k / 2 := by
  have h : ∀ k ∈ Finset.Icc 1 n, 2 * Real.exp (-τ) / L ≤ latW L τ n k / 2 := fun k hk => by
    obtain ⟨m, h1, -, h3⟩ := latFreq_ge' hL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast h1
    have h4 : 4 / L ≤ latFreq L n k := le_trans (by have : 0 < 4 / L := by positivity
                                                    nlinarith) h3
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-τ)).le
    rw [latW, freq]
    calc _ = 4 / L * Real.exp (-τ) / 2 := by ring
      _ ≤ _ := by linarith
  have := Finset.card_nsmul_le_sum _ _ _ h
  rw [Nat.card_Icc, nsmul_eq_mul] at this
  simpa [mul_comm] using this

/-- **Thermal heat does not grow with the number of points; the energy of the lowest state and the heat of the evolved lowest state do.** The lattice of `n + 1` points on a circle of length `L`, at the
time `t > 0`: at any temperature `T` the heat and the entropy have bounds without `n`; the lowest energy is at least `2n e^{−t}/L`; the modes that were in their lowest state at the time `0` carry a heat of
at least `δ log (n + 1) − K`. -/
theorem thermal_not_flipped {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : 0 < t) {T : ℝ} (hT : 0 < T) : ∃ δ K : ℝ, 0 < δ ∧ ∀ (n : ℕ) (a b p q : ℕ → ℝ → ℝ), LatModes L n a b p q →
    latHeat L t T n ≤ Real.pi ^ 2 / 12 * (L * T ^ 2 * Real.exp t) ∧ latEnt L t T n ≤ Real.pi ^ 2 / 6 * (L * T * Real.exp t) ∧
    2 * Real.exp (-t) / L * n ≤ ∑ k ∈ Finset.Icc 1 n, latW L t n k / 2 ∧
    δ * Real.log (n + 1) - K ≤ ∑ k ∈ Finset.Icc 1 n, heat (latFreq L n k) (a k) (b k) (p k) (q k) t := by
  obtain ⟨δ, K, hδ, h⟩ := heat_ge_log hL ht
  exact ⟨δ, K, hδ, fun n a b p q H => ⟨(thermal_uniform hL t hT n).1, (thermal_uniform hL t hT n).2, zero_point_ge hL t n, h n a b p q H⟩⟩

end RH.GravityLaw.RootIILimit.Planck

#print axioms RH.GravityLaw.RootIILimit.Planck.thermal_uniform
#print axioms RH.GravityLaw.RootIILimit.Planck.thermal_limit
#print axioms RH.GravityLaw.RootIILimit.Planck.thermal_density
#print axioms RH.GravityLaw.RootIILimit.Planck.thermal_lt
#print axioms RH.GravityLaw.RootIILimit.Planck.not_extensive
#print axioms RH.GravityLaw.RootIILimit.Planck.thermal_not_flipped
