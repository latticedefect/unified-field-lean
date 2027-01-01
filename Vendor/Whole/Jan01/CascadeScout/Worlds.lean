import Vendor.Whole.Jan01.CascadeScout.Returns
import Vendor.Whole.Dec30.WaveSystem.ModularSpectrum

/-!
# Gravity's lattice and the primes come back; the waves of the modular surface do not

**In plain words.** The quantum lattice of gravity, left alone at a fixed coupling, never settles and never warms up, at any coupling and with any number of points. The primes do the same: `ζ(β + it)` comes back to where it was, over and over, and has no
limit. What does settle is a world with a way out: a tone of the modular surface leaves through the cusp and dies as `e^{−t/4}`, each tone a zero of `ζ`. So forgetting is leaking.

* **`gravity_never_warms`**: a state of the lattice on `n + 1` points whose means all tend to the thermal ones at some temperature is the thermal state from the start. **`gravity_no_second_law`**: no mean that only ever grows, except a constant one.
  **`gravity_moves`**: and there are states that do not settle, `(level 0 + level k)/√2`.
* **`gravity_sum_returns`**, **`zeta_returns`**: the heat sum at complex time, `∑ e^{−(β+it)λ_k}` for gravity and `ζ(β + it)`, `β > 1`, for the primes, returns. **`gravity_sum_no_limit`**, **`zeta_no_limit`**: neither has a limit.
* **`surface_forgets`**: every tone of the modular surface's own evolution `Z(t)` tends to zero, with size `e^{−t/4}` times the start (the tree's RH, `surface_spectrum_vertical`).
* `vec`: a unit vector as a state on the levels, so all of this holds for the waves of Schrödinger's equation too.

**What it teaches.** The heat sum of a hole is expected to decay and that of a closed system cannot: that is Maldacena's form of the puzzle of what a hole does with what falls in (2001). Both halves are here as theorems about our objects, and `ζ` is on both
sides. Its values right of `1` are the heat sum of a closed gas and come back; its zeros are the tones of an open surface and die.

**What it does not say.** The coupling is fixed: the lattice that follows a universe has a coupling that runs (`IsLatticeFlow`), and there the energy does fall (`gowdy_second_law`). Nothing is said of how long a return takes, nor of the limit of infinitely many points,
where the return may be lost. The surface is not a hole of the lattice.

Used by name: `eigB`, `levN`, `levels_lattice`, `gravity_clock`, `therm`, `part`, `wt`, `logE`, `wt_logE`, `bcZ_summable_iff`, `surface`, `surface_spectrum_vertical`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CascadeScout

open Complex Set Filter RH.ThermalFlow RH.LeadJoins RH.BostConnes RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace ComplexOrder

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : HilbertBasis ι ℂ H} {E : ι → ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H}

/-! ## 1. A vector is a state -/

/-- The state of the vector `x`. -/
def vec (x : H) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun b := ⟪x, b x⟫_ℂ
  map_add' a b := by rw [add_apply, inner_add_right]
  map_smul' c b := by rw [smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]

theorem vec_apply (x : H) (b : H →L[ℂ] H) : vec x b = ⟪x, b x⟫_ℂ := rfl

theorem vec_jump (x : H) (i j : ι) : vec x (jump e i j) = ⟪x, e i⟫_ℂ * ⟪e j, x⟫_ℂ := by rw [vec_apply, jump_apply, inner_smul_right, mul_comm]

theorem vec_state (e : HilbertBasis ι ℂ H) {x : H} (hx : ‖x‖ = 1) : NState e (vec x) where
  pos a := by
    rw [vec_apply, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    have h := Complex.zero_le_real.2 (sq_nonneg ‖a x‖)
    push_cast at h; exact h
  one := by rw [vec_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hx]; norm_num
  normal := by
    have h := parseval e x
    rw [hx, one_pow] at h
    have h2 := Complex.hasSum_ofReal.2 h
    rw [ofReal_one] at h2
    refine h2.congr_fun fun i => ?_
    rw [vec_jump, ← inner_conj_symm x (e i), conj_mul']
    push_cast; rfl

/-- **Two levels of different energy, added, do not settle.** -/
theorem exists_moving (hU : Clock e E U) {i j : ι} (hE : E i ≠ E j) :
    ∃ φ, NState e φ ∧ ∃ b, ¬ ∃ L, Tendsto (fun t => φ (flow U t b)) atTop (𝓝 L) := by
  classical
  have hij : i ≠ j := fun h => hE (by rw [h])
  let c : ℂ := ((√2)⁻¹ : ℝ)
  have hc : c ≠ 0 := by simp [c]
  let x : H := c • (e i + e j)
  have hx : ‖x‖ = 1 := by
    have h1 : ‖e i + e j‖ ^ 2 = 2 := by
      have := @norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ℂ H _ _ _ (e i) (e j) (e.orthonormal.2 hij)
      rw [e.orthonormal.1, e.orthonormal.1] at this
      rw [_root_.sq, this]; norm_num
    have h2 : ‖e i + e j‖ = √2 := by rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_smul, h2, norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  refine ⟨vec x, vec_state e hx, ?_⟩
  by_contra h
  push Not at h
  have h1 := ((settles_iff hU (vec_state e hx)).1 h).off hU hE
  rw [vec_jump] at h1
  simp only [x, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_e, if_neg hij.symm] at h1
  simp [hc] at h1

/-! ## 2. Heat sums at complex time -/

/-- **A heat sum at complex time returns.** -/
theorem heat_returns {β : ℝ} (hZ : Summable (wt E β)) : Returns fun t => ∑' i, (wt E β i : ℂ) * exp (I * (t * E i : ℝ)) :=
  sum_returns E (hZ.congr fun i => by rw [norm_real, Real.norm_of_nonneg (wt_pos E β i).le])

/-- **And has no limit**, as soon as one level has an energy that is not zero. -/
theorem heat_no_limit {β : ℝ} (hZ : Summable (wt E β)) {i : ι} (hi : E i ≠ 0) :
    ¬ ∃ L, Tendsto (fun t : ℝ => ∑' i, (wt E β i : ℂ) * exp (I * (t * E i : ℝ))) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 := (heat_returns hZ).still hL
  have h2 := (h1 (Real.pi / E i)).trans (h1 0).symm
  have hs : ∀ r : ℝ, Summable fun i => (wt E β i : ℂ) * exp (I * (r * E i : ℝ)) := fun r =>
    Summable.of_norm (hZ.congr fun i => by rw [norm_mul, norm_phase, mul_one, norm_real, Real.norm_of_nonneg (wt_pos E β i).le])
  have hre : ∀ r : ℝ, (∑' i, (wt E β i : ℂ) * exp (I * (r * E i : ℝ))).re = ∑' i, wt E β i * Real.cos (r * E i) := fun r => by
    rw [re_tsum (hs r)]
    refine tsum_congr fun i => ?_
    rw [re_ofReal_mul, mul_comm I, exp_ofReal_mul_I_re]
  have hsr : ∀ r : ℝ, Summable fun i => wt E β i * Real.cos (r * E i) := fun r =>
    (Complex.hasSum_re (hs r).hasSum).summable.congr fun i => by rw [re_ofReal_mul, mul_comm I, exp_ofReal_mul_I_re]
  have h3 := congrArg Complex.re h2
  rw [hre, hre] at h3
  have h4 : ∑' j, wt E β j * Real.cos (Real.pi / E i * E j) < ∑' j, wt E β j * Real.cos (0 * E j) := by
    refine (hsr _).tsum_lt_tsum (i := i) (fun j => ?_) ?_ (hsr _)
    · rw [zero_mul, Real.cos_zero]; exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (wt_pos E β j).le
    · rw [zero_mul, Real.cos_zero, div_mul_cancel₀ _ hi, Real.cos_pi]; have := wt_pos E β i; linarith
  exact h4.ne h3

/-! ## 3. The quantum lattice of gravity -/

section gravity

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
include hε

/-- Some level is above the lowest. -/
theorem exists_level : ∃ k, levN T n ε k ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := (levels_lattice T n hε).summable 1 one_pos
  simp only [h, mul_zero, neg_zero, Real.exp_zero] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1.tendsto_atTop_zero)

variable {V : ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Clock (eigB T (n + 1) hε) (levN T n ε) V)
include hV

/-- **Gravity's lattice never warms up**: a state whose means tend to the thermal ones is the thermal state already. -/
theorem gravity_never_warms {φ : (HN (n + 1) →L[ℂ] HN (n + 1)) →ₗ[ℂ] ℂ} (hφ : NState (eigB T (n + 1) hε) φ) {β : ℝ} (hβ : 0 < β) :
    (∀ b, Tendsto (fun t => φ (flow V t b)) atTop (𝓝 (therm (eigB T (n + 1) hε) (levN T n ε) β ((levels_lattice T n hε).summable β hβ) b))) ↔ Kms V β φ := by
  rw [kms_iff hV hβ hφ]
  constructor
  · exact fun h => ⟨_, never_warms hV hφ h⟩
  · rintro ⟨hZ, rfl⟩ b
    simp only [therm_steady hV hZ _ b]
    exact tendsto_const_nhds

/-- **No mean of gravity's lattice runs one way**, unless it stands still. -/
theorem gravity_no_second_law {φ : (HN (n + 1) →L[ℂ] HN (n + 1)) →ₗ[ℂ] ℂ} (hφ : NState (eigB T (n + 1) hε) φ) (b : HN (n + 1) →L[ℂ] HN (n + 1))
    (hm : Monotone fun t => (φ (flow V t b)).re) (t : ℝ) : (φ (flow V t b)).re = (φ b).re := no_second_law hV hφ b hm t

/-- **And it has states that never settle.** -/
theorem gravity_moves : ∃ φ, NState (eigB T (n + 1) hε) φ ∧ ∃ b, ¬ ∃ L, Tendsto (fun t => φ (flow V t b)) atTop (𝓝 L) := by
  obtain ⟨k, hk⟩ := exists_level T n hε
  exact exists_moving hV (i := k) (j := 0) (by rw [(levels_lattice T n hε).zero]; exact hk)

omit hV

/-- The heat sum of the lattice at complex time returns, at every temperature. -/
theorem gravity_sum_returns {β : ℝ} (hβ : 0 < β) : Returns fun t => ∑' k, (wt (levN T n ε) β k : ℂ) * exp (I * (t * levN T n ε k : ℝ)) :=
  heat_returns ((levels_lattice T n hε).summable β hβ)

/-- And has no limit. -/
theorem gravity_sum_no_limit {β : ℝ} (hβ : 0 < β) : ¬ ∃ L, Tendsto (fun t : ℝ => ∑' k, (wt (levN T n ε) β k : ℂ) * exp (I * (t * levN T n ε k : ℝ))) atTop (𝓝 L) := by
  obtain ⟨k, hk⟩ := exists_level T n hε
  exact heat_no_limit ((levels_lattice T n hε).summable β hβ) hk

end gravity

/-! ## 4. The primes -/

theorem wt_primes {β : ℝ} (hβ : 1 < β) : Summable (wt logE β) := by rw [wt_logE]; exact (bcZ_summable_iff β).2 hβ

/-- `ζ(β − it)` is the heat sum of the gas of primes at complex time. -/
theorem zeta_heat {β : ℝ} (hβ : 1 < β) (t : ℝ) : riemannZeta (β - I * t) = ∑' n, (wt logE β n : ℂ) * exp (I * (t * logE n : ℝ)) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hβ)]
  refine tsum_congr fun n => ?_
  have h0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h1 : Complex.log ((n : ℂ) + 1) = (logE n : ℂ) := by rw [logE, ofReal_log (by positivity)]; push_cast; rfl
  rw [cpow_def_of_ne_zero h0, one_div, ← exp_neg, h1, wt, ofReal_exp, ← exp_add]
  congr 1; push_cast; ring

/-- **The primes come back**: `ζ` on every vertical line right of `1` returns. -/
theorem zeta_returns {β : ℝ} (hβ : 1 < β) : Returns fun t => riemannZeta (β - I * t) := by
  simp only [zeta_heat hβ]; exact heat_returns (wt_primes hβ)

/-- **`ζ` has no limit up a vertical line right of `1`.** -/
theorem zeta_no_limit {β : ℝ} (hβ : 1 < β) : ¬ ∃ L, Tendsto (fun t : ℝ => riemannZeta (β - I * t)) atTop (𝓝 L) := by
  simp only [zeta_heat hβ]
  refine heat_no_limit (wt_primes hβ) (i := 1) ?_
  rw [logE]; norm_num

/-! ## 5. What has a way out forgets -/

open RH.WaveSystem.TrackG2 (surface) in
open RH.WaveSystem.TrackF2 (En) in
/-- **Every tone of the modular surface dies**, at the rate `1/4`. -/
theorem surface_forgets {μ : ℂ} {x : En} (hK : x ∈ surface.K) (h0 : x ≠ 0) (hx : ∀ t : ℝ, 0 ≤ t → surface.Z t x = exp (μ * t) • x) :
    (∀ t : ℝ, 0 ≤ t → ‖surface.Z t x‖ = Real.exp (-t / 4) * ‖x‖) ∧ Tendsto (fun t : ℝ => surface.Z t x) atTop (𝓝 0) := by
  have h1 : μ.re = -1 / 4 := RH.WaveSystem.surface_spectrum_vertical μ ⟨x, hK, h0, hx⟩
  have h2 : ∀ t : ℝ, 0 ≤ t → ‖surface.Z t x‖ = Real.exp (-t / 4) * ‖x‖ := fun t ht => by
    rw [hx t ht, norm_smul, norm_exp]
    congr 2; simp [h1]; ring
  refine ⟨h2, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
  have h3 : Tendsto (fun t : ℝ => Real.exp (-t / 4) * ‖x‖) atTop (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ => Real.exp (-(t / 4))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    have h5 := h4.mul_const ‖x‖
    rw [zero_mul] at h5
    exact h5.congr fun t => by rw [neg_div]
  exact h3.congr' ((eventually_ge_atTop 0).mono fun t ht => (h2 t ht).symm)

end RH.CascadeScout
