import Vendor.Whole.Dec26.DiracTwistor.GlobalFlip

/-!
# The bound electron's constant can vanish, and where

Tom, 2026-12-26: "the bound electron, where aω is below |aμ|".

* **`threshold_wave`**: on the line `ω = μ`, where the electron is just free, the wave of the lowest positive value is the same for every spin of the hole: `sin(θ/2)^m cos(θ/2)^(m+1)` and `−i sin(θ/2)^(m+1) cos(θ/2)^m`, `|k| = m + ½`.
* **`threshold_slopes`**: so the slopes of that value are the same all along the line: `−(2k + 1)/(2k + 2)` in `aω` and `−1/(2k + 2)` in `aμ`, for `k > 0`.
* **`bound_vanishes`**: as near as one likes to `|aω| = aμ = |k| + ½`, `aω` with the sign of `k`, there is a bound electron, `|aω| < aμ`, whose constant is zero.
* **`vanishing_window`**: and nowhere at low energy: if the constant is zero for `k > 0`, then `aω > k − ½`, and `aω` or `|aμ|` is at least `k + ½`. For a bound electron, `k − ½ < aω < |aμ|` and `|aμ| ≥ k + ½`.
  `vanishing_window'`: for `k < 0` the same with `−aω`.

**What it teaches.** At the threshold the electron's lowest wave does not notice how fast the hole turns; only its constant does, in a straight line. Near the threshold the energy moves
the constant `2k + 1` times as much as the rest mass: twice for `k = ½`, four times for `k = 3/2`. The constant of a bound electron can be zero, but only if `k` and `aω` have one sign, the electron turning with the hole, and
the energy is large enough: with zero energy, or turning against the hole, it never is.

**Triviality check.** The wave is written down and checked in the equation; its slopes are not computed by integrals but from the two relations between the means (`UnitSol.virial`). `bound_vanishes` is an existence statement, by
continuity: by the slopes the constant changes sign on short segments beside `(|k| + ½, |k| + ½)` inside the bound region. That the zeros form a curve is not stated.

"Bound" means `|aω| < |aμ|` here. No state of finite size sits on these zeros around a hole with a horizon, since there is none at any energy (`HorizonBound.lean`).

What is not here: the zeros for a spin without a horizon, where states can stay.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

/-! ## The wave at the threshold -/

/-- **The lowest wave at `ω = μ` is the same for every spin.** -/
theorem threshold_wave (m : ℕ) (b : ℝ) : AngSol 1 b (((m : ℝ) + 1 / 2 : ℝ) : ℂ) b (((m : ℝ) + 1 - b : ℝ) : ℂ) (fun θ => ((wtm m θ : ℝ) : ℂ)) (fun θ => -Complex.I * ((wtp m θ : ℝ) : ℂ)) where
  diffm θ hθ := (wtm_deriv m hθ).ofReal_comp.differentiableAt
  diffp θ hθ := ((wtp_deriv m hθ).ofReal_comp.const_mul (-Complex.I)).differentiableAt
  eqm θ hθ := by
    have e : ((Real.sin θ : ℝ) : ℂ) * ((wtp m θ : ℝ) : ℂ) = (1 - ((Real.cos θ : ℝ) : ℂ)) * ((wtm m θ : ℝ) : ℂ) := by exact_mod_cast congrArg Complex.ofReal (sin_wtp m θ)
    rw [angM, ((wtp_deriv m hθ).ofReal_comp.const_mul (-Complex.I)).deriv]
    push_cast at e ⊢
    linear_combination (Complex.I * b) * e
  eqp θ hθ := by
    have e : ((Real.sin θ : ℝ) : ℂ) * ((wtm m θ : ℝ) : ℂ) = (1 + ((Real.cos θ : ℝ) : ℂ)) * ((wtp m θ : ℝ) : ℂ) := by exact_mod_cast congrArg Complex.ofReal (sin_wtm m θ)
    rw [angP, (wtm_deriv m hθ).ofReal_comp.deriv]
    push_cast at e ⊢
    linear_combination (b : ℂ) * e - (((m : ℂ) + 1 - b - b * Complex.cos θ) * ((wtp m θ : ℝ) : ℂ)) * Complex.I_mul_I
  bdd := by
    have c1 : Continuous fun θ : ℝ => ((wtm m θ : ℝ) : ℂ) := by unfold wtm; fun_prop
    have c2 : Continuous fun θ : ℝ => -Complex.I * ((wtp m θ : ℝ) : ℂ) := by unfold wtp; fun_prop
    obtain ⟨B1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) c1.continuousOn
    obtain ⟨B2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) c2.continuousOn
    exact ⟨max B1 B2, fun θ hθ => ⟨(h1 θ (Ioo_subset_Icc_self hθ)).trans (le_max_left _ _), (h2 θ (Ioo_subset_Icc_self hθ)).trans (le_max_right _ _)⟩⟩
  ne := by
    have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact ⟨Real.pi / 2, hmid, Or.inl (by exact_mod_cast (wtm_pos m hmid).ne')⟩

/-- **The slopes along the threshold**: the same at every spin. -/
theorem gv_threshold (m : ℕ) (b : ℝ) : HasFDerivAt (gv m 0) (-(((2 * (m : ℝ) + 2) / (2 * m + 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / (2 * (m : ℝ) + 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (b, b) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- one vector for all spins
  let S₀ : Lp Two 2 angν := (threshold_wave m 0).pair.memL.toLp
  have hne : ‖S₀‖ ≠ 0 := norm_ne_zero_iff.2 (threshold_wave m 0).vec_ne
  let S : Lp Two 2 angν := ((‖S₀‖ : ℂ))⁻¹ • S₀
  have hS1 : ‖S‖ = 1 := by
    show ‖((‖S₀‖ : ℂ))⁻¹ • S₀‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hne]
  have hU : ∀ x : ℝ, UnitSol ((m : ℝ) + 1 / 2) (x, x) (gv m 0 (x, x)) S := fun x => by
    rw [gv_line_zero]
    exact ⟨⟨_, _, threshold_wave m x, _, rfl⟩, hS1⟩
  -- its means, from the relations without spin
  obtain ⟨z, _, _, v1, v2⟩ := (hU 0).virial
  rw [gv_line_zero] at v1 v2
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at v1 v2
  have h3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  have h1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hA : meanA S = 1 / (2 * (m : ℝ) + 3) := by
    rw [eq_div_iff h3]
    refine mul_left_cancel₀ h1 ?_
    linear_combination v2 + 2 * ((m : ℝ) + 1) * v1
  have hY : meanY S = (2 * (m : ℝ) + 2) / (2 * m + 3) := by rw [← v1, hA]; field_simp
  have d := gv_deriv m 0 (hU b)
  rwa [slopeMap, hA, hY] at d

variable {k : ℝ} {m : ℕ}

/-- **The slopes of the lowest value at `ω = μ`**, for every spin of the hole and `k > 0`. -/
theorem threshold_slopes (hk : |k| = m + 1 / 2) (h0 : 0 < k) (b : ℝ) :
    HasFDerivAt (allValue k 0) (-(((2 * k + 1) / (2 * k + 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / (2 * k + 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (b, b) := by
  have e : allValue k 0 = gv m 0 := funext fun q => allValue_pos hk h0.le 0 q
  rw [abs_of_pos h0] at hk
  have h := gv_threshold m b
  rw [e, hk, show (2 * ((m : ℝ) + 1 / 2) + 1) = 2 * m + 2 by ring, show (2 * ((m : ℝ) + 1 / 2) + 2) = 2 * m + 3 by ring]
  exact h

/-! ## Zeros in the bound region -/

theorem gv_bound_zero (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ α β : ℝ, 0 < α ∧ α < β ∧ |α - (m + 1)| < ε ∧ |β - (m + 1)| < ε ∧ gv m 0 (α, β) = 0 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set c : ℝ := (m : ℝ) + 1 with hc
  set t : ℝ := 2 * (m : ℝ) + 3 with ht
  have ht0 : 0 < t := by positivity
  -- going into the bound region, steeply, the value falls below zero
  let ray : ℝ → ℝ × ℝ := fun s => (c - s, c + t * s)
  have hray : HasDerivAt ray (-1, t) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => c - s) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub c
    have h2 : HasDerivAt (fun s : ℝ => c + t * s) t 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul t).const_add c
    exact h1.prodMk h2
  have hr0 : ray 0 = (c, c) := by simp [ray]
  have hd0 : HasFDerivAt (gv m 0) (-(((2 * (m : ℝ) + 2) / (2 * m + 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / (2 * (m : ℝ) + 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (ray 0) := by rw [hr0]; exact gv_threshold m c
  have hd : HasDerivAt (gv m 0 ∘ ray) (-(1 / t)) 0 := by
    refine (hd0.comp_hasDerivAt (0 : ℝ) hray).congr_deriv ?_
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [ht]; field_simp; ring
  have hz : (gv m 0 ∘ ray) 0 = 0 := by show gv m 0 (ray 0) = 0; rw [hr0, gv_line_zero]; ring
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := gv m 0 ∘ ray) (x₀ := 0) (by rw [hd.deriv]; exact neg_neg_of_pos (by positivity)) hz
  have hneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), gv m 0 (ray s) < 0 := by
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
    have hs0 : 0 < s := hs0
    rw [zero_sub, sign_neg (neg_neg_of_pos hs0)] at hs
    exact sign_eq_neg_one_iff.1 hs
  obtain ⟨s, hs, hs0, hs1⟩ := (hneg.and (Ioo_mem_nhdsGT (show (0 : ℝ) < min c (ε / (t + 1)) from lt_min (by positivity) (by positivity)))).exists
  have hsc : s < c := hs1.trans_le (min_le_left _ _)
  have hsε : s * (t + 1) < ε := by have := hs1.trans_le (min_le_right _ _); rwa [lt_div_iff₀ (by positivity)] at this
  have hts : 0 < t * s := by positivity
  -- between the line and there it is zero
  have hcont : ContinuousOn (fun β : ℝ => gv m 0 (c - s, β)) (Icc (c - s) (c + t * s)) := ((gv_continuous m 0).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hline : gv m 0 (c - s, c - s) = s := by rw [gv_line_zero]; ring
  obtain ⟨β, hβ, hβ0⟩ := intermediate_value_Icc' (by linarith : c - s ≤ c + t * s) hcont ⟨hs.le, by show 0 ≤ gv m 0 (c - s, c - s); rw [hline]; exact hs0.le⟩
  have hβ0 : gv m 0 (c - s, β) = 0 := hβ0
  have hlt : c - s < β := lt_of_le_of_ne hβ.1 fun h => by rw [← h, hline] at hβ0; linarith
  refine ⟨c - s, β, by linarith, hlt, ?_, ?_, hβ0⟩
  · rw [show c - s - c = -s by ring, abs_neg, abs_of_pos hs0]; nlinarith
  · rw [abs_lt]; constructor <;> nlinarith [hβ.2]

theorem bound_zero_pos (hk : |k| = m + 1 / 2) (h0 : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧ |α - (k + 1 / 2)| < ε ∧ |β - (k + 1 / 2)| < ε ∧ ∃ Sm Sp : ℝ → ℂ, AngSol 1 α k β 0 Sm Sp := by
  obtain ⟨α, β, h1, h2, h3, h4, h5⟩ := gv_bound_zero m hε
  have hk' := hk
  rw [abs_of_pos h0] at hk'
  rw [show (m : ℝ) + 1 = k + 1 / 2 by rw [hk']; ring] at h3 h4
  refine ⟨α, β, h1, h2, h3, h4, (allValue_iff hk 1 α β 0).2 ⟨0, ?_⟩⟩
  rw [one_mul, one_mul, allValue_pos hk h0.le, h5, Complex.ofReal_zero]

/-- **There are bound electrons whose constant is zero**, as near as one likes to `|aω| = aμ = |k| + ½`, with `aω` of the sign of `k`. -/
theorem bound_vanishes (hk : |k| = m + 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : ℝ, 0 < k * α ∧ |α| < β ∧ |(|α|) - (|k| + 1 / 2)| < ε ∧ |β - (|k| + 1 / 2)| < ε ∧ ∃ Sm Sp : ℝ → ℂ, AngSol 1 α k β 0 Sm Sp := by
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · obtain ⟨α, β, h1, h2, h3, h4, Sm, Sp, h⟩ := bound_zero_pos (k := -k) (by rw [abs_neg]; exact hk) (by linarith) hε
    have h5 := h.swap.flip
    rw [neg_neg, neg_neg, neg_zero] at h5
    rw [← abs_of_neg h0] at h3 h4
    exact ⟨-α, β, by nlinarith, by rw [abs_neg, abs_of_pos h1]; exact h2, by rw [abs_neg, abs_of_pos h1]; exact h3, h4, _, _, h5⟩
  · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [h0, abs_zero] at hk; linarith
  · obtain ⟨α, β, h1, h2, h3, h4, h⟩ := bound_zero_pos hk h0 hε
    rw [← abs_of_pos h0] at h3 h4
    exact ⟨α, β, mul_pos h0 h1, by rw [abs_of_pos h1]; exact h2, by rw [abs_of_pos h1]; exact h3, h4, h⟩

/-! ## Where it cannot vanish -/

/-- The mean of the mass's matrix is above `−1`: the wave is not all at one pole. -/
theorem meanA_gt {S : Lp Two 2 angν} (hS : ‖S‖ = 1) : -1 < meanA S := by
  refine lt_of_le_of_ne (abs_le.1 (meanA_le hS)).1 fun h => ?_
  have hsymm : ⟪opA S, S⟫_ℂ = ⟪S, opA S⟫_ℂ := spinOp_symm 1 0 1 S S
  have hAn : ‖opA S‖ ≤ 1 := by
    have := spinOp_norm 1 0 1 S
    rw [hS] at this
    norm_num at this
    exact this
  -- then `A S = −S`
  have h1 : ‖S + opA S‖ ^ 2 = 1 + 2 * meanA S + ‖opA S‖ ^ 2 := by rw [@norm_add_sq ℂ, hS, one_pow]; rfl
  have h2 : S + opA S = 0 := by
    have h3 : ‖S + opA S‖ ^ 2 ≤ 0 := by rw [h1, ← h]; nlinarith [norm_nonneg (opA S)]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
  have h4 : opA S = -S := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
  -- so `Y Y S = 0`, and `S` is zero away from the poles
  have h5 : opY (opY S) = 0 := by
    have := opA_sq S
    rw [h4, map_neg, h4, neg_neg] at this
    exact left_eq_add.1 this.symm
  have h6 : opY S = 0 := by
    have : ⟪opY S, opY S⟫_ℂ = 0 := by rw [spinOp_symm 1 1 0, h5, inner_zero_right]
    exact inner_self_eq_zero.1 this
  have h7 : S = 0 := by
    refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
    filter_upwards [spinOp_ae 1 1 0 S, (Lp.eq_zero_iff_ae_eq_zero).1 h6, ae_restrict_mem measurableSet_Ioo] with t e1 e2 ht
    rw [e1] at e2
    have hs : ((Real.sin t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_mem_Ioo ht).ne'
    have c0 := congrFun (congrArg (fun v : Two => (v : Fin 2 → ℂ)) e2) 0
    have c1 := congrFun (congrArg (fun v : Two => (v : Fin 2 → ℂ)) e2) 1
    simp [spinMat] at c0 c1
    have hs' : Complex.sin (t : ℂ) ≠ 0 := by simpa using hs
    ext i; fin_cases i
    · show S t 0 = 0
      exact c1.resolve_left hs'
    · show S t 1 = 0
      exact c0.resolve_left hs'
  rw [h7, norm_zero] at hS
  exact zero_ne_one hS

/-- **Where the constant can be zero**, for `k > 0`: only with `aω > k − ½`, and `|aω|` or `|aμ|` at least `k + ½`. -/
theorem vanishing_window (hk : |k| = m + 1 / 2) (h0 : 0 < k) {α β : ℝ} {Sm Sp : ℝ → ℂ} (h : AngSol 1 α k β 0 Sm Sp) : k - 1 / 2 < α ∧ k + 1 / 2 ≤ max |α| |β| := by
  constructor
  · have h' : AngSol 1 ((α, β) : ℝ × ℝ).1 k ((α, β) : ℝ × ℝ).2 ((0 : ℝ) : ℂ) Sm Sp := by rw [Complex.ofReal_zero]; exact h
    obtain ⟨S, hS⟩ := h'.unitSol
    obtain ⟨z, z0, z1, _, v2⟩ := hS.virial
    have hx := meanA_gt hS.unit
    rw [abs_of_pos h0] at hk
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [mul_zero, zero_mul, zero_add] at v2
    have h1 : k - 1 / 2 < α * (1 - z) := by linarith
    have h2 : 0 < α * (1 - z) := lt_of_le_of_lt (by rw [hk]; linarith) h1
    have hα : 0 < α := by
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (neg_nonneg.2 hn) (sub_nonneg.2 z1)]
    nlinarith
  · have := constant_away m hk h
    rw [norm_zero, one_mul, one_mul, abs_of_pos h0] at this
    linarith

/-- The same for `k < 0`, with the energy of the other sign. -/
theorem vanishing_window' (hk : |k| = m + 1 / 2) (h0 : k < 0) {α β : ℝ} {Sm Sp : ℝ → ℂ} (h : AngSol 1 α k β 0 Sm Sp) : |k| - 1 / 2 < -α ∧ |k| + 1 / 2 ≤ max |α| |β| := by
  have := vanishing_window (k := -k) (by rw [abs_neg]; exact hk) (by linarith) h.swap
  rw [abs_neg, abs_neg] at this
  rwa [abs_of_neg h0]

end RH.DiracTwistor
