import Vendor.Whole.Jan02.NightSpace.ZeroField
import Vendor.Whole.Jan02.NightQuantum.ZeroMirror

/-!
# The centre of a mirror: the body there, the sign of the equation, and the mirror with `J² = −1`

**In plain words.** Take a function with a mirror, `Λ(2c − s) = w Λ(s)`, and let its zeros be bodies, as in `ZeroField`. The pulls on the two sides of the centre are opposite. At the centre itself there is either no body, and then a body put there at rest stays, or there is one, and its mass is the order of the zero. The sign `w` says whether that mass is even or odd. And the zeros have a mirror of the quantum kind, with the square `−1`, exactly when it is even.

* **`pull_odd`**: the force at `2c − ζ` is minus the force at `ζ`.
* **`centre_body`**: near the centre the field is that of one body at `c` with the mass `m`, the order of `Λ` there, and a field with no body at `c`.
* **`sign_is_parity`**: `w = (−1)^m`. **`minus_has_body`**: so with `w = −1` there is always a body at the centre.
* **`mirror_iff_sign`**: the zeros have an antilinear mirror that keeps the flow, with `J² = −1`, exactly when `w = 1`.
* **`centre_rest`**: with no body at the centre, a body at rest there stays at rest.

**What it teaches.** Three readings of one parity: the sign of the equation, the mass at the centre, and the kind of the mirror.

**What was there**, used by name or beside it. `ZeroField.force_zeroField`, `still_iff`; `ZeroMirror.quaternion_iff_even`. `RH.DensityFunctional.sign_eq_neg_one_pow_order` (`WeakBSDApplied.lean`) is `sign_is_parity` for a function with its centre at 1; the argument here is the same, at any centre, and the body and the mirror are added.

**What it is not.** The mass is the multiplicity of a zero, in the units of `RH.ShrinkingPair.SideBySide.bodies`. Nothing here says what the order is for any given function.

**Triviality check.** The parity is one comparison of leading terms; each of the other parts is a theorem of tonight read at the centre.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.CentreBody

open Filter Topology RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.ShrinkingPair.SideBySide RH.ShrinkingPair.Holonomy RH.NightSpace.ZeroField RH.NightQuantum.ZeroMirror

variable {Λ : ℂ → ℂ} {c : ℝ} {w : ℂ}

/-- The slopes at the two ends of the mirror. -/
theorem deriv_mirror (h : Mirrored Λ c w) (ζ : ℂ) : deriv Λ (2 * c - ζ) = -(w * deriv Λ ζ) := by
  have a : HasDerivAt (fun s => Λ (2 * c - s)) (-deriv Λ (2 * c - ζ)) ζ := (h.entire (2 * c - ζ)).hasDerivAt.comp_const_sub (2 * (c : ℂ)) ζ
  have b : HasDerivAt (fun s => Λ (2 * c - s)) (w * deriv Λ ζ) ζ := by
    rw [show (fun s => Λ (2 * c - s)) = fun s => w * Λ s from funext h.eqn]
    exact (h.entire ζ).hasDerivAt.const_mul w
  rw [← a.unique b, neg_neg]

/-- **The pulls on the two sides are opposite.** -/
theorem pull_odd (h : Mirrored Λ c w) (u : ℝ) {ζ : ℂ} (h0 : Λ ζ ≠ 0) : force (zeroField Λ) (u, 2 * c - ζ) = -force (zeroField Λ) (u, ζ) := by
  have h1 : Λ (2 * c - ζ) ≠ 0 := by rw [h.eqn]; exact mul_ne_zero h.sign h0
  rw [force_zeroField (h.entire _) h1, force_zeroField (h.entire _) h0, logDeriv_apply, logDeriv_apply, deriv_mirror h, h.eqn, neg_div, mul_div_mul_left _ _ h.sign]
  ring

theorem order_finite (h : Mirrored Λ c w) : analyticOrderAt Λ (c : ℂ) ≠ ⊤ := by
  intro k
  rw [analyticOrderAt_eq_top] at k
  obtain ⟨s, hs⟩ := h.nonzero
  have han : AnalyticOnNhd ℂ Λ Set.univ := fun z _ => h.entire.analyticAt z
  exact hs (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ (c : ℂ)) k (Set.mem_univ s))

/-- The function near the centre. -/
theorem near_centre (h : Mirrored Λ c w) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c ≠ 0 ∧ ∀ᶠ z in 𝓝 (c : ℂ), Λ z = (z - c) ^ analyticOrderNatAt Λ c * g z := by
  have e : analyticOrderAt Λ (c : ℂ) = (analyticOrderNatAt Λ c : ℕ) := (Nat.cast_analyticOrderNatAt (order_finite h)).symm
  obtain ⟨g, hg, h0, k⟩ := ((h.entire.analyticAt (c : ℂ)).analyticOrderAt_eq_natCast).1 e
  exact ⟨g, hg, h0, by simpa only [smul_eq_mul] using k⟩

/-- **The body at the centre**: its mass is the order of the zero. -/
theorem centre_body (h : Mirrored Λ c w) (u : ℝ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] (c : ℂ), zeroField Λ (u, z) = bodies {()} (fun _ _ => (analyticOrderNatAt Λ c : ℝ)) (fun _ => (c : ℂ)) (u, z) + zeroField g (u, z) := by
  obtain ⟨g, hg, h0, k⟩ := near_centre h
  refine ⟨g, hg, h0, ?_⟩
  filter_upwards [nhdsWithin_le_nhds k, nhdsWithin_le_nhds (hg.continuousAt.eventually_ne h0), self_mem_nhdsWithin] with z k1 k2 k3
  have hz : ‖z - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 k3)
  simp only [zeroField, bodies, Finset.sum_singleton, k1, norm_mul, norm_pow]
  rw [Real.log_mul (pow_ne_zero _ hz) (norm_ne_zero_iff.2 k2), Real.log_pow]; ring

/-- **The sign of the equation is the parity of the mass at the centre.** -/
theorem sign_is_parity (h : Mirrored Λ c w) : w = (-1) ^ analyticOrderNatAt Λ c := by
  obtain ⟨g, hg, h0, k⟩ := near_centre h
  generalize analyticOrderNatAt Λ (c : ℂ) = m at k ⊢
  have r : Tendsto (fun z : ℂ => 2 * (c : ℂ) - z) (𝓝 c) (𝓝 c) :=
    (by fun_prop : Continuous fun z : ℂ => 2 * (c : ℂ) - z).tendsto' c c (by ring)
  have z0 : ∀ᶠ z in 𝓝[≠] (c : ℂ), (-1 : ℂ) ^ m * g (2 * c - z) - w * g z = 0 := by
    filter_upwards [nhdsWithin_le_nhds k, nhdsWithin_le_nhds (r.eventually k), self_mem_nhdsWithin] with z k1 k2 k3
    have hz : (z - c) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 k3)
    have e := h.eqn z
    rw [k1, k2, show (2 * (c : ℂ) - z - c) = -(z - c) by ring, neg_pow] at e
    apply mul_left_cancel₀ hz
    linear_combination e
  have cont : ContinuousAt (fun z : ℂ => (-1 : ℂ) ^ m * g (2 * c - z) - w * g z) c := by
    have g2 : ContinuousAt (fun z : ℂ => g (2 * c - z)) c := hg.continuousAt.comp_of_eq (by fun_prop) (by ring)
    exact (continuousAt_const.mul g2).sub (continuousAt_const.mul hg.continuousAt)
  have l : (-1 : ℂ) ^ m * g (2 * c - c) - w * g c = 0 :=
    tendsto_nhds_unique (cont.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (z0.mono fun z hz => hz.symm))
  rw [show 2 * (c : ℂ) - c = c by ring] at l
  exact (mul_right_cancel₀ h0 (sub_eq_zero.1 l)).symm

/-- **With the sign `−1` there is a body at the centre.** -/
theorem minus_has_body (h : Mirrored Λ c (-1)) : Λ c = 0 := by
  by_contra k
  have e := sign_is_parity h
  rw [analyticOrderNatAt, (h.entire.analyticAt (c : ℂ)).analyticOrderAt_eq_zero.2 k] at e
  norm_num at e

/-- **The mirror with `J² = −1` is there exactly when the sign is `1`.** -/
theorem mirror_iff_sign (h : Mirrored Λ c w) :
    (∃ J : HM Λ →ₛₗ[starRingEnd ℂ] HM Λ, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (turn (height Λ) t a) = turn (height Λ) t (J a)) ∧ ∀ a, J (J a) = -a) ↔ w = 1 := by
  rw [quaternion_iff_even h]
  have e := sign_is_parity h
  constructor
  · intro k; rw [e]; exact k.neg_one_pow
  · intro k
    by_contra o
    rw [k, (Nat.not_even_iff_odd.1 o).neg_one_pow] at e
    norm_num at e

/-- **With no body at the centre, a body at rest there stays.** -/
theorem centre_rest (h : Mirrored Λ c w) (h0 : Λ c ≠ 0) : IsGeodesic (beam (zeroField Λ)) (still (c : ℂ)) := by
  refine (still_iff h.entire h0).2 ?_
  have cc : 2 * (c : ℂ) - c = c := by ring
  have e : w = 1 := by
    have k := h.eqn c
    rw [cc] at k
    exact mul_right_cancel₀ h0 (by rw [one_mul]; exact k.symm)
  have d := deriv_mirror h c
  rw [cc, e, one_mul] at d
  have k : (2 : ℂ) * deriv Λ c = 0 := by linear_combination d
  exact (mul_eq_zero.1 k).resolve_left two_ne_zero

end RH.NightSpace.CentreBody

#print axioms RH.NightSpace.CentreBody.pull_odd
#print axioms RH.NightSpace.CentreBody.centre_body
#print axioms RH.NightSpace.CentreBody.sign_is_parity
#print axioms RH.NightSpace.CentreBody.minus_has_body
#print axioms RH.NightSpace.CentreBody.mirror_iff_sign
#print axioms RH.NightSpace.CentreBody.centre_rest
