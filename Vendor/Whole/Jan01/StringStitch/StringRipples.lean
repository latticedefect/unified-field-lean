import Vendor.Whole.Dec30.FreeString.Light
import Vendor.Whole.Dec31.ExactRipple.Forced
import Vendor.Whole.Dec31.ExactRipple.Short
import Vendor.Whole.Jan01.ShrinkingPair.Energy

/-!
# The string's own waves are ripples that fade as light does, and one virial law for ripples and for stars

Tom, 2027-01-01: "stitch FreeString, BetterGauge and ExactRipple next".

**What the tree had**, used by name. The closed string of `N` tables, with the restoring force `act (ν²)`, `ν = 2 sin(πk/N)` (`RH.GravityLaw.FreeString`, 30 December). `RH.ExactRipple.forced_le` (31 December): ripples with any symmetric coupling `K`, in the time of the Gowdy universe, have an energy that falls as that of light, up to their height; it says
"the coupling of neighbours on any number of points" and has no such `K` in it. The shortest ripple `shortC`, each point against its neighbours. The Lagrange–Jacobi identity for stars (`RH.ShrinkingPair.virial`, 1 January).

* `force κ`: the string's restoring force, times `κ`. `force_symm`: it is symmetric.
* **`string_fades_as_light`**: so the waves of the string of `N` tables, in the time of the Gowdy universe, have the energy of light up to `3 e^t δ v`, `δ` their height and `v` their speed. Neither the number of tables nor the strength `κ` is in the bound.
* **`shortest_is_top`**: the shortest ripple is a wave of the string, with `ν² = 2 − 2 cos φ` between `3` and `4`; `nu_sq_le`: no wave of the string has more than `4`.
* **`ripple_virial`**: the second derivative of `‖p‖²` is `4K − 4V`, `K` the motion and `V` the bonds. **`one_virial`**: for stars it is `4K − 2U`. Both are `4K − 2nV`, where `V` is of degree `n`: `n = 2` for bonds, and `n = −1` with `V = −U` for gravity.

**What it teaches.** That ripples fade as light rests on equal motion and bonds in the mean, and this is the virial law, for a spring where the stars have Newton's pull.

**Triviality check.** `string_fades_as_light` is `forced_le` at the string's `K`; the virial law is the product rule.

**What it is not.** The quantum states of the string: `FreeString` is at one time of the universe, with no factor `e^(−2t)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StringStitch

open Set RH.GravityLaw.FreeString RH.ExactRipple
open RH.GravityLaw.EinsteinLimit (shortC shortφ shortφ_cos shortC_next)
open scoped InnerProductSpace

attribute [-instance] Classical.decEq Classical.propDecidable

variable {N : ℕ}

abbrev Str (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The restoring force of the string of `N` tables, of strength `κ`. -/
def force (N : ℕ) (κ : ℝ) : Str N →L[ℝ] Str N := LinearMap.toContinuousLinearMap
  { toFun := fun c => WithLp.toLp 2 (κ • act (fun ν => ν ^ 2) c.ofLp)
    map_add' := fun c c' => by rw [WithLp.ofLp_add, act_add, smul_add]; rfl
    map_smul' := fun a c => by rw [WithLp.ofLp_smul, act_smul, smul_comm]; rfl }

theorem force_apply (κ : ℝ) (c : Str N) (i : Fin N) : force N κ c i = κ * act (fun ν => ν ^ 2) c.ofLp i := rfl

theorem inner_force (κ : ℝ) (c c' : Str N) : ⟪c, force N κ c'⟫_ℝ = κ * quad (fun ν => ν ^ 2) c.ofLp c'.ofLp := by
  rw [PiLp.inner_apply, quad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [force_apply, RCLike.inner_apply, conj_trivial]; ring

/-- **The force is symmetric.** -/
theorem force_symm (κ : ℝ) (c c' : Str N) : ⟪force N κ c, c'⟫_ℝ = ⟪c, force N κ c'⟫_ℝ := by
  rw [real_inner_comm, inner_force, inner_force, quad_symm]

/-- **The waves of the string in an expanding universe fade as light does**, whatever the number of tables and the strength. -/
theorem string_fades_as_light (κ : ℝ) {p p₁ : ℝ → Str N} (h : ∀ t, HasDerivAt p (p₁ t) t) (h₁ : ∀ t, HasDerivAt p₁ (-(Real.exp (-2 * t) • force N κ (p t))) t)
    {s t δ v : ℝ} (hst : s ≤ t) (hδ : ∀ u ∈ Icc s t, ‖p u‖ ≤ δ) (hv : ∀ u ∈ Icc s t, ‖p₁ u‖ ≤ v) :
    |Real.exp t * (‖p₁ t‖ ^ 2 + Real.exp (-2 * t) * (κ * quad (fun ν => ν ^ 2) (p t).ofLp (p t).ofLp)) -
      Real.exp s * (‖p₁ s‖ ^ 2 + Real.exp (-2 * s) * (κ * quad (fun ν => ν ^ 2) (p s).ofLp (p s).ofLp))| ≤ 3 * (Real.exp t * (δ * v)) := by
  have := forced_le (force_symm κ) h h₁ hst hδ hv
  simpa only [rE, inner_force] using this

/-! ## The shortest ripple -/

/-- No wave of the string has `ν²` above `4`. -/
theorem nu_sq_le (N k : ℕ) : nu N k ^ 2 ≤ 4 := by
  rw [nu, mul_pow]; nlinarith [Real.sin_sq_le_one (Real.pi * k / N)]

/-- The string's force on a point is twice it less its two neighbours. -/
theorem act_sq [NeZero N] (c : Fin N → ℝ) (i : Fin N) : act (fun ν => ν ^ 2) c i = 2 * c i - c (finRotate N i) - c ((finRotate N).symm i) := by
  have h : ∑ j : Fin N, (if i = finRotate N j then (1 : ℝ) else 0) * c j = c ((finRotate N).symm i) := by
    rw [Finset.sum_eq_single ((finRotate N).symm i)]
    · simp
    · intro j _ hj; rw [if_neg, zero_mul]; intro h; exact hj (by rw [h, Equiv.symm_apply_apply])
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [act, circ_sq_entry, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h]
  simp

/-- **The shortest ripple is a wave of the string, at the top of its frequencies.** -/
theorem shortest_is_top {n : ℕ} (hn : 1 ≤ n) :
    act (fun ν => ν ^ 2) (shortC n) = (2 - 2 * Real.cos (shortφ n)) • shortC n ∧ 3 ≤ 2 - 2 * Real.cos (shortφ n) ∧ 2 - 2 * Real.cos (shortφ n) ≤ 4 := by
  refine ⟨funext fun i => ?_, by linarith [shortφ_cos hn], by linarith [Real.neg_one_le_cos (shortφ n)]⟩
  rw [act_sq, Pi.smul_apply, smul_eq_mul]
  linarith [shortC_next n i]

/-! ## The virial law -/

/-- **The virial law of ripples**: the second derivative of `‖p‖²` is four times the motion less four times the bonds. -/
theorem ripple_virial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : H →L[ℝ] H} {p p₁ : ℝ → H} {t : ℝ} (h : HasDerivAt p (p₁ t) t)
    (h₁ : HasDerivAt p₁ (-(Real.exp (-2 * t) • K (p t))) t) :
    HasDerivAt (fun t => ‖p t‖ ^ 2) (2 * ⟪p t, p₁ t⟫_ℝ) t ∧
      HasDerivAt (fun t => 2 * ⟪p t, p₁ t⟫_ℝ) (4 * (‖p₁ t‖ ^ 2 / 2) - 2 * 2 * (Real.exp (-2 * t) * ⟪p t, K (p t)⟫_ℝ / 2)) t := by
  refine ⟨h.norm_sq, ((h.inner ℝ h₁).const_mul 2).congr_deriv ?_⟩
  rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- **One virial law**, `4K − 2nV` with `V` of degree `n`: for the string's waves `n = 2`, and for stars under Newton's pull `n = −1`, `V = −U`. -/
theorem one_virial :
    (∀ (N : ℕ) (κ : ℝ) (p p₁ : ℝ → Str N) (t : ℝ), HasDerivAt p (p₁ t) t → HasDerivAt p₁ (-(Real.exp (-2 * t) • force N κ (p t))) t →
      HasDerivAt (fun t => 2 * ⟪p t, p₁ t⟫_ℝ) (4 * (‖p₁ t‖ ^ 2 / 2) - 2 * 2 * (Real.exp (-2 * t) * ⟪p t, force N κ (p t)⟫_ℝ / 2)) t) ∧
    (∀ (N : ℕ) (m : Fin N → ℝ) (T : ℝ) (x₀ v₀ : Fin N → RH.ColeyProblems.E3) (q v : ℝ → Fin N → RH.ColeyProblems.E3), RH.ColeyProblems.IsNBodySolution m T x₀ v₀ q v → ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun t => ∑ i, m i * (2 * ⟪q t i, v t i⟫_ℝ)) (4 * RH.ShrinkingPair.kin m (v t) - 2 * (-1) * (-RH.ShrinkingPair.pull m (q t))) (Ici 0) t) :=
  ⟨fun _ _ _ _ _ h h₁ => (ripple_virial h h₁).2, fun _ _ _ _ _ _ _ h _ ht => (RH.ShrinkingPair.virial h ht).2.congr_deriv (by ring)⟩

end RH.StringStitch
