import Vendor.FLT.Definitions.Def_AutomorphicForm_EisensteinScattering

/-!
# The boundary term of Poisson summation is Mathlib's `ζ(1)`; the scattering at `½` is `−1`

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, paper XIX ("Nonlinear Poisson summation
and transfer on automorphic forms"), §2, Lemma 2.1 and Proposition 2.2.

There, on `GL₁` over `ℚ` with the standard character taken twice, the test `f_c` sums over `ℚ^×` to
`S(c) = 4 Σ d(n) K₀(2πcn)`. The rational boundary point `0` carries the evaluation `e₀(f_c) = A + log c`, with
`A = γ − log 4π`, although `f_c → 0` at the adelic origin. The constant comes from the completed zeta
`Λ(s) = Γ_ℝ(s) ζ(s)`, which at `s = 1` begins `1/(s − 1) + A/2`.

**What is proved here** (no hypothesis):
* **`boundary_value_is_zeta_one`**: `A = 2 Λ(1) = 2 ζ(1)` in Mathlib's conventions. The value Mathlib ascribes to `Λ` and
  `ζ` at their pole is exactly half of XIX's boundary evaluation at `c = 1`.
* **`lambda_constant_term`**: `Λ(s) − 1/(s − 1) → A/2` as `s → 1`: the constant term of `Λ` at its pole, which is the
  meaningful statement behind the assigned value. In fact `Λ(s) − 1/(s − 1) = Λ₀(s) − 1/s` for every `s`
  (`lambda_sub_pole`).
* **`scattering_limit_half`**: the Eisenstein scattering `φ(s) = Λ(2s − 1)/Λ(2s)` of the tree
  (`eisensteinScattering`, `Vendor/FLT/Definitions/Def_AutomorphicForm_EisensteinScattering.lean`) tends to **`−1`** as
  `s → ½`. The tree's `eisensteinScattering_one_half : eisensteinScattering (1/2) = 1` is the quotient of the two values
  Mathlib assigns at the poles `0` and `1` (equal by the functional equation), not the value of the meromorphic
  function. **`assigned_ne_limit`** records both, next to each other.

**Already in the tree.** The limit `−1` is `RH.Paths.Scattering.tendsto_phi_half_vendored` (`Vendor/Nov01/Scattering.lean`, line 156), for the same quotient written `phi`. What is new here is that the FLT definition is that function, next to the value assigned at the pole, and the boundary term `A`.

**What it teaches.** A value at a pole is a boundary evaluation, not a limit: this is XIX's point in its smallest case.
Mathlib's choice `ζ(1) = (γ − log 4π)/2` is not arbitrary. It is the boundary term of the two-copy Poisson formula at
`c = 1`. The scattering at the centre is `−1`, as the classical `E(z, ½) ≡ 0` needs. The tree's assigned `1` is not
that value.

**What is not proved here.** Koshliakov's formula itself (it needs `K₀` and its Mellin transform, not in Mathlib). The
second-difference argument that fixes `e₀` is `BoundaryUnique.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BoundaryPoisson

open Filter Topology Complex
open scoped Real

/-- XIX's constant `A = γ − log 4π`. -/
def bA : ℂ := (Real.eulerMascheroniConstant : ℂ) - Complex.log (4 * π)

/-- **The boundary value at `c = 1` is twice Mathlib's value of `Λ` and of `ζ` at the pole.** -/
theorem boundary_value_is_zeta_one : bA = 2 * completedRiemannZeta 1 ∧ bA = 2 * riemannZeta 1 := by
  refine ⟨?_, ?_⟩
  · rw [completedRiemannZeta_one, bA]; ring
  · rw [riemannZeta_one, bA]; ring

/-- `Λ(s) − 1/(s − 1) = Λ₀(s) − 1/s`, for every `s` (Lean's division). -/
theorem lambda_sub_pole (s : ℂ) : completedRiemannZeta s - 1 / (s - 1) = completedRiemannZeta₀ s - 1 / s := by
  rw [completedRiemannZeta_eq]
  have h : (1 : ℂ) / (1 - s) = -(1 / (s - 1)) := by
    rw [show (1 : ℂ) - s = -(s - 1) by ring, one_div, one_div, inv_neg]
  rw [h]; ring

/-- **The constant term of `Λ` at `1` is `A/2`.** -/
theorem lambda_constant_term :
    Tendsto (fun s => completedRiemannZeta s - 1 / (s - 1)) (𝓝 1) (𝓝 (bA / 2)) := by
  simp_rw [lambda_sub_pole]
  have h1 : Tendsto completedRiemannZeta₀ (𝓝 1) (𝓝 (completedRiemannZeta₀ 1)) :=
    (differentiable_completedZeta₀ 1).continuousAt.tendsto
  have h2 : Tendsto (fun s : ℂ => 1 / s) (𝓝 1) (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div tendsto_id one_ne_zero
  have := h1.sub h2
  rw [completedRiemannZeta₀_one] at this
  convert this using 2
  rw [bA]; ring

/-- `f(w) = (w − 1) Λ(w)`, which tends to `1` at `w = 1`. -/
def resid (w : ℂ) : ℂ := (w - 1) * completedRiemannZeta w

theorem lambda_eq_resid {w : ℂ} (hw : w ≠ 1) : completedRiemannZeta w = resid w / (w - 1) := by
  rw [resid, mul_div_cancel_left₀ _ (sub_ne_zero.2 hw)]

/-- Away from `½`, `φ(s) = −f(2 − 2s)/f(2s)`. -/
theorem scattering_eq {s : ℂ} (hs : s ≠ 1 / 2) : eisensteinScattering s = -(resid (2 - 2 * s) / resid (2 * s)) := by
  have h2 : 2 * s ≠ 1 := fun h => hs (by linear_combination h / 2)
  have h3 : 2 - 2 * s ≠ 1 := fun h => hs (by linear_combination -h / 2)
  have hfe : completedRiemannZeta (2 * s - 1) = completedRiemannZeta (2 - 2 * s) := by
    rw [← completedRiemannZeta_one_sub]; ring_nf
  rw [eisensteinScattering_def, hfe, lambda_eq_resid h3, lambda_eq_resid h2]
  have e1 : (2 - 2 * s - 1) = -(2 * s - 1) := by ring
  rw [e1, div_neg, neg_div, div_div_div_cancel_right₀ (sub_ne_zero.2 h2)]

theorem tendsto_two_mul : Tendsto (fun s : ℂ => 2 * s) (𝓝[≠] (1 / 2)) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℂ => 2 * s) (𝓝 (1 / 2)) (𝓝 (2 * (1 / 2))) := tendsto_id.const_mul 2
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    intro h; rw [Set.mem_singleton_iff] at h; exact hs (by rw [Set.mem_singleton_iff]; linear_combination h / 2)

theorem tendsto_two_sub : Tendsto (fun s : ℂ => 2 - 2 * s) (𝓝[≠] (1 / 2)) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℂ => 2 - 2 * s) (𝓝 (1 / 2)) (𝓝 (2 - 2 * (1 / 2))) :=
      tendsto_const_nhds.sub (tendsto_id.const_mul 2)
    rw [show (2 : ℂ) - 2 * (1 / 2) = 1 by norm_num] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    intro h; rw [Set.mem_singleton_iff] at h; exact hs (by rw [Set.mem_singleton_iff]; linear_combination -h / 2)

/-- **The Eisenstein scattering tends to `−1` at the centre.** -/
theorem scattering_limit_half : Tendsto eisensteinScattering (𝓝[≠] (1 / 2)) (𝓝 (-1)) := by
  have hr : Tendsto resid (𝓝[≠] 1) (𝓝 1) := completedRiemannZeta_residue_one
  have h := ((hr.comp tendsto_two_sub).div (hr.comp tendsto_two_mul) one_ne_zero).neg
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (scattering_eq hs).symm

/-- **The assigned value and the limit, side by side**: Mathlib's pointwise `φ(½) = 1` (the tree's
`eisensteinScattering_one_half`), while `φ(s) → −1` as `s → ½`. -/
theorem assigned_ne_limit : eisensteinScattering (1 / 2) = 1 ∧
    Tendsto eisensteinScattering (𝓝[≠] (1 / 2)) (𝓝 (-1)) ∧ (1 : ℂ) ≠ -1 :=
  ⟨eisensteinScattering_one_half, scattering_limit_half, by norm_num⟩

end RH.BoundaryPoisson

#print axioms RH.BoundaryPoisson.boundary_value_is_zeta_one
#print axioms RH.BoundaryPoisson.lambda_constant_term
#print axioms RH.BoundaryPoisson.scattering_limit_half
#print axioms RH.BoundaryPoisson.assigned_ne_limit
