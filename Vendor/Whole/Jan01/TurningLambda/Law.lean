import Vendor.Whole.Jan01.TurningLambda.Horizons

/-!
# The first law with spin and `Λ`

**In plain words.** A horizon of a turning hole with a cosmological constant is given by three numbers: where it is (`r`), how the hole turns (`a`) and how fast empty space expands (`k = Λ/3 = H²`). When they change, the energy changes by heat, by turning, and by the energy of the vacuum pushed out:

`dE = T dS + Ω dJ − V dρ`.

* `energy = M/(1 + ka²)²`, `momentum = aM/(1 + ka²)²`, `quarterArea`, `density = 3k/8π`.
* `warmth = Q′/(4π(r² + a²))` (`RH.TurningLambda.surface_gravity`, over `2π`), `turnRate = a(1 − kr²)/(r² + a²)`, `volume = (4π/3)(r(r² + a²)/(1 + ka²) + aJ)`.
* **`first_law`**: the law, at every horizon at once: the inner one, the hole's and the edge of the universe; only the sign of `T` differs. **`smarr`**: `E = 2TS + 2ΩJ + 2Vρ`.
* **`entropy_forced`**: turned round: on any connected set of horizons with `T ≠ 0`, the law holds for a function `S` exactly when `S` is a quarter of the area and one number.
* `law_at_rest`: with `a = 0` all of it is join 808 (`RH.OneConstant.mass`, `slope`, `quarter`, `vol`, `rho`).
* **`cold_sum`**: for three horizons and the fourth zero, `1/T₁ + 1/T₂ + 1/T₃ + 1/T₄ = 0`. It is `sum_entropies` seen through the first law.

**What it teaches.** The energy in the law is not `M` and the rate of turning is not the one on the chart. The rate is measured against the frame that does not turn far away, `a/(r² + a²) − ka²·(…)`: it is `a(1 − kr²)/(r² + a²)`, and at a place with `kr² = 1` nothing is left of it.
The volume has a part `aJ` that is there only because of the spin.

**Triviality check.** `first_law` is one derivative. The energy, the momentum and the rate are the known ones (Gibbons, Perry and Pope 2005) and the volume is that of Cvetič, Gibbons, Kubizňák and Pope (2011), both written for `Λ < 0`; here they are put in, and the theorem is that they fit together for either sign. That `E` and `J`
are the charges of the metric, as a limit at infinity, is not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurningLambda

open Real Filter
open scoped Topology

/-- A horizon: its radius, the spin and `k = Λ/3`. -/
abbrev Label := ℝ × ℝ × ℝ

def energy (x : Label) : ℝ := massOf x.2.1 x.2.2 x.1 / (1 + x.2.2 * x.2.1 ^ 2) ^ 2
def momentum (x : Label) : ℝ := x.2.1 * energy x
def entropy (x : Label) : ℝ := quarterArea x.2.1 x.2.2 x.1
def density (x : Label) : ℝ := 3 * x.2.2 / (8 * π)
def warmth (x : Label) : ℝ := deriv (QL (massOf x.2.1 x.2.2 x.1) x.2.1 x.2.2) x.1 / (4 * π * (x.1 ^ 2 + x.2.1 ^ 2))
def turnRate (x : Label) : ℝ := x.2.1 * (1 - x.2.2 * x.1 ^ 2) / (x.1 ^ 2 + x.2.1 ^ 2)
def volume (x : Label) : ℝ := 4 * π / 3 * (x.1 * (x.1 ^ 2 + x.2.1 ^ 2) / (1 + x.2.2 * x.2.1 ^ 2) + x.2.1 * momentum x)

/-- The labels that are horizons outside the centre, with a sphere that closes. -/
def labels : Set Label := {x | 0 < x.1 ∧ 0 < 1 + x.2.2 * x.2.1 ^ 2}

variable {x : Label}

theorem momentum_eq (x : Label) : momentum x = spinJ (massOf x.2.1 x.2.2 x.1) x.2.1 x.2.2 := by unfold momentum energy spinJ; ring

theorem on_horizon (h : 0 < x.1) : QL (massOf x.2.1 x.2.2 x.1) x.2.1 x.2.2 x.1 = 0 := by rw [QL_eq h.ne', sub_self, mul_zero]

theorem warmth_eq (h : 0 < x.1) : warmth x = (x.1 ^ 2 - 3 * x.2.2 * x.1 ^ 4 - x.2.2 * x.2.1 ^ 2 * x.1 ^ 2 - x.2.1 ^ 2) / (4 * π * x.1 * (x.1 ^ 2 + x.2.1 ^ 2)) := by
  have := pi_pos
  rw [warmth, deriv_QL, massOf]; field_simp; ring

/-- **The law along any change of the three numbers.** -/
theorem law_along {r a k : ℝ → ℝ} {r' a' k' t : ℝ} (hr : HasDerivAt r r' t) (ha : HasDerivAt a a' t) (hk : HasDerivAt k k' t) (h1 : 0 < r t) (h2 : 0 < 1 + k t * a t ^ 2) :
    ∃ S' J' : ℝ, HasDerivAt (fun s => entropy (r s, a s, k s)) S' t ∧ HasDerivAt (fun s => momentum (r s, a s, k s)) J' t ∧ HasDerivAt (fun s => density (r s, a s, k s)) (3 * k' / (8 * π)) t ∧
      HasDerivAt (fun s => energy (r s, a s, k s)) (warmth (r t, a t, k t) * S' + turnRate (r t, a t, k t) * J' - volume (r t, a t, k t) * (3 * k' / (8 * π))) t := by
  have hp := pi_pos
  have dr2 := hr.fun_pow 2
  have da2 := ha.fun_pow 2
  have dX := dr2.fun_add da2
  have dXi := (hk.fun_mul da2).const_add 1
  have dm := ((dX.fun_mul ((hk.fun_mul dr2).const_sub 1)).fun_div (hr.const_mul 2) (by positivity))
  have dE := dm.fun_div (dXi.fun_pow 2) (by positivity)
  have dS := (dX.const_mul π).fun_div dXi h2.ne'
  have dJ := ha.fun_mul dE
  have dρ := (hk.const_mul 3).div_const (8 * π)
  refine ⟨_, _, dS, dJ, dρ, dE.congr_deriv ?_⟩
  rw [warmth_eq h1]
  simp only [turnRate, volume, momentum, energy, massOf]
  obtain ⟨R, hR⟩ : ∃ R, R = r t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = a t := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = k t := ⟨_, rfl⟩
  rw [← hR] at h1
  rw [← hA, ← hK] at h2
  simp only [← hR, ← hA, ← hK]
  have hX : R ^ 2 + A ^ 2 ≠ 0 := by positivity
  have hXi := h2.ne'
  have hR0 := h1.ne'
  push_cast
  simp only [pow_one]
  field_simp
  ring

theorem quot {f g : Label → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)

theorem diff_all (hx : x ∈ labels) : DifferentiableAt ℝ energy x ∧ DifferentiableAt ℝ momentum x ∧ DifferentiableAt ℝ entropy x ∧ DifferentiableAt ℝ density x := by
  have h1 : 2 * x.1 ≠ 0 := by have := hx.1; positivity
  have h2 : 1 + x.2.2 * x.2.1 ^ 2 ≠ 0 := hx.2.ne'
  have h3 : (1 + x.2.2 * x.2.1 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h2
  have e : DifferentiableAt ℝ energy x := by
    unfold energy massOf
    exact quot (f := fun x : Label => (x.1 ^ 2 + x.2.1 ^ 2) * (1 - x.2.2 * x.1 ^ 2) / (2 * x.1)) (g := fun x : Label => (1 + x.2.2 * x.2.1 ^ 2) ^ 2)
      (quot (f := fun x : Label => (x.1 ^ 2 + x.2.1 ^ 2) * (1 - x.2.2 * x.1 ^ 2)) (g := fun x : Label => 2 * x.1) (by fun_prop) (by fun_prop) h1) (by fun_prop) h3
  refine ⟨e, ?_, ?_, ?_⟩
  · exact (show DifferentiableAt ℝ (fun x : Label => x.2.1) x by fun_prop).mul e
  · unfold entropy quarterArea
    exact quot (f := fun x : Label => π * (x.1 ^ 2 + x.2.1 ^ 2)) (g := fun x : Label => 1 + x.2.2 * x.2.1 ^ 2) (by fun_prop) (by fun_prop) h2
  · unfold density; fun_prop

/-- The derivative in a direction is the derivative along a line. -/
theorem along_line {f : Label → ℝ} (hf : DifferentiableAt ℝ f x) (v : Label) : HasDerivAt (fun s : ℝ => f (x.1 + s * v.1, x.2.1 + s * v.2.1, x.2.2 + s * v.2.2)) (fderiv ℝ f x v) 0 := by
  have l : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 l

/-- **The first law of every horizon**: `dE = T dS + Ω dJ − V dρ`. -/
theorem first_law (hx : x ∈ labels) : fderiv ℝ energy x = warmth x • fderiv ℝ entropy x + turnRate x • fderiv ℝ momentum x - volume x • fderiv ℝ density x := by
  obtain ⟨dE, dJ, dS, dρ⟩ := diff_all hx
  refine ContinuousLinearMap.ext fun v => ?_
  have l : ∀ p w : ℝ, HasDerivAt (fun s : ℝ => p + s * w) w 0 := fun p w => by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add p
  obtain ⟨S', J', s1, s2, s3, s4⟩ := law_along (l x.1 v.1) (l x.2.1 v.2.1) (l x.2.2 v.2.2) (by simpa using hx.1) (by simpa using hx.2)
  have e1 := (along_line dE v).unique s4
  have e2 := (along_line dS v).unique s1
  have e3 := (along_line dJ v).unique s2
  have e4 := (along_line dρ v).unique s3
  simp only [zero_mul, add_zero, Prod.mk.eta] at e1
  show fderiv ℝ energy x v = warmth x * fderiv ℝ entropy x v + turnRate x * fderiv ℝ momentum x v - volume x * fderiv ℝ density x v
  rw [e1, e2, e3, e4]

/-- **The energy itself**: `E = 2TS + 2ΩJ + 2Vρ`. -/
theorem smarr (hx : x ∈ labels) : energy x = 2 * (warmth x * entropy x) + 2 * (turnRate x * momentum x) + 2 * (volume x * density x) := by
  have hp := pi_pos
  obtain ⟨r, a, k⟩ := x
  obtain ⟨h1, h2⟩ := hx
  have h1 : 0 < r := h1
  have h2 : 0 < 1 + k * a ^ 2 := h2
  rw [warmth_eq (x := (r, a, k)) h1]
  simp only [turnRate, volume, momentum, energy, massOf, entropy, quarterArea, density]
  have hX : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **The entropy is forced, with spin and `Λ` both there.** -/
theorem entropy_forced {U : Set Label} (hU : IsOpen U) (cU : IsPreconnected U) (sub : U ⊆ labels) (hot : ∀ x ∈ U, warmth x ≠ 0) (S : Label → ℝ) :
    (∀ x ∈ U, DifferentiableAt ℝ S x ∧ fderiv ℝ energy x = warmth x • fderiv ℝ S x + turnRate x • fderiv ℝ momentum x - volume x • fderiv ℝ density x) ↔ ∃ C : ℝ, ∀ x ∈ U, S x = entropy x + C := by
  constructor
  · intro h
    have hd : ∀ x ∈ U, HasFDerivAt (fun y => S y - entropy y) (0 : Label →L[ℝ] ℝ) x := fun x hx => by
      obtain ⟨dS, e⟩ := h x hx
      have e' := first_law (sub hx)
      have : fderiv ℝ S x = fderiv ℝ entropy x := by
        rw [e'] at e
        have : warmth x • fderiv ℝ entropy x = warmth x • fderiv ℝ S x := by
          exact add_right_cancel (sub_left_injective e)
        exact (smul_right_injective _ (hot x hx) this).symm
      have h0 := dS.hasFDerivAt.sub (diff_all (sub hx)).2.2.1.hasFDerivAt
      rwa [this, sub_self] at h0
    obtain ⟨C, hC⟩ := hU.exists_is_const_of_fderiv_eq_zero cU (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) fun x hx => (hd x hx).fderiv
    exact ⟨C, fun x hx => by have := hC x hx; linarith⟩
  · rintro ⟨C, hC⟩ x hx
    have e : S =ᶠ[𝓝 x] fun y => entropy y + C := by filter_upwards [hU.mem_nhds hx] with y hy using hC y hy
    have d := ((diff_all (sub hx)).2.2.1.hasFDerivAt.add_const C).congr_of_eventuallyEq e
    exact ⟨d.differentiableAt, by rw [d.fderiv]; exact first_law (sub hx)⟩

/-- **Without spin all of it is the law of join 808.** -/
theorem law_at_rest {r H : ℝ} (hr : 0 < r) : energy (r, 0, H ^ 2) = RH.OneConstant.mass (r, H) ∧ warmth (r, 0, H ^ 2) = RH.OneConstant.slope (r, H) ∧ entropy (r, 0, H ^ 2) = RH.OneConstant.quarter (r, H) ∧
    volume (r, 0, H ^ 2) = RH.OneConstant.vol (r, H) ∧ density (r, 0, H ^ 2) = RH.OneConstant.rho (r, H) := by
  have hp := pi_pos
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · simp only [energy, massOf, RH.OneConstant.mass]; field_simp; ring
  · rw [warmth_eq (x := (r, 0, H ^ 2)) hr, RH.OneConstant.slope_eq (x := (r, H)) hr]; simp only; field_simp; ring
  · simp only [entropy, quarterArea, RH.OneConstant.quarter]; ring
  · simp only [volume, momentum, RH.OneConstant.vol]; ring

/-- **The coldnesses of the four horizons add up to zero.** -/
theorem cold_sum {M a k r₁ r₂ r₃ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (e1 : QL M a k r₁ = 0) (e2 : QL M a k r₂ = 0) (e3 : QL M a k r₃ = 0) (hk : 0 < k) :
    4 * π * (r₁ ^ 2 + a ^ 2) / deriv (QL M a k) r₁ + 4 * π * (r₂ ^ 2 + a ^ 2) / deriv (QL M a k) r₂ + 4 * π * (r₃ ^ 2 + a ^ 2) / deriv (QL M a k) r₃ +
      4 * π * ((-(r₁ + r₂ + r₃)) ^ 2 + a ^ 2) / deriv (QL M a k) (-(r₁ + r₂ + r₃)) = 0 := by
  obtain ⟨g, m, -⟩ := three_radii h12 h23 e1 e2 e3
  have h2 := h1.trans h12
  have h3 := h2.trans h23
  have d : ∀ r, deriv (QL M a k) r = -(4 * k * r ^ 3) + 2 * (k * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) * r - k * ((r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃)) := fun r => by
    rw [deriv_QL, g, ← m]; ring
  have d1 : deriv (QL M a k) r₁ = -(k * ((r₂ - r₁) * (r₃ - r₁) * (2 * r₁ + r₂ + r₃))) := by rw [d]; ring
  have d2 : deriv (QL M a k) r₂ = k * ((r₂ - r₁) * (r₃ - r₂) * (r₁ + 2 * r₂ + r₃)) := by rw [d]; ring
  have d3 : deriv (QL M a k) r₃ = -(k * ((r₃ - r₁) * (r₃ - r₂) * (r₁ + r₂ + 2 * r₃))) := by rw [d]; ring
  have d4 : deriv (QL M a k) (-(r₁ + r₂ + r₃)) = k * ((2 * r₁ + r₂ + r₃) * (r₁ + 2 * r₂ + r₃) * (r₁ + r₂ + 2 * r₃)) := by rw [d]; ring
  have n1 := (sub_pos.2 h12).ne'
  have n2 := (sub_pos.2 h23).ne'
  have n3 := (sub_pos.2 (h12.trans h23)).ne'
  have n4 : 2 * r₁ + r₂ + r₃ ≠ 0 := by positivity
  have n5 : r₁ + 2 * r₂ + r₃ ≠ 0 := by positivity
  have n6 : r₁ + r₂ + 2 * r₃ ≠ 0 := by positivity
  rw [d1, d2, d3, d4]
  have k0 := hk.ne'
  field_simp
  ring

end RH.TurningLambda
