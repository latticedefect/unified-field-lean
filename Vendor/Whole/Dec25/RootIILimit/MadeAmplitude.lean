import Vendor.Whole.Dec25.RootIILimit.FlipHeat
import Vendor.Whole.Dec25.PositiveGeometry.Wavefunction

/-!
# The amplitude of a made state: between two one-site wavefunctions, with its heat added to the site

Tom, 2026-12-25: "keep going on the amplitude link to the made states". Written by hand, no agents.

`RH.PositiveGeometry.Diagram.psi` (`PositiveGeometry/Wavefunction.lean`) is the wavefunction of a tree diagram: `1/x` for one
site of energy `x`, and by recursion one over the total energy times the sum over the cut edges, the energy of the cut edge
added to the two sites it joined. Here it is tied to the lattice in two places.

**1. One mode in imaginary time.** `psi` is a time integral over the past with the weight `e^{xη}` at each site.
* `integral_site`: `∫_{η ≤ 0} e^{xη} dη = psi (site x)`.
* `response y a η = (e^{aη} − e^{yη})/(y² − a²)`. `response_zero`, **`response_equation`**: it vanishes at the time `0` and
  solves `r'' = y² r − e^{aη}`: the equation of a mode of frequency `y` in imaginary time (`u'' = −y² u` with the time turned
  by `i`), driven by the insertion `e^{aη}`.
* `psi_two_site`: `psi (graft y (site x₁) (site x₂)) = 1/((x₁ + x₂)(x₁ + y)(x₂ + y))`. **`integral_two_site`**:
  `∫_{η ≤ 0} e^{bη} · response y a η dη = psi (graft y (site b) (site a))`. So the two-site wavefunction is one insertion
  read against the mode's response to the other: the edge of the diagram is a mode, and its energy is the mode's frequency.
* `response_fill`: `e^{bη} · response y a η = (e^{(b+a)η} − e^{(b+y)η})/(y² − a²)`: integrating out a leaf of energy `a` hung by
  an edge `y` leaves its parent with the energy `b + a`, less the same with `b + y`. That is the tree's `leaf_formula`.

**2. A made state of the lattice.** For a state `q` of the form domain of norm `1`, at the coupling `ε`, with the weights
`P_k = |⟨e_k, q⟩|²` on the levels and the heats `h_k = λ_k − λ₀` (`eigB`, `hasSum_norm_sq`, `heat_hasSum`, `FlipHeat.lean`):
`madeAmp X = ∑_k P_k/(h_k + X)`, the sum over the levels of the one-site wavefunctions `psi (site (X + h_k))`. It is
`⟨q, (H − λ₀ + X)⁻¹ q⟩` written on the levels, and (not proved here) the integral over the past of `e^{Xη}` times the
return amplitude of `q` in imaginary time.
* `madeAmp_le`: `madeAmp X ≤ psi (site X)`.
* **`psi_le_madeAmp`**: `psi (site (X + heat)) ≤ madeAmp X`, with `heat = enN` the energy of `q` above the lowest one.
  Jensen's inequality for `h ↦ 1/(h + X)`.
* `madeAmp_of_no_heat`: a state with no heat has `madeAmp X = psi (site X)`.
* **`heat_ge_defect`**: `X² (psi (site X) − madeAmp X) ≤ heat` at every `X > 0`.

So the amplitude of a made state lies between the one-site wavefunction at the energy `X` and the one at `X + heat`: the
heat is what is added to the site, as the recursion of `psi` adds the energy of a cut edge to the sites it joined.

**3. Two injected energies: each level is an edge.**
* `pair_level`: `(1/(x₁ + x₂)) (1/(x₁ + h) + 1/(x₂ + h)) = 2h · psi (graft h (site x₁) (site x₂)) + psi (site (x₁ + h)) · psi (site (x₂ + h))`.
* **`madeAmp_pair`**: `(madeAmp X₁ + madeAmp X₂)/(X₁ + X₂)` is the sum over the levels of `P_k` times `2 h_k` times the
  two-site wavefunction whose edge has the energy `h_k`, the heat of the level, plus the product of the two one-site
  wavefunctions with `h_k` added. One over the total energy `X₁ + X₂` stands in front, as in the recursion of `psi`.
  In words, not proved: the left side is the amplitude of two insertions ordered in imaginary time, with the weights
  `e^{X₁η₁}`, `e^{X₂η₂}`, for the state the first insertion makes.

**How thin each is.** Part 1 is two integrals of exponentials (`integral_exp_mul_Iic`) and a derivative; `integral_two_site`
is then algebra. Part 3 is an identity of fractions summed over the levels. Part 2 is Jensen's inequality and `1/(h + X) ≤ 1/X` summed over the levels; it holds for any weights and
heats with these sums (`amp_le`, `amp_ge`, `defect_le` are stated that way), so nothing in it is special to the table. The
content is the placement: the same `psi` that the amplitude work proves things about bounds the lattice's made states, with
the lattice's heat in the place of an edge's energy.

**What is not here.** `madeAmp` is defined as the sum over the levels; that it is a time integral of `⟨q, e^{η(H−λ₀)} q⟩` is
not proved (the tree has no heat semigroup of the lattice as an operator). Nothing joins a diagram with two or more edges to
the lattice: for that the insertions of the lattice would have to be expanded to first order in a field, which is not done.
The mode of Part 1 has a fixed frequency; the lattice's modes have the frequency `ω e^{−t}`. The time is imaginary
throughout Part 1: for real time the integrals need a damping that is not put in. No input of Root II is discharged.

Used by name: `Diagram`, `psi`, `psi_site`, `psi_graft`, `cutSum`, `cuts`, `shift`, `energy` (`PositiveGeometry/Wavefunction.lean`);
`eigB`, `hasSum_norm_sq`, `heat_hasSum` (`FlipHeat.lean`); `enN` (`TimesEnergy.lean`); `lamN`, `lamN_mono`
(`ManyPoints/Coupled.lean`, `ManyPoints/Lattice.lean`). Cited: `leaf_formula`, `residue_eq_amp`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set RH.GravityLaw.ManyPoints RH.PositiveGeometry RH.PositiveGeometry.Diagram

open scoped InnerProductSpace

/-! ## 1. One mode in imaginary time -/

/-- **The one-site wavefunction is the integral of the insertion over the past.** -/
theorem integral_site {x : ℝ} (hx : 0 < x) : ∫ η in Iic (0 : ℝ), Real.exp (x * η) = psi (site x) := by
  rw [integral_exp_mul_Iic hx, psi_site, mul_zero, Real.exp_zero, one_div]

/-- The response of a mode of frequency `y`, in imaginary time, to the insertion `e^{aη}`, with the value `0` at the time `0`. -/
def response (y a η : ℝ) : ℝ := (Real.exp (a * η) - Real.exp (y * η)) / (y ^ 2 - a ^ 2)

theorem response_zero (y a : ℝ) : response y a 0 = 0 := by simp [response]

/-- The velocity of the response. -/
def responseVel (y a η : ℝ) : ℝ := (a * Real.exp (a * η) - y * Real.exp (y * η)) / (y ^ 2 - a ^ 2)

theorem hasDerivAt_response (y a η : ℝ) : HasDerivAt (response y a) (responseVel y a η) η := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * η) * a) η := by
    simpa using ((hasDerivAt_id η).const_mul a).exp
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (y * s)) (Real.exp (y * η) * y) η := by
    simpa using ((hasDerivAt_id η).const_mul y).exp
  have h := (h1.sub h2).div_const (y ^ 2 - a ^ 2)
  refine h.congr_deriv ?_
  rw [responseVel]
  ring

/-- **The response solves the mode's equation in imaginary time, with the insertion as its source**:
`r'' = y² r − e^{aη}`. -/
theorem response_equation {y a : ℝ} (h : y ^ 2 - a ^ 2 ≠ 0) (η : ℝ) :
    HasDerivAt (responseVel y a) (y ^ 2 * response y a η - Real.exp (a * η)) η := by
  have h1 : HasDerivAt (fun s : ℝ => a * Real.exp (a * s)) (a * (Real.exp (a * η) * a)) η := by
    simpa using (((hasDerivAt_id η).const_mul a).exp).const_mul a
  have h2 : HasDerivAt (fun s : ℝ => y * Real.exp (y * s)) (y * (Real.exp (y * η) * y)) η := by
    simpa using (((hasDerivAt_id η).const_mul y).exp).const_mul y
  have h3 := (h1.sub h2).div_const (y ^ 2 - a ^ 2)
  refine h3.congr_deriv ?_
  rw [response]
  field_simp
  ring

/-- The two-site wavefunction of the tree. -/
theorem psi_two_site (x₁ x₂ y : ℝ) :
    psi (graft y (site x₁) (site x₂)) = (x₁ + x₂)⁻¹ * ((x₁ + y)⁻¹ * (x₂ + y)⁻¹) := by
  rw [psi_graft]
  simp [cutSum, cuts, shift, energy, psi_site]

/-- **Integrating out a leaf**: the parent's weight times the response is the parent with the leaf's energy, less the
parent with the edge's energy. -/
theorem response_fill (y a b η : ℝ) :
    Real.exp (b * η) * response y a η = (Real.exp ((b + a) * η) - Real.exp ((b + y) * η)) / (y ^ 2 - a ^ 2) := by
  rw [response, add_mul, add_mul, Real.exp_add, Real.exp_add]
  ring

/-- **The two-site wavefunction is one insertion read against the mode's response to the other.** -/
theorem integral_two_site {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (hay : a ≠ y) :
    ∫ η in Iic (0 : ℝ), Real.exp (b * η) * response y a η = psi (graft y (site b) (site a)) := by
  have hd : y ^ 2 - a ^ 2 ≠ 0 := by
    intro h
    have h1 : (y - a) * (y + a) = 0 := by linarith [h]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hay (by linarith)
    · linarith
  have hba : 0 < b + a := by linarith
  have hby : 0 < b + y := by linarith
  simp_rw [response_fill]
  have i1 := integrableOn_exp_mul_Iic hba 0
  have i2 := integrableOn_exp_mul_Iic hby 0
  rw [integral_div, integral_sub i1 i2, integral_exp_mul_Iic hba, integral_exp_mul_Iic hby, psi_two_site]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- **One level, two injected energies**: `(1/(x₁ + x₂)) (1/(x₁ + h) + 1/(x₂ + h))` is `2h` times the two-site wavefunction with
the edge energy `h`, plus the product of the two one-site wavefunctions with `h` added. -/
theorem pair_level {x₁ x₂ h : ℝ} (h1 : 0 < x₁) (h2 : 0 < x₂) (hh : 0 ≤ h) :
    (x₁ + x₂)⁻¹ * ((x₁ + h)⁻¹ + (x₂ + h)⁻¹) =
      2 * h * psi (graft h (site x₁) (site x₂)) + psi (site (x₁ + h)) * psi (site (x₂ + h)) := by
  rw [psi_two_site, psi_site, psi_site]
  have e1 : x₁ + x₂ ≠ 0 := by linarith
  have e2 : x₁ + h ≠ 0 := by linarith
  have e3 : x₂ + h ≠ 0 := by linarith
  field_simp
  ring

/-! ## 2. Weights on levels: between two one-site wavefunctions -/

section levels

variable {P h : ℕ → ℝ} (hP : ∀ k, 0 ≤ P k) (hh : ∀ k, 0 ≤ h k) (hs : HasSum P 1) {Q : ℝ} (hQ : HasSum (fun k => h k * P k) Q)
  {X : ℝ} (hX : 0 < X)

include hP hh hs hX in
theorem summable_amp : Summable fun k => P k / (h k + X) := by
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (hP k) (by linarith [hh k])) (fun k => ?_) (hs.summable.div_const X)
  exact div_le_div_of_nonneg_left (hP k) hX (by linarith [hh k])

include hP hh hs hX in
/-- The amplitude is at most the one-site wavefunction. -/
theorem amp_le : ∑' k, P k / (h k + X) ≤ 1 / X := by
  have h1 := Summable.tsum_le_tsum (fun k => div_le_div_of_nonneg_left (hP k) hX (by linarith [hh k] : X ≤ h k + X))
    (summable_amp hP hh hs hX) (hs.summable.div_const X)
  rwa [tsum_div_const, hs.tsum_eq] at h1

include hP hh hs hQ hX in
/-- **Jensen**: the amplitude is at least the one-site wavefunction with the heat added to the site. -/
theorem amp_ge : 1 / (X + Q) ≤ ∑' k, P k / (h k + X) := by
  have hQ0 : 0 ≤ Q := hQ.nonneg fun k => mul_nonneg (hh k) (hP k)
  have hXQ : 0 < X + Q := by linarith
  -- the tangent line of `1/(h + X)` at `h = Q`
  have key : ∀ k, P k / (X + Q) - (h k * P k - Q * P k) / (X + Q) ^ 2 ≤ P k / (h k + X) := fun k => by
    have hk : 0 < h k + X := by linarith [hh k]
    have e : P k / (h k + X) - (P k / (X + Q) - (h k * P k - Q * P k) / (X + Q) ^ 2) =
        P k * (h k - Q) ^ 2 / ((h k + X) * (X + Q) ^ 2) := by
      field_simp
      ring
    have : 0 ≤ P k * (h k - Q) ^ 2 / ((h k + X) * (X + Q) ^ 2) := by
      have := hP k
      positivity
    linarith
  have s1 : HasSum (fun k => P k / (X + Q) - (h k * P k - Q * P k) / (X + Q) ^ 2) (1 / (X + Q) - (Q - Q * 1) / (X + Q) ^ 2) :=
    (hs.div_const _).sub ((hQ.sub (hs.mul_left Q)).div_const _)
  have h1 := s1.summable.tsum_le_tsum key (summable_amp hP hh hs hX)
  rw [s1.tsum_eq] at h1
  simpa using h1

include hP hh hs hQ hX in
/-- **The amplitude falls below the one-site wavefunction by at most the heat over `X²`.** -/
theorem defect_le : X ^ 2 * (1 / X - ∑' k, P k / (h k + X)) ≤ Q := by
  have hQ0 : 0 ≤ Q := hQ.nonneg fun k => mul_nonneg (hh k) (hP k)
  have h1 := amp_ge hP hh hs hQ hX
  have hXQ : 0 < X + Q := by linarith
  have e : X ^ 2 * (1 / X - 1 / (X + Q)) = X * Q / (X + Q) := by
    field_simp
    ring
  have h2 : X * Q / (X + Q) ≤ Q := by
    rw [div_le_iff₀ hXQ]
    nlinarith
  have h3 : X ^ 2 * (1 / X - ∑' k, P k / (h k + X)) ≤ X ^ 2 * (1 / X - 1 / (X + Q)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end levels

/-! ## 3. A made state of the lattice -/

section lattice

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-- **The amplitude of a state of the lattice at the injected energy `X`**: the sum over the levels of the weight of the
level over its heat plus `X`. -/
def madeAmp {ε : ℝ} (hε : 0 ≤ ε) (q : QN (n + 1)) (X : ℝ) : ℝ :=
  ∑' k, ‖⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ‖ ^ 2 / ((lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) + X)

variable {n} {ε : ℝ} (hε : 0 ≤ ε) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) {X : ℝ} (hX : 0 < X)

include hq hX

theorem madeAmp_le : madeAmp T n hε q X ≤ psi (site X) := by
  have hs := hasSum_norm_sq T n hε (embN (n + 1) q)
  rw [hq, one_pow] at hs
  rw [psi_site, ← one_div]
  exact amp_le (fun k => sq_nonneg _) (fun k => sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k))) hs hX

/-- **The amplitude of a made state is at least the one-site wavefunction with its heat added to the site.** -/
theorem psi_le_madeAmp : psi (site (X + enN T n ε q)) ≤ madeAmp T n hε q X := by
  have hs := hasSum_norm_sq T n hε (embN (n + 1) q)
  rw [hq, one_pow] at hs
  rw [psi_site, ← one_div]
  exact amp_ge (fun k => sq_nonneg _) (fun k => sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k))) hs
    (heat_hasSum T n hε q) hX

/-- A state with no heat has the amplitude of one site. -/
theorem madeAmp_of_no_heat (h0 : enN T n ε q = 0) : madeAmp T n hε q X = psi (site X) := by
  have h1 := psi_le_madeAmp T hε hq hX
  rw [h0, add_zero] at h1
  exact le_antisymm (madeAmp_le T hε hq hX) h1

/-- **The heat bounds how far the amplitude falls below one site's**, at every injected energy. -/
theorem heat_ge_defect : X ^ 2 * (psi (site X) - madeAmp T n hε q X) ≤ enN T n ε q := by
  have hs := hasSum_norm_sq T n hε (embN (n + 1) q)
  rw [hq, one_pow] at hs
  rw [psi_site, ← one_div]
  exact defect_le (fun k => sq_nonneg _) (fun k => sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k))) hs
    (heat_hasSum T n hε q) hX

omit hq hX in
/-- **Each level is an edge**: the pair of injected energies `X₁`, `X₂`, over the total energy, is the sum over the levels of
`2 h_k` times the two-site wavefunction with the edge energy `h_k`, plus the two one-site wavefunctions with `h_k` added. -/
theorem madeAmp_pair {X₁ X₂ : ℝ} (h1 : 0 < X₁) (h2 : 0 < X₂) :
    (X₁ + X₂)⁻¹ * (madeAmp T n hε q X₁ + madeAmp T n hε q X₂) =
      ∑' k, ‖⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ‖ ^ 2 *
        (2 * (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) * psi (graft (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) (site X₁) (site X₂)) +
          psi (site (X₁ + (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε))) * psi (site (X₂ + (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε)))) := by
  have hs := hasSum_norm_sq T n hε (embN (n + 1) q)
  have hP : ∀ k, 0 ≤ ‖⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ‖ ^ 2 := fun k => sq_nonneg _
  have hh : ∀ k, 0 ≤ lamN T (n + 1) k ε - lamN T (n + 1) 0 ε := fun k => sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k))
  have s1 : Summable fun k => ‖⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ‖ ^ 2 / ((lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) + X₁) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg (hP k) (by linarith [hh k]))
      (fun k => div_le_div_of_nonneg_left (hP k) h1 (by linarith [hh k])) (hs.summable.div_const X₁)
  have s2 : Summable fun k => ‖⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ‖ ^ 2 / ((lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) + X₂) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg (hP k) (by linarith [hh k]))
      (fun k => div_le_div_of_nonneg_left (hP k) h2 (by linarith [hh k])) (hs.summable.div_const X₂)
  rw [madeAmp, madeAmp, ← s1.tsum_add s2, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← pair_level h1 h2 (hh k)]
  have e1 : lamN T (n + 1) k ε - lamN T (n + 1) 0 ε + X₁ ≠ 0 := by linarith [hh k]
  have e2 : lamN T (n + 1) k ε - lamN T (n + 1) 0 ε + X₂ ≠ 0 := by linarith [hh k]
  have e3 : X₁ + (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) ≠ 0 := by linarith [hh k]
  have e4 : X₂ + (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) ≠ 0 := by linarith [hh k]
  have e5 : X₁ + X₂ ≠ 0 := by linarith
  field_simp
  ring

end lattice

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.integral_site
#print axioms RH.GravityLaw.RootIILimit.response_equation
#print axioms RH.GravityLaw.RootIILimit.psi_two_site
#print axioms RH.GravityLaw.RootIILimit.integral_two_site
#print axioms RH.GravityLaw.RootIILimit.amp_le
#print axioms RH.GravityLaw.RootIILimit.amp_ge
#print axioms RH.GravityLaw.RootIILimit.defect_le
#print axioms RH.GravityLaw.RootIILimit.madeAmp_le
#print axioms RH.GravityLaw.RootIILimit.psi_le_madeAmp
#print axioms RH.GravityLaw.RootIILimit.madeAmp_of_no_heat
#print axioms RH.GravityLaw.RootIILimit.heat_ge_defect
#print axioms RH.GravityLaw.RootIILimit.pair_level
#print axioms RH.GravityLaw.RootIILimit.madeAmp_pair
