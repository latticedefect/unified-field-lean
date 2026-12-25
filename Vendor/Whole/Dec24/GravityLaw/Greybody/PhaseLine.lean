import Vendor.Whole.Dec24.GravityLaw.Greybody.Phase
import Vendor.Whole.Dec24.GravityLaw.Greybody.Line

/-!
# Reflection and transmission on the line, with a phase at each end

`Line.lean` with the waves `e^{∓iqx}` at `−∞` replaced by `e^{∓iθm(x)}` and the waves `e^{∓iωx}` at `+∞` by `e^{∓iθp(x)}`, for real
functions `θm`, `θp` (`AsympP`, `Phase.lean`). `q` and `ω` are the wavenumbers in the derivatives. In place of the integrability of
`Q − q²` and `Q − ω²` the hypothesis is `PCoefficient Q θm θp ω q`: solutions of `u″ + Q u = 0` with every pair of amplitudes exist
at each end. Nothing else is assumed about `Q`, `θm`, `θp`.

* `exists_ingoingP`: for `ω ≠ 0` there is a solution that is `e^{−iθm}` at `−∞` (purely ingoing there); at `+∞` it is
  `A e^{−iθp} + B e^{iθp}` with `ω (|A|² − |B|²) = q`.
* `IsScatteringP Q θm θp ω q R T u u′`: `u ~ T e^{−iθm}` at `−∞` and `u ~ e^{−iθp} + R e^{iθp}` at `+∞`. `IsScatteringP.flux`:
  `ω (1 − |R|²) = q |T|²`, with no hypothesis on `Q`, `ω`, `q`, `θm`, `θp`.
* `IsScatteringP.norm_R`: for `ω > 0` and `T ≠ 0`: `|R| < 1 ⟺ q > 0`, `|R| = 1 ⟺ q = 0`, `|R| > 1 ⟺ q < 0`.
  `IsScatteringP.T_ne_zero`: under `PCoefficient`, `T ≠ 0` whenever `q ≠ 0`, `ω ≠ 0`.
* `NoModeP Q θm θp ω q`: a solution that is purely ingoing at `−∞` and purely outgoing at `+∞` has ingoing amplitude zero (so it is
  zero, under `PCoefficient` and `q ≠ 0`). It holds when `ω q > 0` (`noModeP_of_pos`, from the flux). Under it, for `ω ≠ 0`, the
  coefficients are unique (`IsScatteringP.unique`) and, with `PCoefficient`, exist (`exists_scatteringP_of_noMode`); so under
  `PCoefficient` they exist and are unique for `ω q > 0` (`exists_scatteringP`).
* `reflCoeffP`, `transCoeffP`: the coefficients, with `flux_coeffP`.
* `eq_zero_of_asympP_atBot`: for `q ≠ 0`, when solutions with every pair of amplitudes exist at `−∞`, a solution with zero amplitudes
  there is zero; so there the amplitudes at `−∞` determine the solution.
* `IsUpScatteringP`: the solution that leaves `−∞` as the unit wave `e^{iθm}`, with a returning wave `R′ e^{−iθm}` and the transmitted
  wave `T′ e^{iθp}` at `+∞`. `IsScatteringP.exists_up`: it exists whenever a scattering solution with `T ≠ 0` does.
  `IsScatteringP.trans_up`: `ω T′ = q T`. For `ω ≠ 0`, `q ≠ 0`: `IsScatteringP.up_fraction`, `(ω/q) |T′|² = 1 − |R|²`, the same
  factor as for the wave coming from `+∞`, and `IsScatteringP.norm_up_refl`, `|R′| = |R|`.
* The plane-wave case is `θm x = q x`, `θp x = ω x`: `Coefficient.toP` (for `ω ≠ 0`, `q ≠ 0`), `isScatteringP_linear`,
  `isUpScatteringP_linear`, `noModeP_linear`.
* `IsScatteringP.of_phase_tendsto`: if `θm − θm′ → c` at `−∞`, then going from `θm` to `θm′` multiplies `T` by `e^{−ic}` and leaves
  `R` alone.

For `ω q < 0` (the superradiant band of a rotating hole) `NoModeP` is not proved here, as `NoMode` is not in `Line.lean`.

On the proof path: the extremal hole (`Extremal.lean`) takes `θm` to be the phase of the ingoing wave at the degenerate horizon, and the
mode-stability proof takes `θp` to be the phase with a logarithm at infinity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set Complex
open scoped ComplexConjugate
open RH.BilliardBound (wron)

/-- Solutions with prescribed amplitudes exist at both ends, for the phases `θm` (at `−∞`, wavenumber `q`) and `θp` (at `+∞`,
wavenumber `ω`). -/
structure PCoefficient (Q : ℝ → ℝ) (θm θp : ℝ → ℝ) (ω q : ℝ) : Prop where
  left : ∀ A B : ℂ, ∃ u u' : ℝ → ℂ, Solves Q u u' ∧ AsympP atBot θm q A B u u'
  right : ∀ A B : ℂ, ∃ u u' : ℝ → ℂ, Solves Q u u' ∧ AsympP atTop θp ω A B u u'

variable {Q θm θp : ℝ → ℝ} {ω q : ℝ} {u u' v v' : ℝ → ℂ} {R T R' T' : ℂ}

/-! ## Amplitudes determine solutions -/

/-- The zero function has zero amplitudes. -/
theorem amplitudes_zeroP {l : Filter ℝ} [l.NeBot] {θ : ℝ → ℝ} {p : ℝ} (hp : p ≠ 0) {A B : ℂ}
    (h : AsympP l θ p A B (fun _ => 0) (fun _ => 0)) : A = 0 ∧ B = 0 := by
  have hI : (2 * I * (p : ℂ)) ≠ 0 := by simp [hp]
  have z : ∀ g g' : ℝ → ℂ, wron (fun _ => 0) (fun _ => 0) g g' = fun _ => 0 := fun g g' => by
    funext x; simp [wron]
  have t1 := wronP_tendsto h (asympP_pwave l θ p 0 1)
  have t2 := wronP_tendsto h (asympP_pwave l θ p 1 0)
  rw [z] at t1 t2
  have e1 := tendsto_nhds_unique t1 tendsto_const_nhds
  have e2 := tendsto_nhds_unique t2 tendsto_const_nhds
  constructor
  · have : 2 * I * p * A = 0 := by linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left hI
  · have : 2 * I * p * B = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 this).resolve_left hI

/-- **A solution with zero amplitudes at `−∞` vanishes identically**, for `q ≠ 0`, when solutions with every pair of amplitudes exist
at `−∞` for the phase `θm` (the field `left` of `PCoefficient`). -/
theorem eq_zero_of_asympP_atBot
    (hl : ∀ A B : ℂ, ∃ u u' : ℝ → ℂ, Solves Q u u' ∧ AsympP atBot θm q A B u u') (hq : q ≠ 0)
    (hu : Solves Q u u') (h0 : AsympP atBot θm q 0 0 u u') (x : ℝ) : u x = 0 ∧ u' x = 0 := by
  obtain ⟨f, f', hf, hfa⟩ := hl 1 0
  obtain ⟨g, g', hg, hga⟩ := hl 0 1
  have hI : (2 * I * (q : ℂ)) ≠ 0 := by simp [hq]
  have c1 : wron f f' g g' x = 2 * I * q := by
    have := tendsto_nhds_unique ((wronP_tendsto hfa hga).congr fun y => wron_const hf hg y x) tendsto_const_nhds
    rw [← this]; ring
  have c2 : wron u u' f f' x = 0 := by
    have := tendsto_nhds_unique ((wronP_tendsto h0 hfa).congr fun y => wron_const hu hf y x) tendsto_const_nhds
    rw [← this]; ring
  have c3 : wron u u' g g' x = 0 := by
    have := tendsto_nhds_unique ((wronP_tendsto h0 hga).congr fun y => wron_const hu hg y x) tendsto_const_nhds
    rw [← this]; ring
  exact eq_zero_of_wron_eq_zero (by rw [c1]; exact hI) c2 c3

/-! ## The ingoing solution -/

/-- **The solution that is purely ingoing at `−∞`**, and its two amplitudes at `+∞`: `ω (|A|² − |B|²) = q`. -/
theorem exists_ingoingP (hQ : PCoefficient Q θm θp ω q) (hω : ω ≠ 0) :
    ∃ (u u' : ℝ → ℂ) (A B : ℂ), Solves Q u u' ∧ AsympP atBot θm q 1 0 u u' ∧ AsympP atTop θp ω A B u u' ∧
      ω * (‖A‖ ^ 2 - ‖B‖ ^ 2) = q := by
  obtain ⟨f, f', hf, hfa⟩ := hQ.left 1 0
  obtain ⟨g₁, g₁', hg₁, ha₁⟩ := hQ.right 1 0
  obtain ⟨g₂, g₂', hg₂, ha₂⟩ := hQ.right 0 1
  have hI : (2 * I * (ω : ℂ)) ≠ 0 := by simp [hω]
  have c12 : ∀ x, wron g₁ g₁' g₂ g₂' x = 2 * I * ω := fun x => by
    have := tendsto_nhds_unique ((wronP_tendsto ha₁ ha₂).congr fun y => wron_const hg₁ hg₂ y x) tendsto_const_nhds
    rw [← this]; ring
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A * (2 * I * ω) = wron f f' g₂ g₂' 0 :=
    ⟨wron f f' g₂ g₂' 0 / (2 * I * ω), div_mul_cancel₀ _ hI⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B * (2 * I * ω) = -wron f f' g₁ g₁' 0 :=
    ⟨-wron f f' g₁ g₁' 0 / (2 * I * ω), div_mul_cancel₀ _ hI⟩
  have key : ∀ x, f x = A * g₁ x + B * g₂ x ∧ f' x = A * g₁' x + B * g₂' x := fun x => by
    have e1 := wron_const hf hg₁ x 0
    have e2 := wron_const hf hg₂ x 0
    have e3 := c12 x
    have w1 : wron (fun x => f x - (A * g₁ x + B * g₂ x)) (fun x => f' x - (A * g₁' x + B * g₂' x)) g₁ g₁' x = 0 := by
      simp only [wron] at e1 e3 hB ⊢
      linear_combination e1 + B * e3 + hB
    have w2 : wron (fun x => f x - (A * g₁ x + B * g₂ x)) (fun x => f' x - (A * g₁' x + B * g₂' x)) g₂ g₂' x = 0 := by
      simp only [wron] at e2 e3 hA ⊢
      linear_combination e2 - A * e3 - hA
    have hz := eq_zero_of_wron_eq_zero (by rw [e3]; exact hI) w1 w2
    exact ⟨sub_eq_zero.1 hz.1, sub_eq_zero.1 hz.2⟩
  have hat : AsympP atTop θp ω A B f f' := by
    have h := (ha₁.const_mul A).add (ha₂.const_mul B)
    have e1 : A * 1 + B * 0 = A := by ring
    have e2 : A * 0 + B * 1 = B := by ring
    have ef : (fun x => A * g₁ x + B * g₂ x) = f := funext fun x => (key x).1.symm
    have ef' : (fun x => A * g₁' x + B * g₂' x) = f' := funext fun x => (key x).2.symm
    rwa [e1, e2, ef, ef'] at h
  refine ⟨f, f', A, B, hf, hfa, hat, ?_⟩
  have := flux_identityP hf hfa hat
  simpa using this

/-! ## Scattering solutions -/

/-- **A scattering solution**: purely ingoing at `−∞` with amplitude `T` (the transmitted wave); at `+∞` the unit incoming wave
`e^{−iθp}` and the reflected wave `R e^{iθp}`. -/
def IsScatteringP (Q : ℝ → ℝ) (θm θp : ℝ → ℝ) (ω q : ℝ) (R T : ℂ) (u u' : ℝ → ℂ) : Prop :=
  Solves Q u u' ∧ AsympP atBot θm q T 0 u u' ∧ AsympP atTop θp ω 1 R u u'

/-- **The flux identity of a scattering solution**: `ω (1 − |R|²) = q |T|²`. -/
theorem IsScatteringP.flux (h : IsScatteringP Q θm θp ω q R T u u') : ω * (1 - ‖R‖ ^ 2) = q * ‖T‖ ^ 2 := by
  have := flux_identityP h.1 h.2.1 h.2.2
  simpa using this

/-- In the usual form `|R|² + (q/ω) |T|² = 1`. -/
theorem IsScatteringP.norm_sq (hω : ω ≠ 0) (h : IsScatteringP Q θm θp ω q R T u u') : ‖R‖ ^ 2 + q / ω * ‖T‖ ^ 2 = 1 := by
  have e := h.flux
  field_simp
  linear_combination -e

/-- **Reflection with loss, total reflection, reflection with gain**: for `ω > 0` and `T ≠ 0`, `|R| < 1`, `|R| = 1`, `|R| > 1`
according as `q > 0`, `q = 0`, `q < 0`. -/
theorem IsScatteringP.norm_R (hω : 0 < ω) (hT : T ≠ 0) (h : IsScatteringP Q θm θp ω q R T u u') :
    (‖R‖ < 1 ↔ 0 < q) ∧ (‖R‖ = 1 ↔ q = 0) ∧ (1 < ‖R‖ ↔ q < 0) := by
  have e := h.flux
  have hT' : 0 < ‖T‖ ^ 2 := by positivity
  have hR := norm_nonneg R
  have hk : 0 < ω * (1 + ‖R‖) / ‖T‖ ^ 2 := by positivity
  have hq : q = ω * (1 + ‖R‖) / ‖T‖ ^ 2 * (1 - ‖R‖) := by
    field_simp
    linear_combination -e
  refine ⟨?_, ?_, ?_⟩
  · rw [hq, mul_pos_iff_of_pos_left hk, sub_pos]
  · rw [hq, mul_eq_zero, sub_eq_zero]
    constructor
    · intro h1; exact Or.inr h1.symm
    · rintro (h1 | h1)
      · exact absurd h1 hk.ne'
      · exact h1.symm
  · rw [hq]
    constructor
    · intro h1; exact mul_neg_of_pos_of_neg hk (sub_neg.2 h1)
    · intro h1
      by_contra h2
      exact absurd h1 (not_lt.2 (mul_nonneg hk.le (sub_nonneg.2 (not_lt.1 h2))))

/-- **At the threshold `q = 0` the reflection is total**: `|R| = 1`. -/
theorem IsScatteringP.norm_R_eq_one (hω : ω ≠ 0) (hq : q = 0) (h : IsScatteringP Q θm θp ω q R T u u') : ‖R‖ = 1 := by
  have e := h.flux
  rw [hq, zero_mul] at e
  have h1 : (‖R‖ - 1) * (‖R‖ + 1) = 0 := by
    have := (mul_eq_zero.1 e).resolve_left hω
    linear_combination -this
  have h2 : ‖R‖ + 1 ≠ 0 := by have := norm_nonneg R; linarith
  linarith [(mul_eq_zero.1 h1).resolve_right h2]

/-- **The transmitted amplitude is not zero.** -/
theorem IsScatteringP.T_ne_zero (hQ : PCoefficient Q θm θp ω q) (hω : ω ≠ 0) (hq : q ≠ 0) (h : IsScatteringP Q θm θp ω q R T u u') :
    T ≠ 0 := by
  intro hT
  rw [hT] at h
  have hz := eq_zero_of_asympP_atBot hQ.left hq h.1 h.2.1
  have eu : u = fun _ => 0 := funext fun x => (hz x).1
  have eu' : u' = fun _ => 0 := funext fun x => (hz x).2
  have h3 := h.2.2
  rw [eu, eu'] at h3
  exact one_ne_zero (amplitudes_zeroP hω h3).1

/-! ## The solution that leaves `−∞` -/

/-- **The up solution**: at `−∞` the unit wave `e^{iθm}` leaving `−∞` and a returning wave `R′ e^{−iθm}`; at `+∞` only the
transmitted wave `T′ e^{iθp}`. -/
def IsUpScatteringP (Q : ℝ → ℝ) (θm θp : ℝ → ℝ) (ω q : ℝ) (R' T' : ℂ) (u u' : ℝ → ℂ) : Prop :=
  Solves Q u u' ∧ AsympP atBot θm q R' 1 u u' ∧ AsympP atTop θp ω 0 T' u u'

/-- Its flux identity: `ω |T′|² = q (1 − |R′|²)`. -/
theorem IsUpScatteringP.flux (h : IsUpScatteringP Q θm θp ω q R' T' u u') : ω * ‖T'‖ ^ 2 = q * (1 - ‖R'‖ ^ 2) := by
  have e := flux_identityP h.1 h.2.1 h.2.2
  rw [norm_zero, norm_one] at e
  linear_combination -e

/-- **Reciprocity of the two scattering solutions**: `ω T′ = q T`. -/
theorem IsScatteringP.trans_up (h : IsScatteringP Q θm θp ω q R T u u') (h' : IsUpScatteringP Q θm θp ω q R' T' v v') :
    (ω : ℂ) * T' = q * T := by
  have e := reciprocityP h.1 h'.1 h.2.1 h.2.2 h'.2.1 h'.2.2
  linear_combination e

/-- **The wave that leaves `−∞` reaches `+∞` with the same factor**: for `ω ≠ 0`, `q ≠ 0`, `(ω/q) |T′|² = 1 − |R|²`. -/
theorem IsScatteringP.up_fraction (hω : ω ≠ 0) (hq : q ≠ 0) (h : IsScatteringP Q θm θp ω q R T u u')
    (h' : IsUpScatteringP Q θm θp ω q R' T' v v') : ω / q * ‖T'‖ ^ 2 = 1 - ‖R‖ ^ 2 := by
  have e := h.trans_up h'
  have en : ω ^ 2 * ‖T'‖ ^ 2 = q ^ 2 * ‖T‖ ^ 2 := by
    have := congrArg (fun z : ℂ => ‖z‖ ^ 2) e
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] using this
  have f := h.flux
  rw [div_mul_eq_mul_div, div_eq_iff hq]
  apply mul_left_cancel₀ (pow_ne_zero 2 hω)
  linear_combination ω * en - (q * ω) * f

/-- The two reflection coefficients have the same modulus: for `ω ≠ 0`, `q ≠ 0`, `|R′| = |R|`. -/
theorem IsScatteringP.norm_up_refl (hω : ω ≠ 0) (hq : q ≠ 0) (h : IsScatteringP Q θm θp ω q R T u u')
    (h' : IsUpScatteringP Q θm θp ω q R' T' v v') : ‖R'‖ = ‖R‖ := by
  have a := h'.flux
  have b := h.up_fraction hω hq h'
  rw [div_mul_eq_mul_div, div_eq_iff hq] at b
  have c : q * (‖R'‖ ^ 2 - ‖R‖ ^ 2) = 0 := by linear_combination a - b
  have d : ‖R'‖ ^ 2 = ‖R‖ ^ 2 := by linarith [(mul_eq_zero.1 c).resolve_left hq]
  have hn : (‖R'‖ - ‖R‖) * (‖R'‖ + ‖R‖) = 0 := by linear_combination d
  rcases mul_eq_zero.1 hn with h1 | h1
  · linarith
  · have := norm_nonneg R'; have := norm_nonneg R; linarith

/-- **The up solution exists whenever a scattering solution with `T ≠ 0` does**: it is a combination of the scattering solution and its
conjugate, with `R′ = −R̄ T/T̄` and `T′ = (1 − |R|²)/T̄`. -/
theorem IsScatteringP.exists_up (hT : T ≠ 0) (h : IsScatteringP Q θm θp ω q R T u u') :
    ∃ v v' : ℝ → ℂ, IsUpScatteringP Q θm θp ω q (-(conj R * T / conj T)) ((1 - (‖R‖ : ℂ) ^ 2) / conj T) v v' := by
  have hc : conj T ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hT
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = -(conj R / conj T) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = 1 / conj T := ⟨_, rfl⟩
  refine ⟨fun x => α * u x + β * conj (u x), fun x => α * u' x + β * conj (u' x),
    (h.1.const_mul α).add (h.1.conj.const_mul β), ?_, ?_⟩
  · have a := (h.2.1.const_mul α).add (h.2.1.conj.const_mul β)
    have e1 : α * T + β * conj (0 : ℂ) = -(conj R * T / conj T) := by rw [hα, hβ, map_zero]; field_simp; ring
    have e2 : α * 0 + β * conj T = 1 := by rw [hβ]; field_simp; ring
    rw [e1, e2] at a
    exact a
  · have a := (h.2.2.const_mul α).add (h.2.2.conj.const_mul β)
    have e1 : α * 1 + β * conj R = 0 := by rw [hα, hβ]; field_simp; ring
    have e2 : α * R + β * conj (1 : ℂ) = (1 - (‖R‖ : ℂ) ^ 2) / conj T := by
      rw [hα, hβ, map_one, ← Complex.conj_mul' R]; field_simp; ring
    rw [e1, e2] at a
    exact a

/-! ## Existence and uniqueness -/

/-- A solution that is purely ingoing at `−∞` and purely outgoing at `+∞` has ingoing amplitude zero. Under
`PCoefficient Q θm θp ω q` and `q ≠ 0` it is then the zero solution (`eq_zero_of_asympP_atBot`): there is no mode. -/
def NoModeP (Q : ℝ → ℝ) (θm θp : ℝ → ℝ) (ω q : ℝ) : Prop :=
  ∀ (u u' : ℝ → ℂ) (T B : ℂ), Solves Q u u' → AsympP atBot θm q T 0 u u' → AsympP atTop θp ω 0 B u u' → T = 0

/-- **For `ω q > 0` there is no such mode**: its flux would have both signs. -/
theorem noModeP_of_pos (h : 0 < ω * q) : NoModeP Q θm θp ω q := by
  intro u u' T B hu hm hp
  have e := flux_identityP hu hm hp
  rw [norm_zero] at e
  by_contra hT
  have hT' : 0 < ‖T‖ ^ 2 := by positivity
  have e2 : ω * q * ‖T‖ ^ 2 = -(ω ^ 2 * ‖B‖ ^ 2) := by linear_combination (-ω) * e
  have h1 : 0 < ω * q * ‖T‖ ^ 2 := mul_pos h hT'
  have h2 : 0 ≤ ω ^ 2 * ‖B‖ ^ 2 := by positivity
  linarith

/-- **The coefficients of a scattering solution are unique.** -/
theorem IsScatteringP.unique (hω : ω ≠ 0) (hN : NoModeP Q θm θp ω q) (h1 : IsScatteringP Q θm θp ω q R T u u')
    (h2 : IsScatteringP Q θm θp ω q R' T' v v') : R = R' ∧ T = T' := by
  have hs := h1.1.sub h2.1
  have hm := h1.2.1.sub h2.2.1
  have hp := h1.2.2.sub h2.2.2
  rw [sub_self] at hm hp
  have hT : T - T' = 0 := hN _ _ _ _ hs hm hp
  have e := flux_identityP hs hm hp
  rw [hT, norm_zero] at e
  have h3 : ‖R - R'‖ ^ 2 = 0 := by
    have : ω * ‖R - R'‖ ^ 2 = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).resolve_left hω
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)), sub_eq_zero.1 hT⟩

/-- **A scattering solution exists when there is no mode.** -/
theorem exists_scatteringP_of_noMode (hQ : PCoefficient Q θm θp ω q) (hω : ω ≠ 0) (hN : NoModeP Q θm θp ω q) :
    ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScatteringP Q θm θp ω q R T u u' := by
  obtain ⟨f, f', A, B, hf, hm, hp, -⟩ := exists_ingoingP hQ hω
  have hA : A ≠ 0 := by
    intro hA0
    rw [hA0] at hp
    exact one_ne_zero (hN f f' 1 B hf hm hp)
  refine ⟨B / A, 1 / A, fun x => 1 / A * f x, fun x => 1 / A * f' x, hf.const_mul _, ?_, ?_⟩
  · have h := hm.const_mul (1 / A)
    have e1 : 1 / A * 1 = 1 / A := mul_one _
    have e2 : 1 / A * 0 = 0 := mul_zero _
    rwa [e1, e2] at h
  · have h := hp.const_mul (1 / A)
    have e1 : 1 / A * A = 1 := by field_simp
    have e2 : 1 / A * B = B / A := by ring
    rwa [e1, e2] at h

/-- **Existence for `ω q > 0`.** -/
theorem exists_scatteringP (hQ : PCoefficient Q θm θp ω q) (h : 0 < ω * q) :
    ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScatteringP Q θm θp ω q R T u u' :=
  exists_scatteringP_of_noMode hQ (left_ne_zero_of_mul h.ne') (noModeP_of_pos h)

/-! ## The coefficients -/

open Classical in
/-- The reflection coefficient: the `R` of a scattering solution (zero if there is none). -/
def reflCoeffP (Q : ℝ → ℝ) (θm θp : ℝ → ℝ) (ω q : ℝ) : ℂ :=
  if h : ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScatteringP Q θm θp ω q R T u u' then h.choose else 0

open Classical in
/-- The transmission coefficient: the `T` of the same scattering solution (zero if there is none). -/
def transCoeffP (Q : ℝ → ℝ) (θm θp : ℝ → ℝ) (ω q : ℝ) : ℂ :=
  if h : ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScatteringP Q θm θp ω q R T u u' then h.choose_spec.choose else 0

theorem exists_isScatteringP_coeff (h : ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScatteringP Q θm θp ω q R T u u') :
    ∃ u u' : ℝ → ℂ, IsScatteringP Q θm θp ω q (reflCoeffP Q θm θp ω q) (transCoeffP Q θm θp ω q) u u' := by
  unfold reflCoeffP transCoeffP
  rw [dif_pos h, dif_pos h]
  exact h.choose_spec.choose_spec

/-- Every scattering solution has these coefficients. -/
theorem IsScatteringP.eq_coeff (hω : ω ≠ 0) (hN : NoModeP Q θm θp ω q) (h : IsScatteringP Q θm θp ω q R T u u') :
    R = reflCoeffP Q θm θp ω q ∧ T = transCoeffP Q θm θp ω q := by
  obtain ⟨v, v', hv⟩ := exists_isScatteringP_coeff ⟨R, T, u, u', h⟩
  exact h.unique hω hN hv

/-- **The flux identity of the coefficients**: `ω (1 − |R|²) = q |T|²`. -/
theorem flux_coeffP (hQ : PCoefficient Q θm θp ω q) (hω : ω ≠ 0) (hN : NoModeP Q θm θp ω q) :
    ω * (1 - ‖reflCoeffP Q θm θp ω q‖ ^ 2) = q * ‖transCoeffP Q θm θp ω q‖ ^ 2 := by
  obtain ⟨u, u', h⟩ := exists_isScatteringP_coeff (exists_scatteringP_of_noMode hQ hω hN)
  exact h.flux

/-! ## The plane-wave case -/

/-- **The coefficients of `Line.lean` are the case of linear phases**: for `ω ≠ 0`, `q ≠ 0`, from the Jost solutions of `Jost.lean`. -/
theorem Coefficient.toP {Q : ℝ → ℝ} {ω q : ℝ} (hQ : Coefficient Q ω q) (hω : ω ≠ 0) (hq : q ≠ 0) :
    PCoefficient Q (fun x => q * x) (fun x => ω * x) ω q where
  left A B := by
    obtain ⟨u, u', hu, ha⟩ := exists_jost_atBot hQ.cont hq hQ.left A B
    exact ⟨u, u', hu, asympP_linear.2 ha⟩
  right A B := by
    obtain ⟨u, u', hu, ha⟩ := exists_jost_atTop hQ.cont hω hQ.right A B
    exact ⟨u, u', hu, asympP_linear.2 ha⟩

/-- With linear phases a scattering solution is one in the sense of `Line.lean`. -/
theorem isScatteringP_linear {Q : ℝ → ℝ} {ω q : ℝ} {R T : ℂ} {u u' : ℝ → ℂ} :
    IsScatteringP Q (fun x => q * x) (fun x => ω * x) ω q R T u u' ↔ IsScattering Q ω q R T u u' := by
  simp only [IsScatteringP, IsScattering, asympP_linear]

/-- With linear phases an up solution is one in the sense of `Line.lean`. -/
theorem isUpScatteringP_linear {Q : ℝ → ℝ} {ω q : ℝ} {R' T' : ℂ} {u u' : ℝ → ℂ} :
    IsUpScatteringP Q (fun x => q * x) (fun x => ω * x) ω q R' T' u u' ↔ IsUpScattering Q ω q R' T' u u' := by
  simp only [IsUpScatteringP, IsUpScattering, asympP_linear]

/-- With linear phases the absence of a mode is that of `Line.lean`. -/
theorem noModeP_linear {Q : ℝ → ℝ} {ω q : ℝ} : NoModeP Q (fun x => q * x) (fun x => ω * x) ω q ↔ NoMode Q ω q := by
  simp only [NoModeP, NoMode, asympP_linear]

/-! ## Change of phase -/

/-- **Changing the phase at `−∞` by a function with a limit**: if `θm − θm′ → c` at `−∞`, a scattering solution for `θm` is one for
`θm′` with the same `R` and with `T` multiplied by `e^{−ic}`, a number of modulus one (`norm_ph`). -/
theorem IsScatteringP.of_phase_tendsto {Q : ℝ → ℝ} {θm θm' θp : ℝ → ℝ} {ω q : ℝ} {R T : ℂ} {u u' : ℝ → ℂ} {c : ℝ}
    (h : IsScatteringP Q θm θp ω q R T u u') (hc : Tendsto (fun x => θm x - θm' x) atBot (𝓝 c)) :
    IsScatteringP Q θm' θp ω q R (T * ph (-c)) u u' := by
  have a := h.2.1.of_phase_tendsto hc
  rw [zero_mul] at a
  exact ⟨h.1, a, h.2.2⟩

end RH.GravityLaw.Greybody
