import Vendor.Whole.Dec24.GravityLaw.Greybody.Jost

/-!
# Reflection and transmission on the line

`u″ + Q u = 0` with `Q` continuous, `Q − q²` integrable towards `−∞` and `Q − ω²` integrable towards `+∞` (`Coefficient Q ω q`). In
`wave p A B = A e^{−ipx} + B e^{ipx}` the first wave travels to the left and the second to the right (time factor `e^{−iωt}`).

* `exists_ingoing`: for `ω ≠ 0`, `q ≠ 0` there is a solution that is `e^{−iqx}` at `−∞` (purely ingoing there); at `+∞` it is
  `A e^{−iωx} + B e^{iωx}` with `ω (|A|² − |B|²) = q`.
* `IsScattering Q ω q R T u u′`: `u ~ T e^{−iqx}` at `−∞` and `u ~ e^{−iωx} + R e^{iωx}` at `+∞`. `IsScattering.flux`:
  `ω (1 − |R|²) = q |T|²`, with no hypothesis on `Q`, `ω`, `q`.
* `IsScattering.norm_R`: for `ω > 0` and `T ≠ 0`: `|R| < 1 ⟺ q > 0`, `|R| = 1 ⟺ q = 0`, `|R| > 1 ⟺ q < 0`.
  `IsScattering.T_ne_zero`: `T ≠ 0` whenever `q ≠ 0`, `ω ≠ 0`.
* `NoMode Q ω q`: no nonzero solution is purely ingoing at `−∞` and purely outgoing at `+∞`. It holds when `ω q > 0`
  (`noMode_of_pos`, from the flux). Under it the coefficients are unique (`IsScattering.unique`) and exist
  (`exists_scattering_of_noMode`); so they exist and are unique for `ω q > 0` (`exists_scattering`).
* `reflCoeff`, `transCoeff`: the coefficients, with `flux_coeff`.
* `eq_zero_of_asymp_atBot`: a solution with zero amplitudes at `−∞` is zero, so the amplitudes at `−∞` determine the solution.

For `ω q < 0` (the superradiant band of a rotating hole) `NoMode` is not proved here: it is the statement that there is no mode of
real frequency that is ingoing at the horizon and outgoing at infinity.

On the proof path: `Greybody.lean` takes `Q` to be the coefficient of the radial equation of Kerr.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set MeasureTheory Complex
open RH.BilliardBound (wron)

/-- The hypotheses on the coefficient: continuous, with integrable differences from `q²` towards `−∞` and from `ω²` towards `+∞`. -/
structure Coefficient (Q : ℝ → ℝ) (ω q : ℝ) : Prop where
  cont : Continuous Q
  left : ∀ x, IntegrableOn (fun y => Q y - q ^ 2) (Iic x)
  right : ∀ x, IntegrableOn (fun y => Q y - ω ^ 2) (Ici x)

variable {Q : ℝ → ℝ} {ω q : ℝ} {u u' v v' : ℝ → ℂ} {R T R' T' : ℂ}

/-! ## Amplitudes determine solutions -/

/-- The zero function has zero amplitudes. -/
theorem amplitudes_zero {l : Filter ℝ} [l.NeBot] {p : ℝ} (hp : p ≠ 0) {A B : ℂ}
    (h : Asymp l p A B (fun _ => 0) (fun _ => 0)) : A = 0 ∧ B = 0 := by
  have hI : (2 * I * (p : ℂ)) ≠ 0 := by simp [hp]
  have z : ∀ g g' : ℝ → ℂ, wron (fun _ => 0) (fun _ => 0) g g' = fun _ => 0 := fun g g' => by
    funext x; simp [wron]
  have t1 := wron_tendsto h (asymp_wave l p 0 1)
  have t2 := wron_tendsto h (asymp_wave l p 1 0)
  rw [z] at t1 t2
  have e1 := tendsto_nhds_unique t1 tendsto_const_nhds
  have e2 := tendsto_nhds_unique t2 tendsto_const_nhds
  constructor
  · have : 2 * I * p * A = 0 := by linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left hI
  · have : 2 * I * p * B = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 this).resolve_left hI

/-- **A solution with zero amplitudes at `−∞` vanishes identically.** -/
theorem eq_zero_of_asymp_atBot (hc : Continuous Q) (hl : ∀ x, IntegrableOn (fun y => Q y - q ^ 2) (Iic x)) (hq : q ≠ 0)
    (hu : Solves Q u u') (h0 : Asymp atBot q 0 0 u u') (x : ℝ) : u x = 0 ∧ u' x = 0 := by
  obtain ⟨f, f', hf, hfa⟩ := exists_jost_atBot hc hq hl 1 0
  obtain ⟨g, g', hg, hga⟩ := exists_jost_atBot hc hq hl 0 1
  have hI : (2 * I * (q : ℂ)) ≠ 0 := by simp [hq]
  have c1 : wron f f' g g' x = 2 * I * q := by
    have := tendsto_nhds_unique ((wron_tendsto hfa hga).congr fun y => wron_const hf hg y x) tendsto_const_nhds
    rw [← this]; ring
  have c2 : wron u u' f f' x = 0 := by
    have := tendsto_nhds_unique ((wron_tendsto h0 hfa).congr fun y => wron_const hu hf y x) tendsto_const_nhds
    rw [← this]; ring
  have c3 : wron u u' g g' x = 0 := by
    have := tendsto_nhds_unique ((wron_tendsto h0 hga).congr fun y => wron_const hu hg y x) tendsto_const_nhds
    rw [← this]; ring
  exact eq_zero_of_wron_eq_zero (by rw [c1]; exact hI) c2 c3

/-! ## The ingoing solution -/

/-- **The solution that is purely ingoing at `−∞`**, and its two amplitudes at `+∞`: `ω (|A|² − |B|²) = q`. -/
theorem exists_ingoing (hQ : Coefficient Q ω q) (hω : ω ≠ 0) (hq : q ≠ 0) :
    ∃ (u u' : ℝ → ℂ) (A B : ℂ), Solves Q u u' ∧ Asymp atBot q 1 0 u u' ∧ Asymp atTop ω A B u u' ∧
      ω * (‖A‖ ^ 2 - ‖B‖ ^ 2) = q := by
  obtain ⟨f, f', hf, hfa⟩ := exists_jost_atBot hQ.cont hq hQ.left 1 0
  obtain ⟨g₁, g₁', hg₁, ha₁⟩ := exists_jost_atTop hQ.cont hω hQ.right 1 0
  obtain ⟨g₂, g₂', hg₂, ha₂⟩ := exists_jost_atTop hQ.cont hω hQ.right 0 1
  have hI : (2 * I * (ω : ℂ)) ≠ 0 := by simp [hω]
  have c12 : ∀ x, wron g₁ g₁' g₂ g₂' x = 2 * I * ω := fun x => by
    have := tendsto_nhds_unique ((wron_tendsto ha₁ ha₂).congr fun y => wron_const hg₁ hg₂ y x) tendsto_const_nhds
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
  have hat : Asymp atTop ω A B f f' := by
    have h := (ha₁.const_mul A).add (ha₂.const_mul B)
    have e1 : A * 1 + B * 0 = A := by ring
    have e2 : A * 0 + B * 1 = B := by ring
    have ef : (fun x => A * g₁ x + B * g₂ x) = f := funext fun x => (key x).1.symm
    have ef' : (fun x => A * g₁' x + B * g₂' x) = f' := funext fun x => (key x).2.symm
    rwa [e1, e2, ef, ef'] at h
  refine ⟨f, f', A, B, hf, hfa, hat, ?_⟩
  have := flux_identity hf hfa hat
  simpa using this

/-! ## Scattering solutions -/

/-- **A scattering solution**: purely ingoing at `−∞` with amplitude `T` (the transmitted wave); at `+∞` the unit incoming wave
`e^{−iωx}` and the reflected wave `R e^{iωx}`. -/
def IsScattering (Q : ℝ → ℝ) (ω q : ℝ) (R T : ℂ) (u u' : ℝ → ℂ) : Prop :=
  Solves Q u u' ∧ Asymp atBot q T 0 u u' ∧ Asymp atTop ω 1 R u u'

/-- **The flux identity of a scattering solution**: `ω (1 − |R|²) = q |T|²`. -/
theorem IsScattering.flux (h : IsScattering Q ω q R T u u') : ω * (1 - ‖R‖ ^ 2) = q * ‖T‖ ^ 2 := by
  have := flux_identity h.1 h.2.1 h.2.2
  simpa using this

/-- In the usual form `|R|² + (q/ω) |T|² = 1`. -/
theorem IsScattering.norm_sq (hω : ω ≠ 0) (h : IsScattering Q ω q R T u u') : ‖R‖ ^ 2 + q / ω * ‖T‖ ^ 2 = 1 := by
  have e := h.flux
  field_simp
  linear_combination -e

/-- **Reflection with loss, total reflection, reflection with gain**: for `ω > 0` and `T ≠ 0`, `|R| < 1`, `|R| = 1`, `|R| > 1`
according as `q > 0`, `q = 0`, `q < 0`. -/
theorem IsScattering.norm_R (hω : 0 < ω) (hT : T ≠ 0) (h : IsScattering Q ω q R T u u') :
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
theorem IsScattering.norm_R_eq_one (hω : ω ≠ 0) (hq : q = 0) (h : IsScattering Q ω q R T u u') : ‖R‖ = 1 := by
  have e := h.flux
  rw [hq, zero_mul] at e
  have h1 : (‖R‖ - 1) * (‖R‖ + 1) = 0 := by
    have := (mul_eq_zero.1 e).resolve_left hω
    linear_combination -this
  have h2 : ‖R‖ + 1 ≠ 0 := by have := norm_nonneg R; linarith
  linarith [(mul_eq_zero.1 h1).resolve_right h2]

/-- **The transmitted amplitude is not zero.** -/
theorem IsScattering.T_ne_zero (hQ : Coefficient Q ω q) (hω : ω ≠ 0) (hq : q ≠ 0) (h : IsScattering Q ω q R T u u') :
    T ≠ 0 := by
  intro hT
  rw [hT] at h
  have hz := eq_zero_of_asymp_atBot hQ.cont hQ.left hq h.1 h.2.1
  have eu : u = fun _ => 0 := funext fun x => (hz x).1
  have eu' : u' = fun _ => 0 := funext fun x => (hz x).2
  have h3 := h.2.2
  rw [eu, eu'] at h3
  exact one_ne_zero (amplitudes_zero hω h3).1

/-! ## Existence and uniqueness -/

/-- No nonzero solution is purely ingoing at `−∞` and purely outgoing at `+∞`. -/
def NoMode (Q : ℝ → ℝ) (ω q : ℝ) : Prop :=
  ∀ (u u' : ℝ → ℂ) (T B : ℂ), Solves Q u u' → Asymp atBot q T 0 u u' → Asymp atTop ω 0 B u u' → T = 0

/-- **For `ω q > 0` there is no such mode**: its flux would have both signs. -/
theorem noMode_of_pos (h : 0 < ω * q) : NoMode Q ω q := by
  intro u u' T B hu hm hp
  have e := flux_identity hu hm hp
  rw [norm_zero] at e
  by_contra hT
  have hT' : 0 < ‖T‖ ^ 2 := by positivity
  have e2 : ω * q * ‖T‖ ^ 2 = -(ω ^ 2 * ‖B‖ ^ 2) := by linear_combination (-ω) * e
  have h1 : 0 < ω * q * ‖T‖ ^ 2 := mul_pos h hT'
  have h2 : 0 ≤ ω ^ 2 * ‖B‖ ^ 2 := by positivity
  linarith

/-- **The coefficients of a scattering solution are unique.** -/
theorem IsScattering.unique (hω : ω ≠ 0) (hN : NoMode Q ω q) (h1 : IsScattering Q ω q R T u u')
    (h2 : IsScattering Q ω q R' T' v v') : R = R' ∧ T = T' := by
  have hs := h1.1.sub h2.1
  have hm := h1.2.1.sub h2.2.1
  have hp := h1.2.2.sub h2.2.2
  rw [sub_self] at hm hp
  have hT : T - T' = 0 := hN _ _ _ _ hs hm hp
  have e := flux_identity hs hm hp
  rw [hT, norm_zero] at e
  have h3 : ‖R - R'‖ ^ 2 = 0 := by
    have : ω * ‖R - R'‖ ^ 2 = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).resolve_left hω
  exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)), sub_eq_zero.1 hT⟩

/-- **A scattering solution exists when there is no mode.** -/
theorem exists_scattering_of_noMode (hQ : Coefficient Q ω q) (hω : ω ≠ 0) (hq : q ≠ 0) (hN : NoMode Q ω q) :
    ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScattering Q ω q R T u u' := by
  obtain ⟨f, f', A, B, hf, hm, hp, -⟩ := exists_ingoing hQ hω hq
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
theorem exists_scattering (hQ : Coefficient Q ω q) (h : 0 < ω * q) :
    ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScattering Q ω q R T u u' :=
  exists_scattering_of_noMode hQ (left_ne_zero_of_mul h.ne') (right_ne_zero_of_mul h.ne') (noMode_of_pos h)

/-! ## The coefficients -/

open Classical in
/-- The reflection coefficient: the `R` of a scattering solution (zero if there is none). -/
def reflCoeff (Q : ℝ → ℝ) (ω q : ℝ) : ℂ :=
  if h : ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScattering Q ω q R T u u' then h.choose else 0

open Classical in
/-- The transmission coefficient: the `T` of the same scattering solution (zero if there is none). -/
def transCoeff (Q : ℝ → ℝ) (ω q : ℝ) : ℂ :=
  if h : ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScattering Q ω q R T u u' then h.choose_spec.choose else 0

theorem exists_isScattering_coeff (h : ∃ (R T : ℂ) (u u' : ℝ → ℂ), IsScattering Q ω q R T u u') :
    ∃ u u' : ℝ → ℂ, IsScattering Q ω q (reflCoeff Q ω q) (transCoeff Q ω q) u u' := by
  unfold reflCoeff transCoeff
  rw [dif_pos h, dif_pos h]
  exact h.choose_spec.choose_spec

/-- Every scattering solution has these coefficients. -/
theorem IsScattering.eq_coeff (hω : ω ≠ 0) (hN : NoMode Q ω q) (h : IsScattering Q ω q R T u u') :
    R = reflCoeff Q ω q ∧ T = transCoeff Q ω q := by
  obtain ⟨v, v', hv⟩ := exists_isScattering_coeff ⟨R, T, u, u', h⟩
  exact h.unique hω hN hv

/-- **The flux identity of the coefficients**: `ω (1 − |R|²) = q |T|²`. -/
theorem flux_coeff (hQ : Coefficient Q ω q) (hω : ω ≠ 0) (hq : q ≠ 0) (hN : NoMode Q ω q) :
    ω * (1 - ‖reflCoeff Q ω q‖ ^ 2) = q * ‖transCoeff Q ω q‖ ^ 2 := by
  obtain ⟨u, u', h⟩ := exists_isScattering_coeff (exists_scattering_of_noMode hQ hω hq hN)
  exact h.flux

end RH.GravityLaw.Greybody
