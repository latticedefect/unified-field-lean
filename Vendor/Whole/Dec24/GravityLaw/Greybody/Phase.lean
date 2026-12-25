import Vendor.Whole.Dec24.GravityLaw.Greybody.Wronskian

/-!
# The flux identity with a reference phase

`Wronskian.lean` compares a solution of `u″ + Q u = 0` with the plane waves `e^{∓ipx}`. That is the right comparison when `Q − p²`
is integrable. When `Q − p²` decays only like `1/x` (the extremal hole at its horizon; the transformed equation of the
mode-stability proof at infinity) the solutions are `e^{∓iθ(x)}` with a phase `θ` that is not linear, and the comparison is with
those.

* `ph t = e^{it}`; `pwave θ A B = A e^{−iθ} + B e^{iθ}`; `pwave' θ p A B = −ip A e^{−iθ} + ip B e^{iθ}`.
* `AsympP l θ p A B u u′`: along `l`, `u − pwave θ A B → 0` and `u′ − pwave' θ p A B → 0`. Here `p` is the limit of `θ′`; the
  definition does not mention `θ′`. With `θ x = p x` it is `Asymp l p A B u u′` (`asympP_linear`).
* `wronP_tendsto`: the Wronskian of two such solutions tends to `2ip (A D − B C)`, for any real function `θ`.
* `reciprocityP`, `flux_identityP`: the identities of `Wronskian.lean`, with a phase `θm` at `−∞` and a phase `θp` at `+∞`. Nothing
  is assumed about the phases.
* `AsympP.congr_phase`: phases that agree eventually give the same statement. `AsympP.of_phase_tendsto`: if `θ₂ − θ₁ → c`, the
  amplitudes for `θ₁` are those for `θ₂` times `e^{∓ic}`; so a change of phase by a function with a limit changes `T` by a factor of
  modulus one and leaves `|T|` alone.

On the proof path: `PhaseLine.lean` builds reflection and transmission on these, `PhaseJost.lean` the solutions; the extremal
hole and the Whiting transform use them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set Complex
open scoped ComplexConjugate
open RH.BilliardBound (wron)
open RH.GravityLaw.Bogoliubov (outProfile)

/-! ## The unit phase -/

/-- `e^{it}`. -/
def ph (t : ℝ) : ℂ := Complex.exp (I * t)

theorem norm_ph (t : ℝ) : ‖ph t‖ = 1 := by
  rw [ph, mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

theorem ph_neg_mul (t : ℝ) : ph (-t) * ph t = 1 := by
  rw [ph, ph, ← Complex.exp_add]; simp

theorem ph_add (s t : ℝ) : ph (s + t) = ph s * ph t := by
  rw [ph, ph, ph, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ph_zero : ph 0 = 1 := by simp [ph]

theorem ph_ne_zero (t : ℝ) : ph t ≠ 0 := Complex.exp_ne_zero _

theorem conj_ph (t : ℝ) : conj (ph t) = ph (-t) := by
  rw [ph, ph, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem ph_continuous : Continuous ph := by unfold ph; fun_prop

theorem outProfile_eq_ph (p x : ℝ) : outProfile p x = ph (p * x) := by
  rw [outProfile, ph]; congr 1; push_cast; ring

/-- If `θ′ = k` at `x` then `(e^{iθ})′ = i k e^{iθ}` there. -/
theorem ph_comp_hasDerivAt {θ : ℝ → ℝ} {k x : ℝ} (h : HasDerivAt θ k x) :
    HasDerivAt (fun y => ph (θ y)) (I * k * ph (θ x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => I * ((θ y : ℝ) : ℂ)) (I * k) x := by
    simpa using (h.ofReal_comp).const_mul I
  have h2 := h1.cexp
  unfold ph
  refine h2.congr_deriv ?_
  ring

/-! ## Waves with a phase -/

/-- `A e^{−iθ(x)} + B e^{iθ(x)}`. -/
def pwave (θ : ℝ → ℝ) (A B : ℂ) (x : ℝ) : ℂ := A * ph (-(θ x)) + B * ph (θ x)

/-- `−ip A e^{−iθ(x)} + ip B e^{iθ(x)}`: the derivative of `pwave θ A B` where `θ′ = p`. -/
def pwave' (θ : ℝ → ℝ) (p : ℝ) (A B : ℂ) (x : ℝ) : ℂ := -(I * p) * A * ph (-(θ x)) + I * p * B * ph (θ x)

theorem pwave_linear (p : ℝ) (A B : ℂ) : pwave (fun x => p * x) A B = wave p A B := by
  funext x
  simp only [pwave, wave, outProfile_eq_ph, neg_mul]

theorem pwave'_linear (p : ℝ) (A B : ℂ) : pwave' (fun x => p * x) p A B = wave' p A B := by
  funext x
  simp only [pwave', wave', outProfile_eq_ph, neg_mul]

theorem norm_pwave_le (θ : ℝ → ℝ) (A B : ℂ) (x : ℝ) : ‖pwave θ A B x‖ ≤ ‖A‖ + ‖B‖ := by
  unfold pwave
  refine (norm_add_le _ _).trans ?_
  simp [norm_ph]

theorem norm_pwave'_le (θ : ℝ → ℝ) (p : ℝ) (A B : ℂ) (x : ℝ) : ‖pwave' θ p A B x‖ ≤ |p| * (‖A‖ + ‖B‖) := by
  unfold pwave'
  refine (norm_add_le _ _).trans ?_
  simp [norm_ph]
  ring_nf
  exact le_refl _

theorem pwave_add (θ : ℝ → ℝ) (A B C D : ℂ) (x : ℝ) : pwave θ (A + C) (B + D) x = pwave θ A B x + pwave θ C D x := by
  unfold pwave; ring

theorem pwave'_add (θ : ℝ → ℝ) (p : ℝ) (A B C D : ℂ) (x : ℝ) :
    pwave' θ p (A + C) (B + D) x = pwave' θ p A B x + pwave' θ p C D x := by
  unfold pwave'; ring

theorem pwave_mul (θ : ℝ → ℝ) (c A B : ℂ) (x : ℝ) : pwave θ (c * A) (c * B) x = c * pwave θ A B x := by
  unfold pwave; ring

theorem pwave'_mul (θ : ℝ → ℝ) (p : ℝ) (c A B : ℂ) (x : ℝ) : pwave' θ p (c * A) (c * B) x = c * pwave' θ p A B x := by
  unfold pwave'; ring

/-- The Wronskian of two waves with the same phase is constant, for any real function `θ`. -/
theorem pwave_wron (θ : ℝ → ℝ) (p : ℝ) (A B C D : ℂ) (x : ℝ) :
    pwave θ A B x * pwave' θ p C D x - pwave' θ p A B x * pwave θ C D x = 2 * I * p * (A * D - B * C) := by
  have h := ph_neg_mul (θ x)
  unfold pwave pwave'
  linear_combination (2 * I * p * (A * D - B * C)) * h

/-! ## Behaviour along a filter -/

/-- `u ~ A e^{−iθ} + B e^{iθ}` along `l`, and `u′ ~ −ip A e^{−iθ} + ip B e^{iθ}`. -/
def AsympP (l : Filter ℝ) (θ : ℝ → ℝ) (p : ℝ) (A B : ℂ) (u u' : ℝ → ℂ) : Prop :=
  Tendsto (fun x => u x - pwave θ A B x) l (𝓝 0) ∧ Tendsto (fun x => u' x - pwave' θ p A B x) l (𝓝 0)

variable {Q : ℝ → ℝ} {u u' v v' : ℝ → ℂ} {l : Filter ℝ} {θ : ℝ → ℝ} {p : ℝ} {A B C D : ℂ}

/-- With the linear phase `θ x = p x` this is the plane-wave statement. -/
theorem asympP_linear : AsympP l (fun x => p * x) p A B u u' ↔ Asymp l p A B u u' := by
  unfold AsympP Asymp
  rw [pwave_linear, pwave'_linear]

theorem AsympP.add (hu : AsympP l θ p A B u u') (hv : AsympP l θ p C D v v') :
    AsympP l θ p (A + C) (B + D) (fun x => u x + v x) (fun x => u' x + v' x) := by
  constructor
  · have := hu.1.add hv.1
    rw [add_zero] at this
    exact this.congr fun x => by rw [pwave_add]; ring
  · have := hu.2.add hv.2
    rw [add_zero] at this
    exact this.congr fun x => by rw [pwave'_add]; ring

theorem AsympP.const_mul (hu : AsympP l θ p A B u u') (c : ℂ) :
    AsympP l θ p (c * A) (c * B) (fun x => c * u x) (fun x => c * u' x) := by
  constructor
  · have := hu.1.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by rw [pwave_mul]; ring
  · have := hu.2.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by rw [pwave'_mul]; ring

theorem AsympP.sub (hu : AsympP l θ p A B u u') (hv : AsympP l θ p C D v v') :
    AsympP l θ p (A - C) (B - D) (fun x => u x - v x) (fun x => u' x - v' x) := by
  have h := hu.add (hv.const_mul (-1))
  have e1 : A + -1 * C = A - C := by ring
  have e2 : B + -1 * D = B - D := by ring
  rw [e1, e2] at h
  constructor
  · exact h.1.congr fun x => by ring
  · exact h.2.congr fun x => by ring

/-- The conjugate of `A e^{−iθ} + B e^{iθ}` is `B̄ e^{−iθ} + Ā e^{iθ}`. -/
theorem AsympP.conj (h : AsympP l θ p A B u u') :
    AsympP l θ p (conj B) (conj A) (fun x => conj (u x)) (fun x => conj (u' x)) := by
  constructor
  · have := (Complex.continuous_conj.tendsto 0).comp h.1
    simp only [map_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp_apply, pwave, map_sub, map_add, map_mul, conj_ph, neg_neg]
    ring
  · have := (Complex.continuous_conj.tendsto 0).comp h.2
    simp only [map_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp_apply, pwave', map_sub, map_add, map_mul, map_neg, conj_ph, neg_neg,
      Complex.conj_I, Complex.conj_ofReal]
    ring

/-- The waves themselves. -/
theorem asympP_pwave (l : Filter ℝ) (θ : ℝ → ℝ) (p : ℝ) (A B : ℂ) : AsympP l θ p A B (pwave θ A B) (pwave' θ p A B) :=
  ⟨by simpa using tendsto_const_nhds, by simpa using tendsto_const_nhds⟩

/-- The statement depends on the functions only along the filter. -/
theorem AsympP.congr {w w' : ℝ → ℂ} (h : AsympP l θ p A B u u') (hu : u =ᶠ[l] w) (hu' : u' =ᶠ[l] w') :
    AsympP l θ p A B w w' :=
  ⟨h.1.congr' (hu.mono fun x hx => by rw [hx]), h.2.congr' (hu'.mono fun x hx => by rw [hx])⟩

/-- Phases that agree along the filter give the same statement. -/
theorem AsympP.congr_phase {θ₂ : ℝ → ℝ} (h : AsympP l θ p A B u u') (hθ : θ =ᶠ[l] θ₂) : AsympP l θ₂ p A B u u' :=
  ⟨h.1.congr' (hθ.mono fun x hx => by simp only [pwave, hx]),
    h.2.congr' (hθ.mono fun x hx => by simp only [pwave', hx])⟩

/-- **Change of phase.** If `θ₂ − θ₁ → c` along `l` and `u ~ A e^{−iθ₂} + B e^{iθ₂}`, then `u ~ A e^{−ic} e^{−iθ₁} + B e^{ic} e^{iθ₁}`:
a phase is fixed only up to a function with a limit, and changing it multiplies the amplitudes by numbers of modulus one. -/
theorem AsympP.of_phase_tendsto {θ₁ θ₂ : ℝ → ℝ} {c : ℝ} (h : AsympP l θ₂ p A B u u')
    (hc : Tendsto (fun x => θ₂ x - θ₁ x) l (𝓝 c)) : AsympP l θ₁ p (A * ph (-c)) (B * ph c) u u' := by
  have hp : Tendsto (fun x => ph (θ₂ x - θ₁ x) - ph c) l (𝓝 0) := by
    have := (ph_continuous.tendsto c).comp hc
    simpa using this.sub_const (ph c)
  have hm : Tendsto (fun x => ph (-(θ₂ x - θ₁ x)) - ph (-c)) l (𝓝 0) := by
    have := (ph_continuous.tendsto (-c)).comp hc.neg
    simpa using this.sub_const (ph (-c))
  have bd : ∀ s : ℝ → ℝ, IsBoundedUnder (· ≤ ·) l (norm ∘ fun x => ph (s x)) := fun s =>
    isBoundedUnder_of ⟨1, fun x => by simp [norm_ph]⟩
  -- the two phase factors
  have e1 : Tendsto (fun x => ph (θ₂ x) - ph c * ph (θ₁ x)) l (𝓝 0) := by
    have := hp.zero_mul_isBoundedUnder_le (bd θ₁)
    refine this.congr fun x => ?_
    have : θ₂ x = (θ₂ x - θ₁ x) + θ₁ x := by ring
    conv_rhs => rw [this, ph_add]
    ring
  have e2 : Tendsto (fun x => ph (-(θ₂ x)) - ph (-c) * ph (-(θ₁ x))) l (𝓝 0) := by
    have := hm.zero_mul_isBoundedUnder_le (bd fun x => -(θ₁ x))
    refine this.congr fun x => ?_
    have : -(θ₂ x) = -(θ₂ x - θ₁ x) + -(θ₁ x) := by ring
    conv_rhs => rw [this, ph_add]
    ring
  constructor
  · have := (h.1.add (e2.const_mul A)).add (e1.const_mul B)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    unfold pwave; ring
  · have := (h.2.add (e2.const_mul (-(I * p) * A))).add (e1.const_mul (I * p * B))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    unfold pwave'; ring

/-- **The Wronskian of two solutions with wave behaviour along `l`** tends to `2ip (A D − B C)`, whatever the phase. -/
theorem wronP_tendsto {f f' g g' : ℝ → ℂ} (hf : AsympP l θ p A B f f') (hg : AsympP l θ p C D g g') :
    Tendsto (wron f f' g g') l (𝓝 (2 * I * p * (A * D - B * C))) := by
  have b1 : ∀ (A B : ℂ), IsBoundedUnder (· ≤ ·) l (norm ∘ pwave θ A B) := fun A B =>
    isBoundedUnder_of ⟨‖A‖ + ‖B‖, fun x => norm_pwave_le θ A B x⟩
  have b2 : ∀ (A B : ℂ), IsBoundedUnder (· ≤ ·) l (norm ∘ pwave' θ p A B) := fun A B =>
    isBoundedUnder_of ⟨|p| * (‖A‖ + ‖B‖), fun x => norm_pwave'_le θ p A B x⟩
  have h1 := prod_lim hf.1 hg.2 (b1 A B) (b2 C D)
  have h2 := prod_lim hf.2 hg.1 (b2 A B) (b1 C D)
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  have h4 : Tendsto (fun x => wron f f' g g' x - 2 * I * p * (A * D - B * C)) l (𝓝 0) :=
    h3.congr fun x => by
      rw [← pwave_wron θ p A B C D x]; unfold wron; ring
  simpa using h4.add_const (2 * I * p * (A * D - B * C))

/-! ## The flux identity -/

/-- **Reciprocity with phases**: for two solutions with wave behaviour at both ends, `ω (A₁ B₂ − B₁ A₂) = q (C₁ D₂ − D₁ C₂)`. -/
theorem reciprocityP {θm θp : ℝ → ℝ} {ω q : ℝ} {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℂ} {f f' g g' : ℝ → ℂ} (hf : Solves Q f f')
    (hg : Solves Q g g') (hfm : AsympP atBot θm q C₁ D₁ f f') (hfp : AsympP atTop θp ω A₁ B₁ f f')
    (hgm : AsympP atBot θm q C₂ D₂ g g') (hgp : AsympP atTop θp ω A₂ B₂ g g') :
    (ω : ℂ) * (A₁ * B₂ - B₁ * A₂) = q * (C₁ * D₂ - D₁ * C₂) := by
  have c : ∀ x, wron f f' g g' x = wron f f' g g' 0 := fun x => wron_const hf hg x 0
  have e1 := tendsto_nhds_unique ((wronP_tendsto hfp hgp).congr c) tendsto_const_nhds
  have e2 := tendsto_nhds_unique ((wronP_tendsto hfm hgm).congr c) tendsto_const_nhds
  have e := e1.trans e2.symm
  have hI : (2 * I : ℂ) ≠ 0 := by simp
  apply mul_left_cancel₀ hI
  linear_combination e

/-- **The flux identity with phases.** If `u ~ C e^{−iθm} + D e^{iθm}` at `−∞` (wavenumber `q`) and `u ~ A e^{−iθp} + B e^{iθp}` at
`+∞` (wavenumber `ω`), then `ω (|A|² − |B|²) = q (|C|² − |D|²)`. -/
theorem flux_identityP {θm θp : ℝ → ℝ} {ω q : ℝ} (hu : Solves Q u u') (hm : AsympP atBot θm q C D u u')
    (hp : AsympP atTop θp ω A B u u') : ω * (‖A‖ ^ 2 - ‖B‖ ^ 2) = q * (‖C‖ ^ 2 - ‖D‖ ^ 2) := by
  have e := reciprocityP hu hu.conj hm hp hm.conj hp.conj
  simp only [Complex.mul_conj'] at e
  have e' : ((ω * (‖A‖ ^ 2 - ‖B‖ ^ 2) : ℝ) : ℂ) = ((q * (‖C‖ ^ 2 - ‖D‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination e
  exact_mod_cast e'

end RH.GravityLaw.Greybody
