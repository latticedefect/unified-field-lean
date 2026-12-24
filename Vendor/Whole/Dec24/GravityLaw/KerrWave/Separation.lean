import Vendor.Whole.Dec24.GravityLaw.KerrWave.Contracted

/-!
# The wave equation of the Kerr metric separates

`mode w m R S` is `e^{−iwt} e^{imφ} R(r) S(θ)`; `radialOp` and `angularOp` are Teukolsky's two ordinary differential operators for a
scalar field.

* `sig_mul_waveOpC_mode`: `Σ □(mode) = e^{−iwt} e^{imφ} (S · radialOp R + R · angularOp S)`, and `sig_mul_waveOpC_mode_div` is the same
  with the factor `Φ/(R S)`.
* `separation`: on `r ∈ I`, `θ ∈ J` the mode solves `□Φ = 0` iff there is one constant `K` with `radialOp R = K R` on `I` and
  `angularOp S = −K S` on `J`.

On the proof path: the radial operator found here is the one whose near region is the Casimir of the hidden conformal symmetry.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrWave

open Matrix RH.GravityLaw.Calculus RH.GravityLaw.Horizon Filter
open scoped Topology

variable {M a : ℝ}

/-! ## Products of functions of one coordinate -/

theorem coordPartial_mulC {n : ℕ} {f h : Coord n → ℂ} {p : Coord n} (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) (i : Fin n) :
    coordPartial i (fun q => f q * h q) p = coordPartial i f p * h p + f p * coordPartial i h p := by
  simp [coordPartial, fderiv_fun_mul hf hh]
  ring

theorem coordPartial_const_mulC {n : ℕ} {f : Coord n → ℂ} {p : Coord n} (c : ℂ) (hf : DifferentiableAt ℝ f p) (i : Fin n) :
    coordPartial i (fun q => c * f q) p = c * coordPartial i f p := by
  rw [coordPartial_mulC (differentiableAt_const c) hf, coordPartial_const, zero_mul, zero_add]

/-- `e^{c x}` for a complex `c` and a real `x`. -/
theorem hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (c * x)) (c * Complex.exp (c * x)) x := by
  have h : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
  simpa [mul_comm] using h.cexp

/-- The mode `e^{−iwt} e^{imφ} R(r) S(θ)`. -/
def mode (w m : ℂ) (R S : ℝ → ℂ) (p : Coord 4) : ℂ :=
  Complex.exp (-Complex.I * w * p 0) * Complex.exp (Complex.I * m * p 3) * (R (p 1) * S (p 2))

variable {w m : ℂ} {R S : ℝ → ℂ} {p : Coord 4}

theorem differentiableAt_phase (w m : ℂ) (p : Coord 4) :
    DifferentiableAt ℝ (fun q : Coord 4 => Complex.exp (-Complex.I * w * q 0) * Complex.exp (Complex.I * m * q 3)) p := by
  have h0 : DifferentiableAt ℝ (fun q : Coord 4 => Complex.exp (-Complex.I * w * q 0)) p :=
    DifferentiableAt.comp (f := fun q : Coord 4 => q 0) (g := fun x : ℝ => Complex.exp (-Complex.I * w * x)) p
      (hasDerivAt_cexp_mul _ _).differentiableAt (by fun_prop)
  have h3 : DifferentiableAt ℝ (fun q : Coord 4 => Complex.exp (Complex.I * m * q 3)) p :=
    DifferentiableAt.comp (f := fun q : Coord 4 => q 3) (g := fun x : ℝ => Complex.exp (Complex.I * m * x)) p
      (hasDerivAt_cexp_mul _ _).differentiableAt (by fun_prop)
  exact h0.mul h3

theorem differentiableAt_coord {n : ℕ} {f : ℝ → ℂ} {p : Coord n} (j : Fin n) (hf : DifferentiableAt ℝ f (p j)) :
    DifferentiableAt ℝ (fun q : Coord n => f (q j)) p :=
  DifferentiableAt.comp (f := fun q : Coord n => q j) (g := f) p hf (by fun_prop)

theorem differentiableAt_mode (hR : DifferentiableAt ℝ R (p 1)) (hS : DifferentiableAt ℝ S (p 2)) :
    DifferentiableAt ℝ (mode w m R S) p :=
  (differentiableAt_phase w m p).mul ((differentiableAt_coord 1 hR).mul (differentiableAt_coord 2 hS))

/-- The four partial derivatives of a mode. -/
theorem coordPartial_mode (hR : DifferentiableAt ℝ R (p 1)) (hS : DifferentiableAt ℝ S (p 2)) :
    coordPartial 0 (mode w m R S) p = -Complex.I * w * mode w m R S p ∧
      coordPartial 1 (mode w m R S) p = mode w m (deriv R) S p ∧
      coordPartial 2 (mode w m R S) p = mode w m R (deriv S) p ∧
      coordPartial 3 (mode w m R S) p = Complex.I * m * mode w m R S p := by
  have h0 : DifferentiableAt ℝ (fun q : Coord 4 => Complex.exp (-Complex.I * w * q 0)) p :=
    differentiableAt_coord (f := fun x : ℝ => Complex.exp (-Complex.I * w * x)) 0 (hasDerivAt_cexp_mul _ _).differentiableAt
  have h3 : DifferentiableAt ℝ (fun q : Coord 4 => Complex.exp (Complex.I * m * q 3)) p :=
    differentiableAt_coord (f := fun x : ℝ => Complex.exp (Complex.I * m * x)) 3 (hasDerivAt_cexp_mul _ _).differentiableAt
  have hR' := differentiableAt_coord (p := p) 1 hR
  have hS' := differentiableAt_coord (p := p) 2 hS
  have key : ∀ i, coordPartial i (mode w m R S) p =
      ((if i = 0 then -Complex.I * w * Complex.exp (-Complex.I * w * p 0) else 0) * Complex.exp (Complex.I * m * p 3) +
        Complex.exp (-Complex.I * w * p 0) * (if i = 3 then Complex.I * m * Complex.exp (Complex.I * m * p 3) else 0)) *
          (R (p 1) * S (p 2)) +
      Complex.exp (-Complex.I * w * p 0) * Complex.exp (Complex.I * m * p 3) *
        ((if i = 1 then deriv R (p 1) else 0) * S (p 2) + R (p 1) * (if i = 2 then deriv S (p 2) else 0)) := by
    intro i
    unfold mode
    rw [coordPartial_mulC (h0.fun_mul h3) (hR'.fun_mul hS'), coordPartial_mulC h0 h3, coordPartial_mulC hR' hS',
      coordPartial_coord_fun (fun x : ℝ => Complex.exp (-Complex.I * w * x)) i 0 p,
      coordPartial_coord_fun (fun x : ℝ => Complex.exp (Complex.I * m * x)) i 3 p,
      coordPartial_coord_fun R i 1 p, coordPartial_coord_fun S i 2 p, (hasDerivAt_cexp_mul _ _).deriv,
      (hasDerivAt_cexp_mul _ _).deriv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [key] <;> simp [mode] <;> ring

theorem contDiffAt_coord {n : ℕ} {f : ℝ → ℂ} {p : Coord n} (j : Fin n) (hf : ContDiffAt ℝ 2 f (p j)) :
    ContDiffAt ℝ 2 (fun q : Coord n => f (q j)) p :=
  ContDiffAt.comp (f := fun q : Coord n => q j) (g := f) p hf (by fun_prop)

theorem contDiffAt_cexp_mul (c : ℂ) (x : ℝ) : ContDiffAt ℝ 2 (fun x : ℝ => Complex.exp (c * x)) x :=
  (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt).cexp

theorem contDiffAt_mode (hR : ContDiffAt ℝ 2 R (p 1)) (hS : ContDiffAt ℝ 2 S (p 2)) : ContDiffAt ℝ 2 (mode w m R S) p :=
  ((contDiffAt_coord (f := fun x : ℝ => Complex.exp (-Complex.I * w * x)) 0 (contDiffAt_cexp_mul _ _)).mul
    (contDiffAt_coord (f := fun x : ℝ => Complex.exp (Complex.I * m * x)) 3 (contDiffAt_cexp_mul _ _))).mul
    ((contDiffAt_coord 1 hR).mul (contDiffAt_coord 2 hS))

theorem differentiableAt_deriv {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (h.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))

theorem eventually_mode {P : Coord 4 → Prop} (hR : ContDiffAt ℝ 2 R (p 1)) (hS : ContDiffAt ℝ 2 S (p 2))
    (h : ∀ q : Coord 4, DifferentiableAt ℝ R (q 1) → DifferentiableAt ℝ S (q 2) → P q) : ∀ᶠ q in 𝓝 p, P q := by
  have e1 : ∀ᶠ q : Coord 4 in 𝓝 p, DifferentiableAt ℝ R (q 1) :=
    (continuous_apply (1 : Fin 4)).continuousAt.eventually
      ((hR.eventually (by simp)).mono fun _ hq => hq.differentiableAt (by norm_num))
  have e2 : ∀ᶠ q : Coord 4 in 𝓝 p, DifferentiableAt ℝ S (q 2) :=
    (continuous_apply (2 : Fin 4)).continuousAt.eventually
      ((hS.eventually (by simp)).mono fun _ hq => hq.differentiableAt (by norm_num))
  filter_upwards [e1, e2] with q h1 h2 using h q h1 h2

/-! ## The two ordinary differential operators -/

/-- The radial operator `d/dr(Δ R') + (((r² + a²) w − a m)²/Δ) R`. -/
def radialOp (M a : ℝ) (w m : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (fun x : ℝ => (Del M a x : ℂ) * deriv R x) r +
    (((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * w - a * m) ^ 2 / (Del M a r : ℂ) * R r

/-- The angular operator `(1/sin θ) d/dθ(sin θ S') − (a w sin θ − m/sin θ)² S`. -/
def angularOp (a : ℝ) (w m : ℂ) (S : ℝ → ℂ) (θ : ℝ) : ℂ :=
  1 / (Real.sin θ : ℂ) * deriv (fun x : ℝ => (Real.sin x : ℂ) * deriv S x) θ -
    (a * w * (Real.sin θ : ℂ) - m / (Real.sin θ : ℂ)) ^ 2 * S θ

theorem hasDerivAt_Del (M a r : ℝ) : HasDerivAt (fun x : ℝ => Del M a x) (2 * r - 2 * M) r := by
  have := ((hasDerivAt_pow 2 r).sub ((hasDerivAt_id r).const_mul (2 * M))).add_const (a ^ 2)
  refine this.congr_deriv ?_
  simp

theorem deriv_Del_mul (M a : ℝ) {R : ℝ → ℂ} {r : ℝ} (hR : ContDiffAt ℝ 2 R r) :
    deriv (fun x : ℝ => (Del M a x : ℂ) * deriv R x) r =
      (Del M a r : ℂ) * deriv (deriv R) r + ((2 * r - 2 * M : ℝ) : ℂ) * deriv R r := by
  rw [((hasDerivAt_Del M a r).ofReal_comp.fun_mul (differentiableAt_deriv hR).hasDerivAt).deriv]
  ring

theorem deriv_sin_mul {S : ℝ → ℂ} {θ : ℝ} (hS : ContDiffAt ℝ 2 S θ) :
    deriv (fun x : ℝ => (Real.sin x : ℂ) * deriv S x) θ =
      (Real.sin θ : ℂ) * deriv (deriv S) θ + (Real.cos θ : ℂ) * deriv S θ := by
  rw [((Real.hasDerivAt_sin θ).ofReal_comp.fun_mul (differentiableAt_deriv hS).hasDerivAt).deriv]
  ring

/-- **The Kerr wave operator on a mode**: `Σ □Φ = e^{−iwt} e^{imφ} (S · radialOp R + R · angularOp S)`. -/
theorem sig_mul_waveOpC_mode (hp : p ∈ kerrDomain M a) (hR : ContDiffAt ℝ 2 R (p 1)) (hS : ContDiffAt ℝ 2 S (p 2)) :
    (Sig a (p 1) (p 2) : ℂ) * waveOpC (kerrBL M a) (mode w m R S) p =
      Complex.exp (-Complex.I * w * p 0) * Complex.exp (Complex.I * m * p 3) *
        (S (p 2) * radialOp M a w m R (p 1) + R (p 1) * angularOp a w m S (p 2)) := by
  obtain ⟨-, hD, hs⟩ := id hp
  have dR := hR.differentiableAt (by norm_num)
  have dS := hS.differentiableAt (by norm_num)
  have dM := differentiableAt_mode (w := w) (m := m) dR dS
  obtain ⟨m0, m1, m2, m3⟩ := coordPartial_mode (w := w) (m := m) dR dS
  have e0 : coordPartial 0 (mode w m R S) =ᶠ[𝓝 p] fun q => -Complex.I * w * mode w m R S q :=
    eventually_mode hR hS fun q h1 h2 => (coordPartial_mode h1 h2).1
  have e1 : coordPartial 1 (mode w m R S) =ᶠ[𝓝 p] mode w m (deriv R) S :=
    eventually_mode hR hS fun q h1 h2 => (coordPartial_mode h1 h2).2.1
  have e2 : coordPartial 2 (mode w m R S) =ᶠ[𝓝 p] mode w m R (deriv S) :=
    eventually_mode hR hS fun q h1 h2 => (coordPartial_mode h1 h2).2.2.1
  have e3 : coordPartial 3 (mode w m R S) =ᶠ[𝓝 p] fun q => Complex.I * m * mode w m R S q :=
    eventually_mode hR hS fun q h1 h2 => (coordPartial_mode h1 h2).2.2.2
  rw [sig_mul_waveOpC hp (contDiffAt_mode hR hS), coordPartial_congr e0, coordPartial_congr e1, coordPartial_congr e2,
    coordPartial_congr e3, coordPartial_congr e3, coordPartial_const_mulC _ dM, coordPartial_const_mulC _ dM,
    coordPartial_const_mulC _ dM, (coordPartial_mode (differentiableAt_deriv hR) dS).2.1,
    (coordPartial_mode dR (differentiableAt_deriv hS)).2.2.1, m0, m1, m2, m3, radialOp, angularOp, deriv_Del_mul M a hR,
    deriv_sin_mul hS]
  have hD' : (Del M a (p 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
  have hs' : (Real.sin (p 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have hDe : 2 * (M : ℂ) * (p 1 : ℂ) = (p 1 : ℂ) ^ 2 + (a : ℂ) ^ 2 - (Del M a (p 1) : ℂ) := by unfold Del; push_cast; ring
  simp only [mode]
  push_cast at *
  generalize (Del M a (p 1) : ℂ) = Δ at *
  generalize Complex.sin (p 2 : ℂ) = s at *
  generalize Complex.cos (p 2 : ℂ) = c at *
  generalize Complex.exp (-Complex.I * w * p 0) = E at *
  generalize Complex.exp (Complex.I * m * p 3) = F at *
  generalize (p 1 : ℂ) = r at *
  rw [show 4 * (M : ℂ) * a * r = 2 * a * (r ^ 2 + a ^ 2 - Δ) by rw [← hDe]; ring]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The same with the factor `Φ/(R S)`, where `R` and `S` do not vanish. -/
theorem sig_mul_waveOpC_mode_div (hp : p ∈ kerrDomain M a) (hR : ContDiffAt ℝ 2 R (p 1)) (hS : ContDiffAt ℝ 2 S (p 2))
    (hR0 : R (p 1) ≠ 0) (hS0 : S (p 2) ≠ 0) :
    (Sig a (p 1) (p 2) : ℂ) * waveOpC (kerrBL M a) (mode w m R S) p =
      mode w m R S p / (R (p 1) * S (p 2)) *
        (S (p 2) * radialOp M a w m R (p 1) + R (p 1) * angularOp a w m S (p 2)) := by
  rw [sig_mul_waveOpC_mode hp hR hS, mode, mul_div_assoc, div_self (mul_ne_zero hR0 hS0), mul_one]

/-- The mode solves the wave equation at `p` iff `S · radialOp R + R · angularOp S = 0` there. -/
theorem waveOpC_mode_eq_zero_iff (hp : p ∈ kerrDomain M a) (hR : ContDiffAt ℝ 2 R (p 1)) (hS : ContDiffAt ℝ 2 S (p 2)) :
    waveOpC (kerrBL M a) (mode w m R S) p = 0 ↔
      S (p 2) * radialOp M a w m R (p 1) + R (p 1) * angularOp a w m S (p 2) = 0 := by
  have h := sig_mul_waveOpC_mode (w := w) (m := m) hp hR hS
  have hS' : (Sig a (p 1) (p 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.1
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hS'

/-- **Separation of the wave equation of the Kerr metric.** Let `I × J` be a set of `(r, θ)` in the Boyer–Lindquist domain on which `R`
and `S` are `C²`, with `R ≠ 0` at one point of `I` and `S ≠ 0` at one point of `J`. The mode solves `□Φ = 0` at every point with `r ∈ I`,
`θ ∈ J` iff there is a constant `K` with `radialOp R = K R` on `I` and `angularOp S = −K S` on `J`. -/
theorem separation {I J : Set ℝ} (hdom : ∀ r ∈ I, ∀ θ ∈ J, Sig a r θ ≠ 0 ∧ Del M a r ≠ 0 ∧ Real.sin θ ≠ 0)
    (hR : ∀ r ∈ I, ContDiffAt ℝ 2 R r) (hS : ∀ θ ∈ J, ContDiffAt ℝ 2 S θ) (hR0 : ∃ r ∈ I, R r ≠ 0) (hS0 : ∃ θ ∈ J, S θ ≠ 0) :
    (∀ p : Coord 4, p 1 ∈ I → p 2 ∈ J → waveOpC (kerrBL M a) (mode w m R S) p = 0) ↔
      ∃ K : ℂ, (∀ r ∈ I, radialOp M a w m R r = K * R r) ∧ ∀ θ ∈ J, angularOp a w m S θ = -K * S θ := by
  have pt : (∀ p : Coord 4, p 1 ∈ I → p 2 ∈ J → waveOpC (kerrBL M a) (mode w m R S) p = 0) ↔
      ∀ r ∈ I, ∀ θ ∈ J, S θ * radialOp M a w m R r + R r * angularOp a w m S θ = 0 := by
    constructor
    · intro h r hr θ hθ
      have hp : (![0, r, θ, 0] : Coord 4) ∈ kerrDomain M a := hdom r hr θ hθ
      exact (waveOpC_mode_eq_zero_iff hp (hR r hr) (hS θ hθ)).1 (h ![0, r, θ, 0] hr hθ)
    · intro h p h1 h2
      exact (waveOpC_mode_eq_zero_iff (hdom _ h1 _ h2) (hR _ h1) (hS _ h2)).2 (h _ h1 _ h2)
  rw [pt]
  obtain ⟨r₀, hr₀, hRr⟩ := hR0
  obtain ⟨θ₀, hθ₀, hSθ⟩ := hS0
  constructor
  · intro h
    refine ⟨radialOp M a w m R r₀ / R r₀, fun r hr => ?_, fun θ hθ => ?_⟩
    · have h1 := h r hr θ₀ hθ₀
      have h2 := h r₀ hr₀ θ₀ hθ₀
      have h3 : S θ₀ * (radialOp M a w m R r * R r₀ - radialOp M a w m R r₀ * R r) = 0 := by
        linear_combination R r₀ * h1 - R r * h2
      have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hSθ)
      field_simp
      exact h4
    · have h1 := h r₀ hr₀ θ hθ
      field_simp
      linear_combination h1
  · rintro ⟨K, h1, h2⟩ r hr θ hθ
    rw [h1 r hr, h2 θ hθ]
    ring

/-- The separation theorem with `R` and `S` nowhere zero on nonempty sets. -/
theorem separation_of_ne_zero {I J : Set ℝ} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hdom : ∀ r ∈ I, ∀ θ ∈ J, Sig a r θ ≠ 0 ∧ Del M a r ≠ 0 ∧ Real.sin θ ≠ 0)
    (hR : ∀ r ∈ I, ContDiffAt ℝ 2 R r) (hS : ∀ θ ∈ J, ContDiffAt ℝ 2 S θ) (hR0 : ∀ r ∈ I, R r ≠ 0) (hS0 : ∀ θ ∈ J, S θ ≠ 0) :
    (∀ p : Coord 4, p 1 ∈ I → p 2 ∈ J → waveOpC (kerrBL M a) (mode w m R S) p = 0) ↔
      ∃ K : ℂ, (∀ r ∈ I, radialOp M a w m R r = K * R r) ∧ ∀ θ ∈ J, angularOp a w m S θ = -K * S θ :=
  separation hdom hR hS (hI.imp fun r hr => ⟨hr, hR0 r hr⟩) (hJ.imp fun θ hθ => ⟨hθ, hS0 θ hθ⟩)

end RH.GravityLaw.KerrWave
