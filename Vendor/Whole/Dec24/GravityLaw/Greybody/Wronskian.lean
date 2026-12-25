import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Modes
import Vendor.Whole.Dec22.HartnollAdelic.BesselUnique

/-!
# The flux identity of a wave on the line

For `u″ + Q u = 0` on the line with `Q` real (`Solves`), the Wronskian of two solutions is constant (`wron_const`; the Wronskian is the
tree's `RH.BilliardBound.wron`). A solution that behaves as `A e^{−ipx} + B e^{ipx}` along a filter, with its derivative (`Asymp`; the
waves are the tree's `Bogoliubov.outProfile`), has the Wronskian `2ip (A D − B C)` there against a second such solution
(`wron_tendsto`). Comparing the two ends:

* `reciprocity`: for any two solutions with wave behaviour at both ends, `ω (A₁ B₂ − B₁ A₂) = q (C₁ D₂ − D₁ C₂)`.
* `flux_identity`: for a solution and its conjugate: if `u ~ C e^{−iqx} + D e^{iqx}` at `−∞` and `u ~ A e^{−iωx} + B e^{iωx}` at `+∞`,
  then `ω (|A|² − |B|²) = q (|C|² − |D|²)`.

Nothing is assumed about `Q` besides being real, and nothing about `ω`, `q`: the identity holds at `q = 0` too.

On the proof path: `Greybody.lean` applies this to the radial equation of Kerr (`Bogoliubov.kerr_mode`), `ω` the frequency at infinity
and `q = ω − mΩ₊` the frequency at the horizon.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Filter Topology Set Complex
open scoped ComplexConjugate
open RH.BilliardBound (wron)
open RH.GravityLaw.Bogoliubov (outProfile norm_outProfile outProfile_deriv)

/-! ## Solutions and their Wronskian -/

/-- `u″ + Q u = 0` on the line, with `u′` the derivative of `u`. -/
def Solves (Q : ℝ → ℝ) (u u' : ℝ → ℂ) : Prop :=
  ∀ x, HasDerivAt u (u' x) x ∧ HasDerivAt u' (-((Q x : ℂ) * u x)) x

variable {Q : ℝ → ℝ} {u u' v v' : ℝ → ℂ}

theorem Solves.add (hu : Solves Q u u') (hv : Solves Q v v') :
    Solves Q (fun x => u x + v x) (fun x => u' x + v' x) := fun x =>
  ⟨(hu x).1.fun_add (hv x).1, ((hu x).2.fun_add (hv x).2).congr_deriv (by ring)⟩

theorem Solves.const_mul (hu : Solves Q u u') (c : ℂ) :
    Solves Q (fun x => c * u x) (fun x => c * u' x) := fun x =>
  ⟨(hu x).1.const_mul c, ((hu x).2.const_mul c).congr_deriv (by ring)⟩

theorem Solves.sub (hu : Solves Q u u') (hv : Solves Q v v') :
    Solves Q (fun x => u x - v x) (fun x => u' x - v' x) := fun x =>
  ⟨(hu x).1.fun_sub (hv x).1, ((hu x).2.fun_sub (hv x).2).congr_deriv (by ring)⟩

/-- The conjugate of a solution is a solution: `Q` is real. -/
theorem Solves.conj (hu : Solves Q u u') :
    Solves Q (fun x => conj (u x)) (fun x => conj (u' x)) := fun x =>
  ⟨(hu x).1.star, ((hu x).2.star).congr_deriv (by
    simp only [← starRingEnd_apply, map_neg, map_mul, Complex.conj_ofReal])⟩

/-- **The Wronskian of two solutions is constant.** -/
theorem wron_const {f f' g g' : ℝ → ℂ} (hf : Solves Q f f') (hg : Solves Q g g') (x y : ℝ) :
    wron f f' g g' x = wron f f' g g' y := by
  have hd : ∀ t, HasDerivAt (wron f f' g g') 0 t := fun t => by
    have h := ((hf t).1.fun_mul (hg t).2).fun_sub ((hf t).2.fun_mul (hg t).1)
    exact h.congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x y

/-- If the Wronskians of a pair `(h, h′)` against two pairs `(f, f′)`, `(g, g′)` vanish at a point where the Wronskian of those two
is not zero, then `h` and `h′` vanish at that point. -/
theorem eq_zero_of_wron_eq_zero {f f' g g' h h' : ℝ → ℂ} {x : ℝ} (hW : wron f f' g g' x ≠ 0)
    (h1 : wron h h' f f' x = 0) (h2 : wron h h' g g' x = 0) : h x = 0 ∧ h' x = 0 := by
  unfold wron at hW h1 h2
  constructor
  · apply (mul_eq_zero.1 _).resolve_right hW
    linear_combination (f x) * h2 - (g x) * h1
  · apply (mul_eq_zero.1 _).resolve_right hW
    linear_combination (f' x) * h2 - (g' x) * h1

/-! ## Waves -/

/-- The two waves of frequency `p`: `A e^{−ipx} + B e^{ipx}`. With the time factor `e^{−iωt}` the first travels to the left (towards
the horizon), the second to the right (towards infinity). -/
def wave (p : ℝ) (A B : ℂ) (x : ℝ) : ℂ := A * outProfile (-p) x + B * outProfile p x

/-- Its derivative, `−ip A e^{−ipx} + ip B e^{ipx}`. -/
def wave' (p : ℝ) (A B : ℂ) (x : ℝ) : ℂ := -(I * p) * A * outProfile (-p) x + I * p * B * outProfile p x

theorem outProfile_hasDerivAt (p x : ℝ) : HasDerivAt (outProfile p) (I * p * outProfile p x) x := by
  have : DifferentiableAt ℝ (outProfile p) x := by unfold outProfile; fun_prop
  have h := this.hasDerivAt; rwa [outProfile_deriv] at h

theorem outProfile_mul (p x : ℝ) : outProfile (-p) x * outProfile p x = 1 := by
  rw [outProfile, outProfile, ← Complex.exp_add]; simp

theorem conj_outProfile (p x : ℝ) : conj (outProfile p x) = outProfile (-p) x := by
  rw [outProfile, outProfile, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

theorem outProfile_continuous (p : ℝ) : Continuous (outProfile p) := by unfold outProfile; fun_prop

theorem norm_wave_le (p : ℝ) (A B : ℂ) (x : ℝ) : ‖wave p A B x‖ ≤ ‖A‖ + ‖B‖ := by
  unfold wave
  refine (norm_add_le _ _).trans ?_
  simp [norm_outProfile]

theorem norm_wave'_le (p : ℝ) (A B : ℂ) (x : ℝ) : ‖wave' p A B x‖ ≤ |p| * (‖A‖ + ‖B‖) := by
  unfold wave'
  refine (norm_add_le _ _).trans ?_
  simp [norm_outProfile]
  ring_nf
  exact le_refl _

theorem wave_add (p : ℝ) (A B C D : ℂ) (x : ℝ) : wave p (A + C) (B + D) x = wave p A B x + wave p C D x := by
  unfold wave; ring

theorem wave'_add (p : ℝ) (A B C D : ℂ) (x : ℝ) : wave' p (A + C) (B + D) x = wave' p A B x + wave' p C D x := by
  unfold wave'; ring

theorem wave_mul (p : ℝ) (c A B : ℂ) (x : ℝ) : wave p (c * A) (c * B) x = c * wave p A B x := by
  unfold wave; ring

theorem wave'_mul (p : ℝ) (c A B : ℂ) (x : ℝ) : wave' p (c * A) (c * B) x = c * wave' p A B x := by
  unfold wave'; ring

/-- The waves solve the free equation `u″ + p² u = 0`. -/
theorem wave_solves (p : ℝ) (A B : ℂ) : Solves (fun _ => p ^ 2) (wave p A B) (wave' p A B) := fun x => by
  have em := outProfile_hasDerivAt (-p) x
  have ep := outProfile_hasDerivAt p x
  constructor
  · refine ((em.const_mul A).fun_add (ep.const_mul B)).congr_deriv ?_
    unfold wave'; push_cast; ring
  · refine ((em.const_mul (-(I * p) * A)).fun_add (ep.const_mul (I * p * B))).congr_deriv ?_
    unfold wave; push_cast
    linear_combination ((p : ℂ) ^ 2 * (A * outProfile (-p) x + B * outProfile p x)) * I_sq

/-- The Wronskian of two waves of the same frequency. -/
theorem wave_wron (p : ℝ) (A B C D : ℂ) (x : ℝ) :
    wave p A B x * wave' p C D x - wave' p A B x * wave p C D x = 2 * I * p * (A * D - B * C) := by
  have h := outProfile_mul p x
  unfold wave wave'
  linear_combination (2 * I * p * (A * D - B * C)) * h

/-! ## Behaviour along a filter -/

/-- `u ~ A e^{−ipx} + B e^{ipx}` along `l`, together with its derivative. -/
def Asymp (l : Filter ℝ) (p : ℝ) (A B : ℂ) (u u' : ℝ → ℂ) : Prop :=
  Tendsto (fun x => u x - wave p A B x) l (𝓝 0) ∧ Tendsto (fun x => u' x - wave' p A B x) l (𝓝 0)

variable {l : Filter ℝ} {p : ℝ} {A B C D : ℂ}

theorem Asymp.add (hu : Asymp l p A B u u') (hv : Asymp l p C D v v') :
    Asymp l p (A + C) (B + D) (fun x => u x + v x) (fun x => u' x + v' x) := by
  constructor
  · have := hu.1.add hv.1
    rw [add_zero] at this
    exact this.congr fun x => by rw [wave_add]; ring
  · have := hu.2.add hv.2
    rw [add_zero] at this
    exact this.congr fun x => by rw [wave'_add]; ring

theorem Asymp.const_mul (hu : Asymp l p A B u u') (c : ℂ) :
    Asymp l p (c * A) (c * B) (fun x => c * u x) (fun x => c * u' x) := by
  constructor
  · have := hu.1.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by rw [wave_mul]; ring
  · have := hu.2.const_mul c
    rw [mul_zero] at this
    exact this.congr fun x => by rw [wave'_mul]; ring

theorem Asymp.sub (hu : Asymp l p A B u u') (hv : Asymp l p C D v v') :
    Asymp l p (A - C) (B - D) (fun x => u x - v x) (fun x => u' x - v' x) := by
  have h := hu.add (hv.const_mul (-1))
  have e1 : A + -1 * C = A - C := by ring
  have e2 : B + -1 * D = B - D := by ring
  rw [e1, e2] at h
  constructor
  · exact h.1.congr fun x => by ring
  · exact h.2.congr fun x => by ring

/-- The conjugate of `A e^{−ipx} + B e^{ipx}` is `B̄ e^{−ipx} + Ā e^{ipx}`. -/
theorem Asymp.conj (h : Asymp l p A B u u') :
    Asymp l p (conj B) (conj A) (fun x => conj (u x)) (fun x => conj (u' x)) := by
  constructor
  · have := (Complex.continuous_conj.tendsto 0).comp h.1
    simp only [map_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp_apply, wave, map_sub, map_add, map_mul, conj_outProfile, neg_neg]
    ring
  · have := (Complex.continuous_conj.tendsto 0).comp h.2
    simp only [map_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp_apply, wave', map_sub, map_add, map_mul, map_neg, conj_outProfile, neg_neg,
      Complex.conj_I, Complex.conj_ofReal]
    ring

/-- The waves themselves. -/
theorem asymp_wave (l : Filter ℝ) (p : ℝ) (A B : ℂ) : Asymp l p A B (wave p A B) (wave' p A B) :=
  ⟨by simpa using tendsto_const_nhds, by simpa using tendsto_const_nhds⟩

/-- Products of functions that approach bounded ones. -/
theorem prod_lim {u v a b : ℝ → ℂ} (hu : Tendsto (fun x => u x - a x) l (𝓝 0))
    (hv : Tendsto (fun x => v x - b x) l (𝓝 0)) (ha : IsBoundedUnder (· ≤ ·) l (norm ∘ a))
    (hb : IsBoundedUnder (· ≤ ·) l (norm ∘ b)) : Tendsto (fun x => u x * v x - a x * b x) l (𝓝 0) := by
  have h := ((hu.mul hv).add (hu.zero_mul_isBoundedUnder_le hb)).add (isBoundedUnder_le_mul_tendsto_zero ha hv)
  simp only [mul_zero, add_zero] at h
  exact h.congr fun x => by ring

/-- **The Wronskian of two solutions with wave behaviour along `l`** tends to `2ip (A D − B C)`. -/
theorem wron_tendsto {f f' g g' : ℝ → ℂ} (hf : Asymp l p A B f f') (hg : Asymp l p C D g g') :
    Tendsto (wron f f' g g') l (𝓝 (2 * I * p * (A * D - B * C))) := by
  have b1 : ∀ (A B : ℂ), IsBoundedUnder (· ≤ ·) l (norm ∘ wave p A B) := fun A B =>
    isBoundedUnder_of ⟨‖A‖ + ‖B‖, fun x => norm_wave_le p A B x⟩
  have b2 : ∀ (A B : ℂ), IsBoundedUnder (· ≤ ·) l (norm ∘ wave' p A B) := fun A B =>
    isBoundedUnder_of ⟨|p| * (‖A‖ + ‖B‖), fun x => norm_wave'_le p A B x⟩
  have h1 := prod_lim hf.1 hg.2 (b1 A B) (b2 C D)
  have h2 := prod_lim hf.2 hg.1 (b2 A B) (b1 C D)
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  have h4 : Tendsto (fun x => wron f f' g g' x - 2 * I * p * (A * D - B * C)) l (𝓝 0) :=
    h3.congr fun x => by
      rw [← wave_wron p A B C D x]; unfold wron; ring
  simpa using h4.add_const (2 * I * p * (A * D - B * C))

/-! ## The flux identity -/

/-- **Reciprocity**: for two solutions with wave behaviour at both ends, `ω (A₁ B₂ − B₁ A₂) = q (C₁ D₂ − D₁ C₂)`. -/
theorem reciprocity {ω q : ℝ} {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℂ} {f f' g g' : ℝ → ℂ} (hf : Solves Q f f') (hg : Solves Q g g')
    (hfm : Asymp atBot q C₁ D₁ f f') (hfp : Asymp atTop ω A₁ B₁ f f') (hgm : Asymp atBot q C₂ D₂ g g')
    (hgp : Asymp atTop ω A₂ B₂ g g') : (ω : ℂ) * (A₁ * B₂ - B₁ * A₂) = q * (C₁ * D₂ - D₁ * C₂) := by
  have c : ∀ x, wron f f' g g' x = wron f f' g g' 0 := fun x => wron_const hf hg x 0
  have e1 := tendsto_nhds_unique ((wron_tendsto hfp hgp).congr c) tendsto_const_nhds
  have e2 := tendsto_nhds_unique ((wron_tendsto hfm hgm).congr c) tendsto_const_nhds
  have e := e1.trans e2.symm
  have hI : (2 * I : ℂ) ≠ 0 := by simp
  apply mul_left_cancel₀ hI
  linear_combination e

/-- **The flux identity.** If `u ~ C e^{−iqx} + D e^{iqx}` at `−∞` and `u ~ A e^{−iωx} + B e^{iωx}` at `+∞`, then
`ω (|A|² − |B|²) = q (|C|² − |D|²)`: the flux carried to the left is the same at both ends. -/
theorem flux_identity {ω q : ℝ} (hu : Solves Q u u') (hm : Asymp atBot q C D u u') (hp : Asymp atTop ω A B u u') :
    ω * (‖A‖ ^ 2 - ‖B‖ ^ 2) = q * (‖C‖ ^ 2 - ‖D‖ ^ 2) := by
  have e := reciprocity hu hu.conj hm hp hm.conj hp.conj
  simp only [Complex.mul_conj'] at e
  have e' : ((ω * (‖A‖ ^ 2 - ‖B‖ ^ 2) : ℝ) : ℂ) = ((q * (‖C‖ ^ 2 - ‖D‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    linear_combination e
  exact_mod_cast e'

end RH.GravityLaw.Greybody
