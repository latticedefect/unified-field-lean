import Vendor.Whole.Dec30.ShannonGravity.TwoBoosts
import Vendor.Whole.Dec29.KerrPhase.KerrPhase
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Carter

/-!
# Every circle round a spinning hole is a flat strip, boosted

Tom, 2026-12-31: "its realivaility"; "write it up". `TwoBoosts.lean` found the two speeds of light in the equator to be `tanh (η ± ζ)`. This is the reason, and it holds at every latitude.

On the circle `r, θ` round the axis let `X = R φ` be the length along the rim `R = √(r² + a²) sin θ`, and let `η` be the rapidity with `sinh η = a sin θ/√Σ`, `Σ = r² + a² cos² θ` (`spinB`).

* **`boosted_circle`**: Kerr's metric on `(t, φ)` is `X'² − (Δ/(r² + a²)) T'²`, where `(T', X')` is `(t, X)` boosted by `η`. So a circle is a flat strip whose clock is slow by `√Δ/√(r² + a²)`, seen by someone who runs along it with the speed `a sin θ/√(r² + a²)`. The spin is in the boost and the horizon in the clock; the mass enters in the clock alone.
* **`light_on_circle`**: so light goes round at `R w = tanh (η + ζ)` or `tanh (η − ζ)`, `tanh ζ = √Δ/√(r² + a²)` (`openBoost`), and `ζ` is the same at every latitude.
* **`frame_rate`**: the frame of the strip turns at `a/(r² + a²)`, the same at every latitude, and that is the rate in the hole's wave equation (`Bogoliubov.kerr_mode`): waves are read in this frame too.
* **`edge_iff`**: the edge of the ergosphere is `ζ = η` at every latitude: `r² + a² cos² θ = 2Mr`.
* **`inside_is_a_turn`**: between the horizons `Δ < 0` and `ζ` is imaginary: with `tan χ = √(−Δ)/√(r² + a²)` the shape `z` of the hole's torus is `−R z = tanh (η − iχ)`. Outside, light's own part is a boost, inside a turn: the horizon is where the one becomes the other.
* **`lap_slips`**: once round, `φ ↦ φ + 2π`, is in the frame of the strip the step `(−2πR sinh η, 2πR cosh η)`: it moves the clock. For `a ≠ 0` the clocks of that frame do not close up round the ring.

* **`carter_is_strip_speed`** (Tom: "i thougt we had carter constant"; the tree has it, `KerrGeodesic.carter`, `carter_const`): Carter's constant is `Σ` times the square of the speed along the sphere, `Σ θ̇² + Ẋ'²`, in the frame of the strip, and `μ² a² cos² θ`. For light it is that square alone. **`energy_is_strip_clock`**: the other bracket of the motion,
  `E (r² + a²) − a L`, is the strip's clock, `Δ √Σ/√(r² + a²) · Ṫ'`.
* **`flip_swaps_the_boosts`**: in the equator the spin's rapidities at the two horizons are exchanged by the tree's involution, `sinh η₊ · sinh η₋ = 1` (`KerrPhase.conjRap`), and the angles of the two plaquettes add up to a quarter turn. That is the flip `z ↦ −1/z`, which exchanges `i r₊/a` and `i r₋/a`. `prime_boosts`: for the hole of `q`, `M = (q + 1)/4`,
  `a = √q/2`, they are `sinh η₊ = 1/√q` and `sinh η₋ = √q`.

**Used by name.** `quad_BL`, `fB`, `fW`, `fX`, `Sig_sin` (`KerrGeodesic/Kerr.lean`: Carter's form of the metric); `openBoost`; `KerrTorus.torusX`, `torusY`, `MirrorRing.light_is_the_shape`; `rp_mul_rm`, `KerrPhase.conjRap`, `sinh_conjRap`, `gd_conjRap`.

**Triviality check.** It is Carter's form `−(Δ/Σ)(dt − a sin² θ dφ)² + (sin² θ/Σ)((r² + a²) dφ − a dt)²` with the two brackets seen to be one boost: `1 − a² sin² θ/(r² + a²) = Σ/(r² + a²)`. Two lines.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.BoostedCircle

open Real
open RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.GravityLaw.Horizon RH.TwoBoosts

variable {M a r θ : ℝ}

/-- The rapidity of the spin on the circle `r, θ`. -/
def spinB (a r θ : ℝ) : ℝ := arsinh (a * sin θ / √(Sig a r θ))

/-- The radius of the rim. -/
def rim (a r θ : ℝ) : ℝ := √(r ^ 2 + a ^ 2) * sin θ

theorem Sig_pos (hr : 0 < r) (a θ : ℝ) : 0 < Sig a r θ := by unfold Sig; positivity

theorem spinB_values (hr : 0 < r) (a θ : ℝ) : sinh (spinB a r θ) = a * sin θ / √(Sig a r θ) ∧ cosh (spinB a r θ) = √(r ^ 2 + a ^ 2) / √(Sig a r θ) := by
  have hS := Sig_pos hr a θ
  refine ⟨sinh_arsinh _, ?_⟩
  rw [spinB, cosh_arsinh, div_pow, Real.sq_sqrt hS.le, show 1 + (a * sin θ) ^ 2 / Sig a r θ = (r ^ 2 + a ^ 2) / Sig a r θ by rw [eq_div_iff hS.ne', add_mul, div_mul_cancel₀ _ hS.ne', Sig_sin]; ring, Real.sqrt_div (by positivity)]

/-- In the equator it is the rapidity of `TwoBoosts`. -/
theorem spinB_equator (hr : 0 < r) (a : ℝ) : spinB a r (π / 2) = spinBoost a r := by
  rw [spinB, spinBoost, Sig_equator, Real.sin_pi_div_two, mul_one, Real.sqrt_sq hr.le]

/-- **A circle round a spinning hole is a flat strip, boosted**: on `dt`, `dφ` Kerr's metric is `X'² − (Δ/(r² + a²)) T'²`, with `X = R φ` and `(T', X')` the boost of `(dt, dX)` by the rapidity `η` of the spin. For every radius `r > 0`, every latitude, every mass and spin. -/
theorem boosted_circle (hr : 0 < r) (M a θ dt dφ : ℝ) :
    quad (kerrBL M a) ![0, r, θ, 0] (tphi dt dφ) =
      (cosh (spinB a r θ) * (rim a r θ * dφ) - sinh (spinB a r θ) * dt) ^ 2 - Del M a r / (r ^ 2 + a ^ 2) * (cosh (spinB a r θ) * dt - sinh (spinB a r θ) * (rim a r θ * dφ)) ^ 2 := by
  have hS := Sig_pos hr a θ
  obtain ⟨h1, h2⟩ := spinB_values hr a θ
  have hq := Real.sq_sqrt hS.le
  have hρ : 0 < r ^ 2 + a ^ 2 := by positivity
  have hp := Real.sq_sqrt hρ.le
  have hs : √(Sig a r θ) ≠ 0 := (Real.sqrt_pos.2 hS).ne'
  rw [quad_BL (by simpa using hS.ne')]
  have e1 : cosh (spinB a r θ) * (rim a r θ * dφ) - sinh (spinB a r θ) * dt = sin θ * ((r ^ 2 + a ^ 2) * dφ - a * dt) / √(Sig a r θ) := by
    rw [h1, h2, rim]; field_simp; rw [hp]
  have e2 : cosh (spinB a r θ) * dt - sinh (spinB a r θ) * (rim a r θ * dφ) = √(r ^ 2 + a ^ 2) * (dt - a * sin θ ^ 2 * dφ) / √(Sig a r θ) := by
    rw [h1, h2, rim]; field_simp
  rw [e1, e2, div_pow, div_pow, hq, mul_pow √(r ^ 2 + a ^ 2), hp]
  simp only [fB, fW, fX, tphi]
  simp
  field_simp
  ring

/-! ## 1. Light on every circle -/

/-- `tanh ζ = √Δ/√(r² + a²)`: the clock of the strip. -/
theorem tanh_open (hM : 0 < M) (hr : 0 < r) (hD : 0 ≤ Del M a r) : tanh (openBoost M a r) = √(Del M a r) / √(r ^ 2 + a ^ 2) := by
  obtain ⟨s2, c2⟩ := open_values (a := a) hM hr hD
  have hm : 0 < √(2 * M * r) := Real.sqrt_pos.2 (by positivity)
  rw [tanh_eq_sinh_div_cosh, s2, c2]; field_simp

/-- **Light goes round every circle at `tanh (η + ζ)` or `tanh (η − ζ)`** on its rim, `ζ` the same at every latitude. -/
theorem light_on_circle (hM : 0 < M) (hr : 0 < r) (hD : 0 ≤ Del M a r) (w : ℝ) :
    quad (kerrBL M a) ![0, r, θ, 0] (tphi 1 w) = 0 ↔ rim a r θ * w = tanh (spinB a r θ + openBoost M a r) ∨ rim a r θ * w = tanh (spinB a r θ - openBoost M a r) := by
  have hρ : 0 < r ^ 2 + a ^ 2 := by positivity
  have ht : Del M a r / (r ^ 2 + a ^ 2) = tanh (openBoost M a r) ^ 2 := by rw [tanh_open hM hr hD, div_pow, Real.sq_sqrt hD, Real.sq_sqrt hρ.le]
  rw [boosted_circle hr, ht, mul_one]
  set e := spinB a r θ
  set z := openBoost M a r
  set x := rim a r θ * w
  have hz := (cosh_pos z).ne'
  rw [← mul_pow, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg, tanh_eq_sinh_div_cosh z, tanh_eq_sinh_div_cosh (e + z), tanh_eq_sinh_div_cosh (e - z), eq_div_iff (cosh_pos _).ne', eq_div_iff (cosh_pos _).ne', sinh_add, cosh_add, sinh_sub, cosh_sub]
  constructor
  · rintro (h | h)
    · left; field_simp at h; linear_combination h
    · right; field_simp at h; linear_combination h
  · rintro (h | h)
    · left; field_simp; linear_combination h
    · right; field_simp; linear_combination h

/-- **The edge of the ergosphere is where the two parts are equal**, at every latitude. -/
theorem edge_iff (hM : 0 < M) (hr : 0 < r) (ha : 0 ≤ a) (hs : 0 ≤ sin θ) (hD : 0 ≤ Del M a r) : openBoost M a r = spinB a r θ ↔ r ^ 2 + a ^ 2 * cos θ ^ 2 = 2 * M * r := by
  have hS := Sig_pos hr a θ
  have hm : 0 < 2 * M * r := by positivity
  have hS' : Sig a r θ = r ^ 2 + a ^ 2 * cos θ ^ 2 := rfl
  have hsc : sin θ ^ 2 = 1 - cos θ ^ 2 := Real.sin_sq θ
  rw [spinB, openBoost, arsinh_inj, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, div_pow, Real.sq_sqrt hS.le, div_eq_div_iff hm.ne' hS.ne', hS', mul_pow, hsc]
  unfold Del
  constructor
  · intro h
    have h1 : (r ^ 2 + a ^ 2) * (r ^ 2 + a ^ 2 * cos θ ^ 2 - 2 * M * r) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (by positivity))
  · intro h
    linear_combination (r ^ 2 + a ^ 2) * h

/-- **The frame of the strip turns at `a/(r² + a²)`, the same at every latitude**: on the rim that is the spin's speed `tanh η`. It is the rate in the hole's wave equation, `(ω − m a/(r² + a²))²` (`Bogoliubov.kerr_mode`), so a wave of any winding `m` is read in this frame. At the horizon it is `Ω₊`. -/
theorem frame_rate (hr : 0 < r) (a θ : ℝ) : rim a r θ * (a / (r ^ 2 + a ^ 2)) = tanh (spinB a r θ) := by
  obtain ⟨h1, h2⟩ := spinB_values hr a θ
  have hS := Real.sqrt_pos.2 (Sig_pos hr a θ)
  have hρ : 0 < r ^ 2 + a ^ 2 := by positivity
  have hp := Real.sq_sqrt hρ.le
  have hsρ := Real.sqrt_pos.2 hρ
  rw [tanh_eq_sinh_div_cosh, h1, h2, rim]
  field_simp
  rw [hp]

/-! ## 2. Inside, light's boost is a turn -/

/-- **Between the horizons light's own part is a turn**: with `χ = arctan (√(−Δ)/√(r² + a²))` the shape `z = x + iy` of the hole's torus is `−R z = tanh (η − iχ)`. -/
theorem inside_is_a_turn (hM : 0 ≤ M) (hr : 0 < r) (hs : 0 < sin θ) (hD : Del M a r < 0) :
    -((rim a r θ : ℝ) : ℂ) * ((KerrTorus.torusX M a r θ : ℂ) + KerrTorus.torusY M a r θ * Complex.I) =
      Complex.tanh ((spinB a r θ : ℂ) - (arctan (√(-Del M a r) / √(r ^ 2 + a ^ 2)) : ℝ) * Complex.I) := by
  have hS := Sig_pos hr a θ
  obtain ⟨h1, h2⟩ := spinB_values hr a θ
  have hρ : 0 < r ^ 2 + a ^ 2 := by positivity
  have hp := Real.sq_sqrt hρ.le
  have hsS := Real.sqrt_pos.2 hS
  have hsρ := Real.sqrt_pos.2 hρ
  have hqD := Real.sq_sqrt (neg_nonneg.2 hD.le)
  have hB : 0 < KerrTorus.bigA M a r θ := by unfold KerrTorus.bigA KerrTorus.sig; positivity
  set c := arctan (√(-Del M a r) / √(r ^ 2 + a ^ 2)) with hc
  have hcos : 0 < cos c := Real.cos_arctan_pos _
  have htan : sin c = √(-Del M a r) / √(r ^ 2 + a ^ 2) * cos c := by rw [← Real.tan_arctan (√(-Del M a r) / √(r ^ 2 + a ^ 2)), ← hc, Real.tan_mul_cos hcos.ne']
  have kD : RH.HeckeHoles.kerrDelta M a r = Del M a r := rfl
  have kS : KerrTorus.sig a r θ = Sig a r θ := rfl
  have kB : KerrTorus.bigA M a r θ = (r ^ 2 + a ^ 2) ^ 2 - Del M a r * a ^ 2 * sin θ ^ 2 := by rw [KerrTorus.bigA_eq, kD]
  have h2M : 2 * M * r = r ^ 2 + a ^ 2 - Del M a r := by unfold Del; ring
  -- the denominator `cosh (η − iχ)` is not zero
  have hden : Complex.cosh ((spinB a r θ : ℂ) - (c : ℝ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at this
    simp at this
    rcases this with h3 | h3
    · exact (cosh_pos _).ne' h3
    · exact hcos.ne' h3
  rw [Complex.tanh_eq_sinh_div_cosh, eq_div_iff hden, Complex.sinh_sub, Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h2, htan]
  unfold KerrTorus.torusX KerrTorus.torusY KerrTorus.drag rim
  rw [kD, kS, kB, show 2 * M * r * a = (r ^ 2 + a ^ 2 - Del M a r) * a by rw [← h2M]]
  rw [kB] at hB
  set q := √(-Del M a r)
  set ρ := √(r ^ 2 + a ^ 2)
  set σ := √(Sig a r θ)
  have eD : Del M a r = -q ^ 2 := by linarith
  have eρ : r ^ 2 + a ^ 2 = ρ ^ 2 := hp.symm
  have eσ : Sig a r θ = ρ ^ 2 - a ^ 2 * sin θ ^ 2 := by rw [Sig_sin, eρ]
  rw [eD, eρ] at hB ⊢
  rw [eσ]
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hsS.ne'
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hsρ.ne'
  have hsn : ((sin θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hN : Complex.sin θ ^ 2 * (q : ℂ) ^ 2 * (a : ℂ) ^ 2 + (ρ : ℂ) ^ 4 ≠ 0 := by
    have e : (ρ ^ 2) ^ 2 - -q ^ 2 * a ^ 2 * sin θ ^ 2 = sin θ ^ 2 * q ^ 2 * a ^ 2 + ρ ^ 4 := by ring
    rw [e] at hB
    rw [← Complex.ofReal_sin]
    exact_mod_cast hB.ne'
  push_cast at hsn ⊢
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  linear_combination (Complex.sin θ * a * Complex.cos c - q * Complex.cos c * Complex.I) * mul_inv_cancel₀ hN

/-! ## 3. Once round -/

/-- **A lap moves the clock**: `φ ↦ φ + 2π` at fixed `t` is, in the frame of the strip, the step `(−2πR sinh η, 2πR cosh η)`; the clocks of that frame close up round the ring exactly when the hole does not spin. -/
theorem lap_slips (hr : 0 < r) (hs : 0 < sin θ) (t X : ℝ) :
    (cosh (spinB a r θ) * t - sinh (spinB a r θ) * (X + 2 * π * rim a r θ)) - (cosh (spinB a r θ) * t - sinh (spinB a r θ) * X) = -(2 * π * rim a r θ * sinh (spinB a r θ)) ∧
      (2 * π * rim a r θ * sinh (spinB a r θ) = 0 ↔ a = 0) := by
  refine ⟨by ring, ?_⟩
  have hR : 0 < 2 * π * rim a r θ := by
    unfold rim
    have : 0 < √(r ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
    have := Real.pi_pos
    positivity
  have hS := Real.sqrt_pos.2 (Sig_pos hr a θ)
  rw [mul_eq_zero, or_iff_right hR.ne', (spinB_values hr a θ).1, div_eq_zero_iff, or_iff_left hS.ne', mul_eq_zero, or_iff_left hs.ne']

/-! ## 4. Carter's constant -/

/-- The steps along the strip, in Carter's brackets. -/
theorem strip_steps (hr : 0 < r) (a θ dt dφ : ℝ) :
    cosh (spinB a r θ) * (rim a r θ * dφ) - sinh (spinB a r θ) * dt = sin θ * ((r ^ 2 + a ^ 2) * dφ - a * dt) / √(Sig a r θ) ∧
      cosh (spinB a r θ) * dt - sinh (spinB a r θ) * (rim a r θ * dφ) = √(r ^ 2 + a ^ 2) * (dt - a * sin θ ^ 2 * dφ) / √(Sig a r θ) := by
  obtain ⟨h1, h2⟩ := spinB_values hr a θ
  have hp := Real.sq_sqrt (show 0 ≤ r ^ 2 + a ^ 2 by positivity)
  have hs : √(Sig a r θ) ≠ 0 := (Real.sqrt_pos.2 (Sig_pos hr a θ)).ne'
  constructor
  · rw [h1, h2, rim]; field_simp; rw [hp]
  · rw [h1, h2, rim]; field_simp

/-- **Carter's constant is the speed along the sphere in the frame of the strip**: `K = Σ (Σ θ̇² + Ẋ'²) + μ² a² cos² θ`, `Ẋ' = cosh η · R φ̇ − sinh η · ṫ`. For light the last term is not there, and `K`, which `carter_const` keeps along every geodesic, is `Σ` times that speed squared. -/
theorem carter_is_strip_speed {γ : ℝ → Coord 4} {t : ℝ} (hr : 0 < γ t 1) (hs : sin (γ t 2) ≠ 0) :
    carter M a γ t = Sig a (γ t 1) (γ t 2) * (Sig a (γ t 1) (γ t 2) * vel γ t 2 ^ 2 +
        (cosh (spinB a (γ t 1) (γ t 2)) * (rim a (γ t 1) (γ t 2) * vel γ t 3) - sinh (spinB a (γ t 1) (γ t 2)) * vel γ t 0) ^ 2) +
      massSq M a γ t * a ^ 2 * cos (γ t 2) ^ 2 := by
  have hS := Sig_pos hr a (γ t 2)
  rw [(strip_steps hr a (γ t 2) (vel γ t 0) (vel γ t 3)).1, div_pow, Real.sq_sqrt hS.le, carter, polar_part hS.ne' hs, mom_two hS.ne', fX]
  field_simp

/-- **The other bracket is the strip's clock**: `E (r² + a²) − a L = Δ √Σ/√(r² + a²) · Ṫ'`, `Ṫ' = cosh η · ṫ − sinh η · R φ̇`. -/
theorem energy_is_strip_clock {γ : ℝ → Coord 4} {t : ℝ} (hr : 0 < γ t 1) :
    energy M a γ t * (γ t 1 ^ 2 + a ^ 2) - a * angMomZ M a γ t = Del M a (γ t 1) * √(Sig a (γ t 1) (γ t 2)) / √(γ t 1 ^ 2 + a ^ 2) *
      (cosh (spinB a (γ t 1) (γ t 2)) * vel γ t 0 - sinh (spinB a (γ t 1) (γ t 2)) * (rim a (γ t 1) (γ t 2) * vel γ t 3)) := by
  have hS := Sig_pos hr a (γ t 2)
  have h1 := (Real.sqrt_pos.2 hS).ne'
  have h2 := (Real.sqrt_pos.2 (show 0 < γ t 1 ^ 2 + a ^ 2 by positivity)).ne'
  rw [(strip_steps hr a (γ t 2) (vel γ t 0) (vel γ t 3)).2, radial_part hS.ne', fW]
  field_simp

/-! ## 5. The flip -/

/-- **The flip exchanges the spin's boost at the two horizons**: `sinh η₊ · sinh η₋ = 1`, so each is the other's partner under the tree's involution, and the two plaquettes' angles add up to `π/2`. -/
theorem flip_swaps_the_boosts (ha : 0 < a) (h : a ≤ M) :
    sinh (spinBoost a (RH.KerrComplexTime.rp M a)) * sinh (spinBoost a (RH.KerrComplexTime.rm M a)) = 1 ∧
      spinBoost a (RH.KerrComplexTime.rm M a) = RH.KerrPhase.conjRap (spinBoost a (RH.KerrComplexTime.rp M a)) ∧
      WickAngle.gd (spinBoost a (RH.KerrComplexTime.rp M a)) + WickAngle.gd (spinBoost a (RH.KerrComplexTime.rm M a)) = π / 2 := by
  have hM : 0 < M := ha.trans_le h
  have hm := RH.KerrComplexTime.rp_mul_rm h ha.le
  have hp : 0 < RH.KerrComplexTime.rp M a := by
    unfold RH.KerrComplexTime.rp
    have : 0 ≤ RH.KerrComplexTime.D M a := Real.sqrt_nonneg _
    linarith
  have hr : 0 < RH.KerrComplexTime.rm M a := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_iff.2 (Or.inl ⟨hp.le, hc⟩)
    have := pow_pos ha 2
    linarith
  have h1 : sinh (spinBoost a (RH.KerrComplexTime.rp M a)) * sinh (spinBoost a (RH.KerrComplexTime.rm M a)) = 1 := by
    rw [spinBoost, spinBoost, sinh_arsinh, sinh_arsinh, div_mul_div_comm, hm, ← sq, div_self (by positivity)]
  have hpos : 0 < spinBoost a (RH.KerrComplexTime.rp M a) := arsinh_pos_iff.2 (by positivity)
  have h2 : spinBoost a (RH.KerrComplexTime.rm M a) = RH.KerrPhase.conjRap (spinBoost a (RH.KerrComplexTime.rp M a)) := by
    refine sinh_injective ?_
    rw [RH.KerrPhase.sinh_conjRap hpos]
    exact eq_inv_of_mul_eq_one_right h1
  exact ⟨h1, h2, by rw [h2, RH.KerrPhase.gd_conjRap hpos]; ring⟩

/-- For the hole of `q`, `r₊ = q/2`, `r₋ = ½`, `a = √q/2`: `sinh η₊ = 1/√q`, `sinh η₋ = √q`. -/
theorem prime_boosts {q : ℝ} (hq : 0 < q) : sinh (spinBoost (√q / 2) (q / 2)) = 1 / √q ∧ sinh (spinBoost (√q / 2) (1 / 2)) = √q := by
  have h := Real.sq_sqrt hq.le
  have h0 := (Real.sqrt_pos.2 hq).ne'
  constructor
  · rw [spinBoost, sinh_arsinh, div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff hq.ne' h0]
    linear_combination h
  · rw [spinBoost, sinh_arsinh, div_div_div_cancel_right₀ two_ne_zero, div_one]

end RH.BoostedCircle

end
