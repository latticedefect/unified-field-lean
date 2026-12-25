import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.SU2Diag
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.GGLondonModel
import Vendor.Whole.Dec13.ClassGaugeBridge.ClassGaugeBridge
import Vendor.Whole.Dec25.TwinObjects.TwistEaters

/-!
# The Higgs field on the torus: light goes straight through, the `W` turns, and the vortex sits where it is heaviest

Tom, 2026-12-25: "didn't alpoge release a new navirer stokes since we have votex areas law and this stuff are we missing
something for how this work"; "its almost like lieght just shots right thorugh, but mass it causes thises rotation and votex
mass fields like symetry breaking from the higgs field which is the plan torus involution field"; "so if its not perfectly
clolours balacned we get mass".

The gauge group is `SU(2)`, a Higgs value is a group element `Φ`, and up to conjugation it is a point `cartan a` of the torus
(`exists_conj_cartan`). A field value `field h w` has a part `h` along the Higgs direction (the light) and a part `w` across it
(the `W`).

* **`ad_cartan`**: carried round the Higgs value `a`, the light is unchanged and the `W` turns by `2a`.
* **`massSq_eq`**: the squared mass of the `W` is `m² = 4 sin² a`. **`hop_cost`**: the Higgs term of a link `U` is
  `(m²/2) |U₁₀|²` exactly, so it is a mass term for the `W` and the light does not enter. At `a = π/2` this is the tree's
  `unitary_temporalPlaq_halfReTr` with its `m_W² = 4`. `classWeight_eq_mass`: the class law of one link is the Wilson weight
  times `m²/4`.
* **`flip_cartan`, `fixed_iff_massless`, `massless_iff_central`**: the involution `a ↦ −a` of the torus is conjugation by `J`.
  Its fixed points are the centre `±1`, and there and only there the `W` has no mass.
* **`centre_iff_heaviest`, `vortex_iff_heaviest`**: the involution is the centre flip `−1` exactly where `m² = 4`, the greatest
  value, and exactly there `Φ` has a vortex partner, a `Y` with `Φ Y = −Y Φ`. `ggHiggs_vortex`: that is every value of the
  Higgs field of `GGLondonModel`.
* **`no_light`, `vortex_floor`**: round the two loops of such a pair no part of the field goes straight through, light
  included, and the pair `D, J` moves every value by at least `4` times its size.
* **`still_iff`, `mass_le_freq`**: a part that turns cannot stand still, and a wave that comes home after `P` turned by `2a`
  has `m² ≤ (ωP)²`.
* **`arms_mass`**: the same for a flow. `TurnedPeriod` is the hypothesis of Alpöge and Buckmaster's blow-up theorem,
  `W(s + P, y) = R W(s, R⁻¹ y)`. For a rotation by `θ` about the axis the axial velocity of `m` arms obeys the hypothesis of
  `arms_mass`, and has the mass of the Higgs value `−mθ/2`; the mean over the angle, `m = 0`, is the light.
  `arms_half_spacing`: arms turned by half their spacing have `m² = 4`, the vortex value.

**Used by name**: `cartan`, `iPauli3`, `pauli3`, `offDiag`, `halfReTr`, `halfReTr_conj`, `tracelessOrbitMap`,
`halfReTr_tracelessOrbitMap`, `halfReTr_conj_cartan_mul`, `exists_conj_cartan` (`Vendor/Whole/Dec18/SethWilsonNotes`), `Rel`,
`scalar_of_commute` (`Dec25/TwinObjects/TwistEaters`), `classWeight` (`Dec13/ClassGaugeBridge`), `dSU2`, `jSU2`, `negOne`.

**Is it trivial?** Each step is `2 × 2` matrix algebra. What is not by construction is that three conditions given separately
in the tree are one: the involution acting as the centre, the greatest `W` mass, and the existence of a vortex partner.
`arms_mass` is one inequality, `4 sin² x ≤ (2x)²`, read on both sides.

**What is not here.** These are masses of the classical field at a fixed Higgs value. The mass gap of the pure gauge theory,
which has no Higgs field, is not touched. That a fluid vortex is a centre vortex is not claimed: they share the turned period,
not the area law. The profile of Alpöge and Buckmaster is a hypothesis in their Lean; the certificate for it was not public on
2026-12-25 (`github.com/tristanbuckmaster/navier-stokes`, last push 2026-11-20).
-/

set_option autoImplicit false

noncomputable section

namespace RH.HiggsTorus

open StatementsV3 YMCentre.Compactified YMCentre.Twist YMCentre.Twist.ElectricRP YMCentre.Toy2D YMIRBasin.ConcreteHaar RH.TwinObjects
open scoped ComplexConjugate

/-! ## Light goes straight through, the `W` turns -/

/-- A value of the gauge field: `h` along the Higgs direction (the light), `w` across it (the `W`). -/
def field (h : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ((h : ℂ) * Complex.I) • pauli3 + offDiag w

/-- Carrying a field value round a loop with holonomy `U`. -/
def ad (U : SUN 2) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (U : Matrix (Fin 2) (Fin 2) ℂ) * X * star (U : Matrix (Fin 2) (Fin 2) ℂ)

/-- The phase a `W` picks up from the Higgs value `cartan a`. -/
def turn (a : ℝ) : ℂ := Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I)

theorem coe_cartan (a : ℝ) : ((cartan a : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) =
    !![(Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I, 0; 0, (Real.cos a : ℂ) - (Real.sin a : ℂ) * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact cartan_zero_zero a
  · exact cartan_zero_one a
  · exact cartan_one_zero a
  · exact cartan_one_one a

theorem turn_re (a : ℝ) : (turn a).re = Real.cos a ^ 2 - Real.sin a ^ 2 := by
  rw [turn, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul']

theorem turn_im (a : ℝ) : (turn a).im = 2 * Real.sin a * Real.cos a := by
  rw [turn, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul]

/-- **Light goes straight through and the `W` turns by `2a`.** -/
theorem ad_cartan (a h : ℝ) (w : ℂ) : ad (cartan a) (field h w) = field h (turn a * w) := by
  have hs := Real.cos_sq_add_sin_sq a
  unfold ad field
  rw [coe_cartan]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli3, offDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, turn_re, turn_im, -Complex.ofReal_cos,
      -Complex.ofReal_sin] <;> first | (ring1) | (linear_combination h * hs) | (linear_combination -h * hs)

/-! ## The mass -/

/-- The squared mass of the `W` at the Higgs value `cartan a`: the squared distance its phase moves it. -/
def massSq (a : ℝ) : ℝ := Complex.normSq (turn a - 1)

theorem massSq_eq (a : ℝ) : massSq a = 4 * Real.sin a ^ 2 := by
  rw [massSq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, turn_re, turn_im, Complex.one_re, Complex.one_im]
  linear_combination (Real.cos a ^ 2 + Real.sin a ^ 2 - 1) * Real.cos_sq_add_sin_sq a

/-- The same mass read off any Higgs value, not only one on the torus. -/
def higgsMass (Φ : SUN 2) : ℝ := 4 * (1 - halfReTr Φ ^ 2)

theorem higgsMass_cartan (a : ℝ) : higgsMass (cartan a) = massSq a := by
  rw [higgsMass, halfReTr_cartan, massSq_eq]; linear_combination -4 * Real.cos_sq_add_sin_sq a

theorem higgsMass_conj (P Φ : SUN 2) : higgsMass (P * Φ * P⁻¹) = higgsMass Φ := by
  rw [higgsMass, higgsMass, halfReTr_conj]

theorem massSq_nonneg (a : ℝ) : 0 ≤ massSq a := Complex.normSq_nonneg _

theorem massSq_le_four (a : ℝ) : massSq a ≤ 4 := by
  rw [massSq_eq]; linarith [Real.sin_sq_le_one a]

theorem cartan_inv (a : ℝ) : (cartan a)⁻¹ = cartan (-a) := by
  refine Subtype.ext ?_
  change star ((cartan a : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [coe_cartan, coe_cartan]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The first column of an element of `SU(2)` has length one. -/
theorem normSq_col (U : SUN 2) : Complex.normSq (U.1 0 0) + Complex.normSq (U.1 1 0) = 1 := by
  have h := halfReTr_conj_cartan_mul U 0 0
  have h0 : cartan 0 = 1 := by
    refine Subtype.ext ?_
    rw [coe_cartan]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h1 : halfReTr (1 : SUN 2) = 1 := by rw [← h0, halfReTr_cartan, Real.cos_zero]
  rw [h0, mul_one, halfReTr_conj, h1] at h
  simpa using h.symm

/-- **The Higgs term of a link is a mass term for the `W` and for nothing else**: carrying the Higgs value `cartan a` across the
link `U` costs `(m²/2) |U₁₀|²`, `m² = 4 sin² a`. The phase of `U₀₀`, the light, does not enter. -/
theorem hop_cost (U : SUN 2) (a : ℝ) :
    1 - halfReTr (U * cartan a * U⁻¹ * (cartan a)⁻¹) = massSq a / 2 * Complex.normSq (U.1 1 0) := by
  have h1 := normSq_col U
  rw [cartan_inv, halfReTr_conj_cartan_mul, massSq_eq, add_neg_cancel, Real.cos_zero, sub_neg_eq_add, ← two_mul,
    Real.cos_two_mul']
  linear_combination (-1 : ℝ) * h1 - Complex.normSq (U.1 1 0) * Real.cos_sq_add_sin_sq a

/-- The class law of one link is the Wilson weight times the mass: `classWeight β a = e^{2β cos a} m²/4`. -/
theorem classWeight_eq_mass (β a : ℝ) :
    RH.ClassGaugeBridge.classWeight β a = Real.exp (2 * β * Real.cos a) * (massSq a / 4) := by
  rw [RH.ClassGaugeBridge.classWeight, massSq_eq]; ring

/-! ## The involution of the torus -/

/-- **The flip of the torus**: `J` turns the Higgs value `a` into `−a`. -/
theorem flip_cartan (a : ℝ) : jSU2 * cartan a * jSU2⁻¹ = cartan (-a) := by
  refine Subtype.ext ?_
  change (jSU2 : Matrix (Fin 2) (Fin 2) ℂ) * (cartan a : SUN 2).1 * star (jSU2 : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [coe_cartan, coe_cartan, coe_jSU2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> ring

/-- On the field the flip reverses the light and conjugates the `W`. -/
theorem ad_flip (h : ℝ) (w : ℂ) : ad jSU2 (field h w) = field (-h) (conj w) := by
  unfold ad field
  rw [coe_jSU2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli3, offDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem cartan_eq_iff (a : ℝ) (s : ℝ) (Z : SUN 2)
    (hZ : (Z : Matrix (Fin 2) (Fin 2) ℂ) = (s : ℂ) • 1) :
    cartan (-a) = Z * cartan a ↔ (Real.cos a = s * Real.cos a ∧ -Real.sin a = s * Real.sin a) := by
  have e : ((Z * cartan a : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = (s : ℂ) • (cartan a : SUN 2).1 := by
    rw [coe_mul_SUN, hZ, Matrix.smul_mul, one_mul]
  constructor
  · intro h
    have h1 := congrArg (fun X : SUN 2 => (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp only [e, Matrix.smul_apply, coe_cartan] at h1
    have hr := congrArg Complex.re h1
    have hi := congrArg Complex.im h1
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at hr hi
    exact ⟨hr, hi⟩
  · rintro ⟨hc, hn⟩
    refine Subtype.ext ?_
    rw [e, coe_cartan, coe_cartan, Real.cos_neg, Real.sin_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> linarith

/-- **The fixed points of the involution are where the `W` has no mass.** -/
theorem fixed_iff_massless (a : ℝ) : cartan (-a) = cartan a ↔ massSq a = 0 := by
  have h := cartan_eq_iff a 1 1 (by simp)
  rw [one_mul] at h
  rw [h, massSq_eq]
  constructor
  · rintro ⟨-, h2⟩
    have : Real.sin a = 0 := by linarith
    rw [this]; norm_num
  · intro h0
    have : Real.sin a = 0 := by nlinarith [sq_nonneg (Real.sin a)]
    rw [this]; norm_num

/-- **Where the involution is the centre flip `−1`, the `W` has its greatest mass**, `4`. -/
theorem centre_iff_heaviest (a : ℝ) : cartan (-a) = negOne * cartan a ↔ massSq a = 4 := by
  have h := cartan_eq_iff a (-1) negOne (by simp)
  have hs := Real.cos_sq_add_sin_sq a
  rw [h, massSq_eq]
  constructor
  · rintro ⟨h1, -⟩
    have : Real.cos a = 0 := by linarith
    rw [this] at hs; linarith
  · intro h4
    have : Real.cos a = 0 := by nlinarith [sq_nonneg (Real.cos a)]
    rw [this]; norm_num

/-- **No mass exactly at the centre**: the `W` of a Higgs value `Φ` is massless iff `Φ = 1` or `Φ = −1`. -/
theorem massless_iff_central (Φ : SUN 2) : higgsMass Φ = 0 ↔ Φ = 1 ∨ Φ = negOne := by
  constructor
  · intro h
    obtain ⟨P, θ, rfl⟩ := exists_conj_cartan Φ
    rw [higgsMass_conj, higgsMass, halfReTr_cartan] at h
    have hs := Real.cos_sq_add_sin_sq θ
    have hsin : Real.sin θ = 0 := by nlinarith [sq_nonneg (Real.sin θ)]
    have hcos : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by linarith
    rcases mul_eq_zero.1 hcos with hc | hc
    · left
      have : cartan θ = 1 := by
        refine Subtype.ext ?_
        rw [coe_cartan, hsin, show Real.cos θ = 1 by linarith]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this, mul_one, mul_inv_cancel]
    · right
      have : cartan θ = negOne := by
        refine Subtype.ext ?_
        rw [coe_cartan, hsin, show Real.cos θ = -1 by linarith, coe_negOne]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this, ← cs_one, ← cs_comm, mul_inv_cancel_right]
  · rintro (rfl | rfl) <;> simp [higgsMass, halfReTr]

/-! ## The vortex -/

/-- **A Higgs value has a vortex partner exactly when its `W` is heaviest**: some `Y` has `Φ Y = −Y Φ` iff `m² = 4`. -/
theorem vortex_iff_heaviest (Φ : SUN 2) : (∃ Y, TwinObjects.Rel 1 Φ Y) ↔ higgsMass Φ = 4 := by
  obtain ⟨P, θ, rfl⟩ := exists_conj_cartan Φ
  rw [higgsMass_conj, higgsMass_cartan]
  constructor
  · rintro ⟨Y, hY⟩
    unfold TwinObjects.Rel at hY
    have h1 : P * cartan θ * P⁻¹ = cs 1 * (Y * (P * cartan θ * P⁻¹) * Y⁻¹) := by
      rw [← mul_assoc, ← hY, mul_inv_cancel_right]
    have h2 := congrArg rtr h1
    rw [rtr_cs_mul, val_one_two] at h2
    have h3 : ∀ X : SUN 2, rtr X = 2 * halfReTr X := fun X => by unfold rtr halfReTr; ring
    simp only [h3, halfReTr_conj, halfReTr_cartan, pow_one] at h2
    have h4 : Real.cos θ = 0 := by linarith
    have hs := Real.cos_sq_add_sin_sq θ
    rw [massSq_eq]; rw [h4] at hs; linarith
  · intro h
    have hc := (centre_iff_heaviest θ).2 h
    refine ⟨P * jSU2 * P⁻¹, TwinObjects.Rel.symm ?_⟩
    have hf : jSU2 * cartan θ = negOne * cartan θ * jSU2 := by
      rw [← hc, ← flip_cartan, inv_mul_cancel_right]
    unfold TwinObjects.Rel
    calc P * jSU2 * P⁻¹ * (P * cartan θ * P⁻¹) = P * (jSU2 * cartan θ) * P⁻¹ := by group
      _ = P * cs 1 * (cartan θ * jSU2) * P⁻¹ := by rw [hf, cs_one]; simp only [mul_assoc]
      _ = cs 1 * (P * cartan θ * P⁻¹ * (P * jSU2 * P⁻¹)) := by rw [← cs_comm]; group

/-- **Every value of the tree's Higgs field has a vortex partner.** The Georgi–Glashow field of `GGLondonModel` lives on the
sphere `tr Φ = 0`, which is exactly where the `W` is heaviest. -/
theorem ggHiggs_vortex (V : SUN 2) : higgsMass (tracelessOrbitMap V) = 4 ∧ ∃ Y, TwinObjects.Rel 1 (tracelessOrbitMap V) Y := by
  have h : higgsMass (tracelessOrbitMap V) = 4 := by rw [higgsMass, halfReTr_tracelessOrbitMap]; norm_num
  exact ⟨h, (vortex_iff_heaviest _).2 h⟩

/-- **In a vortex nothing goes straight through**: a field value carried unchanged round both loops of a pair with
`A B = −B A` is zero, light included. -/
theorem no_light {A B : SUN 2} (hAB : TwinObjects.Rel 1 A B) {h : ℝ} {w : ℂ} (hA : ad A (field h w) = field h w)
    (hB : ad B (field h w) = field h w) : h = 0 ∧ w = 0 := by
  have co : ∀ {U : SUN 2}, ad U (field h w) = field h w →
      field h w * (U : Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ) * field h w := by
    intro U hU
    have hu : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
    calc field h w * (U : Matrix (Fin 2) (Fin 2) ℂ) = ad U (field h w) * (U : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hU]
      _ = _ := by unfold ad; rw [mul_assoc, hu, mul_one]
  have hne : (A : Matrix (Fin 2) (Fin 2) ℂ) * B ≠ (B : Matrix (Fin 2) (Fin 2) ℂ) * A := by
    intro e
    have h0 : TwinObjects.Rel 0 A B := by
      unfold TwinObjects.Rel; rw [cs_zero, one_mul]; exact Subtype.ext (by simpa only [coe_mul_SUN] using e)
    exact absurd (hAB.unique h0) (by decide)
  obtain ⟨c1, c2, -⟩ := scalar_of_commute (co hA) (co hB) hne
  constructor
  · have := congrArg Complex.im c1
    simp [field, pauli3, offDiag] at this
    linarith
  · simpa [field, pauli3, offDiag] using c2

/-- The size of a field value. -/
def size (h : ℝ) (w : ℂ) : ℝ := h ^ 2 + Complex.normSq w

/-- **The vortex pair `D, J` gives every part of the field a mass**: `D` keeps the light and reverses the `W`, `J` reverses the
light, and together they move a field value by at least `4` times its size. -/
theorem vortex_floor (h : ℝ) (w : ℂ) :
    ad dSU2 (field h w) = field h (-w) ∧ ad jSU2 (field h w) = field (-h) (conj w) ∧
      4 * size h w ≤ size (h - h) (-w - w) + size (-h - h) (conj w - w) := by
  refine ⟨?_, ad_flip h w, ?_⟩
  · unfold ad field
    rw [coe_dSU2]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pauli3, offDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp only [size, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im]
    nlinarith [sq_nonneg w.im]

/-! ## A field that comes home turned -/

/-- **What turns cannot stand still**: a constant field value fits a loop with Higgs value `a` exactly when it is light only, or
the `W` has no mass. -/
theorem still_iff (a h : ℝ) (w : ℂ) : ad (cartan a) (field h w) = field h w ↔ w = 0 ∨ massSq a = 0 := by
  rw [ad_cartan]
  constructor
  · intro e
    have h1 := congrFun (congrFun e 0) 1
    have h2 : (turn a - 1) * w = 0 := by
      have h3 : turn a * w = w := by simpa [field, pauli3, offDiag, -mul_eq_right₀, -mul_eq_left₀] using h1
      linear_combination h3
    rcases mul_eq_zero.1 h2 with h3 | h3
    · right; rw [massSq, h3, map_zero]
    · exact Or.inl h3
  · rintro (rfl | h0)
    · rw [mul_zero]
    · have : turn a = 1 := sub_eq_zero.1 (Complex.normSq_eq_zero.1 h0)
      rw [this, one_mul]

/-- **The mass is a floor on the frequency.** A wave `e^{iωs}` that comes home after `P` turned by `2a` has
`m(a)² ≤ (ω P)²`. -/
theorem mass_le_freq {a ω P : ℝ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ s : ℝ, Complex.exp (((ω * (s + P) : ℝ) : ℂ) * Complex.I) * c =
      turn a * (Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) * c)) : massSq a ≤ (ω * P) ^ 2 := by
  have h0 := h 0
  rw [zero_add, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h0
  have h1 : turn a = turn (ω * P / 2) := by
    rw [← mul_right_cancel₀ hc h0, turn]; congr 3; ring
  have h2 : massSq a = 4 * Real.sin (ω * P / 2) ^ 2 := by rw [← massSq_eq, massSq, massSq, h1]
  have h3 := sq_le_sq' (neg_le_of_abs_le (Real.abs_sin_le_abs (x := ω * P / 2))) (le_of_abs_le (Real.abs_sin_le_abs (x := ω * P / 2)))
  rw [sq_abs] at h3
  rw [h2]; linarith

/-- The turned period of Alpöge and Buckmaster's profile, `W(s + P, y) = R W(s, R⁻¹ y)`, for a field on any space with an
isometry. -/
def TurnedPeriod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : ℝ) (R : V ≃ₗᵢ[ℝ] V) (W : ℝ → V → V) : Prop :=
  ∀ (s : ℝ) (y : V), W (s + P) y = R (W s (R.symm y))

/-- A field that stands still and has a turned period is carried to itself by `R`. -/
theorem TurnedPeriod.still {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : ℝ} {R : V ≃ₗᵢ[ℝ] V} {W₀ : V → V}
    (h : TurnedPeriod P R fun _ => W₀) (y : V) : W₀ (R y) = R (W₀ y) := by
  have := h 0 (R y); simpa using this

/-- A wave of `m` arms, `c e^{i(ωs + mφ)}`: the axial velocity of a pattern at one radius and height. -/
def arms (m : ℤ) (ω : ℝ) (c : ℂ) (s φ : ℝ) : ℂ := Complex.exp (((ω * s + m * φ : ℝ) : ℂ) * Complex.I) * c

/-- **The arms of a turned flow have the `W`'s mass.** If `m` arms come home after `P` turned by the angle `θ`, then
`4 sin²(mθ/2) ≤ (ω P)²`: the arms are the field `W` at the Higgs value `−mθ/2`, and the mean over the angle (`m = 0`) is the light. -/
theorem arms_mass {m : ℤ} {ω P θ : ℝ} {c : ℂ} (hc : c ≠ 0) (h : ∀ s φ : ℝ, arms m ω c (s + P) φ = arms m ω c s (φ - θ)) :
    massSq (-(m * θ) / 2) ≤ (ω * P) ^ 2 := by
  refine mass_le_freq hc fun s => ?_
  have h0 := h s 0
  unfold arms at h0
  rw [mul_zero, add_zero] at h0
  rw [h0, turn, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Arms turned by half their spacing, `θ = π/m`, have the mass of the vortex value, `4`. -/
theorem arms_half_spacing {m : ℤ} (hm : m ≠ 0) : massSq (-(m * (Real.pi / m)) / 2) = 4 := by
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  rw [mul_div_cancel₀ _ hm', massSq_eq, neg_div, Real.sin_neg, Real.sin_pi_div_two]; norm_num

end RH.HiggsTorus

#print axioms RH.HiggsTorus.ad_cartan
#print axioms RH.HiggsTorus.hop_cost
#print axioms RH.HiggsTorus.fixed_iff_massless
#print axioms RH.HiggsTorus.vortex_iff_heaviest
#print axioms RH.HiggsTorus.massless_iff_central
#print axioms RH.HiggsTorus.ggHiggs_vortex
#print axioms RH.HiggsTorus.still_iff
#print axioms RH.HiggsTorus.no_light
#print axioms RH.HiggsTorus.vortex_floor
#print axioms RH.HiggsTorus.arms_mass
#print axioms RH.HiggsTorus.arms_half_spacing
