import Vendor.Whole.Dec21.BilliardBound.EnergyBound
import Vendor.Whole.Dec21.BilliardBound.Green
import Vendor.Whole.Dec18.TurokCmHartnollMp.SelbergHalf
import Vendor.Whole.Dec18.TurokCmHartnollMp.HartnollTurok
import Definitions.Def_RH_Triangle_Scattering

/-!
# Every wave on Hartnoll–Yang's table is on the half line

Hartnoll–Yang (arXiv:2502.02661 eq. 5–6): the Wheeler–DeWitt wave near a singularity solves `−y²Δψ = λψ` on the table,
with `ψ = 0` on the walls, and `λ = s(1 − s)` (`RH.SelbergHalf.lap 2 s`).

* `hypLap_eq`: the tree's `RH.Paths.Scattering.hypLap` is `−y²(ψ_xx + ψ_yy)`.
* `eigenvalue_mul_norm`: `λ · ∫ |ψ|² dx dy/y² = ∫ (|ψ_x|² + |ψ_y|²) dx dy` for a finite-energy eigenfunction, `λ` any
  complex number; `eigenvalue_ge`: so `λ` is real and at least `4π²`.
* `wave_on_half_line`: a nonzero finite-energy wave of eigenvalue `s(1 − s)` has `Re s = ½` and `(Im s)² ≥ 4π² − ¼`.
* `walls_of_odd`, `odd_wave_on_half_line`: the same for a function invariant under `z ↦ z + 1` and `z ↦ −1/z` and odd
  under `z ↦ −z̄`, which vanishes on the walls by `RH.HartnollTurok.odd_automorphic_walls`.

That nonzero waves exist is not proved here (they are the odd Maass forms of `SL₂(ℤ)`).

On the proof path: it supplies, for this table, the two inputs of `RH.SelbergHalf.selberg_iff`, the reality of `λ` and
`λ > spinAxis(2)²`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Real MeasureTheory Set Filter Topology

open scoped ComplexConjugate

open RH.SelbergHalf (lap)
open RH.FoldOrbits (spinAxis)
open RH.Paths.Scattering (hypLap)

variable {ψ : ℂ → ℂ}

/-- The tree's hyperbolic Laplacian in the partial derivatives of `RH.BilliardBound.Table`. -/
theorem hypLap_eq (ψ : ℂ → ℂ) (p : ℝ × ℝ) :
    hypLap ψ (p.1 + p.2 * Complex.I) = -((p.2 : ℂ) ^ 2) * (pxx ψ p + pyy ψ p) := by
  simp [hypLap, pxx, pyy, px, py]

/-- The norm `∫ |ψ|² dx dy/y²` over the table. -/
noncomputable def normT (ψ : ℂ → ℂ) : ℝ := ∫ p in table, ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 / p.2 ^ 2

/-- A `C¹` function that is not zero somewhere on the table has positive norm. -/
theorem normT_pos (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table)
    (hne : ∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) : 0 < normT ψ := by
  have h0 : 0 ≤ normT ψ := integral_nonneg fun p => by positivity
  refine lt_of_le_of_ne h0 fun hz => ?_
  obtain ⟨p, hp, hψ⟩ := hne
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun p : ℝ × ℝ => by positivity)
    (integrableOn_norm h hw hE)).1 hz.symm
  have he := Measure.eqOn_open_of_ae_eq hae isOpen_table ((continuousOn_weighted h).mono table_subset_upper)
    continuousOn_const hp
  have hy : 0 < p.2 := table_subset_upper hp
  have : 0 < ‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 / p.2 ^ 2 := by
    have := norm_pos_iff.2 hψ
    positivity
  exact this.ne' he

/-- **The eigenvalue is the energy over the norm**: `λ ∫ |ψ|² dx dy/y² = ∫ (|ψ_x|² + |ψ_y|²) dx dy`. -/
theorem eigenvalue_mul_norm (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table) {lam : ℂ}
    (hlam : ∀ p ∈ table, hypLap ψ (p.1 + p.2 * Complex.I) = lam * ψ (p.1 + p.2 * Complex.I)) :
    lam * (normT ψ : ℂ) = ((∫ p in table, energy ψ p : ℝ) : ℂ) := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  have hN := integrableOn_norm h1 hw hE
  have hpt : ∀ p ∈ table, conj (ψ (p.1 + p.2 * Complex.I)) * (pxx ψ p + pyy ψ p) =
      -lam * ((‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 / p.2 ^ 2 : ℝ) : ℂ) := by
    intro p hp
    have hy : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (table_subset_upper hp : 0 < p.2).ne'
    have e := hlam p hp
    rw [hypLap_eq] at e
    have e2 : pxx ψ p + pyy ψ p = -(lam * ψ (p.1 + p.2 * Complex.I)) / (p.2 : ℂ) ^ 2 := by
      rw [← e]; field_simp
    rw [e2]
    push_cast
    rw [← Complex.conj_mul']
    ring
  have hL : IntegrableOn (fun p : ℝ × ℝ => conj (ψ (p.1 + p.2 * Complex.I)) * (pxx ψ p + pyy ψ p)) table :=
    (integrableOn_congr_fun hpt measurableSet_table).2 (hN.ofReal.const_mul (-lam))
  have hG := green h hw (integrableOn_mass h1 hw hE) hE hL
  rw [setIntegral_congr_fun measurableSet_table hpt, integral_const_mul, integral_complex_ofReal] at hG
  have hG' : -lam * (normT ψ : ℂ) = -((∫ p in table, energy ψ p : ℝ) : ℂ) := hG
  linear_combination -hG'

/-- **Every eigenvalue on the table is real and at least `4π²`.** -/
theorem eigenvalue_ge (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table)
    (hne : ∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) {lam : ℂ}
    (hlam : ∀ p ∈ table, hypLap ψ (p.1 + p.2 * Complex.I) = lam * ψ (p.1 + p.2 * Complex.I)) :
    lam.im = 0 ∧ 4 * π ^ 2 ≤ lam.re := by
  have h1 : ContDiffOn ℝ 1 ψ upper := h.of_le (by norm_num)
  have hN := normT_pos h1 hw hE hne
  have hmul := eigenvalue_mul_norm h hw hE hlam
  have hre := congrArg Complex.re hmul
  have him := congrArg Complex.im hmul
  rw [Complex.re_mul_ofReal, Complex.ofReal_re] at hre
  rw [Complex.im_mul_ofReal, Complex.ofReal_im] at him
  refine ⟨(mul_eq_zero.1 him).resolve_right hN.ne', ?_⟩
  have hb : 4 * π ^ 2 * normT ψ ≤ ∫ p in table, energy ψ p := energy_bound_integral h1 hw hE
  rw [← hre] at hb
  exact le_of_mul_le_mul_right hb hN

/-- **Every wave on Hartnoll–Yang's table is on the half line.** A nonzero finite-energy `C²` function that vanishes on
the walls and satisfies `−y²Δψ = s(1 − s)ψ` on the table has `Re s = ½`, `Im s ≠ 0` and `(Im s)² ≥ 4π² − ¼`. -/
theorem wave_on_half_line (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table)
    (hne : ∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) {s : ℂ}
    (hs : ∀ p ∈ table, hypLap ψ (p.1 + p.2 * Complex.I) = lap 2 s * ψ (p.1 + p.2 * Complex.I)) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧ 4 * π ^ 2 - 1 / 4 ≤ s.im ^ 2 := by
  obtain ⟨him, hge⟩ := eigenvalue_ge h hw hE hne hs
  have hax : spinAxis 2 = 1 / 2 := RH.SelbergHalf.ladder_axes.1
  have hlt : spinAxis 2 ^ 2 < (lap 2 s).re := by
    rw [hax]
    nlinarith [pi_gt_three]
  obtain ⟨h1, h2⟩ := (RH.SelbergHalf.selberg_iff him).1 hlt
  have hre := RH.SelbergHalf.lap_re 2 s
  rw [h1, hax] at hre
  rw [hax] at h1
  exact ⟨h1, h2, by nlinarith⟩

/-- An odd automorphic function vanishes on the three walls (`RH.HartnollTurok.odd_automorphic_walls`). -/
theorem walls_of_odd (hT : ∀ z, ψ (z + 1) = ψ z) (hS : ∀ z, z ≠ 0 → ψ (-1 / z) = ψ z)
    (hodd : ∀ z, ψ (-(starRingEnd ℂ) z) = -ψ z) : Walls ψ := by
  intro x y _ _ _ _ hwall
  obtain ⟨w0, w1, w2⟩ := RH.HartnollTurok.odd_automorphic_walls ψ hT hS hodd (x + y * Complex.I)
  rcases hwall with hx | hx | hx
  · exact w0 (by simpa using hx)
  · exact w1 (by simpa using hx)
  · refine w2 ?_
    have : ‖(x + y * Complex.I : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I, hx]
    nlinarith [norm_nonneg (x + y * Complex.I : ℂ)]

/-- **Odd automorphic waves are on the half line**: Selberg's bound for them, with `4π²` in place of `¼`. -/
theorem odd_wave_on_half_line (h : ContDiffOn ℝ 2 ψ upper) (hT : ∀ z, ψ (z + 1) = ψ z)
    (hS : ∀ z, z ≠ 0 → ψ (-1 / z) = ψ z) (hodd : ∀ z, ψ (-(starRingEnd ℂ) z) = -ψ z)
    (hE : IntegrableOn (energy ψ) table) (hne : ∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) {s : ℂ}
    (hs : ∀ p ∈ table, hypLap ψ (p.1 + p.2 * Complex.I) = lap 2 s * ψ (p.1 + p.2 * Complex.I)) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧ 4 * π ^ 2 - 1 / 4 ≤ s.im ^ 2 :=
  wave_on_half_line h (walls_of_odd hT hS hodd) hE hne hs

end RH.BilliardBound
