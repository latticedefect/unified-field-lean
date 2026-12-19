import Vendor.Whole.Dec18.TurokCmHartnollMp.HalfLineFE
import Vendor.Whole.Dec18.TurokCmHartnollMp.OddDirichlet
import Vendor.Whole.Dec14.GaussianShtuka.GaussianShtuka

/-!
# Hartnoll–Yang's conformal weight and Boyle–Turok's modulus: one pair of horizons, one swap, one boundary condition

Hartnoll–Yang's Wheeler–DeWitt wave (arXiv:2502.02661 eq. 5–6) has the two conformal weights `s` and `1 − s`, the roots
of `s(1 − s) = ¼ + ε²` (`RH.SelbergHalf.lap`). Boyle–Turok's universe (arXiv:2109.06204 eq. 3, 6) has the two turning
points `A₁`, `A₂` of the Friedmann equation and the modulus `m = A₁/A₂` (`RH.SheetSwap.turok_eq6`). Each was joined to
the Kerr hole (`lap_horizons`, `turning_kerr`). Here they are joined to each other.

* **The modulus of a wave** (`cay`). `m = s/(1 − s)` is the ratio of the two weights.
  - Turok's `x = (1 + m)²/m` is the reciprocal of the Wheeler–DeWitt eigenvalue (`turokX_cay`), and
    `(D − 1)²/λ` on `ℍ^D` (`turokX_lap`).
  - The sheet swap `s ↦ 1 − s` is Turok's `m ↦ 1/m` (`cay_swap`), and `cay` commutes with time reversal (`cay_conj`).
  - `cay` is the action of the parabolic element `[[1, 0], [−1, 1]]` of `SL₂(ℤ)` on the upper half plane
    (`cay_modular`, `cayγ_trace`).
* **The walls.** The reflections in Hartnoll–Yang's walls `x = ½` and `x² + y² = 1` (`RH.Vesica.σHalf`, `σUnit`) are
  the two swaps composed with time reversal. Their mirrors are the critical line and Turok's close-to-flat circle
  (`walls_are_swap_loci`), and `cay` carries one reflection to the other (`cay_σHalf`, `cay_norm_iff`).
* **The trichotomy** (`turok_eq6_wdw`). For a universe `(λ, κ, r)` and a wave with `s(1 − s) = λr/(3κ)²`, the modulus
  `cay s` satisfies Turok's eq. 6; the universe is close to flat iff `s = ½ + iε` with `ε ≠ 0` (Selberg's bound), and
  far from flat iff `s` is real off the line (an exceptional eigenvalue). The Einstein static universe is the bottom
  `¼` of the spectrum (`einstein_static_bottom`).
* **The corners** (`cay_corners`, `wdw_isotropic`). `cay` sends `(1 + i)/2` to `i` and the isotropic corner `e^{iπ/3}`
  to `ρ`. Turok's `j = 0` universe `m = e^{iπ/3}` is the wave `s = ½ + i/(2√3)`, of eigenvalue `⅓`.
* **Odd is Dirichlet.** A function odd under an involution vanishes at its fixed points
  (`RH.OddDirichlet.odd_fixed`).
  - On the billiard: an odd automorphic function vanishes on the three walls (`odd_automorphic_walls`; Hartnoll–Yang
    eq. 8–9).
  - On the boundary: a state with `ψ(x) = −w(x) ψ(1/x)` vanishes at `x = 1`, the fixed point of Turok's swap
    (`odd_inversion`; Hartnoll–Yang eq. 41, De Clerck–Hartnoll–Yang eq. 76).
  - On the critical line: `ξ((D − 1) − s) = −ξ(s)` gives `ξ(spinAxis D) = 0` (`odd_axis`; Hartnoll–Yang eq. 18, 46 at
    `D = 2`, De Clerck–Hartnoll–Yang eq. 78 at `D = 3`). For level-one cusp forms that is weight `k ≡ 2 (mod 4)`
    (`odd_centre`, `odd_centre_18`, `odd_centre_22`).
  - On a finite set of cells, with the converse: `RH.OddDirichlet.dirichlet_iff_odd`.
* **The Gaussian rung** (`complex_primon_gaussian`). De Clerck–Hartnoll–Yang's simplest complex primon gas (their
  eq. 105–110) has the factor `(1 − X)(1 − χ₄(p)X)` over a rational prime, `X = p^{−s/2}`; its trace `1 + χ₄(p)` is the
  record's `gaussCount`, the block `[1] ⊕ χ₄[1]` of `RH.RungSeries.gauss_blocks`.
* **The fixed point of Boyle–Turok–Vaibhav** (*Fixed points of classical gravity coupled with a Standard-Model-like
  theory*, eq. 12, 14; `btv_fixed_ray`, `btv_standard_model`). The
  beta functions `β_{Λ/G}`, `β₁`, `β₂` vanish exactly on the ray `n_{1/2} = 4n₁`, `n₀′ = 3n₁`, `n₀ = 0`.
-/

set_option autoImplicit false

namespace RH.HartnollTurok

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped MatrixGroups Real
open RH.CMCorners (turokX jTurok)
open RH.SelbergHalf (lap)
open RH.FoldOrbits (spinAxis)
open RH.Vesica (σHalf σUnit)
open RH.FabricEntropy (attractor)
open RH.OddDirichlet (odd_fixed)

/-! ## 1. The modulus of a wave -/

/-- `m = s/(1 − s)`, the ratio of the two conformal weights `s`, `1 − s` of a Wheeler–DeWitt wave. -/
noncomputable def cay (s : ℂ) : ℂ := s / (1 - s)

/-- **On `ℍ^D`**: the ratio of the two weights `s`, `(D − 1) − s` has Turok's `x = (D − 1)²/λ`. -/
theorem turokX_lap (D : ℝ) {s : ℂ} (h : lap D s ≠ 0) :
    turokX (s / (((D - 1 : ℝ) : ℂ) - s)) = ((D - 1 : ℝ) : ℂ) ^ 2 / lap D s :=
  (RH.SheetSwap.turokX_ratio (by ring) rfl h).1

/-- **Turok's `x` is the reciprocal Wheeler–DeWitt eigenvalue**: `(1 + m)²/m = 1/(s(1 − s))` for `m = s/(1 − s)`. -/
theorem turokX_cay {s : ℂ} (h : lap 2 s ≠ 0) : turokX (cay s) = 1 / lap 2 s := by
  have := turokX_lap 2 h
  norm_num at this
  rw [one_div]
  exact this

/-- **The sheet swap is Turok's swap**: `cay (1 − s) = 1/cay s`. -/
theorem cay_swap (s : ℂ) : cay (1 - s) = 1 / cay s := by
  unfold cay
  rw [sub_sub_cancel, one_div_div]

/-- `cay` commutes with time reversal. -/
theorem cay_conj (s : ℂ) : cay ((starRingEnd ℂ) s) = (starRingEnd ℂ) (cay s) := by
  unfold cay
  simp

/-- The parabolic element `[[1, 0], [−1, 1]]` of `SL₂(ℤ)`. -/
def cayγ : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by decide⟩

/-- Its trace is `2`: in `RH.ModularHoleZ` it is an extremal hole. -/
theorem cayγ_trace : (cayγ : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by decide

/-- **`cay` is a modular transformation**: `cayγ • z = z/(1 − z)` on the upper half plane. -/
theorem cay_modular (z : ℍ) : ((cayγ • z : ℍ) : ℂ) = cay z := by
  rw [coe_specialLinearGroup_apply]
  simp only [cayγ, cay]
  simp
  congr 1
  ring

/-- `Im (cay s) = Im s/|1 − s|²`. -/
theorem cay_im (s : ℂ) : (cay s).im = s.im / normSq (1 - s) := by
  unfold cay
  rw [div_im]
  simp only [sub_re, one_re, sub_im, one_im, zero_sub]
  ring

/-- **The critical line goes to Turok's circle**: `‖cay s‖ = 1` iff `Re s = ½`. -/
theorem cay_norm_iff {s : ℂ} (hs : s ≠ 1) : ‖cay s‖ = 1 ↔ s.re = 1 / 2 := by
  have h1 : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  have hn : 0 < ‖1 - s‖ := norm_pos_iff.2 h1
  unfold cay
  rw [norm_div, div_eq_one_iff_eq hn.ne']
  have e1 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have e2 : ‖1 - s‖ ^ 2 = (1 - s.re) ^ 2 + s.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im]
    ring
  constructor
  · intro h
    have : ‖s‖ ^ 2 = ‖1 - s‖ ^ 2 := by rw [h]
    rw [e1, e2] at this
    linarith
  · intro h
    have hsq : ‖s‖ ^ 2 = ‖1 - s‖ ^ 2 := by
      rw [e1, e2, h]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-! ## 2. The walls of the billiard are where a swap is time reversal -/

/-- **The two walls.** `σHalf` (the reflection in `x = ½`) fixes `τ` iff `1 − τ = τ̄` iff `Re τ = ½`; `σUnit` (the
reflection in `|τ| = 1`) fixes `τ` iff `1/τ = τ̄` iff `‖τ‖ = 1`. -/
theorem walls_are_swap_loci {τ : ℂ} (h0 : τ ≠ 0) :
    (σHalf τ = τ ↔ 1 - τ = (starRingEnd ℂ) τ) ∧ (σHalf τ = τ ↔ τ.re = 1 / 2) ∧
      (σUnit τ = τ ↔ 1 / τ = (starRingEnd ℂ) τ) ∧ (σUnit τ = τ ↔ ‖τ‖ = 1) := by
  have hc : (starRingEnd ℂ) τ ≠ 0 := by simpa using h0
  have a : σHalf τ = τ ↔ 1 - τ = (starRingEnd ℂ) τ := by
    unfold σHalf
    constructor <;> intro h <;> linear_combination h
  have b : 1 - τ = (starRingEnd ℂ) τ ↔ τ.re = 1 / 2 := by
    have := RH.SpinHalf.reflect_eq_conj_iff 2 τ
    unfold spinAxis at this
    norm_num at this
    exact this
  have c : σUnit τ = τ ↔ 1 / τ = (starRingEnd ℂ) τ := by
    unfold σUnit
    rw [div_eq_iff hc, div_eq_iff h0]
    constructor <;> intro h <;> linear_combination h
  exact ⟨a, a.trans b, c, c.trans (RH.SpinHalf.turok_swap_conj h0)⟩

/-- **`cay` carries the wall `x = ½` to the wall `|τ| = 1`**: `cay (σHalf s) = σUnit (cay s)`. -/
theorem cay_σHalf (s : ℂ) : cay (σHalf s) = σUnit (cay s) := by
  have h : σHalf s = 1 - (starRingEnd ℂ) s := rfl
  rw [h, cay_swap, cay_conj]
  rfl

/-! ## 3. The trichotomy: Turok's universes and Selberg's bound -/

/-- **Turok's eq. 6 is the Wheeler–DeWitt equation.** For a universe `(λ, κ, r)` and a wave with
`s(1 − s) = λr/(3κ)²`: the modulus `cay s` satisfies `(1 + m)²/m = (3κ)²/(λr)`; the universe is close to flat iff
`s = ½ + iε` with `ε ≠ 0`; it is far from flat iff `s` is real and off the line. -/
theorem turok_eq6_wdw {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 < r) (hκ : κ ≠ 0) {s : ℂ}
    (hs : lap 2 s = ((lam * r / (3 * κ) ^ 2 : ℝ) : ℂ)) :
    turokX (cay s) = (((3 * κ) ^ 2 / (lam * r) : ℝ) : ℂ) ∧
      ((3 * κ) ^ 2 < 4 * lam * r ↔ s.re = 1 / 2 ∧ s.im ≠ 0) ∧
      (4 * lam * r < (3 * κ) ^ 2 ↔ s.im = 0 ∧ s.re ≠ 1 / 2) := by
  have hk : 0 < (3 * κ) ^ 2 := by positivity
  have hpos : 0 < lam * r / (3 * κ) ^ 2 := by positivity
  have hne : lap 2 s ≠ 0 := by
    rw [hs]
    exact_mod_cast hpos.ne'
  have him : (lap 2 s).im = 0 := by rw [hs, ofReal_im]
  have hre : (lap 2 s).re = lam * r / (3 * κ) ^ 2 := by rw [hs, ofReal_re]
  have hax : spinAxis 2 = 1 / 2 := RH.SelbergHalf.ladder_axes.1
  refine ⟨?_, ?_, ?_⟩
  · rw [turokX_cay hne, hs]
    push_cast
    field_simp
  · have := RH.SelbergHalf.selberg_iff him
    rw [hre, hax] at this
    rw [← this, lt_div_iff₀ hk]
    constructor <;> intro h <;> nlinarith
  · have := RH.SelbergHalf.exceptional_iff him
    rw [hre, hax] at this
    rw [← this, div_lt_iff₀ hk]
    constructor <;> intro h <;> nlinarith

/-- **The Einstein static universe is the bottom of the spectrum**: `(3κ)² = 4λr` iff `λr/(3κ)² = ¼`, and there
`s = ½`, `cay s = 1`. -/
theorem einstein_static_bottom {lam κ r : ℝ} (hκ : κ ≠ 0) :
    ((3 * κ) ^ 2 = 4 * lam * r ↔ lam * r / (3 * κ) ^ 2 = spinAxis 2 ^ 2) ∧ lap 2 (1 / 2) = ((spinAxis 2 ^ 2 : ℝ) : ℂ) ∧
      cay (1 / 2) = 1 := by
  have hk : (3 * κ) ^ 2 ≠ 0 := by positivity
  have hax : spinAxis 2 = 1 / 2 := RH.SelbergHalf.ladder_axes.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hax, div_eq_iff hk]
    constructor <;> intro h <;> linarith
  · rw [hax]
    unfold lap
    push_cast
    norm_num
  · unfold cay
    norm_num

/-! ## 4. The corners -/

/-- **The corners under `cay`**: `(1 + i)/2 ↦ i`, and the isotropic corner `e^{iπ/3} ↦ ρ` (the attractors of `(1, 1)`
and `(−1, 1)`). -/
theorem cay_corners :
    cay ((1 + I) / 2) = I ∧ cay (attractor 1 1) = attractor (-1) 1 := by
  constructor
  · unfold cay
    have h : (1 : ℂ) - (1 + I) / 2 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    rw [div_eq_iff h]
    linear_combination (1 / 2 : ℂ) * I_sq
  · have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have e1 : attractor 1 1 = ⟨1 / 2, √3 / 2⟩ := RH.Vesica.attractor_isotropic
    have e2 : attractor (-1) 1 = ⟨-1 / 2, √3 / 2⟩ := by
      apply Complex.ext <;> norm_num [RH.FabricEntropy.attractor]
    rw [e1, e2]
    unfold cay
    have h : (1 : ℂ) - ⟨1 / 2, √3 / 2⟩ ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    rw [div_eq_iff h]
    apply Complex.ext
    · simp only [mul_re, sub_re, one_re, sub_im, one_im]
      nlinarith
    · simp only [mul_im, sub_re, one_re, sub_im, one_im]
      nlinarith

/-- **Turok's isotropic universe as a wave**: the weight `s = ½ + i/(2√3)` has eigenvalue `⅓`, and its modulus is
`e^{iπ/3}`, with `x = 3` and `j = 0`. -/
theorem wdw_isotropic :
    lap 2 ⟨1 / 2, √3 / 6⟩ = 1 / 3 ∧ cay ⟨1 / 2, √3 / 6⟩ = attractor 1 1 ∧ turokX (attractor 1 1) = 3 ∧
      jTurok (3 : ℂ) = 0 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, RH.HeckeHoles.turok_j_zero_corner.1, RH.HeckeHoles.turok_j_zero_corner.2.1⟩
  · unfold lap
    apply Complex.ext
    · simp only [mul_re, sub_re, ofReal_re, sub_im, ofReal_im, div_re, one_re, re_ofNat, im_ofNat, one_im, normSq_ofNat]
      nlinarith
    · simp only [mul_im, sub_re, ofReal_re, sub_im, ofReal_im, div_im, one_re, re_ofNat, im_ofNat, one_im, normSq_ofNat]
      nlinarith
  · rw [RH.Vesica.attractor_isotropic]
    unfold cay
    have h : (1 : ℂ) - ⟨1 / 2, √3 / 6⟩ ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    rw [div_eq_iff h]
    apply Complex.ext
    · simp only [mul_re, sub_re, one_re, sub_im, one_im]
      nlinarith
    · simp only [mul_im, sub_re, one_re, sub_im, one_im]
      nlinarith

/-! ## 5. Odd is Dirichlet -/

/-- **On the billiard** (Hartnoll–Yang eq. 8–9): a function that is invariant under `z ↦ z + 1` and `z ↦ −1/z` and odd
under `z ↦ −z̄` vanishes on the three walls `x = 0`, `x = ½` and `|z| = 1`. -/
theorem odd_automorphic_walls (Ψ : ℂ → ℂ) (hT : ∀ z, Ψ (z + 1) = Ψ z) (hS : ∀ z, z ≠ 0 → Ψ (-1 / z) = Ψ z)
    (hodd : ∀ z, Ψ (-(starRingEnd ℂ) z) = -Ψ z) (z : ℂ) :
    (z.re = 0 → Ψ z = 0) ∧ (z.re = 1 / 2 → Ψ z = 0) ∧ (‖z‖ = 1 → Ψ z = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine odd_fixed Ψ (fun w => -(starRingEnd ℂ) w) hodd ?_
    apply Complex.ext <;> simp [h]
  · have hσ : ∀ w, Ψ (σHalf w) = -Ψ w := by
      intro w
      have : σHalf w = -(starRingEnd ℂ) w + 1 := by unfold σHalf; ring
      rw [this, hT, hodd]
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at h
    exact odd_fixed Ψ σHalf hσ ((walls_are_swap_loci hz0).2.1.2 h)
  · have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at h
    have hσ : ∀ w, w ≠ 0 → Ψ (σUnit w) = -Ψ w := by
      intro w hw
      have hc : -(starRingEnd ℂ) w ≠ 0 := by simpa using hw
      have : σUnit w = -1 / (-(starRingEnd ℂ) w) := by
        unfold σUnit
        rw [neg_div_neg_eq]
      rw [this, hS _ hc, hodd]
    have hfix : σUnit z = z := (walls_are_swap_loci hz0).2.2.2.2 h
    have h1 := hσ z hz0
    rw [hfix] at h1
    have h2 : (2 : ℂ) * Ψ z = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **On the boundary** (Hartnoll–Yang eq. 41, De Clerck–Hartnoll–Yang eq. 76): a state that is odd under the inversion
`x ↦ 1/x` up to a weight `w` with `w 1 = 1` vanishes at `x = 1`. -/
theorem odd_inversion (ψ w : ℝ → ℂ) (hw : w 1 = 1) (h : ∀ x : ℝ, 0 < x → ψ x = -(w x * ψ (1 / x))) : ψ 1 = 0 := by
  have h1 := h 1 one_pos
  rw [hw, one_mul, div_one] at h1
  have h2 : (2 : ℂ) * ψ 1 = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **On the axis of `ℍ^D`** (Hartnoll–Yang eq. 18 at `D = 2`, De Clerck–Hartnoll–Yang eq. 78 at `D = 3`): a function
odd under the sheet swap `s ↦ (D − 1) − s` vanishes at `s = spinAxis D`. -/
theorem odd_axis (D : ℝ) (ξ : ℂ → ℂ) (h : ∀ s, ξ (((D - 1 : ℝ) : ℂ) - s) = -ξ s) : ξ (spinAxis D : ℂ) = 0 := by
  refine odd_fixed ξ (fun s => ((D - 1 : ℝ) : ℂ) - s) h ?_
  unfold spinAxis
  push_cast
  ring

/-- **On the critical line** (Hartnoll–Yang eq. 18): a level-one cusp form whose functional equation has sign `−1`
vanishes at the centre `s = ½` of its line. -/
theorem odd_centre {k : ℤ} (hk : 0 < k) (hodd : (I : ℂ) ^ k = -1) (f : CuspForm 𝒮ℒ k) :
    RH.HalfLineFE.Λn hk f (1 / 2) = 0 := by
  refine odd_fixed (RH.HalfLineFE.Λn hk f) (fun s => 1 - s) (fun s => ?_) (by norm_num)
  rw [RH.HalfLineFE.across_half_line, hodd]
  ring

/-- Weight 18: every level-one cusp form vanishes at the centre. -/
theorem odd_centre_18 (f : CuspForm 𝒮ℒ 18) : RH.HalfLineFE.Λn (by norm_num) f (1 / 2) = 0 :=
  odd_centre (by norm_num) (by
    rw [show (18 : ℤ) = ((18 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (18 : ℕ) = 2 * 9 by norm_num, pow_mul, I_sq]
    norm_num) f

/-- Weight 22: every level-one cusp form vanishes at the centre. -/
theorem odd_centre_22 (f : CuspForm 𝒮ℒ 22) : RH.HalfLineFE.Λn (by norm_num) f (1 / 2) = 0 :=
  odd_centre (by norm_num) (by
    rw [show (22 : ℤ) = ((22 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (22 : ℕ) = 2 * 11 by norm_num, pow_mul, I_sq]
    norm_num) f

/-! ## 6. De Clerck–Hartnoll–Yang's simplest complex primon gas is the Gaussian rung -/

/-- **The factor of `ζ_{ℤ[i]}` over a rational prime** (their eq. 106–110) is `(1 − X)(1 − χ₄(p)X)`: `(1 − X)²` at a
split prime, `1 − X²` at an inert prime, `1 − X` at the ramified prime; and its trace `1 + χ₄(p)` is `gaussCount p`. -/
theorem complex_primon_gaussian (p : ℕ) (X : ℂ) :
    ((RH.GaussianShtuka.gaussCount p : ℤ) = 1 + ZMod.χ₄ (p : ZMod 4)) ∧
      (ZMod.χ₄ (p : ZMod 4) = 1 → (1 - X) * (1 - ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℂ) * X) = (1 - X) ^ 2) ∧
      (ZMod.χ₄ (p : ZMod 4) = -1 → (1 - X) * (1 - ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℂ) * X) = 1 - X ^ 2) ∧
      (ZMod.χ₄ (p : ZMod 4) = 0 → (1 - X) * (1 - ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℂ) * X) = 1 - X) := by
  refine ⟨RH.GaussianShtuka.gaussCount_cast p, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h]
    push_cast
    ring
  · rw [h]
    push_cast
    ring
  · rw [h]
    push_cast
    ring

/-! ## 7. The gravitational fixed point of Boyle–Turok–Vaibhav -/

/-- **The fixed ray** (their eq. 12). With `n₁` gauge fields, `n½` Weyl spinors, `n₀` Klein–Gordon scalars and `n₀′`
Fradkin–Tseytlin scalars, the three beta functions `β_{Λ/G} ∝ n₀ − 2n½ + 2n₁ + 2n₀′`,
`β₁ ∝ (3/2)n₀ + (9/2)n½ + 18n₁ − 12n₀′` and `β₂ ∝ −(1/2)n₀ − (11/4)n½ − 31n₁ + 14n₀′` all vanish iff `n½ = 4n₁`,
`n₀′ = 3n₁` and `n₀ = 0`. -/
theorem btv_fixed_ray (n1 nh n0 n0' : ℚ) :
    (n0 - 2 * nh + 2 * n1 + 2 * n0' = 0 ∧ 3 / 2 * n0 + 9 / 2 * nh + 18 * n1 - 12 * n0' = 0 ∧
        -(1 / 2) * n0 - 11 / 4 * nh - 31 * n1 + 14 * n0' = 0) ↔
      (nh = 4 * n1 ∧ n0' = 3 * n1 ∧ n0 = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **The standard model's point on the ray** (their eq. 14): `(n₁, n½, n₀, n₀′) = (12, 48, 0, 36)`. There
`n½ − 4n₁ + n₀′ = 36`, so `G̃* = 12π/36`, and the numerator of `Λ̃*` is zero. -/
theorem btv_standard_model :
    ((48 : ℚ) = 4 * 12 ∧ (36 : ℚ) = 3 * 12) ∧ (48 : ℚ) - 4 * 12 + 36 = 36 ∧ (0 : ℚ) - 2 * 48 + 2 * 12 + 2 * 36 = 0 := by
  norm_num

/-! ## 8. The seam -/

/-- **Hartnoll–Yang and Boyle–Turok on one object.**
* The modulus of a wave is `cay s = s/(1 − s)`, a modular transformation; the sheet swap is Turok's swap, and
  Turok's `x` is the reciprocal eigenvalue.
* `cay` carries the wall `x = ½` (the critical line) to the wall `|τ| = 1` (the close-to-flat circle).
* A function odd under the sheet swap vanishes on the axis, and one odd under Turok's swap at `x = 1`. -/
theorem hartnoll_turok :
    (∀ s : ℂ, cay (1 - s) = 1 / cay s) ∧ (∀ z : ℍ, ((cayγ • z : ℍ) : ℂ) = cay z) ∧
      (∀ s : ℂ, lap 2 s ≠ 0 → turokX (cay s) = 1 / lap 2 s) ∧
      (∀ s : ℂ, cay (σHalf s) = σUnit (cay s)) ∧ (∀ s : ℂ, s ≠ 1 → (‖cay s‖ = 1 ↔ s.re = 1 / 2)) ∧
      (∀ (D : ℝ) (ξ : ℂ → ℂ), (∀ s, ξ (((D - 1 : ℝ) : ℂ) - s) = -ξ s) → ξ (spinAxis D : ℂ) = 0) ∧
      (∀ ψ w : ℝ → ℂ, w 1 = 1 → (∀ x : ℝ, 0 < x → ψ x = -(w x * ψ (1 / x))) → ψ 1 = 0) :=
  ⟨cay_swap, cay_modular, fun _ h => turokX_cay h, cay_σHalf, fun _ h => cay_norm_iff h, odd_axis, odd_inversion⟩

end RH.HartnollTurok
