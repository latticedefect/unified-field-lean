import Vendor.Whole.Dec18.TurokCmHartnollMp.HartnollTurok

/-!
# Boyle–Turok's universe is a point of Hartnoll–Yang's billiard table

Boyle–Turok's Friedmann equation (arXiv:2109.06204 eq. 3) is the binary quadratic form `λA² − 3κA + r` in `A = a²`
(`RH.SheetSwap.turning`), with `λ` the dark energy, `κ` the spatial curvature and `r` the radiation. A close-to-flat
universe, `(3κ)² < 4λr`, has one turning point in the upper half plane, `pt λ κ r`. Hartnoll–Yang's universe near the
singularity is a point `x + iy` of the upper half plane, with scale-factor exponents `β₁, β₂, β₃` (arXiv:2502.02661
eq. 3; `RH.Vesica.β₁`), confined to `0 ≤ x ≤ ½`, `x² + y² ≥ 1` (their eq. 4). Read at `pt`:

* `beta_pt`: the three exponents are linear in Turok's three parameters,
  `β₁ : β₂ : β₃ = 3κ : 2λ − 3κ : 2r − 3κ`.
* `walls_pt`: the wall `β₁ = 0` is the flat universes `κ = 0`; the wall `β₁ = β₂` is `3κ = λ`; the wall `β₂ = β₃` is
  `λ = r`, the universes fixed by Turok's duality. `isotropic_pt`: `β₁ = β₂ = β₃` iff `3κ = λ = r`.
* `billiard_pt`: the billiard table is `0 ≤ 3κ ≤ λ ≤ r`.
* `pt_duality`: Turok's duality `λ ↔ r` (his eq. 4) is the reflection in the wall `x² + y² = 1`; `pt_flip`: the sign
  of the curvature is the reflection in the wall `x = 0`; `pt_reflect_half`: the reflection in `x = ½` is
  `3κ ↦ 2λ − 3κ`, `r ↦ r + λ − 3κ`. Each fixes the discriminant `(3κ)² − 4λr`.
* `pt_polar`: in Hartnoll–Yang's polar coordinates (their eq. 56; De Clerck–Hartnoll–Yang eq. 54, 67) the radius is
  `ρ² = r/λ`, so their inversion `ρ ↦ 1/ρ` is the duality; and `turokX_pt`: Turok's `x = (3κ)²/(λr)` is
  `4cos²θ` of the polar angle.
* `wave_pt`: the conformal weight of the universe is `s = pt/(2 Re pt)`, on the line `Re s = ½`, with eigenvalue
  `λr/(3κ)²` and modulus `cay s = pt/conj pt`.
* `corner_universes`: the flat self-dual universe `κ = 0`, `λ = r` is the corner `i`; the isotropic universe
  `3κ = λ = r` is the corner `e^{iπ/3}`.
-/

set_option autoImplicit false

namespace RH.FriedmannBilliard

open Complex
open RH.Vesica (β₁ β₂ β₃ σHalf σUnit)
open RH.SheetSwap (turning)
open RH.FabricEntropy (attractor)
open RH.CMCorners (turokX)
open RH.SelbergHalf (lap)
open RH.HartnollTurok (cay)

/-- The turning point in the upper half plane of the universe `(λ, κ, r)`: the root of `λA² − 3κA + r`. -/
noncomputable def pt (lam κ r : ℝ) : ℂ := attractor (3 * κ / lam) (r / lam)

theorem pt_re (lam κ r : ℝ) : (pt lam κ r).re = 3 * κ / (2 * lam) := by
  simp only [pt, attractor]
  ring

theorem pt_im {lam : ℝ} (hl : 0 < lam) (κ r : ℝ) :
    (pt lam κ r).im = √(4 * lam * r - (3 * κ) ^ 2) / (2 * lam) := by
  have e : 4 * (r / lam) - (3 * κ / lam) ^ 2 = (4 * lam * r - (3 * κ) ^ 2) / lam ^ 2 := by
    field_simp
  simp only [pt, attractor]
  rw [e, Real.sqrt_div' _ (sq_nonneg lam), Real.sqrt_sq hl.le]
  ring

theorem pt_im_pos {lam κ r : ℝ} (hl : 0 < lam) (hcf : (3 * κ) ^ 2 < 4 * lam * r) : 0 < (pt lam κ r).im := by
  rw [pt_im hl]
  have : 0 < √(4 * lam * r - (3 * κ) ^ 2) := Real.sqrt_pos.2 (by linarith)
  positivity

/-- `x² + y² = r/λ`. -/
theorem pt_normSq {lam κ r : ℝ} (hl : 0 < lam) (hcf : (3 * κ) ^ 2 ≤ 4 * lam * r) :
    (pt lam κ r).re ^ 2 + (pt lam κ r).im ^ 2 = r / lam := by
  rw [pt_re, pt_im hl, div_pow, div_pow, Real.sq_sqrt (by linarith)]
  field_simp
  ring

/-- **The point is a turning point**: `λA² − 3κA + r = 0` at `A = pt λ κ r`. -/
theorem turning_pt {lam κ r : ℝ} (hl : 0 < lam) (hcf : (3 * κ) ^ 2 ≤ 4 * lam * r) :
    turning (lam : ℂ) (κ : ℂ) (r : ℂ) (pt lam κ r) = 0 := by
  have hA : (3 * κ / lam) ^ 2 ≤ 4 * (r / lam) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc (3 * κ) ^ 2 ≤ 4 * lam * r := hcf
      _ = 4 * (r / lam) * lam ^ 2 := by field_simp
  have h := RH.FabricEntropy.attractor_root hA
  have hl' : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold turning pt
  push_cast at h ⊢
  have h2 : (lam : ℂ) * (attractor (3 * κ / lam) (r / lam) ^ 2 - (3 * (κ : ℂ) / lam) * attractor (3 * κ / lam) (r / lam) +
      (r : ℂ) / lam) = 0 := by rw [h, mul_zero]
  rw [← h2]
  field_simp

/-! ## 1. Hartnoll–Yang's exponents are linear in Turok's parameters -/

/-- **`β₁ : β₂ : β₃ = 3κ : 2λ − 3κ : 2r − 3κ`** at the point of a close-to-flat universe. -/
theorem beta_pt {lam κ r : ℝ} (s : ℝ) (hl : 0 < lam) (hcf : (3 * κ) ^ 2 < 4 * lam * r) :
    β₁ s (pt lam κ r).re (pt lam κ r).im = s * (3 * κ) / (2 * lam * (pt lam κ r).im) ∧
      β₂ s (pt lam κ r).re (pt lam κ r).im = s * (2 * lam - 3 * κ) / (2 * lam * (pt lam κ r).im) ∧
      β₃ s (pt lam κ r).re (pt lam κ r).im = s * (2 * r - 3 * κ) / (2 * lam * (pt lam κ r).im) := by
  have hy := (pt_im_pos hl hcf).ne'
  have hn := pt_normSq hl hcf.le
  have hx := pt_re lam κ r
  have hl0 := hl.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold β₁
    rw [hx]
    field_simp
  · unfold β₂
    rw [hx]
    field_simp
  · unfold β₃
    have e : (pt lam κ r).re * ((pt lam κ r).re - 1) + (pt lam κ r).im ^ 2 = r / lam - 3 * κ / (2 * lam) := by
      rw [← hn, hx]
      ring
    rw [e]
    field_simp

/-- **The three walls.** `β₁ = 0` iff `κ = 0` (flat); `β₁ = β₂` iff `3κ = λ`; `β₂ = β₃` iff `λ = r` (self-dual). -/
theorem walls_pt {lam κ r s : ℝ} (hs : s ≠ 0) (hl : 0 < lam) (hcf : (3 * κ) ^ 2 < 4 * lam * r) :
    (β₁ s (pt lam κ r).re (pt lam κ r).im = 0 ↔ κ = 0) ∧
      (β₁ s (pt lam κ r).re (pt lam κ r).im = β₂ s (pt lam κ r).re (pt lam κ r).im ↔ 3 * κ = lam) ∧
      (β₂ s (pt lam κ r).re (pt lam κ r).im = β₃ s (pt lam κ r).re (pt lam κ r).im ↔ lam = r) := by
  have hy := (pt_im_pos hl hcf).ne'
  have hn := pt_normSq hl hcf.le
  have hl0 := hl.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [RH.Vesica.β₁_eq_zero_iff hs hy, pt_re, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h (by positivity)
    · intro h
      exact Or.inl (by rw [h]; ring)
  · rw [RH.Vesica.β₁_eq_β₂_iff hs hy, pt_re, div_eq_iff (by positivity)]
    constructor <;> intro h <;> linarith
  · rw [RH.Vesica.β₂_eq_β₃_iff hs hy, hn, div_eq_iff hl0]
    constructor <;> intro h <;> linarith

/-- **Isotropy**: `β₁ = β₂ = β₃` iff `3κ = λ = r`. -/
theorem isotropic_pt {lam κ r s : ℝ} (hs : s ≠ 0) (hl : 0 < lam) (hcf : (3 * κ) ^ 2 < 4 * lam * r) :
    (β₁ s (pt lam κ r).re (pt lam κ r).im = β₂ s (pt lam κ r).re (pt lam κ r).im ∧
        β₂ s (pt lam κ r).re (pt lam κ r).im = β₃ s (pt lam κ r).re (pt lam κ r).im) ↔ (3 * κ = lam ∧ lam = r) := by
  obtain ⟨-, h2, h3⟩ := walls_pt hs hl hcf
  rw [h2, h3]

/-- **The billiard table** (Hartnoll–Yang eq. 4): `0 ≤ x ≤ ½` and `x² + y² ≥ 1` iff `0 ≤ 3κ ≤ λ ≤ r`. -/
theorem billiard_pt {lam κ r : ℝ} (hl : 0 < lam) (hcf : (3 * κ) ^ 2 ≤ 4 * lam * r) :
    (0 ≤ (pt lam κ r).re ∧ (pt lam κ r).re ≤ 1 / 2 ∧ 1 ≤ (pt lam κ r).re ^ 2 + (pt lam κ r).im ^ 2) ↔
      (0 ≤ κ ∧ 3 * κ ≤ lam ∧ lam ≤ r) := by
  rw [pt_normSq hl hcf, pt_re, le_div_iff₀ hl, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ## 2. The reflections in the walls are the symmetries of the Friedmann data -/

/-- **Turok's duality is the reflection in the wall `x² + y² = 1`**: `pt r κ λ = 1/conj (pt λ κ r)`. -/
theorem pt_duality {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 < r) (hcf : (3 * κ) ^ 2 ≤ 4 * lam * r) :
    pt r κ lam = σUnit (pt lam κ r) := by
  have hn := pt_normSq hl hcf
  have hns : normSq (pt lam κ r) = r / lam := by rw [normSq_apply, ← hn]; ring
  have hne : pt lam κ r ≠ 0 := by
    intro h
    rw [h, map_zero] at hns
    have : 0 < r / lam := by positivity
    linarith
  have hc : (starRingEnd ℂ) (pt lam κ r) ≠ 0 := by simpa using hne
  unfold σUnit
  rw [eq_div_iff hc]
  have e : 4 * r * lam - (3 * κ) ^ 2 = 4 * lam * r - (3 * κ) ^ 2 := by ring
  apply Complex.ext
  · simp only [mul_re, conj_re, conj_im, one_re]
    rw [pt_re, pt_re, pt_im hr, pt_im hl, e]
    have hs : √(4 * lam * r - (3 * κ) ^ 2) ^ 2 = 4 * lam * r - (3 * κ) ^ 2 := Real.sq_sqrt (by linarith)
    set S := √(4 * lam * r - (3 * κ) ^ 2)
    field_simp
    nlinarith [hs]
  · simp only [mul_im, conj_re, conj_im, one_im]
    rw [pt_re, pt_re, pt_im hr, pt_im hl, e]
    set S := √(4 * lam * r - (3 * κ) ^ 2)
    field_simp
    ring

/-- **The sign of the curvature is the reflection in the wall `x = 0`**: `pt λ (−κ) r = −conj (pt λ κ r)`. -/
theorem pt_flip {lam : ℝ} (hl : 0 < lam) (κ r : ℝ) : pt lam (-κ) r = -(starRingEnd ℂ) (pt lam κ r) := by
  apply Complex.ext
  · simp only [neg_re, conj_re]
    rw [pt_re, pt_re]
    ring
  · simp only [neg_im, conj_im, neg_neg]
    rw [pt_im hl, pt_im hl]
    ring_nf

/-- **The reflection in the wall `x = ½`** is `3κ ↦ 2λ − 3κ`, `r ↦ r + λ − 3κ`. -/
theorem pt_reflect_half {lam : ℝ} (hl : 0 < lam) (κ r : ℝ) :
    pt lam ((2 * lam - 3 * κ) / 3) (r + lam - 3 * κ) = σHalf (pt lam κ r) := by
  unfold σHalf
  apply Complex.ext
  · simp only [sub_re, one_re, conj_re]
    rw [pt_re, pt_re]
    field_simp
  · simp only [sub_im, one_im, conj_im, zero_sub, neg_neg]
    rw [pt_im hl, pt_im hl]
    congr 2
    ring

/-- The three reflections fix the discriminant `(3κ)² − 4λr`. -/
theorem disc_invariant (lam κ r : ℝ) :
    (3 * κ) ^ 2 - 4 * r * lam = (3 * κ) ^ 2 - 4 * lam * r ∧ (3 * -κ) ^ 2 - 4 * lam * r = (3 * κ) ^ 2 - 4 * lam * r ∧
      (3 * ((2 * lam - 3 * κ) / 3)) ^ 2 - 4 * lam * (r + lam - 3 * κ) = (3 * κ) ^ 2 - 4 * lam * r := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ## 3. Polar coordinates, Turok's `x` and the conformal weight -/

/-- **The radius is the ratio of radiation to dark energy**: `‖pt‖² = r/λ`, and the dual universe has the inverse
radius. -/
theorem pt_polar {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 < r) (hcf : (3 * κ) ^ 2 ≤ 4 * lam * r) :
    normSq (pt lam κ r) = r / lam ∧ normSq (pt r κ lam) = 1 / normSq (pt lam κ r) := by
  have h1 : normSq (pt lam κ r) = r / lam := by
    rw [normSq_apply, ← pt_normSq hl hcf]
    ring
  have h2 : normSq (pt r κ lam) = lam / r := by
    rw [normSq_apply, ← pt_normSq (lam := r) (κ := κ) (r := lam) hr (by linarith)]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, h2, one_div_div]

/-- **Turok's `x` is `4cos²θ` of the polar angle**: for the ratio `m` of the two turning points,
`(1 + m)²/m = (3κ)²/(λr) = 4x²/(x² + y²)`. -/
theorem turokX_pt {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 < r) (hcf : (3 * κ) ^ 2 ≤ 4 * lam * r) :
    turokX (pt lam κ r / (starRingEnd ℂ) (pt lam κ r)) = (((3 * κ) ^ 2 / (lam * r) : ℝ) : ℂ) ∧
      (3 * κ) ^ 2 / (lam * r) = 4 * (pt lam κ r).re ^ 2 / ((pt lam κ r).re ^ 2 + (pt lam κ r).im ^ 2) := by
  have hn := pt_normSq hl hcf
  have hns : normSq (pt lam κ r) = r / lam := (pt_polar hl hr hcf).1
  have hsum : pt lam κ r + (starRingEnd ℂ) (pt lam κ r) = ((3 * κ / lam : ℝ) : ℂ) := by
    rw [add_conj, pt_re]
    push_cast
    field_simp
  have hprod : pt lam κ r * (starRingEnd ℂ) (pt lam κ r) = ((r / lam : ℝ) : ℂ) := by
    rw [mul_conj, hns]
  have hp : ((r / lam : ℝ) : ℂ) ≠ 0 := by
    have : 0 < r / lam := by positivity
    exact_mod_cast this.ne'
  refine ⟨?_, ?_⟩
  · rw [(RH.SheetSwap.turokX_ratio hsum hprod hp).1]
    push_cast
    field_simp
  · rw [hn, pt_re]
    field_simp
    ring

/-- **The conformal weight of a universe**: `s = pt/(2 Re pt)` has `Re s = ½`, eigenvalue `s(1 − s) = λr/(3κ)²`, and
modulus `cay s = pt/conj pt`. -/
theorem wave_pt {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 < r) (hκ : κ ≠ 0) (hcf : (3 * κ) ^ 2 ≤ 4 * lam * r) :
    (pt lam κ r / ((2 * (pt lam κ r).re : ℝ) : ℂ)).re = 1 / 2 ∧
      lap 2 (pt lam κ r / ((2 * (pt lam κ r).re : ℝ) : ℂ)) = ((lam * r / (3 * κ) ^ 2 : ℝ) : ℂ) ∧
      cay (pt lam κ r / ((2 * (pt lam κ r).re : ℝ) : ℂ)) = pt lam κ r / (starRingEnd ℂ) (pt lam κ r) := by
  have hx : (pt lam κ r).re ≠ 0 := by
    rw [pt_re]
    positivity
  have h2x : ((2 * (pt lam κ r).re : ℝ) : ℂ) ≠ 0 := by
    have : 2 * (pt lam κ r).re ≠ 0 := by positivity
    exact_mod_cast this
  have hns : normSq (pt lam κ r) = r / lam := (pt_polar hl hr hcf).1
  have hsum : pt lam κ r + (starRingEnd ℂ) (pt lam κ r) = ((2 * (pt lam κ r).re : ℝ) : ℂ) := add_conj _
  have hprod : pt lam κ r * (starRingEnd ℂ) (pt lam κ r) = ((r / lam : ℝ) : ℂ) := by rw [mul_conj, hns]
  have hone : (1 : ℂ) - pt lam κ r / ((2 * (pt lam κ r).re : ℝ) : ℂ) =
      (starRingEnd ℂ) (pt lam κ r) / ((2 * (pt lam κ r).re : ℝ) : ℂ) := by
    rw [eq_div_iff h2x, sub_mul, div_mul_cancel₀ _ h2x, ← hsum]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [div_ofReal_re]
    field_simp
  · unfold lap
    have e : ((2 - 1 : ℝ) : ℂ) = 1 := by norm_num
    rw [e, hone, div_mul_div_comm, hprod, pt_re]
    push_cast
    field_simp
  · unfold cay
    rw [hone, div_div_div_cancel_right₀ h2x]

/-- **The corner universes**: the flat self-dual universe `(1, 0, 1)` is the corner `i`, and the isotropic universe
`3κ = λ = r` is the corner `e^{iπ/3}`. -/
theorem corner_universes : pt 1 0 1 = I ∧ pt 1 (1 / 3) 1 = attractor 1 1 := by
  constructor
  · have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    apply Complex.ext <;> simp [pt, attractor, h4]
  · unfold pt
    norm_num

/-! ## 4. The seam -/

/-- **Turok's universe on Hartnoll–Yang's table.** For a close-to-flat universe `(λ, κ, r)` with `λ, r > 0`:
its point is a turning point; the three exponents are `3κ : 2λ − 3κ : 2r − 3κ`; the duality `λ ↔ r` is the reflection
in the unit circle and inverts the radius `ρ² = r/λ`; and Turok's `x` is `(3κ)²/(λr)`. -/
theorem friedmann_billiard {lam κ r : ℝ} (s : ℝ) (hl : 0 < lam) (hr : 0 < r) (hcf : (3 * κ) ^ 2 < 4 * lam * r) :
    turning (lam : ℂ) (κ : ℂ) (r : ℂ) (pt lam κ r) = 0 ∧ 0 < (pt lam κ r).im ∧
      (β₁ s (pt lam κ r).re (pt lam κ r).im = s * (3 * κ) / (2 * lam * (pt lam κ r).im) ∧
        β₂ s (pt lam κ r).re (pt lam κ r).im = s * (2 * lam - 3 * κ) / (2 * lam * (pt lam κ r).im) ∧
        β₃ s (pt lam κ r).re (pt lam κ r).im = s * (2 * r - 3 * κ) / (2 * lam * (pt lam κ r).im)) ∧
      pt r κ lam = σUnit (pt lam κ r) ∧ normSq (pt lam κ r) = r / lam ∧
      turokX (pt lam κ r / (starRingEnd ℂ) (pt lam κ r)) = (((3 * κ) ^ 2 / (lam * r) : ℝ) : ℂ) :=
  ⟨turning_pt hl hcf.le, pt_im_pos hl hcf, beta_pt s hl hcf, pt_duality hl hr hcf.le, (pt_polar hl hr hcf.le).1,
    (turokX_pt hl hr hcf.le).1⟩

end RH.FriedmannBilliard
