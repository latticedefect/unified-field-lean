import Vendor.Whole.Dec30.ShannonGravity.LightColours
import Vendor.Whole.Dec25.PictureJoins.LehmerTurn
import Vendor.Whole.Dec18.TurokCmHartnollMp.LadderHoles

/-!
# Light and matter: one law for the energy of the flip, and matter never rests

Tom, 2026-12-30: "Do matter", after "it is energy" and "light is perectly coloured balance esisnetien mode".

A Frobenius pair of sum `λ` at `q` is the hole of mass `M = |λ|/4` and spin `a = √q/2`. Light's pairs `(1, pᵏ)` have more mass than spin and two horizons. Matter, a cusp form with Deligne's bound, has more spin than mass; its horizons are complex, and the tree puts
them on the other wall of the table, the circle `|z| = 1` (`HorizonPt`, `horizon_wall`).

* **`flip_law`**: for every hole, at every horizon point `z` of the upper half plane, the flip `z ↦ −1/z` moves it by `2 arcosh (max (M/a) (a/M))`. **`flip_energy`**: so in a ring of `N` springs the flip there holds `(2 arcosh (max (M/a) (a/M)))²/N` at the least.
  Light and matter have one law: the larger of mass and spin over the smaller. It is nothing exactly at `M = a`, the closed hole (`flip_rests_iff`).
* **`matter_energy`**: for `Δ` at a prime `p`, where the tree writes `|τ(p)| = 2 p^{11/2}/cosh u` (`deligne_lehmer_at_iff_rapidity`), the flip holds `(2u)²/N`: `u` is half of what the flip moves.
* **`matter_never_rests`**: with Deligne's bound, at every prime with `τ(p) ≠ 0` that energy is `(2u)²/N` with `u > 0`, because `4p¹¹` is not a square. The bound is needed for the form `(2u)²`, that is for the turn; that the energy is more than nothing needs no bound
  (`RH.OneFlip.matter_held`). **`matter_small`**: at `p = 2, 3, 5, 7, 11` with no hypothesis. `matter_far`: at every prime below `396156469247999`, on
  Deligne's bound alone.
* **`place_iff`**: `τ(p) ≠ 0`, Lehmer's statement at `p`, is that matter's hole at `p` has a horizon point on the half plane at all. At `τ(p) = 0` there would be none (`centre_has_no_place`).
* **`matter_in_colours`**: `Δ = tick³/27`, `tick = b(a³ − b³)` the clock of the colours: matter's colours come in threes too, so the balance in colour does not tell light from matter (`RH.LightColours.light_is_balanced` is both). And it is the form in light's string:
  the string in light is the rate of `log Δ`. `matter_first`: at the first place light has nothing (`light_first`) and matter has `1`.

**What it teaches.** The flip can rest only where mass and spin are equal, and that is the corner where the two walls meet. Light sits on one wall, boosted; matter on the other, turned. Light can close, at the centre of every even dimension; `Δ` never does, at any prime.

**Used by name.** `HorizonPt`, `horizon_flip`, `flux_cost`, `band_ne_zero_iff_rapidity`, `sqrt_pow_eleven`, `sq_ne_four_pow_eleven`, `tau_small`, `lehmer_lt_396156469247999`, `disc_words`, `string_in_colours`. Deligne's bound for `τ` is `DeligneBound`; it is a theorem
on constantterm/gln's accepted Lean (`RH.GLnGalois.deligneBound_of_gln`), whose build is deferred, so it stays a named hypothesis here.

**Triviality check.** `flip_law` is the distance from `z` to `−1/z` for the two roots of `z² − i(2M/a)z − 1`, by cases on the wall. `place_iff` is `λ ≠ 0` in other words and no step toward Lehmer. New are the one law, and what `u` is.

What is not here: matter of other levels and weights (the law holds for any pair, the primes are done for `Δ`); that the hole of a cusp form is a body with a mass; Lehmer's statement.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.MatterFlip

open UpperHalfPlane RH.LightWords
open RH.HoleComplexTime (HorizonPt horizon_flip)
open RH.BilliardBound (W)
open RH.RingFlux (flux energies flux_cost)
open RH.Rank16Holonomy (tau DeligneBound)
open RH.ColourStack (tick)
open RH.KerrComplexTime (rp D_sq)
open RH.HalphenFlow (iy)

variable {M a : ℝ}

/-! ## 1. One law -/

/-- The larger of mass and spin over the smaller. -/
def odds (M a : ℝ) : ℝ := max (M / a) (a / M)

theorem one_le_odds (hM : 0 < M) (ha : 0 < a) : 1 ≤ odds M a := by
  rcases le_total a M with h | h
  · exact le_max_of_le_left ((one_le_div ha).2 h)
  · exact le_max_of_le_right ((one_le_div hM).2 h)

/-- **What the flip moves**: at every horizon point of the half plane, of a hole of light or of matter. -/
theorem flip_law (hM : 0 < M) (ha : 0 < a) {z : ℍ} (h : HorizonPt M a z) : dist z (ModularGroup.S • z) = 2 * Real.arcosh (odds M a) := by
  obtain ⟨hz, -, hs⟩ := horizon_flip h
  set w : ℍ := ModularGroup.S • z with hw
  have hwc : (w : ℂ) = -1 / (z : ℂ) := by rw [hw, modular_S_smul]; show (-(z : ℂ))⁻¹ = _; rw [← neg_inv, neg_div, one_div]
  rw [← hwc] at hs
  have hp : (z : ℂ) * w = -1 := by rw [hwc]; field_simp
  have r1 : z.re + w.re = 0 := by have := congrArg Complex.re hs; simpa using this
  have i1 : z.im + w.im = 2 * M / a := by have := congrArg Complex.im hs; simpa using this
  have r2 : z.re * w.re - z.im * w.im = -1 := by have := congrArg Complex.re hp; simpa using this
  have i2 : z.re * w.im + z.im * w.re = 0 := by have := congrArg Complex.im hp; simpa using this
  have y1 := z.im_pos
  have y2 := w.im_pos
  have hm : 0 < M / a := div_pos hM ha
  have hm2 : 2 * M / a = 2 * (M / a) := by ring
  have hinv : a / M = 1 / (M / a) := by rw [one_div_div]
  have hwr : w.re = -z.re := by linarith
  rw [hwr] at r2 i2
  have hc : Real.cosh (dist z w) = 2 * odds M a ^ 2 - 1 := by
    rw [cosh_dist', hwr]
    have hx : z.re * (w.im - z.im) = 0 := by linarith
    rcases mul_eq_zero.1 hx with hx | hx
    · have hy : z.im * w.im = 1 := by rw [hx] at r2; linarith
      have hsum : (z.im + w.im) ^ 2 = 4 * (M / a) ^ 2 := by rw [i1, hm2]; ring
      have h1 : 1 ≤ M / a := by
        by_contra hlt
        have h2 : (M / a) ^ 2 < 1 := by nlinarith [not_le.1 hlt]
        nlinarith [sq_nonneg (z.im - w.im)]
      have ho : odds M a = M / a := by rw [odds, hinv]; exact max_eq_left (((div_le_one hm).2 h1).trans h1)
      rw [ho, hx, mul_assoc, hy, show ((0 : ℝ) - -0) ^ 2 + z.im ^ 2 + w.im ^ 2 = 4 * (M / a) ^ 2 - 2 by linear_combination hsum - 2 * hy]
      ring
    · have hy : w.im = z.im := by linarith
      have hzm : z.im = M / a := by linarith
      have hx2 : z.re ^ 2 = 1 - (M / a) ^ 2 := by rw [hy, hzm] at r2; linarith
      have h1 : M / a ≤ 1 := by nlinarith [sq_nonneg z.re]
      have ho : odds M a = 1 / (M / a) := by rw [odds, hinv]; exact max_eq_right (h1.trans ((one_le_div hm).2 h1))
      rw [ho, hy, hzm, show (z.re - -z.re) ^ 2 = 4 * z.re ^ 2 by ring, hx2]
      have := hm.ne'
      generalize M / a = m at *
      field_simp; ring
  have ho := one_le_odds hM ha
  have hc2 : Real.cosh (2 * Real.arcosh (odds M a)) = 2 * odds M a ^ 2 - 1 := by rw [Real.cosh_two_mul, Real.sinh_sq, Real.cosh_arcosh ho]; ring
  rw [← Real.arcosh_cosh (dist_nonneg (x := z) (y := w)), hc, ← hc2, Real.arcosh_cosh (mul_nonneg two_pos.le (Real.arcosh_nonneg ho))]

variable {n : ℕ}

/-- **The energy of the flip, for light and for matter**: `(2 arcosh (max (M/a) (a/M)))²/N` on a ring of `N = n + 1` springs. -/
theorem flip_energy (hM : 0 < M) (ha : 0 < a) {ℓ : Fin (n + 1) → W} (hℓ : ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) {z : ℍ} (h : HorizonPt M a z) :
    IsLeast (energies ℓ z) ((2 * Real.arcosh (odds M a)) ^ 2 / (n + 1)) := by
  have h1 := flux_cost ℓ z
  rwa [hℓ, flip_law hM ha h] at h1

/-- **The flip rests exactly where mass and spin are equal.** -/
theorem flip_rests_iff (hM : 0 < M) (ha : 0 < a) : (2 * Real.arcosh (odds M a)) ^ 2 / ((n : ℝ) + 1) = 0 ↔ M = a := by
  have ho := one_le_odds hM ha
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hn, pow_eq_zero_iff two_ne_zero, mul_eq_zero, or_iff_right two_ne_zero]
  constructor
  · intro h
    have h1 : odds M a = 1 := by rw [← Real.cosh_arcosh ho, h, Real.cosh_zero]
    have h2 : M / a ≤ 1 := h1 ▸ le_max_left _ _
    have h3 : a / M ≤ 1 := h1 ▸ le_max_right _ _
    exact le_antisymm ((div_le_one ha).1 h2) ((div_le_one hM).1 h3)
  · rintro rfl
    rw [odds, div_self ha.ne', max_self]
    simp

/-- Every hole with mass and spin has a horizon point on the half plane. -/
theorem exists_place (hM : 0 < M) (ha : 0 < a) : ∃ z : ℍ, HorizonPt M a z := by
  rcases le_total a M with h | h
  · have hd := D_sq h ha.le
    have hr : 0 < rp M a / a := by
      have : 0 ≤ RH.KerrComplexTime.D M a := Real.sqrt_nonneg _
      unfold rp; positivity
    refine ⟨iy (rp M a / a) hr, ?_⟩
    show (Complex.I * ((rp M a / a : ℝ) : ℂ)) ^ 2 - Complex.I * (2 * M / a : ℝ) * (Complex.I * ((rp M a / a : ℝ) : ℂ)) - 1 = 0
    have e : (rp M a / a) ^ 2 - 2 * M / a * (rp M a / a) + 1 = 0 := by unfold rp; field_simp; linear_combination hd
    have e' : (((rp M a / a) ^ 2 - 2 * M / a * (rp M a / a) + 1 : ℝ) : ℂ) = 0 := by rw [e, Complex.ofReal_zero]
    push_cast at e' ⊢
    linear_combination -e' + ((rp M a / a : ℂ) ^ 2 - 2 * M / a * (rp M a / a)) * Complex.I_sq
  · have hm : 0 < M / a := div_pos hM ha
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = 1 - (M / a) ^ 2 := ⟨√(1 - (M / a) ^ 2), Real.sq_sqrt (by have := (div_le_one ha).2 h; nlinarith)⟩
    refine ⟨⟨⟨s, M / a⟩, hm⟩, ?_⟩
    show (⟨s, M / a⟩ : ℂ) ^ 2 - Complex.I * (2 * M / a : ℝ) * ⟨s, M / a⟩ - 1 = 0
    apply Complex.ext
    · simp [pow_two]; linear_combination hs
    · simp [pow_two]; ring

/-- A hole with no mass has none: both its points are on the edge. -/
theorem centre_has_no_place (a : ℝ) : ¬∃ z : ℍ, HorizonPt 0 a z := by
  rintro ⟨z, h⟩
  have h1 : (z : ℂ) ^ 2 = 1 := by unfold HorizonPt at h; simpa [sub_eq_zero] using h
  have hz := z.im_pos
  have h3 : ((z : ℂ) - 1) * ((z : ℂ) + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h3 with h2 | h2 <;>
  · have := congrArg Complex.im h2
    simp at this
    exact hz.ne' this

/-! ## 2. Matter -/

variable {p : ℕ}

/-- The mass of the hole of `Δ` at `p`. -/
def matterM (p : ℕ) : ℝ := |(tau p : ℝ)| / 4

/-- Its spin. -/
def matterA (p : ℕ) : ℝ := √((p : ℝ) ^ 11) / 2

theorem matterA_pos (hp : p.Prime) : 0 < matterA p := by
  have : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold matterA; positivity

theorem matterM_pos (h : tau p ≠ 0) : 0 < matterM p := by
  have : (tau p : ℝ) ≠ 0 := by exact_mod_cast h
  unfold matterM; positivity

/-- **What the tree's `u` is**: with `|τ(p)| = 2 p^{11/2}/cosh u` the flip at matter's hole holds `(2u)²/N`. -/
theorem matter_energy (hp : p.Prime) {u : ℝ} (hu : |(tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh u) {ℓ : Fin (n + 1) → W} (hℓ : ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) {z : ℍ}
    (h : HorizonPt (matterM p) (matterA p) z) : IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) := by
  have hA := matterA_pos hp
  have hc := Real.cosh_pos u
  have hu' : |(tau p : ℝ)| = 2 * √((p : ℝ) ^ 11) / Real.cosh u := by rw [hu, RH.PhaseIndependence.Shtuka.sqrt_pow_eleven]
  have hs : 0 < √((p : ℝ) ^ 11) := by unfold matterA at hA; linarith
  have hM : 0 < matterM p := by rw [matterM, hu']; positivity
  have e : matterM p = matterA p / Real.cosh u := by rw [matterM, matterA, hu']; ring
  have ho : odds (matterM p) (matterA p) = Real.cosh u := by
    have e1 : matterA p / matterM p = Real.cosh u := by rw [e]; field_simp
    have e2 : matterM p / matterA p = (Real.cosh u)⁻¹ := by rw [e]; field_simp
    rw [odds, e1, e2]
    exact max_eq_right ((inv_le_one_of_one_le₀ (Real.one_le_cosh u)).trans (Real.one_le_cosh u))
  have h1 := flip_energy hM hA hℓ h
  rw [ho, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg u)] at h1
  rwa [mul_pow, sq_abs, ← mul_pow] at h1

/-- At a prime where `τ(p)² ≤ 4p¹¹` and `τ(p) ≠ 0` the flip at matter's hole holds more than nothing. -/
theorem never_rests_at (hp : p.Prime) (hD : tau p ^ 2 ≤ 4 * (p : ℤ) ^ 11) (h0 : tau p ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ |(tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh u ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (matterM p) (matterA p) z → IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ 11 := by have := hp.pos; positivity
  have hb : RH.WaveDoors.Band (tau p : ℝ) ((p : ℝ) ^ 11) := by unfold RH.WaveDoors.Band; exact_mod_cast hD
  obtain ⟨v, hv⟩ := (RH.PictureJoins.LehmerTurn.band_ne_zero_iff_rapidity hq).1 ⟨hb, by exact_mod_cast h0⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [Real.cosh_zero, div_one] at hv
    have h1 : (tau p : ℝ) ^ 2 = 4 * (p : ℝ) ^ 11 := by rw [← sq_abs, hv, mul_pow, Real.sq_sqrt hq.le]; norm_num
    exact RH.LadderHoles.sq_ne_four_pow_eleven hp (tau p) (by exact_mod_cast h1)
  have hu : |(tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh |v| := by rw [Real.cosh_abs, ← RH.PhaseIndependence.Shtuka.sqrt_pow_eleven, hv]
  exact ⟨|v|, abs_pos.2 hv0, hu, fun n ℓ hℓ z h => matter_energy hp hu hℓ h⟩

theorem sq_le_of_deligne (hD : DeligneBound) (hp : p.Prime) : tau p ^ 2 ≤ 4 * (p : ℤ) ^ 11 := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ 11 := by positivity
  have h := hD p hp
  rw [← RH.PhaseIndependence.Shtuka.sqrt_pow_eleven] at h
  have h1 := (RH.PictureJoins.LehmerTurn.band_iff_abs_le hq).2 h
  unfold RH.WaveDoors.Band at h1
  exact_mod_cast h1

/-- **Matter never rests**: with Deligne's bound, at every prime where `τ(p) ≠ 0` the flip holds `(2u)²/N` with `u > 0`. -/
theorem matter_never_rests (hD : DeligneBound) (hp : p.Prime) (h0 : tau p ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ |(tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh u ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (matterM p) (matterA p) z → IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) :=
  never_rests_at hp (sq_le_of_deligne hD hp) h0

/-- The same below `396156469247999`, on Deligne's bound alone. -/
theorem matter_far (hD : DeligneBound) (hp : p.Prime) (hlt : p < 396156469247999) :
    ∃ u : ℝ, 0 < u ∧ |(tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh u ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (matterM p) (matterA p) z → IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) :=
  matter_never_rests hD hp (RH.LehmerClasses.lehmer_lt_396156469247999 hp hlt)

/-- **At `p = 2, 3, 5, 7, 11` with no hypothesis.** -/
theorem matter_small : ∀ p ∈ [2, 3, 5, 7, 11], ∃ u : ℝ, 0 < u ∧ |(tau p : ℝ)| = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) / Real.cosh u ∧
    ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (matterM p) (matterA p) z → IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) := by
  intro p hp
  have hprime : p.Prime ∧ p < 396156469247999 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact never_rests_at hprime.1 (RH.LadderHoles.tau_small p hp).le (RH.LehmerClasses.lehmer_lt_396156469247999 hprime.1 hprime.2)

/-- **Lehmer's statement at `p` is that matter's hole there has a place on the half plane.** -/
theorem place_iff (hp : p.Prime) : tau p ≠ 0 ↔ ∃ z : ℍ, HorizonPt (matterM p) (matterA p) z := by
  constructor
  · exact fun h => exists_place (matterM_pos h) (matterA_pos hp)
  · rintro ⟨z, h⟩ h0
    rw [matterM, h0, Int.cast_zero, abs_zero, zero_div] at h
    exact centre_has_no_place _ ⟨z, h⟩

/-! ## 3. Matter's colours -/

/-- **Matter in colours**: `Δ` is a twenty-seventh of the cube of the colours' clock. -/
theorem matter_in_colours {y : ℝ} (hy : 0 < y) : ModularForm.discriminant (iy y hy) = ((tick y ^ 3 / 27 : ℝ) : ℂ) := by
  rw [disc_words hy, RH.LightColours.string_in_colours hy]
  congr 1; ring

/-- At the first place matter has `1`, where light has nothing. -/
theorem matter_first : tau 1 = 1 ∧ RH.LightColours.lightNum 1 = 0 := ⟨by decide +kernel, RH.LightColours.light_first⟩

end RH.MatterFlip

end
