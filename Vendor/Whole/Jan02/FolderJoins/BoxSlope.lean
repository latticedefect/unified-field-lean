import Vendor.Whole.Dec31.CurvatureGap.Poincare
import Vendor.Whole.Jan02.LogSobolev.OneLink

/-!
# Poincaré's inequality with slopes, one constant for every volume

Tom, 2027-01-02: "compare folders and lean and see where there are missing joins".

**What the tree had, not joined.** `RH.CurvatureGap.poincare_every_box` (31 December): for `SU(N)`, `0 ≤ β < N²/40`, the spread of any pattern on a
slab is at most a constant times the sum of its strains, link by link, the same constant for every slab. `RH.LogSobolev.poincare_link`
(2 January): the spread of a polynomial of one link, its neighbours held, is at most `2e^{12β}/N` times the mean of the square of its slope. The
second file names the first and does not use it.

* **`poincare_slopes_every_box`**: together: the spread of a pattern on a slab is at most
  `(2e^{12β}/N) · (N/2 − 6κ)/(N/2 − 20κ)` times the sum over the links of the mean of the square of its slope, `κ = β/N`, for every number of steps
  and every side. It is the gap of the diffusion on all the links at once.

The pattern is a polynomial of bounded degree in each link with the others held (`p i z`), as Wilson loops are.

**Not here.** The log-Sobolev inequality for the slab, which needs the entropy in place of the spread in `poincare_every_box`. Weak coupling.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FolderJoins

open MeasureTheory StatementsV3 RH.SpectralWeight RH.HurwitzGauge RH.CurvatureGap RH.LogSobolev PaperLib.Probability Function

variable {N k n L : ℕ}

/-- The mean of the square of the distance from the mean. -/
theorem mean_sq_sub {ρ φ : SUN N → ℝ} (hρ : Continuous ρ) (hp : ∀ u, 0 < ρ u) (hφ : Continuous φ) :
    mean (sunHaar N) ρ (fun u => (φ u - mean (sunHaar N) ρ φ) ^ 2) = mean (sunHaar N) ρ (fun u => φ u ^ 2) - mean (sunHaar N) ρ φ ^ 2 := by
  set m := mean (sunHaar N) ρ φ with hm
  have hZ : 0 < ∫ u, ρ u ∂(sunHaar N) := int_pos (sunHaar N) hρ hp
  have i1 : Integrable (fun u => φ u ^ 2 * ρ u) (sunHaar N) := integrable_cont _ ((hφ.pow 2).mul hρ)
  have i2 : Integrable (fun u => φ u * ρ u) (sunHaar N) := integrable_cont _ (hφ.mul hρ)
  have i3 : Integrable ρ (sunHaar N) := integrable_cont _ hρ
  have hm' : ∫ u, φ u * ρ u ∂(sunHaar N) = m * ∫ u, ρ u ∂(sunHaar N) := by
    rw [hm, mean, div_mul_cancel₀ _ hZ.ne']
  have e : ∫ u, (φ u - m) ^ 2 * ρ u ∂(sunHaar N) = ∫ u, φ u ^ 2 * ρ u ∂(sunHaar N) - m ^ 2 * ∫ u, ρ u ∂(sunHaar N) := by
    have h : (fun u => (φ u - m) ^ 2 * ρ u) = fun u => φ u ^ 2 * ρ u - 2 * m * (φ u * ρ u) + m ^ 2 * ρ u := by funext u; ring
    have j1 : Integrable (fun u => φ u ^ 2 * ρ u - 2 * m * (φ u * ρ u)) (sunHaar N) := i1.sub (i2.const_mul (2 * m))
    have j2 : Integrable (fun u => 2 * m * (φ u * ρ u)) (sunHaar N) := i2.const_mul (2 * m)
    have j3 : Integrable (fun u => m ^ 2 * ρ u) (sunHaar N) := i3.const_mul (m ^ 2)
    rw [h, integral_add j1 j3, integral_sub i1 j2, integral_const_mul, integral_const_mul, hm']
    ring
  unfold mean at *
  rw [e, sub_div, mul_div_assoc, div_self hZ.ne', mul_one]

/-- The strain at one link is at most `2e^{12β}/N` times the mean of the square of the slope there. -/
theorem strain_le_slope [NeZero L] (hN : 0 < N) {β : ℝ} (hβ : 0 ≤ β) (i : Lk n L) {F : (Lk n L → SUN N) → ℝ} (hF : Continuous F)
    (p : (Lk n L → SUN N) → Matrix (Fin N) (Fin N) ℂ → ℝ) (hp : ∀ z, p z ∈ matPoly N k)
    (hpF : ∀ z g, F (update z i g) = p z (g : Matrix (Fin N) (Fin N) ℂ)) (hpi : ∀ z g, p (update z i g) = p z)
    (hc : Continuous fun z => slopeSq (p z) (z i)) :
    strain (rho (wilson N hβ)) i F ≤ 2 * Real.exp (12 * β) / N * Em (rho (wilson N hβ)) fun z => slopeSq (p z) (z i) := by
  have hr := continuous_rho (n := n) (L := L) (wilson N hβ)
  have hr0 := rho_pos (n := n) (L := L) (wilson N hβ)
  have hfl := fl_cont hr hr0 i hF
  have c1 : Continuous fun z => (F z - fl (rho (wilson N hβ)) i F z) ^ 2 := (hF.sub hfl).pow 2
  unfold strain
  rw [← Em_fl hr hr0 i c1, ← Em_fl hr hr0 i hc, ← Em_const_mul hr hr0, ← sub_nonneg,
    ← Em_sub hr hr0 ((fl_cont hr hr0 i hc).const_mul _) (fl_cont hr hr0 i c1)]
  refine Em_nonneg hr hr0 fun z => sub_nonneg.2 ?_
  have e1 : fl (rho (wilson N hβ)) i (fun z => (F z - fl (rho (wilson N hβ)) i F z) ^ 2) z =
      mean (sunHaar N) (fun g => rho (wilson N hβ) (update z i g)) (fun u => p z (u : Matrix (Fin N) (Fin N) ℂ) ^ 2) -
        mean (sunHaar N) (fun g => rho (wilson N hβ) (update z i g)) (fun u => p z (u : Matrix (Fin N) (Fin N) ℂ)) ^ 2 := by
    have cρ : Continuous fun g : SUN N => rho (wilson N hβ) (update z i g) := hr.comp (cont_update i z)
    have hv := mean_sq_sub cρ (fun _ => hr0 _) (continuous_poly (hp z))
    rw [← hv]
    simp only [fl, SpectralWeight.flip, update_idem, hpF]
  have e2 : fl (rho (wilson N hβ)) i (fun z => slopeSq (p z) (z i)) z =
      mean (sunHaar N) (fun g => rho (wilson N hβ) (update z i g)) (slopeSq (p z)) := by
    simp only [fl, SpectralWeight.flip, hpi, update_self]
  rw [e1, e2]
  exact poincare_link hN hβ i z (hp z)

/-- **Poincaré's inequality with slopes, one constant for every volume**: `SU(N)`, `0 ≤ β < N²/40`, `n` steps over the torus of side `L`,
every `n` and every `L ≥ 2`. -/
theorem poincare_slopes_every_box [NeZero L] (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (h1 : β < (N : ℝ) ^ 2 / 40) (hL : 2 ≤ L)
    {F : (Lk n L → SUN N) → ℝ} (hF : Continuous F) (p : Lk n L → (Lk n L → SUN N) → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (hp : ∀ i z, p i z ∈ matPoly N k) (hpF : ∀ i z g, F (update z i g) = p i z (g : Matrix (Fin N) (Fin N) ℂ))
    (hpi : ∀ i z g, p i (update z i g) = p i z) (hc : ∀ i, Continuous fun z => slopeSq (p i z) (z i)) :
    ((N : ℝ) / 2 - 20 * (β / N)) / (N / 2 - 6 * (β / N)) *
        (Em (rho (wilson N hβ)) (fun z => F z ^ 2) - Em (rho (wilson N hβ)) F ^ 2) ≤
      2 * Real.exp (12 * β) / N * ∑ i, Em (rho (wilson N hβ)) fun z => slopeSq (p i z) (z i) := by
  refine (poincare_every_box hN hβ h1 hL hF).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => strain_le_slope (by omega) hβ i hF (p i) (hp i) (hpF i) (hpi i) (hc i)

end RH.FolderJoins

#print axioms RH.FolderJoins.strain_le_slope
#print axioms RH.FolderJoins.poincare_slopes_every_box
