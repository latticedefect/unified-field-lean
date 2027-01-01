import Vendor.Whole.Dec28.DensityFabric.KohnSham
import Vendor.Whole.Dec30.TwinLink.Rungs

/-!
# What the Kohn–Sham system leaves out at a pair of primes is one Hecke value

Tom, 2027-01-01: "what ever happeend to my density functional theorm clock and codes I feel like we we're not stiching the older work to the newer stuff".

**What the tree had**, used by name. The density functional of 28 December (`RH.DensityFabric`): a family of states makes two primes interact, and what the Kohn–Sham system of independent primes leaves out is, at the first harmonics, the covariance of the
two eigenvalues over the family (`connected_correlation`). The twin link of 30 December (`RH.TwinLink.rung_link`): for every Hecke system `b(m − h) b(m + h) = b(m² − h²)` at a pair of primes `m − h`, `m + h`. Neither file used the other.

* **`pair_interaction`**: for a finite family of Hecke systems with the angles `α`, `β` at the primes `m − h`, `m + h`, the missing part is `(2π)² r s/4` times the family's mean of `b(m² − h²)` less the product of its means at the two primes.
* **`twin_interaction`**: at twin primes the one value is at `(p + 1)² − 1`.
* **`pair_exact_iff`**: so the Kohn–Sham system is exact there, at the first harmonics, exactly when the mean at `m² − h²` is the product of the two means.

**What it teaches.** The interaction of two primes needs no second measurement: it is read from one-number means, at `m − h`, `m + h` and `m² − h²`.

**Triviality check.** It is `connected_correlation` with `rung_link` put in; the content is in those two.

**What it is not.** The mean is over a finite family at one fixed pair of primes. It is not the mean over many pairs of primes inside one wave, which the computed clock link of 29 December (`C11`) takes; nothing here proves that link.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DensityStitch

open Real RH.DensityFabric
open RH.BilliardBound (HeckeRec)

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The mean over the family. -/
def mean (f : A → ℝ) : ℝ := (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

/-- The part of the family's joint density at two primes, at the first harmonics, that the Kohn–Sham system of independent primes leaves out. -/
def missing (α β : A → ℝ) (r s : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, Real.cos θ * Real.cos φ * famDensity α β r s θ φ) -
    ∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, Real.cos θ * Real.cos φ * (ksDensity α r θ * ksDensity β s φ)

/-- **The interaction of a pair of primes is one Hecke value**, less the product of the two means. -/
theorem pair_interaction {b : A → ℕ → ℂ} (hb : ∀ a, HeckeRec (b a)) {m h : ℕ} (h1 : 1 ≤ h) (hle : h ≤ m) (hp : (m - h).Prime) (hq : (m + h).Prime)
    {α β : A → ℝ} (hα : ∀ a, b a (m - h) = ((2 * Real.cos (α a) : ℝ) : ℂ)) (hβ : ∀ a, b a (m + h) = ((2 * Real.cos (β a) : ℝ) : ℂ))
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    missing α β r s = (2 * π) ^ 2 * r * s / 4 *
      (mean (fun a => (b a (m ^ 2 - h ^ 2)).re) - mean (fun a => (b a (m - h)).re) * mean (fun a => (b a (m + h)).re)) := by
  have e : ∀ a, (b a (m ^ 2 - h ^ 2)).re = 4 * (Real.cos (α a) * Real.cos (β a)) := fun a => by
    rw [← RH.TwinLink.rung_link (hb a) h1 hle hp hq, hα, hβ, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have e1 : ∀ a, (b a (m - h)).re = 2 * Real.cos (α a) := fun a => by rw [hα, Complex.ofReal_re]
  have e2 : ∀ a, (b a (m + h)).re = 2 * Real.cos (β a) := fun a => by rw [hβ, Complex.ofReal_re]
  rw [missing, connected_correlation hr0 hr1 hs0 hs1]
  simp only [mean, e, e1, e2, ← Finset.mul_sum]
  ring

/-- **At twin primes** the one value is at one below the square of the middle. -/
theorem twin_interaction {b : A → ℕ → ℂ} (hb : ∀ a, HeckeRec (b a)) {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime)
    {α β : A → ℝ} (hα : ∀ a, b a p = ((2 * Real.cos (α a) : ℝ) : ℂ)) (hβ : ∀ a, b a (p + 2) = ((2 * Real.cos (β a) : ℝ) : ℂ))
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    missing α β r s = (2 * π) ^ 2 * r * s / 4 *
      (mean (fun a => (b a ((p + 1) ^ 2 - 1)).re) - mean (fun a => (b a p).re) * mean (fun a => (b a (p + 2)).re)) := by
  have h := pair_interaction hb (m := p + 1) (h := 1) le_rfl (by omega) (by simpa using hp) (by simpa using hq)
    (α := α) (β := β) (by simpa using hα) (by simpa using hβ) hr0 hr1 hs0 hs1
  simpa using h

/-- **The Kohn–Sham system is exact at a pair of primes**, at the first harmonics, exactly when the mean at `m² − h²` is the product of the two means. -/
theorem pair_exact_iff {b : A → ℕ → ℂ} (hb : ∀ a, HeckeRec (b a)) {m h : ℕ} (h1 : 1 ≤ h) (hle : h ≤ m) (hp : (m - h).Prime) (hq : (m + h).Prime)
    {α β : A → ℝ} (hα : ∀ a, b a (m - h) = ((2 * Real.cos (α a) : ℝ) : ℂ)) (hβ : ∀ a, b a (m + h) = ((2 * Real.cos (β a) : ℝ) : ℂ))
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    missing α β r s = 0 ↔
      mean (fun a => (b a (m ^ 2 - h ^ 2)).re) = mean (fun a => (b a (m - h)).re) * mean (fun a => (b a (m + h)).re) := by
  have hc : (2 * π) ^ 2 * r * s / 4 ≠ 0 := by have := Real.pi_pos; positivity
  rw [pair_interaction hb h1 hle hp hq hα hβ hr0 hr1 hs0 hs1, mul_eq_zero, or_iff_right hc, sub_eq_zero]

end RH.DensityStitch
