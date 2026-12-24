import Vendor.Whole.Dec22.HartnollAdelic.WaveCount
import Vendor.Whole.Dec22.HartnollAdelic.WaveEuler

/-!
# Multiplicity one for the odd Hecke waves

* `heckeRec_eq`: a sequence with Hecke's recursion is fixed by its values at the primes (and at `0`).
* `heckeWave_of_one_sub`, `heckeWave_congr_lam`: a wave for `s` is one for `1 − s` (`lap 2` is symmetric), and only the
  eigenvalues at primes enter.
* `proportional`: two odd Hecke waves with the same `s` and the same `λ_p` at every prime are proportional on `ℍ`: their
  Fourier coefficients are `C₁ b(n) √y K_{s−½}(2π|n|y)` with one `b`, so `ψ₂ = (C₁'/C₁) ψ₁`.
* `exists_lam_ne`: so two waves with `s₂ ∈ {s₁, 1 − s₁}` that are not proportional differ in `λ_p` at some prime.
* `exists_lam_ne_seq`: two different waves of `exists_heckeWave_seq` (orthogonal on the tile) with the same spectral
  parameter up to `s ↦ 1 − s` differ in `λ_p` at some prime.
* `MultiplicityOne`: the statement that the `λ_p` fix `s` up to `s ↦ 1 − s`; with it the eigenvalues at primes separate
  any two non-proportional waves (`exists_lam_ne_of_mult`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex MeasureTheory Set
open UpperHalfPlane hiding I

/-- **Hecke's recursion fixes a sequence by its prime values.** On the path: the coefficients `b(n) = C_n/C₁` of a wave are
a function of its eigenvalues `λ_p`. -/
theorem heckeRec_eq {b b' : ℕ → ℂ} (hb : HeckeRec b) (hb' : HeckeRec b') (h0 : b 0 = b' 0)
    (hp : ∀ p : ℕ, p.Prime → b p = b' p) : b = b' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact h0
      · rw [hb.one, hb'.one]
    · set p := n.minFac with hpdef
      have hpr : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h' | h'
        · rw [h', mul_zero] at hm; omega
        · exact h'
      have hlt : m < n := by
        have := hpr.two_le
        rw [← hpdef] at hm
        nlinarith
      rw [← hpdef] at hm
      have e1 := hb.hecke p hpr m hm0
      have e2 := hb'.hecke p hpr m hm0
      rw [← hm] at e1 e2
      have hq : (if p ∣ m then b (m / p) else 0) = if p ∣ m then b' (m / p) else 0 := by
        split_ifs with hd
        · exact ih _ (lt_of_le_of_lt (Nat.div_le_self m p) hlt)
        · rfl
      rw [hp p hpr, ih m hlt, hq] at e1
      linear_combination e2 - e1

/-- `lap 2 (1 − s) = lap 2 s`. -/
theorem lap_one_sub (s : ℂ) : RH.SelbergHalf.lap 2 (1 - s) = RH.SelbergHalf.lap 2 s := by
  unfold RH.SelbergHalf.lap
  push_cast
  ring

/-- A wave for `s` is a wave for `1 − s`. -/
theorem heckeWave_of_one_sub {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ (1 - s) lam) : HeckeWave ψ s lam :=
  ⟨h.smooth, h.finite_energy, h.ne, h.inv, h.odd, fun z => by rw [h.lap z, lap_one_sub], h.hecke⟩

/-- Only the eigenvalues at primes enter a wave. -/
theorem heckeWave_congr_lam {ψ : ℂ → ℂ} {s : ℂ} {lam lam' : ℕ → ℂ} (h : HeckeWave ψ s lam)
    (hl : ∀ p : ℕ, p.Prime → lam p = lam' p) : HeckeWave ψ s lam' :=
  ⟨h.smooth, h.finite_energy, h.ne, h.inv, h.odd, h.lap, fun p hp z => by rw [h.hecke p hp z, hl p hp]⟩

/-- **Multiplicity one at a fixed spectral parameter.** Two odd Hecke waves with the same `s` and the same eigenvalues
are proportional on the upper half plane, with a nonzero constant. On the path: a wave is fixed, up to scale, by its
`L`-function's Euler factors and its archimedean parameter. -/
theorem proportional {ψ₁ ψ₂ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h₁ : HeckeWave ψ₁ s lam) (h₂ : HeckeWave ψ₂ s lam) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, -⟩ := h₁.euler
  obtain ⟨C₂, b', hC2, hHR', hb0', hcoef', hbp', -⟩ := h₂.euler
  have hbb : b = b' := heckeRec_eq hHR hHR' (by rw [hb0, hb0']) fun p hp => by rw [hbp p hp, hbp' p hp]
  subst hbb
  refine ⟨C₂ / C₁, div_ne_zero hC2 hC1, fun z hz => ?_⟩
  have hc : ∀ (n : ℤ) {y : ℝ}, 0 < y → coeffLine ψ₂ n y = C₂ / C₁ * coeffLine ψ₁ n y := by
    have hpos : ∀ (k : ℕ) {y : ℝ}, 0 < k → 0 < y → coeffLine ψ₂ k y = C₂ / C₁ * coeffLine ψ₁ k y := by
      intro k y hk hy
      rw [hcoef k hk y hy, hcoef' k hk y hy]
      field_simp
    intro n y hy
    rcases lt_trichotomy n 0 with hn | hn | hn
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ -n)
      have hk0 : 0 < k := by omega
      have e1 := wave_coeff_odd h₁.smooth h₁.inv h₁.odd hy (-n)
      have e2 := wave_coeff_odd h₂.smooth h₂.inv h₂.odd hy (-n)
      rw [neg_neg] at e1 e2
      rw [e1, e2, hk, hpos k hk0 hy]
      ring
    · subst hn
      have e1 := wave_coeff_odd h₁.smooth h₁.inv h₁.odd hy 0
      have e2 := wave_coeff_odd h₂.smooth h₂.inv h₂.odd hy 0
      rw [neg_zero] at e1 e2
      have z1 : coeffLine ψ₁ 0 y = 0 := by linear_combination e1 / 2
      have z2 : coeffLine ψ₂ 0 y = 0 := by linear_combination e2 / 2
      rw [z1, z2, mul_zero]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn.le
      have hk0 : 0 < k := by omega
      rw [hk]
      exact hpos k hk0 hy
  have hz' : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  have s1 := (wave_hasSum h₁.smooth h₁.inv hz z.re).mul_left (C₂ / C₁)
  have s2 := wave_hasSum h₂.smooth h₂.inv hz z.re
  have s2' : HasSum (fun n : ℤ => C₂ / C₁ * (coeffLine ψ₁ n z.im * cexp (2 * Real.pi * I * n * z.re)))
      (ψ₂ ((z.re : ℂ) + (z.im : ℂ) * I)) := by
    refine s2.congr_fun fun n => ?_
    rw [hc n hz]
    ring
  rw [hz']
  exact s2'.unique s1

/-- **Non-proportional waves differ in some eigenvalue**, when their spectral parameters agree up to `s ↦ 1 − s`. -/
theorem exists_lam_ne {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ} (h₁ : HeckeWave ψ₁ s₁ lam₁)
    (h₂ : HeckeWave ψ₂ s₂ lam₂) (hs : s₂ = s₁ ∨ s₂ = 1 - s₁)
    (hnp : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z) : ∃ p : ℕ, p.Prime ∧ lam₁ p ≠ lam₂ p := by
  by_contra hall
  push Not at hall
  have h₂' : HeckeWave ψ₂ s₁ lam₁ := by
    have h₂l : HeckeWave ψ₂ s₂ lam₁ := heckeWave_congr_lam h₂ fun p hp => (hall p hp).symm
    rcases hs with rfl | rfl
    · exact h₂l
    · exact heckeWave_of_one_sub h₂l
  obtain ⟨c, -, hc⟩ := proportional h₁ h₂'
  exact hnp ⟨c, hc⟩

/-- A wave's squared modulus on the tile has positive, finite integral, as a Bochner integral. -/
theorem integral_normSq_pos {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    0 < ∫ z in tile, ‖ψ z‖ ^ 2 := by
  have hc := h.continuous_upper
  have hm : AEStronglyMeasurable (fun z : ℍ => ‖ψ z‖ ^ 2) ((volume : Measure ℍ).restrict tile) :=
    (hc.norm.pow 2).aestronglyMeasurable
  have hlint : ∫⁻ z in tile, ENNReal.ofReal (‖ψ z‖ ^ 2) = ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 := by
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hint : Integrable (fun z : ℍ => ‖ψ z‖ ^ 2) ((volume : Measure ℍ).restrict tile) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => by positivity), hlint]
    exact lt_top_iff_ne_top.2 h.lintegral_tile_ne_top
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => by positivity) hm, hlint]
  exact ENNReal.toReal_pos h.lintegral_tile_ne_zero h.lintegral_tile_ne_top

/-- Waves orthogonal on the tile are not proportional on `ℍ`. -/
theorem not_proportional_of_orth {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ} (h₁ : HeckeWave ψ₁ s₁ lam₁)
    (h₂ : HeckeWave ψ₂ s₂ lam₂) (horth : ∫ z in tile, (starRingEnd ℂ) (ψ₁ z) * ψ₂ z = 0) :
    ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z := by
  rintro ⟨c, hc⟩
  have e : ∀ z : ℍ, (starRingEnd ℂ) (ψ₁ z) * ψ₂ z = c * ((‖ψ₁ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [hc z z.im_pos]
    have := Complex.conj_mul' (ψ₁ z)
    push_cast
    rw [mul_left_comm, this]
  simp_rw [e] at horth
  rw [integral_const_mul, integral_complex_ofReal] at horth
  rcases mul_eq_zero.1 horth with h0 | h0
  · obtain ⟨z₀, hz₀⟩ := (show ∃ z₀ : ℍ, ψ₂ z₀ ≠ 0 from by
      obtain ⟨q, hq, hψq⟩ := h₂.ne
      exact ⟨⟨q.1 + q.2 * I, by simpa using hq.2.2.1⟩, hψq⟩)
    exact hz₀ (by rw [hc z₀ z₀.im_pos, h0, zero_mul])
  · exact (integral_normSq_pos h₁).ne' (by exact_mod_cast h0)

/-- **Distinct waves of the orthogonal family differ in some eigenvalue**: for the waves of `exists_heckeWave_seq`, two
different indices with spectral parameters equal up to `s ↦ 1 − s` have `λ_p` different at some prime. -/
theorem exists_lam_ne_seq : ∃ (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    (∀ j, HeckeWave (ψ j) (s j) (lam j)) ∧
    ∀ i j, i ≠ j → (s j = s i ∨ s j = 1 - s i) → ∃ p : ℕ, p.Prime ∧ lam i p ≠ lam j p := by
  obtain ⟨ψ, s, lam, hW, horth⟩ := exists_heckeWave_seq
  exact ⟨ψ, s, lam, hW, fun i j hij hs =>
    exists_lam_ne (hW i) (hW j) hs (not_proportional_of_orth (hW i) (hW j) (horth i j hij))⟩

/-- **Multiplicity one, the spectral part**: two odd Hecke waves with the same eigenvalue at every prime have spectral
parameters equal up to `s ↦ 1 − s`. On the path: with `proportional` it makes the eigenvalues at primes a complete label of
the waves. -/
def MultiplicityOne : Prop :=
  ∀ (ψ₁ ψ₂ : ℂ → ℂ) (s₁ s₂ : ℂ) (lam₁ lam₂ : ℕ → ℂ), HeckeWave ψ₁ s₁ lam₁ → HeckeWave ψ₂ s₂ lam₂ →
    (∀ p : ℕ, p.Prime → lam₁ p = lam₂ p) → s₂ = s₁ ∨ s₂ = 1 - s₁

/-- Under `MultiplicityOne`, two odd Hecke waves that are not proportional differ in `λ_p` at some prime. -/
theorem exists_lam_ne_of_mult (hM : MultiplicityOne) {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ}
    (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂)
    (hnp : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z) : ∃ p : ℕ, p.Prime ∧ lam₁ p ≠ lam₂ p := by
  by_contra hall
  push Not at hall
  exact (exists_lam_ne h₁ h₂ (hM ψ₁ ψ₂ s₁ s₂ lam₁ lam₂ h₁ h₂ hall) hnp).elim fun p hp => hp.2 (hall p hp.1)

end RH.GravityLaw.WaveRamanujan
