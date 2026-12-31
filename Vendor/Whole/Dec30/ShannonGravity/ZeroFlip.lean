import Vendor.Whole.Dec30.ShannonGravity.MatterFlip
import Vendor.Whole.Dec29.TrappedLight.TrappedWave
import Vendor.Whole.Nov21.PrimeDimensions.PrimeDimensions
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_Thesis_riemannZeta_ne_zero_of_mem_Ioo

/-!
# The zeros of `ζ` under the law of the flip: off the line nothing is held, and round the line a zero turns at every prime but at most one

Tom, 2026-12-30: "both" (the zeros and all cusp forms), after "it is energy".

At a prime `p` a zero `s` has the pair `p^s`, `p^{1−s}`, of sum `RH.LightCone.lam p s`. The tree calls a pair with `Re s = ½` trapped light (`RH.TrappedLight`). Its two parts, under `RH.MatterFlip.flip_energy`:

* **The boost**, from the real part `β`. **`depth_energy`**: the pair `pairSum q β` holds `((2β − 1) log q)²/N`. **`rh_iff_depth_rests`**, **`depth_rests`**: that every zero's boost holds nothing, at every prime, is the Riemann hypothesis, a theorem.
* **The turn**, from the height `t`. **`zero_energy`**: at `p` the pair of a zero is `2√p cos(t log p)`, and the flip holds `(2 arcosh (1/|cos(t log p)|))²/N`.
* **`one_prime_at_most`**: `t log p` is a whole number of quarter turns for at most one prime, because the logarithms of two primes are independent and no zero has `t = 0`. **`zero_keeps_turning`**: so at every other prime the zero's hole has a place on the half plane,
  and the flip there holds more than nothing. At the one prime that may be left out it either rests, at a half turn, or has no place, at a quarter.

**What it teaches.** The Riemann hypothesis is that light in a zero is at rest as a boost. As a turn it is not at rest anywhere, but perhaps at one prime.

**Used by name.** `RH.riemann_hypothesis`, `beam_latitude`, `log_primes_independent`, `riemannZeta_ne_zero_of_mem_Ioo`, `flip_energy`, `exists_place`, `pairSum`.

**Triviality check.** `rh_iff_depth_rests` is `Re s = ½` written once more, no progress on it. `one_prime_at_most` is unique factorisation; what it needs of `ζ` is only that no zero of the strip is real.

What is not here: that the exceptional prime exists for some zero, or that it never does.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ZeroFlip

open UpperHalfPlane RH.MatterFlip
open RH.HoleComplexTime (HorizonPt)
open RH.BilliardBound (W)
open RH.RingFlux (flux energies)
open RH.HeatRamanujan (pairSum)
open RH.LightCone (lam)

variable {n : ℕ} {ℓ : Fin (n + 1) → W} {z : ℍ}

/-! ## 1. Any value under the law -/

/-- A value `l` at `q` inside the band, off its centre, is `2√q/cosh u`, and the flip at its hole holds `(2u)²/N`. -/
theorem turn_energy {l q u : ℝ} (hq : 0 < q) (hu : |l| = 2 * √q / Real.cosh u) (hℓ : ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) (h : HorizonPt (|l| / 4) (√q / 2) z) :
    IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) := by
  have hs := Real.sqrt_pos.2 hq
  have hc := Real.cosh_pos u
  have hM : 0 < |l| / 4 := by rw [hu]; positivity
  have hA : 0 < √q / 2 := by positivity
  have ho : odds (|l| / 4) (√q / 2) = Real.cosh u := by
    have e1 : √q / 2 / (|l| / 4) = Real.cosh u := by rw [hu]; field_simp; norm_num
    have e2 : |l| / 4 / (√q / 2) = (Real.cosh u)⁻¹ := by rw [← e1, inv_div]
    rw [odds, e1, e2]
    exact max_eq_right ((inv_le_one_of_one_le₀ (Real.one_le_cosh u)).trans (Real.one_le_cosh u))
  have h1 := flip_energy hM hA hℓ h
  rw [ho, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg u)] at h1
  rwa [mul_pow, sq_abs, ← mul_pow] at h1

/-- **Every value within Ramanujan's bound and not `0`** turns by a finite `u`, and rests only at the edge. -/
theorem band_energy {l q : ℝ} (hq : 0 < q) (hb : l ^ 2 ≤ 4 * q) (h0 : l ≠ 0) :
    ∃ u : ℝ, 0 ≤ u ∧ (u = 0 ↔ l ^ 2 = 4 * q) ∧ |l| = 2 * √q / Real.cosh u ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (|l| / 4) (√q / 2) z → IsLeast (energies ℓ z) ((2 * u) ^ 2 / (n + 1)) := by
  obtain ⟨v, hv⟩ := (RH.PictureJoins.LehmerTurn.band_ne_zero_iff_rapidity hq).1 ⟨hb, h0⟩
  have hv' : |l| = 2 * √q / Real.cosh |v| := by rw [Real.cosh_abs, hv]
  refine ⟨|v|, abs_nonneg v, ?_, hv', fun n ℓ hℓ z h => turn_energy hq hv' hℓ h⟩
  have hs := Real.sqrt_pos.2 hq
  have hq2 := Real.sq_sqrt hq.le
  have e : l ^ 2 = 4 * q / Real.cosh v ^ 2 := by rw [← sq_abs, hv, div_pow, mul_pow, hq2]; norm_num
  rw [abs_eq_zero, e]
  constructor
  · rintro rfl; simp
  · intro h
    have hc := Real.cosh_pos v
    have h1 : Real.cosh v ^ 2 = 1 := by field_simp at h; linarith
    have h2 : Real.cosh v = 1 := by nlinarith [Real.one_le_cosh v]
    by_contra h3
    exact absurd h2 (Real.one_lt_cosh.2 h3).ne'

/-- A value has a place on the half plane exactly when it is not `0`. -/
theorem value_place_iff {l q : ℝ} (hq : 0 < q) : l ≠ 0 ↔ ∃ z : ℍ, HorizonPt (|l| / 4) (√q / 2) z := by
  constructor
  · exact fun h => exists_place (by positivity) (by have := Real.sqrt_pos.2 hq; positivity)
  · rintro ⟨z, h⟩ h0
    rw [h0, abs_zero, zero_div] at h
    exact centre_has_no_place _ ⟨z, h⟩

/-! ## 2. The boost of a zero -/

theorem pairSum_cosh {q : ℝ} (hq : 0 < q) (β : ℝ) : pairSum q β = 2 * √q * Real.cosh ((β - 1 / 2) * Real.log q) := by
  have hs : √q = Real.exp (Real.log q / 2) := by rw [Real.exp_half, Real.exp_log hq]
  rw [pairSum, Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hq, Real.cosh_eq, hs]
  have e1 : Real.exp (Real.log q * β) = Real.exp (Real.log q / 2) * Real.exp ((β - 1 / 2) * Real.log q) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (Real.log q * (1 - β)) = Real.exp (Real.log q / 2) * Real.exp (-((β - 1 / 2) * Real.log q)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring

/-- **What the real part holds**: `((2β − 1) log q)²/N`. -/
theorem depth_energy {q : ℝ} (hq : 0 < q) (β : ℝ) (hℓ : ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) (h : HorizonPt (pairSum q β / 4) (√q / 2) z) :
    IsLeast (energies ℓ z) (((2 * β - 1) * Real.log q) ^ 2 / (n + 1)) := by
  have hs := Real.sqrt_pos.2 hq
  set x := (β - 1 / 2) * Real.log q with hx
  have hc := Real.cosh_pos x
  have e : pairSum q β = 2 * √q * Real.cosh x := pairSum_cosh hq β
  have hM : 0 < pairSum q β / 4 := by rw [e]; positivity
  have hA : 0 < √q / 2 := by positivity
  have ho : odds (pairSum q β / 4) (√q / 2) = Real.cosh x := by
    have e1 : pairSum q β / 4 / (√q / 2) = Real.cosh x := by rw [e]; field_simp; norm_num
    have e2 : √q / 2 / (pairSum q β / 4) = (Real.cosh x)⁻¹ := by rw [← e1, inv_div]
    rw [odds, e1, e2]
    exact max_eq_left ((inv_le_one_of_one_le₀ (Real.one_le_cosh x)).trans (Real.one_le_cosh x))
  have h1 := flip_energy hM hA hℓ h
  rw [ho, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg x), mul_pow, sq_abs, ← mul_pow] at h1
  rwa [show (2 * β - 1) * Real.log q = 2 * x by rw [hx]; ring]

/-- **The Riemann hypothesis is that the boost of every zero holds nothing**, at every prime. -/
theorem rh_iff_depth_rests (n : ℕ) : _root_.RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → (¬∃ m : ℕ, s = -2 * (m + 1)) → s ≠ 1 → ∀ p : ℕ, p.Prime → ((2 * s.re - 1) * Real.log p) ^ 2 / ((n : ℝ) + 1) = 0 := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  constructor
  · intro H s h1 h2 h3 p _
    rw [H s h1 h2 h3]; norm_num
  · intro H s h1 h2 h3
    have h := H s h1 h2 h3 2 Nat.prime_two
    have hl : Real.log ((2 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [div_eq_zero_iff, or_iff_left hn, pow_eq_zero_iff two_ne_zero, mul_eq_zero, or_iff_left hl] at h
    linarith

/-- It does. -/
theorem depth_rests (n : ℕ) {s : ℂ} (h1 : riemannZeta s = 0) (h2 : ¬∃ m : ℕ, s = -2 * (m + 1)) (h3 : s ≠ 1) {p : ℕ} (hp : p.Prime) : ((2 * s.re - 1) * Real.log p) ^ 2 / ((n : ℝ) + 1) = 0 :=
  (rh_iff_depth_rests n).1 RH.riemann_hypothesis s h1 h2 h3 p hp

/-! ## 3. The turn of a zero -/

variable {s : ℂ}

theorem on_line (h1 : riemannZeta s = 0) (h2 : ¬∃ m : ℕ, s = -2 * (m + 1)) (h3 : s ≠ 1) : s = 1 / 2 + (s.im : ℂ) * Complex.I := by
  have h := RH.riemann_hypothesis s h1 h2 h3
  apply Complex.ext <;> simp [h]

/-- No zero of the strip is real. -/
theorem time_ne (h1 : riemannZeta s = 0) (h2 : ¬∃ m : ℕ, s = -2 * (m + 1)) (h3 : s ≠ 1) : s.im ≠ 0 := by
  intro h0
  have e := on_line h1 h2 h3
  rw [h0, Complex.ofReal_zero, zero_mul, add_zero] at e
  rw [e] at h1
  exact RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo (σ := 1 / 2) (by norm_num) (by norm_num) (by push_cast; exact h1)

/-- The value of a zero at `p`. -/
theorem zero_value (h1 : riemannZeta s = 0) (h2 : ¬∃ m : ℕ, s = -2 * (m + 1)) (h3 : s ≠ 1) {p : ℕ} (hp : p.Prime) : (lam p s).re = 2 * √(p : ℝ) * Real.cos (s.im * Real.log p) := by
  have h := RH.TrappedLight.beam_latitude (p := (p : ℝ)) (by exact_mod_cast hp.pos) s.im
  rw [← on_line h1 h2 h3] at h
  rw [h, Complex.ofReal_re]

/-- **What the turn of a zero holds at the prime `p`**: `(2 arcosh (1/|cos(t log p)|))²/N`. -/
theorem zero_energy (h1 : riemannZeta s = 0) (h2 : ¬∃ m : ℕ, s = -2 * (m + 1)) (h3 : s ≠ 1) {p : ℕ} (hp : p.Prime) (hc : Real.cos (s.im * Real.log p) ≠ 0)
    (hℓ : ∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) (h : HorizonPt (|(lam p s).re| / 4) (√(p : ℝ) / 2) z) :
    IsLeast (energies ℓ z) ((2 * Real.arcosh (1 / |Real.cos (s.im * Real.log p)|)) ^ 2 / (n + 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha := abs_pos.2 hc
  have h4 : 1 ≤ 1 / |Real.cos (s.im * Real.log p)| := (one_le_div ha).2 (Real.abs_cos_le_one _)
  refine turn_energy hp0 ?_ hℓ h
  rw [Real.cosh_arcosh h4, zero_value h1 h2 h3 hp, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * √(p : ℝ))]
  field_simp

/-- **A zero stands at a whole number of quarter turns for at most one prime.** -/
theorem one_prime_at_most (h1 : riemannZeta s = 0) (h2 : ¬∃ m : ℕ, s = -2 * (m + 1)) (h3 : s ≠ 1) :
    {p : ℕ | p.Prime ∧ ∃ k : ℤ, s.im * Real.log p = k * (Real.pi / 2)}.Subsingleton := by
  rintro p ⟨hp, k, hk⟩ q ⟨hq, m, hm⟩
  by_contra hpq
  have ht := time_ne h1 h2 h3
  have h4 : s.im * ((m : ℝ) * Real.log p - k * Real.log q) = 0 := by linear_combination (m : ℝ) * hk - (k : ℝ) * hm
  have h5 := (mul_eq_zero.1 h4).resolve_left ht
  have h6 := RH.PrimeDimensions.log_primes_independent {p, q} (by simp [hp, hq]) (fun x => if x = p then m else -k) (by
    rw [Finset.sum_pair hpq, if_pos rfl, if_neg (Ne.symm hpq)]
    push_cast; linarith)
  have h7 := h6 q (by simp)
  rw [if_neg (Ne.symm hpq), neg_eq_zero] at h7
  rw [h7, Int.cast_zero, zero_mul] at hk
  exact (mul_ne_zero ht (Real.log_pos (by exact_mod_cast hp.one_lt)).ne') hk

/-- **At every other prime a zero keeps turning**: its hole has a place, and the flip there holds more than nothing. -/
theorem zero_keeps_turning (h1 : riemannZeta s = 0) (h2 : ¬∃ m : ℕ, s = -2 * (m + 1)) (h3 : s ≠ 1) {p : ℕ} (hp : p.Prime) (hk : ¬∃ k : ℤ, s.im * Real.log p = k * (Real.pi / 2)) :
    (∃ z : ℍ, HorizonPt (|(lam p s).re| / 4) (√(p : ℝ) / 2) z) ∧ 0 < Real.arcosh (1 / |Real.cos (s.im * Real.log p)|) ∧
      ∀ (n : ℕ) (ℓ : Fin (n + 1) → W), (∀ z : ℍ, flux ℓ • z = ModularGroup.S • z) → ∀ z : ℍ, HorizonPt (|(lam p s).re| / 4) (√(p : ℝ) / 2) z →
        IsLeast (energies ℓ z) ((2 * Real.arcosh (1 / |Real.cos (s.im * Real.log p)|)) ^ 2 / (n + 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hc : Real.cos (s.im * Real.log p) ≠ 0 := fun h0 => by
    obtain ⟨k, h⟩ := Real.cos_eq_zero_iff.1 h0
    exact hk ⟨2 * k + 1, by rw [h]; push_cast; ring⟩
  have hs : Real.sin (s.im * Real.log p) ≠ 0 := fun h0 => by
    obtain ⟨k, h⟩ := Real.sin_eq_zero_iff.1 h0
    exact hk ⟨2 * k, by rw [← h]; push_cast; ring⟩
  have ha := abs_pos.2 hc
  have hlt : |Real.cos (s.im * Real.log p)| < 1 := by
    have h5 := Real.sin_sq_add_cos_sq (s.im * Real.log p)
    have h6 : 0 < Real.sin (s.im * Real.log p) ^ 2 := by positivity
    rw [← sq_abs (Real.cos _)] at h5
    nlinarith
  refine ⟨(value_place_iff hp0).1 ?_, Real.arcosh_pos ((one_lt_div ha).2 hlt), fun n ℓ hℓ z h => zero_energy h1 h2 h3 hp hc hℓ h⟩
  rw [zero_value h1 h2 h3 hp]
  have := Real.sqrt_pos.2 hp0
  exact mul_ne_zero (by positivity) hc

end RH.ZeroFlip

end
