import Vendor.Whole.Dec31.WavePowers.WaveProducts
import Vendor.Whole.Jan01.InterferenceStitch.Satake

/-!
# The powers of a wave are gratings: `m + 1` equal slits at every prime

Tom, 2027-01-01: "stitch the next unused older folders on the list", "interferences".

**What the tree had**, used by name. Every symmetric power of a wave of the billiard is one cusp form on `GL_{m+1}` with the roots `e^{iθ(2k − m)}`, `k = 0, …, m`, and the product of two different waves is one on `GL_{(m+1)(n+1)}` (`RH.WavePowers.wave_powers`, `wave_products`, 31 December; on four named statements of constantterm/gln, accepted Lean). A Hecke value of
a wave is two phases that meet (`RH.InterferenceStitch.hecke_is_two_ways`, 1 January).

* `slits m θ = ∑ e^{i(2k − m)θ}`: `m + 1` equal amplitudes, each turned by `2θ` from the one before. `slits_one`: with two it is the pair of `hecke_is_two_ways` over `√q`.
* **`grating`**: `sin θ · slits m θ = sin((m + 1)θ)`, the law of a diffraction grating. `slits_le`: at most `m + 1`; `slits_dark`: dark when `(m + 1)θ` is a multiple of `π` and `θ` is not.
* **`powers_are_gratings`**: the Hecke value at every prime of the `m`-th power of a wave is the grating of `m + 1` slits at the wave's angle. **`products_are_gratings`**: that of the product of two different waves is the product of their two gratings.

**What it teaches.** The symmetric powers say more and more about one angle as a grating with more slits does: the same `θ_p`, seen sharper.

**Triviality check.** A geometric sum. That each pattern belongs to one cusp form is `wave_powers`.

**Not here.** The Riemann hypothesis for the product of two such powers (`RH.CuspBridge.WaveRS.wave_pair` has `m = n = 1`): `wave_powers` gives the forms, and what is missing is that gln's `roots`, defined by the local `L`-factor, are the eigenvalues of Hecke's operators at an unramified prime for `GL_n`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightStitch

open Finset

/-- The amplitude of `m + 1` equal slits, each turned by `2θ` from the one before. -/
def slits (m : ℕ) (θ : ℝ) : ℂ := ∑ k ∈ range (m + 1), Complex.exp (((2 * (k : ℝ) - m) * θ : ℝ) * Complex.I)

theorem two_i_sin (x : ℝ) : Complex.exp (x * Complex.I) - Complex.exp (((-x : ℝ) : ℂ) * Complex.I) = 2 * Complex.I * (Real.sin x : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_neg]
  linear_combination (Complex.exp (x * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) * Complex.I_sq

/-- **The law of a grating.** -/
theorem grating (m : ℕ) (θ : ℝ) : (Real.sin θ : ℂ) * slits m θ = (Real.sin ((m + 1) * θ) : ℂ) := by
  have key : (2 * Complex.I * (Real.sin θ : ℂ)) * slits m θ = 2 * Complex.I * (Real.sin ((m + 1) * θ) : ℂ) := by
    rw [← two_i_sin, ← two_i_sin, slits, mul_sum]
    have step : ∀ k ∈ range (m + 1), (Complex.exp (θ * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) * Complex.exp (((2 * (k : ℝ) - m) * θ : ℝ) * Complex.I) =
        Complex.exp (((2 * ((k + 1 : ℕ) : ℝ) - m - 1) * θ : ℝ) * Complex.I) - Complex.exp (((2 * (k : ℝ) - m - 1) * θ : ℝ) * Complex.I) := fun k _ => by
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> push_cast <;> ring
    rw [sum_congr rfl step, sum_range_sub fun k : ℕ => Complex.exp (((2 * (k : ℝ) - m - 1) * θ : ℝ) * Complex.I)]
    congr 3 <;> push_cast <;> ring
  have h2 : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [mul_assoc] at key
  exact mul_left_cancel₀ h2 key

theorem slits_le (m : ℕ) (θ : ℝ) : ‖slits m θ‖ ≤ m + 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [Complex.norm_exp_ofReal_mul_I, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl

/-- **Dark places.** -/
theorem slits_dark {m : ℕ} {θ : ℝ} (h : Real.sin ((m + 1) * θ) = 0) (h0 : Real.sin θ ≠ 0) : slits m θ = 0 := by
  have g := grating m θ
  rw [h, Complex.ofReal_zero] at g
  exact (mul_eq_zero.1 g).resolve_left (Complex.ofReal_ne_zero.2 h0)

/-- **Two slits are the two phases of a Hecke value.** -/
theorem slits_one (q θ : ℝ) : (√q : ℂ) * slits 1 θ = RH.InterferenceStitch.phase q θ + RH.InterferenceStitch.phase q (-θ) := by
  rw [slits, sum_range_succ, sum_range_one, RH.InterferenceStitch.phase, RH.InterferenceStitch.phase, mul_add, add_comm]
  congr 3 <;> push_cast <;> ring

open RH.GLnGalois RH.BilliardBound RH.PrimeLayer RH.WavePowers
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.GLnGalois.GeneralLinearForms.MainStatements₂.Params RH.DistinctWaves RH.DistinctWaves

theorem power_sum (m : ℕ) (lam : ℕ → ℂ) (v : Pl ℚ) : (powerPhases m lam v).sum = slits m (satakeAngle lam (placePrime v)) := rfl

theorem product_sum (m n : ℕ) (lam₁ lam₂ : ℕ → ℂ) (v : Pl ℚ) : (productPhases m n lam₁ lam₂ v).sum = (powerPhases m lam₁ v).sum * (powerPhases n lam₂ v).sum := by
  rw [productPhases, Multiset.sum_bind]
  have l : ∀ (B : Multiset ℂ) (x : ℂ), (B.map fun y => x * y).sum = x * B.sum := fun B x => by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons b B ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, mul_add]
  have r : ∀ (A : Multiset ℂ) (x : ℂ), (A.map fun y => y * x).sum = A.sum * x := fun A x => by
    induction A using Multiset.induction_on with
    | empty => simp
    | cons b A ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, add_mul]
  rw [← r]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => l _ x)

/-- **The powers of a wave are gratings**: one cusp form for each number of slits. -/
theorem powers_are_gratings (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) (m : ℕ) :
    ∃ π : CuspidalRep ℚ, π.n = m + 1 ∧ ∀ v, π.conductor v = 0 ∧ (π.roots v).sum = slits m (satakeAngle lam (placePrime v)) ∧
      (Real.sin (satakeAngle lam (placePrime v)) : ℂ) * (π.roots v).sum = (Real.sin ((m + 1) * satakeAngle lam (placePrime v)) : ℂ) := by
  obtain ⟨π, hn, hv⟩ := wave_powers hG hF hR hT h m
  exact ⟨π, hn, fun v => ⟨(hv v).1, by rw [(hv v).2, power_sum], by rw [(hv v).2, power_sum, grating]⟩⟩

/-- **The product of two different waves is the product of their gratings.** -/
theorem products_are_gratings (hG : LanglandsLine) (hF : Functoriality) (hR : EigenformRepresentation) (hT : RepresentationRamanujan) {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ} (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂)
    (hnp : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z) (hnp' : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₁ z = c * ψ₂ z) (m n : ℕ) :
    ∃ π : CuspidalRep ℚ, π.n = (m + 1) * (n + 1) ∧ ∀ v, π.conductor v = 0 ∧
      (π.roots v).sum = slits m (satakeAngle lam₁ (placePrime v)) * slits n (satakeAngle lam₂ (placePrime v)) := by
  obtain ⟨π, hn, hv⟩ := wave_products hG hF hR hT h₁ h₂ hnp hnp' m n
  exact ⟨π, hn, fun v => ⟨(hv v).1, by rw [(hv v).2, product_sum, power_sum, power_sum]⟩⟩

end RH.LightStitch
