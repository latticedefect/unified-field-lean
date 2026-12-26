import Vendor.Whole.Dec25.RootIILimit.TouchHeat
import Theorems.Thm_Thermo47_cheb_gt_two
import Theorems.Thm_Thermo47_cheb3_values
import Theorems.Thm_Thermo47_cheb3_eq_lucas

/-!
# The Ramanujan band is the bounded set of the Mandelbrot map at its tip

Tom, 2026-12-26: "what math ismost closely resemebeled to mandlebroguth sets", then "go".

The Mandelbrot set is the set of `c` for which the orbit of `0` under `z ↦ z² + c` stays bounded. At its tip, `c = −2`, the map
is the doubling map `z ↦ z² − 2` that the tree already iterates: the Chebyshev orbit `Thermo47.cheb` (`3, 7, 47, 2207`),
`RH.ChessboardRungs.pairLadder_sq` (squaring the scale of a zero pair), `RH.Jitterbug.twist_orbit` (the golden twist).

* **`boundedOrbit_iff`**: the orbit of `z ∈ ℂ` under `z ↦ z² − 2` stays bounded exactly when `z` is real and `|z| ≤ 2`. This is the
  filled Julia set of the Mandelbrot tip. The way: every `z` is `w + 1/w` with `|w| ≥ 1` (`exists_add_inv`), and the map squares
  `w` (`dbl_iterate_add_inv`); for `|w| > 1` the orbit escapes (`not_boundedOrbit_of_one_lt`), and `|w| = 1` makes `z = w + w̄`
  real and at most `2`; `[−2, 2]` is kept by the map.
* **`band_iff_boundedOrbit`**: the tree's band `λ² ≤ 4q` (`RH.WaveDoors.Band`) is exactly that the orbit of `λ/√q` stays bounded.
  **`rp_iff_boundedOrbit`**: `RamanujanPetersson` says that for every odd Hecke wave and every prime, the orbit of `Re λ_p/√p`
  under the doubling map stays bounded (from `RH.WaveDoors.rp_iff_band`).
* **`boost_pos_iff_escapes`**: TouchHeat's boost `λ²/(4q) − 1` is positive exactly when the orbit escapes. **`dbl_iterate_cosh`**:
  outside the band `λ/√q = 2 cosh u` and the `n`-th point of the orbit is `2 cosh (2ⁿ u)`, so **`boost_iterate`**: each step
  doubles the rapidity, and the boost of the `n`-th point is `sinh² (2ⁿ u)` (`RH.GravityLaw.RootIILimit.Heat.boost_cosh`).
* **`cheb_eq_iterate`**: `Thermo47.cheb c₀ k` is the `k`-th point of the orbit of `c₀`. **`three_escapes`**: `3` is outside the
  band, and its orbit is the Lucas numbers `L_{2^{k+1}}` (`Thermo47.cheb3_eq_lucas`), `3, 7, 47, 2207` (`Thermo47.cheb3_values`),
  strictly increasing (`Thermo47.cheb_gt_two`).

**Triviality check.** That the filled Julia set of `z² − 2` is `[−2, 2]` is classical (it is why Chebyshev polynomials are bounded
on that interval). What this file adds is the placement: the tree's band, its boost and its Lucas orbit are the bounded set, the
escape and an escaping orbit of one map, and `RamanujanPetersson` is a statement about that map's bounded set. Nothing here proves
`RamanujanPetersson`, and nothing is said about the Mandelbrot set away from its tip.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DoublingJulia

open scoped ComplexConjugate

/-- **The doubling map** `z ↦ z² − 2`: the Mandelbrot map `z ↦ z² + c` at its tip `c = −2`. -/
def dbl (z : ℂ) : ℂ := z ^ 2 - 2

/-- The orbit of `z` under the doubling map stays bounded. -/
def BoundedOrbit (z : ℂ) : Prop := ∃ C : ℝ, ∀ n : ℕ, ‖dbl^[n] z‖ ≤ C

theorem dbl_iterate_succ (n : ℕ) (z : ℂ) : dbl^[n + 1] z = dbl^[n] z ^ 2 - 2 := by
  rw [Function.iterate_succ_apply']
  rfl

/-- **The doubling map squares `w` in `z = w + 1/w`.** -/
theorem dbl_iterate_add_inv {w : ℂ} (hw : w ≠ 0) (n : ℕ) : dbl^[n] (w + w⁻¹) = w ^ 2 ^ n + (w ^ 2 ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dbl_iterate_succ, ih, show 2 ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul]
    have h : w ^ 2 ^ n ≠ 0 := pow_ne_zero _ hw
    field_simp
    ring

/-- **Every `z` is `w + 1/w` with `|w| ≥ 1`**: `w` and `1/w` are the roots of `X² − zX + 1`. -/
theorem exists_add_inv (z : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ 1 ≤ ‖w‖ ∧ z = w + w⁻¹ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4) two_pos
  have hprod : (z + s) / 2 * ((z - s) / 2) = 1 := by linear_combination (-1 / 4 : ℂ) * hs
  have hsum : (z + s) / 2 + (z - s) / 2 = z := by ring
  have h1 : (z + s) / 2 ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have h2 : (z - s) / 2 ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hn : ‖(z + s) / 2‖ * ‖(z - s) / 2‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  rcases le_total 1 ‖(z + s) / 2‖ with h | h
  · refine ⟨(z + s) / 2, h1, h, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right hprod, hsum]
  · refine ⟨(z - s) / 2, h2, ?_, ?_⟩
    · nlinarith [norm_nonneg ((z + s) / 2), norm_nonneg ((z - s) / 2)]
    · rw [← eq_inv_of_mul_eq_one_left hprod]
      linear_combination -hsum

/-- **For `|w| > 1` the orbit of `w + 1/w` escapes.** -/
theorem not_boundedOrbit_of_one_lt {w : ℂ} (hw : 1 < ‖w‖) : ¬ BoundedOrbit (w + w⁻¹) := by
  rintro ⟨C, hC⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hw
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + 1) / (‖w‖ - 1))
  have h1 := hC n
  rw [dbl_iterate_add_inv hw0] at h1
  have hR1 : 1 ≤ ‖w‖ ^ 2 ^ n := one_le_pow₀ hw.le
  have key : ‖w‖ ^ 2 ^ n - 1 ≤ ‖w ^ 2 ^ n + (w ^ 2 ^ n)⁻¹‖ := by
    have h2 := norm_sub_le (w ^ 2 ^ n + (w ^ 2 ^ n)⁻¹) ((w ^ 2 ^ n)⁻¹)
    rw [add_sub_cancel_right, norm_inv, norm_pow] at h2
    have h3 : (‖w‖ ^ 2 ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    linarith
  have hb : 1 + (n : ℝ) * (‖w‖ - 1) ≤ ‖w‖ ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ ‖w‖ - 1 by linarith) n
    rwa [add_sub_cancel] at this
  have hpow : ‖w‖ ^ n ≤ ‖w‖ ^ 2 ^ n := pow_le_pow_right₀ hw.le Nat.lt_two_pow_self.le
  have hn' : C + 1 < (n : ℝ) * (‖w‖ - 1) := by
    rw [div_lt_iff₀ (by linarith)] at hn
    linarith
  linarith

/-- **The bounded set of the doubling map is `[−2, 2]`**: the orbit of `z` under `z ↦ z² − 2` stays bounded exactly when `z` is
real and `|z| ≤ 2`. The filled Julia set of the Mandelbrot tip. -/
theorem boundedOrbit_iff (z : ℂ) : BoundedOrbit z ↔ z.im = 0 ∧ |z.re| ≤ 2 := by
  constructor
  · intro hb
    obtain ⟨w, -, hw1, rfl⟩ := exists_add_inv z
    have hw : ‖w‖ = 1 := by
      by_contra h
      exact not_boundedOrbit_of_one_lt (lt_of_le_of_ne hw1 (Ne.symm h)) hb
    have hmul : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
      norm_num
    rw [← eq_inv_of_mul_eq_one_right hmul, Complex.add_conj]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re, abs_mul, abs_two]
    have := Complex.abs_re_le_norm w
    rw [hw] at this
    linarith
  · rintro ⟨him, hre⟩
    have inv : ∀ n, (dbl^[n] z).im = 0 ∧ |(dbl^[n] z).re| ≤ 2 := by
      intro n
      induction n with
      | zero => exact ⟨him, hre⟩
      | succ n ih =>
        obtain ⟨h1, h2⟩ := ih
        rw [dbl_iterate_succ]
        have e : dbl^[n] z = ((dbl^[n] z).re : ℂ) := Complex.ext (by simp) (by simp [h1])
        rw [e]
        have hr := abs_le.1 h2
        refine ⟨by simp [sq], ?_⟩
        have e2 : (((dbl^[n] z).re : ℂ) ^ 2 - 2).re = (dbl^[n] z).re * (dbl^[n] z).re - 2 := by simp [sq]
        rw [e2, abs_le]
        constructor <;> nlinarith
    refine ⟨2, fun n => ?_⟩
    obtain ⟨h1, h2⟩ := inv n
    calc ‖dbl^[n] z‖ = |(dbl^[n] z).re| := (Complex.abs_re_eq_norm.2 h1).symm
      _ ≤ 2 := h2

/-! ## The band, the boost and the Lucas orbit -/

/-- **The band is the bounded set**: `λ² ≤ 4q` exactly when the orbit of `λ/√q` under the doubling map stays bounded. -/
theorem band_iff_boundedOrbit {l q : ℝ} (hq : 0 < q) : RH.WaveDoors.Band l q ↔ BoundedOrbit ((l / √q : ℝ) : ℂ) := by
  rw [boundedOrbit_iff, Complex.ofReal_im, Complex.ofReal_re, RH.WaveDoors.Band]
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have h4 : (2 * √q) ^ 2 = 4 * q := by rw [mul_pow, Real.sq_sqrt hq.le]; norm_num
  have habs : |2 * √q| = 2 * √q := abs_of_pos (by positivity)
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, ← h4, sq_le_sq, habs]
  exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- **Ramanujan–Petersson as a statement about the Mandelbrot tip**: for every odd Hecke wave and every prime `p`, the orbit of
`Re λ_p/√p` under `z ↦ z² − 2` stays bounded. -/
theorem rp_iff_boundedOrbit : RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), RH.BilliardBound.HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      BoundedOrbit (((lam p).re / √(p : ℝ) : ℝ) : ℂ) := by
  rw [RH.WaveDoors.rp_iff_band]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun hp => band_iff_boundedOrbit (Nat.cast_pos.2 hp.pos)

/-- **The boost is positive exactly when the orbit escapes.** -/
theorem boost_pos_iff_escapes {l q : ℝ} (hq : 0 < q) :
    0 < RH.GravityLaw.RootIILimit.Heat.boost l q ↔ ¬ BoundedOrbit ((l / √q : ℝ) : ℂ) := by
  rw [← band_iff_boundedOrbit hq, RH.GravityLaw.RootIILimit.Heat.band_iff_boost hq, not_le]

/-- **Outside the band each step doubles the rapidity**: the orbit of `2 cosh u` is `2 cosh (2ⁿ u)`. -/
theorem dbl_iterate_cosh (u : ℝ) (n : ℕ) :
    dbl^[n] ((2 * Real.cosh u : ℝ) : ℂ) = ((2 * Real.cosh (2 ^ n * u) : ℝ) : ℂ) := by
  have hw : Complex.exp (u : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have two_cosh : ∀ x : ℂ, Complex.exp x + (Complex.exp x)⁻¹ = 2 * Complex.cosh x := fun x => by
    rw [← Complex.exp_neg, Complex.cosh]
    ring
  have e0 : ((2 * Real.cosh u : ℝ) : ℂ) = Complex.exp (u : ℂ) + (Complex.exp (u : ℂ))⁻¹ := by
    rw [two_cosh]
    push_cast
    rfl
  rw [e0, dbl_iterate_add_inv hw, ← Complex.exp_nat_mul, two_cosh]
  push_cast
  rfl

/-- **The boost of the `n`-th point of an escaping orbit is `sinh² (2ⁿ u)`.** -/
theorem boost_iterate {q : ℝ} (hq : 0 < q) (u : ℝ) (n : ℕ) :
    RH.GravityLaw.RootIILimit.Heat.boost (√q * (dbl^[n] ((2 * Real.cosh u : ℝ) : ℂ)).re) q = Real.sinh (2 ^ n * u) ^ 2 := by
  rw [dbl_iterate_cosh, Complex.ofReal_re, ← mul_assoc, mul_comm (√q) 2]
  exact RH.GravityLaw.RootIILimit.Heat.boost_cosh hq _

/-- **The tree's Chebyshev orbit is the orbit of the doubling map.** -/
theorem cheb_eq_iterate (c₀ : ℤ) (k : ℕ) : ((Thermo47.cheb c₀ k : ℤ) : ℂ) = dbl^[k] (c₀ : ℂ) := by
  induction k with
  | zero => simp [Thermo47.cheb]
  | succ k ih =>
    rw [dbl_iterate_succ, ← ih]
    show (((Thermo47.cheb c₀ k) ^ 2 - 2 : ℤ) : ℂ) = _
    push_cast
    rfl

/-- **`3` escapes**: it is outside the band, and its orbit is the Lucas numbers `L_{2^{k+1}}`, `3, 7, 47, 2207`, strictly
increasing. -/
theorem three_escapes :
    ¬ BoundedOrbit 3 ∧ (∀ k : ℕ, dbl^[k] (3 : ℂ) = ((Thermo47.lucas (2 ^ (k + 1)) : ℤ) : ℂ)) ∧
      dbl^[3] (3 : ℂ) = 2207 ∧ ∀ k : ℕ, Thermo47.cheb 3 k < Thermo47.cheb 3 (k + 1) := by
  refine ⟨?_, fun k => ?_, ?_, fun k => (Thermo47.cheb_gt_two (by norm_num) k).2⟩
  · rw [boundedOrbit_iff]
    norm_num
  · rw [← Thermo47.cheb3_eq_lucas, cheb_eq_iterate]
    norm_num
  · have h := cheb_eq_iterate 3 3
    rw [Thermo47.cheb3_values.2.2.2] at h
    push_cast at h
    exact h.symm

end RH.DoublingJulia

#print axioms RH.DoublingJulia.dbl_iterate_add_inv
#print axioms RH.DoublingJulia.exists_add_inv
#print axioms RH.DoublingJulia.not_boundedOrbit_of_one_lt
#print axioms RH.DoublingJulia.boundedOrbit_iff
#print axioms RH.DoublingJulia.band_iff_boundedOrbit
#print axioms RH.DoublingJulia.rp_iff_boundedOrbit
#print axioms RH.DoublingJulia.boost_pos_iff_escapes
#print axioms RH.DoublingJulia.dbl_iterate_cosh
#print axioms RH.DoublingJulia.boost_iterate
#print axioms RH.DoublingJulia.cheb_eq_iterate
#print axioms RH.DoublingJulia.three_escapes
