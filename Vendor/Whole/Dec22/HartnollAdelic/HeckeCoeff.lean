import Vendor.Whole.Dec21.BilliardBound.HeckeWave

/-!
# The Hecke relation on the Fourier coefficients of Hartnoll–Yang's wave

For a function `F` of period one on the upper half plane, `coeffLine F n y = ∫₀¹ e^{−2πinx} F(x + iy) dx` is its `n`-th
Fourier coefficient on the line at height `y`.

* `coeffLine_up`: the coefficients of `z ↦ F(pz)` are `a_{n/p}(py)` when `p ∣ n`, and `0` otherwise.
* `coeffLine_down`: the coefficients of `z ↦ ∑_{j<p} F((z + j)/p)` are `p a_{np}(y/p)`.
* `coeffLine_hecke`: so a Hecke eigenfunction, `F(pz) + ∑_{j<p} F((z + j)/p) = λ F(z)`, has
  `λ a_n(y) = [p ∣ n] a_{n/p}(py) + p a_{np}(y/p)` at every `n` and `y > 0`.
* `wave_coeff_hecke`: this holds for the wave of `exists_hecke_wave` at every prime.

On the proof path: once each `a_n(y)` is a multiple `c_n` of one Bessel profile at height `|n|y`, this relation reads
`λ_p c_n = √p (c_{np} + c_{n/p})`, the Hecke recursion of the coefficients. That recursion makes the wave's `L`-function an
Euler product, the global object that glues the local characters of Hartnoll–Yang's eq. 117.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real intervalIntegral
open scoped MatrixGroups

/-- The `n`-th Fourier coefficient of `F` on the horizontal line at height `y`: `∫₀¹ e^{−2πinx} F(x + iy) dx`. -/
noncomputable def coeffLine (F : ℂ → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x)) * F ((x : ℂ) + (y : ℂ) * I)

/-! ## 1. Lines in the upper half plane -/

theorem continuous_line {F : ℂ → ℂ} (hc : ContinuousOn F upper) {c : ℝ} (hc0 : 0 < c) :
    Continuous fun x : ℝ => F ((x : ℂ) + (c : ℂ) * I) := by
  refine hc.comp_continuous (by fun_prop) fun x => ?_
  show 0 < ((x : ℂ) + (c : ℂ) * I).im
  simpa using hc0

theorem continuous_coeff_integrand {F : ℂ → ℂ} (hc : ContinuousOn F upper) {c : ℝ} (hc0 : 0 < c) (w : ℝ) :
    Continuous fun x : ℝ => cexp (-(2 * π * I * w * x)) * F ((x : ℂ) + (c : ℂ) * I) :=
  (by fun_prop : Continuous fun x : ℝ => cexp (-(2 * π * I * w * x))).mul (continuous_line hc hc0)

theorem per_nat {F : ℂ → ℂ} (hper : ∀ z : ℂ, 0 < z.im → F (z + 1) = F z) (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    F (z + k) = F z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 < (z + k).im := by simpa using hz
    rw [Nat.cast_succ, ← add_assoc, hper _ h, ih]

/-! ## 2. The `p` lower cosets -/

/-- One lower coset: `∫₀¹ e^{−2πinx} F((x + iy + j)/p) dx = p ∫_{j/p}^{(j+1)/p} e^{−2πinpu} F(u + iy/p) du`. -/
theorem coeff_down_one (F : ℂ → ℂ) {p : ℕ} (hp : 0 < p) (n : ℤ) (y : ℝ) (j : ℕ) :
    ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x)) * F (((x : ℂ) + (y : ℂ) * I + j) / p) =
      (p : ℂ) * ∫ u in ((j : ℝ) / p)..(((j : ℝ) + 1) / p),
        cexp (-(2 * π * I * ((n * p : ℤ) : ℂ) * u)) * F ((u : ℂ) + ((y / p : ℝ) : ℂ) * I) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set h : ℝ → ℂ := fun u => cexp (-(2 * π * I * ((n * p : ℤ) : ℂ) * u)) * F ((u : ℂ) + ((y / p : ℝ) : ℂ) * I) with hh
  have hpt : ∀ x : ℝ, cexp (-(2 * π * I * n * x)) * F (((x : ℂ) + (y : ℂ) * I + j) / p) = h (x / p + j / p) := by
    intro x
    simp only [hh]
    congr 1
    · have e : -(2 * π * I * ((n * p : ℤ) : ℂ) * (((x / p + j / p : ℝ)) : ℂ)) =
          -(2 * π * I * n * x) + ((-(n * j) : ℤ) : ℂ) * (2 * π * I) := by
        push_cast
        field_simp
        ring
      rw [e, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    · congr 1
      push_cast
      field_simp
      ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_div_add h hp0 ((j : ℝ) / p)]
  rw [zero_div, zero_add, show (1 : ℝ) / p + j / p = ((j : ℝ) + 1) / p by ring]
  simp [Complex.real_smul]

/-- **The lower cosets**: `∫₀¹ e^{−2πinx} ∑_{j<p} F((x + iy + j)/p) dx = p a_{np}(y/p)`. -/
theorem coeffLine_down {F : ℂ → ℂ} (hc : ContinuousOn F upper) {p : ℕ} (hp : 0 < p) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x)) * ∑ j ∈ Finset.range p, F (((x : ℂ) + (y : ℂ) * I + j) / p) =
      (p : ℂ) * coeffLine F (n * p) (y / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hyp : 0 < y / p := div_pos hy hp0
  have hcont : ∀ j : ℕ, Continuous fun x : ℝ => cexp (-(2 * π * I * n * x)) * F (((x : ℂ) + (y : ℂ) * I + j) / p) := by
    intro j
    have h1 := continuous_coeff_integrand hc hyp ((n * p : ℤ) : ℝ)
    have e : (fun x : ℝ => cexp (-(2 * π * I * n * x)) * F (((x : ℂ) + (y : ℂ) * I + j) / p)) =
        fun x : ℝ => (fun u : ℝ => cexp (-(2 * π * I * (((n * p : ℤ) : ℝ) : ℂ) * u)) *
          F ((u : ℂ) + ((y / p : ℝ) : ℂ) * I)) (x / p + j / p) := by
      funext x
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      congr 1
      · have e : -(2 * π * I * (((n * p : ℤ) : ℝ) : ℂ) * (((x / p + j / p : ℝ)) : ℂ)) =
            -(2 * π * I * n * x) + ((-(n * j) : ℤ) : ℂ) * (2 * π * I) := by
          push_cast
          field_simp
          ring
        rw [e, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      · congr 1
        push_cast
        field_simp
        ring
    rw [e]
    exact h1.comp (by fun_prop)
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun j _ => (hcont j).intervalIntegrable 0 1]
  simp_rw [coeff_down_one F hp n y]
  rw [← Finset.mul_sum]
  congr 1
  have hint : ∀ k < p, IntervalIntegrable
      (fun u : ℝ => cexp (-(2 * π * I * ((n * p : ℤ) : ℂ) * u)) * F ((u : ℂ) + ((y / p : ℝ) : ℂ) * I))
      MeasureTheory.volume ((k : ℝ) / p) (((k + 1 : ℕ) : ℝ) / p) := by
    intro k _
    have := continuous_coeff_integrand hc hyp ((n * p : ℤ) : ℝ)
    push_cast at this ⊢
    exact this.intervalIntegrable _ _
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / p) hint
  simp only [Nat.cast_succ] at hs
  rw [hs]
  simp only [Nat.cast_zero, zero_div, div_self hp0.ne', coeffLine]

/-! ## 3. The upper coset -/

theorem geom_root_sum {p : ℕ} (hp : 0 < p) (n : ℤ) :
    ∑ k ∈ Finset.range p, cexp (-(2 * π * I * n / p)) ^ k = if (p : ℤ) ∣ n then (p : ℂ) else 0 := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have : cexp (-(2 * π * I * ((p : ℂ) * (m : ℂ)) / p)) = 1 := by
      have e : -(2 * π * I * ((p : ℂ) * (m : ℂ)) / p) = ((-m : ℤ) : ℂ) * (2 * π * I) := by
        push_cast
        field_simp
      rw [e, exp_int_mul_two_pi_mul_I]
    push_cast
    rw [this]
    simp
  · have hne : cexp (-(2 * π * I * n / p)) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
      apply hd
      refine ⟨-k, ?_⟩
      have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hk' : -(2 * π * I * n) = k * (2 * π * I) * p := by
        rw [← hk]
        field_simp
      have h3 : (2 * π * I : ℂ) * ((n : ℂ) + p * k) = 0 := by linear_combination (-1 : ℂ) * hk'
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 h2
      · have e : (n : ℂ) = (p : ℂ) * ((-k : ℤ) : ℂ) := by
          push_cast
          linear_combination h4
        exact_mod_cast e
    rw [geom_sum_eq hne, ← Complex.exp_nat_mul]
    have e : (p : ℂ) * -(2 * π * I * n / p) = ((-n : ℤ) : ℂ) * (2 * π * I) := by
      push_cast
      field_simp
    rw [e, exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- **The upper coset**: `∫₀¹ e^{−2πinx} F(p(x + iy)) dx = a_{n/p}(py)` when `p ∣ n`, and `0` otherwise. -/
theorem coeffLine_up {F : ℂ → ℂ} (hc : ContinuousOn F upper) (hper : ∀ z : ℂ, 0 < z.im → F (z + 1) = F z)
    {p : ℕ} (hp : 0 < p) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, cexp (-(2 * π * I * n * x)) * F ((p : ℂ) * ((x : ℂ) + (y : ℂ) * I)) =
      if (p : ℤ) ∣ n then coeffLine F (n / p) (p * y) else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpy : 0 < (p : ℝ) * y := mul_pos (by exact_mod_cast hp) hy
  set g : ℝ → ℂ := fun u => cexp (-(2 * π * I * n * u / p)) * F ((u : ℂ) + ((p * y : ℝ) : ℂ) * I) with hg
  have hgc : Continuous g := by
    have := continuous_line hc hpy
    exact (by fun_prop : Continuous fun u : ℝ => cexp (-(2 * π * I * n * u / p))).mul this
  have hpt : ∀ x : ℝ, cexp (-(2 * π * I * n * x)) * F ((p : ℂ) * ((x : ℂ) + (y : ℂ) * I)) = g (p * x) := by
    intro x
    simp only [hg]
    congr 1
    · congr 1
      push_cast
      field_simp
    · congr 1
      push_cast
      ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_mul_left g hp0, mul_zero, mul_one]
  -- split `[0, p]` into unit intervals and shift each to `[0, 1]`
  have hint : ∀ k < p, IntervalIntegrable g MeasureTheory.volume ((k : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) :=
    fun k _ => hgc.intervalIntegrable _ _
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) hint
  simp only [Nat.cast_zero] at hs
  rw [← hs]
  set J : ℂ := ∫ v in (0 : ℝ)..1, cexp (-(2 * π * I * n * v / p)) * F ((v : ℂ) + ((p * y : ℝ) : ℂ) * I) with hJ
  have hk : ∀ k : ℕ, ∫ x in ((k : ℕ) : ℝ)..((k + 1 : ℕ) : ℝ), g x = cexp (-(2 * π * I * n / p)) ^ k * J := by
    intro k
    have e1 : ∫ x in (0 : ℝ)..1, g (x + k) = ∫ x in ((k : ℕ) : ℝ)..((k + 1 : ℕ) : ℝ), g x := by
      rw [intervalIntegral.integral_comp_add_right g (k : ℝ)]
      simp only [zero_add, Nat.cast_succ, add_comm (1 : ℝ) k]
    rw [← e1, hJ, ← intervalIntegral.integral_const_mul]
    congr 1
    funext v
    simp only [hg]
    have hv : 0 < ((v : ℂ) + ((p * y : ℝ) : ℂ) * I).im := by simpa using hpy
    have hF : F (((v + k : ℝ)) + ((p * y : ℝ) : ℂ) * I) = F ((v : ℂ) + ((p * y : ℝ) : ℂ) * I) := by
      rw [← per_nat hper k hv]
      congr 1
      push_cast
      ring
    rw [hF, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hk]
  rw [← Finset.sum_mul, geom_root_sum hp n]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    rw [Int.mul_ediv_cancel_left m (by exact_mod_cast hp.ne'), hJ, coeffLine]
    rw [Complex.real_smul, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ hpC, one_mul]
    congr 1
    funext v
    congr 2
    field_simp
  · simp

/-! ## 4. The Hecke relation -/

/-- **The Hecke relation on the coefficients**: if `F` is continuous on the upper half plane, has period one, and
`F(pz) + ∑_{j<p} F((z + j)/p) = λ F(z)`, then `λ a_n(y) = [p ∣ n] a_{n/p}(py) + p a_{np}(y/p)`. -/
theorem coeffLine_hecke {F : ℂ → ℂ} (hc : ContinuousOn F upper) (hper : ∀ z : ℂ, 0 < z.im → F (z + 1) = F z)
    {p : ℕ} (hp : 0 < p) {lam : ℂ}
    (hH : ∀ z : UpperHalfPlane, F (p * z) + ∑ j ∈ Finset.range p, F ((z + j) / p) = lam * F z)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    lam * coeffLine F n y =
      (if (p : ℤ) ∣ n then coeffLine F (n / p) (p * y) else 0) + (p : ℂ) * coeffLine F (n * p) (y / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpt : ∀ x : ℝ, cexp (-(2 * π * I * n * x)) * (lam * F ((x : ℂ) + (y : ℂ) * I)) =
      cexp (-(2 * π * I * n * x)) * F ((p : ℂ) * ((x : ℂ) + (y : ℂ) * I)) +
        cexp (-(2 * π * I * n * x)) * ∑ j ∈ Finset.range p, F (((x : ℂ) + (y : ℂ) * I + j) / p) := by
    intro x
    have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simpa using hy
    have h := hH ⟨(x : ℂ) + (y : ℂ) * I, hz⟩
    rw [← mul_add, h]
  have hup : Continuous fun x : ℝ => cexp (-(2 * π * I * n * x)) * F ((p : ℂ) * ((x : ℂ) + (y : ℂ) * I)) := by
    have hpy : 0 < (p : ℝ) * y := mul_pos hp0 hy
    have := continuous_coeff_integrand hc hpy (n / p : ℝ)
    refine (this.comp (by fun_prop : Continuous fun x : ℝ => (p : ℝ) * x)).congr ?_
    intro x
    simp only [Function.comp]
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    congr 1
    · congr 1
      push_cast
      field_simp
    · congr 1
      push_cast
      ring
  have hdown : Continuous fun x : ℝ =>
      cexp (-(2 * π * I * n * x)) * ∑ j ∈ Finset.range p, F (((x : ℂ) + (y : ℂ) * I + j) / p) := by
    refine (by fun_prop : Continuous fun x : ℝ => cexp (-(2 * π * I * n * x))).mul ?_
    refine continuous_finsetSum _ fun j _ => ?_
    refine hc.comp_continuous (by fun_prop) fun x => ?_
    show 0 < (((x : ℂ) + (y : ℂ) * I + j) / p).im
    rw [Complex.div_natCast_im]
    simpa using div_pos hy hp0
  rw [coeffLine, ← intervalIntegral.integral_const_mul]
  simp_rw [mul_left_comm lam, hpt]
  rw [intervalIntegral.integral_add (hup.intervalIntegrable 0 1) (hdown.intervalIntegrable 0 1),
    coeffLine_up hc hper hp n hy, coeffLine_down hc hp n hy]

/-- Period one from `SL₂(ℤ)` invariance. -/
theorem per_of_inv {ψ : ℂ → ℂ} (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) :
    ∀ z : ℂ, 0 < z.im → ψ (z + 1) = ψ z := by
  intro z hz
  have h := hinv ModularGroup.T ⟨z, hz⟩
  rw [UpperHalfPlane.modular_T_smul] at h
  simpa [add_comm] using h

/-- **The Hecke relation on the wave's coefficients**: the wave of `exists_hecke_wave` has, at every prime `p`, every
`n` and every `y > 0`, `λ_p a_n(y) = [p ∣ n] a_{n/p}(py) + p a_{np}(y/p)`. -/
theorem wave_coeff_hecke : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ (∃ p ∈ table, ψ (p.1 + p.2 * I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) ∧
    (∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) ∧
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧
    s.re = 1 / 2 ∧ (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    ∀ p : ℕ, p.Prime → ∀ (n : ℤ) (y : ℝ), 0 < y →
      lam p * coeffLine ψ n y =
        (if (p : ℤ) ∣ n then coeffLine ψ (n / p) (p * y) else 0) + (p : ℂ) * coeffLine ψ (n * p) (y / p) := by
  obtain ⟨ψ, s, lam, hsm, -, -, hne, hinv, hodd, hlap, hre, -, hp, -, hreal⟩ := exists_hecke_wave
  refine ⟨ψ, s, lam, hsm, hne, hinv, hodd, hlap, hre, hreal, fun p hpr n y hy => ?_⟩
  have hc : ContinuousOn ψ upper := (hsm 0).continuousOn
  exact coeffLine_hecke hc (per_of_inv hinv) hpr.pos (hp p hpr) n hy

end RH.BilliardBound
