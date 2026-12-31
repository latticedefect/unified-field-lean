import Vendor.Whole.Dec30.WaysJoins.RungSplit
import Vendor.Whole.Nov17.LeechLock
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.ThetaDerivIdentities
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8HarmonicTheta

/-!
# The numbers of the rungs are a modular form, and its square is Ramanujan's

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics", "the split is frobius around the circle".

`N(m) = rungNum m` is the number in the splitting on the rung `m` (`rung_split`).

* **`rung_theta`**: `Σ N(m) e^(πi m τ) = H₂ H₃ H₄ / 4`, with `H₂, H₃, H₄` the fourth powers of Jacobi's three theta functions. **`rung_square`**: the square of it is `16 Δ(τ)`, Ramanujan's form.
* **`rung_tau`**: two by two the rungs are Ramanujan's numbers: `Σ N(i) N(j)` over `i + j = 2n` is `16 τ(n)`, and over an odd number 0.
* `rung_first`: `4, −48, 216, −352` on the rungs `1, 3, 5, 7`, read off `τ = 1, −24, 252, −1472`.
* `moment_deriv`, `D_theta`, **`theta_bracket`**: the theta function and its two derivatives: `2 Θ D²Θ − 6 (DΘ)² = Θ² H₂ H₄ / 16`.

**Used by name.** The derivatives of the theta functions of the sphere packing port (`SPPort.serre_D_two_H₂`, `serre_D_two_H₃`, `serre_D_two_H₄`, `ramanujan_E₂`, `Delta_eq_H₂_H₃_H₄`); `RH.E8Harmonic.hasSum_prod_pi`; `RH.LeechLock.tau`.

**What it teaches.** `N(m)/4 = 1, −12, 54, −88, …` are the coefficients of `η(2z)¹²`, the one newform of weight 6 and level 4 (LMFDB 4.6.a.a). At a prime `p` such a coefficient is a trace of Frobenius, `α + ᾱ` with `α` on the circle of radius `p^(5/2)`. With `r(p) = 8 (p + 1)` the splitting on an odd prime rung is `split3 n · |α + ᾱ| / (p (p + 1))`: Tom's "the split is frobius around the circle", with Frobenius a point of a fixed circle and the splitting its shadow on the real axis. (In `split_circle` it is the other way: there the splitting is the radius.) In this file are the function `H₂ H₃ H₄ / 4`, its square, and the numbers up to 7. That `H₂ H₃ H₄ = 16 η(2z)¹²` with `τ = 2z` and that this is a Hecke eigenform is `rung_eigenform`; that its coefficients at all but finitely many primes are traces of Frobenius is `rung_galois`, on constantterm/gln's theorems.

**Triviality check.** The identity of theta functions is classical: `θ₂⁴θ₃⁴θ₄⁴ = 16 η¹²`, and the harmonic theta series of `ℤ⁴` in the fourth degree is the one cusp form there. `rung_tau` is `rung_square` read coefficient by coefficient. New is only what it is joined to.
**Shown elsewhere.** That `N/4` is a Hecke eigenform (`RungEigen.lean`); the bound `|N(p)| ≤ 8 p^(5/2)` and the Frobenius (`RungFrobenius.lean`).
**Not shown.** The sign of `N(p)` in the motion.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Filter Topology SPPort
open scoped Manifold MatrixGroups
open _root_.UpperHalfPlane hiding I
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The sums `Σ nᵏ e^{πi n² τ}` -/

/-- `Σ nᵏ e^{πi n² τ}` over the whole numbers. -/
def moment (k : ℕ) (t : ℂ) : ℂ := ∑' n : ℤ, (n : ℂ) ^ k * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * t)

theorem term_norm (k : ℕ) (n : ℤ) (t : ℂ) : ‖(n : ℂ) ^ k * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * t)‖ = |(n : ℝ)| ^ k * Real.exp (-Real.pi * (t.im * (n : ℝ) ^ 2)) := by
  rw [norm_mul, norm_pow, Complex.norm_exp, Complex.norm_intCast]; congr 2
  have : (Real.pi * Complex.I * (n : ℂ) ^ 2 * t : ℂ) = ((Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) * (Complex.I * t) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]; ring

theorem bound_summable (k : ℕ) {d : ℝ} (hd : 0 < d) : Summable fun n : ℤ => |(n : ℝ)| ^ k * Real.exp (-Real.pi * (d * (n : ℝ) ^ 2)) := by
  have := summable_pow_mul_jacobiTheta₂_term_bound 0 hd k
  refine this.congr fun n => ?_
  push_cast; simp

theorem moment_summable (k : ℕ) {t : ℂ} (ht : 0 < t.im) : Summable fun n : ℤ => ‖(n : ℂ) ^ k * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * t)‖ :=
  (bound_summable k ht).congr fun n => (term_norm k n t).symm

theorem moment_deriv (k : ℕ) {t : ℂ} (ht : 0 < t.im) : HasDerivAt (moment k) (Real.pi * Complex.I * moment (k + 2) t) t := by
  set d := t.im / 2 with hd
  have d0 : 0 < d := by positivity
  have op : IsOpen {z : ℂ | d < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have pc : IsPreconnected {z : ℂ | d < z.im} := (convex_halfSpace_im_gt d).isPreconnected
  have mt : t ∈ {z : ℂ | d < z.im} := by show d < t.im; linarith
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℤ) (z : ℂ) => (n : ℂ) ^ k * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z))
    (g' := fun (n : ℤ) (z : ℂ) => (n : ℂ) ^ k * (Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z) * (Real.pi * Complex.I * (n : ℂ) ^ 2)))
    ((bound_summable (k + 2) d0).mul_left Real.pi) op pc (fun n y _ => ?_) (fun n y hy => ?_) mt (moment_summable k ht).of_norm mt
  · refine h.congr_deriv ?_
    rw [moment, ← tsum_mul_left]; exact tsum_congr fun n => by ring
  · have := ((hasDerivAt_id y).const_mul (Real.pi * Complex.I * (n : ℂ) ^ 2)).cexp.const_mul ((n : ℂ) ^ k)
    simpa using this
  · have hy : d < y.im := hy
    have e : (n : ℂ) ^ k * (Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * y) * (Real.pi * Complex.I * (n : ℂ) ^ 2)) = (Real.pi * Complex.I) * ((n : ℂ) ^ (k + 2) * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * y)) := by ring
    have p : ‖(Real.pi * Complex.I : ℂ)‖ = Real.pi := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [e, norm_mul, p, term_norm]
    have : Real.exp (-Real.pi * (y.im * (n : ℝ) ^ 2)) ≤ Real.exp (-Real.pi * (d * (n : ℝ) ^ 2)) := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, sq_nonneg (n : ℝ), mul_nonneg Real.pi_pos.le (mul_nonneg (sub_pos.2 hy).le (sq_nonneg (n : ℝ)))])
    have := Real.pi_pos
    gcongr

/-! ## 2. The theta function and its two derivatives -/

theorem theta_moment (z : ℍ) : Θ₃ z = moment 0 z := by
  show ∑' n : ℤ, Θ₃_term n z = _
  rw [moment]; exact tsum_congr fun n => by rw [Θ₃_term, pow_zero, one_mul]

theorem D_of {F : ℍ → ℂ} {f : ℂ → ℂ} {f' : ℂ} {z : ℍ} (h : ∀ w : ℍ, F w = f w) (hf : HasDerivAt f f' z) : D F z = (2 * Real.pi * Complex.I)⁻¹ * f' := by
  have e : F ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] f := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    show F (ofComplex w) = f w
    rw [ofComplex_apply_of_im_pos hw, h]
  rw [D, e.deriv_eq, hf.deriv]

theorem D_moment (k : ℕ) (z : ℍ) : D (fun w : ℍ => moment k w) z = moment (k + 2) z / 2 := by
  rw [D_of (fun _ => rfl) (moment_deriv k z.im_pos)]
  have := Real.pi_ne_zero
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast this
  field_simp

theorem theta_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Θ₃ := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have hw : 0 < w.im := hw
  have e : Θ₃ ∘ ofComplex =ᶠ[𝓝 w] moment 0 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with v hv
    show Θ₃ (ofComplex v) = _
    rw [ofComplex_apply_of_im_pos hv, theta_moment]
  exact ((moment_deriv 0 hw).differentiableAt.congr_of_eventuallyEq e).differentiableWithinAt

theorem theta_ne (z : ℍ) : Θ₃ z ≠ 0 := fun h => by
  have d := Delta_eq_H₂_H₃_H₄ z
  have : H₃ z = 0 := by show Θ₃ z ^ 4 = 0; rw [h]; ring
  rw [this, mul_zero, zero_mul] at d
  exact Δ_ne_zero z (by simpa [Delta_apply] using d)

/-- `24 D Θ₃ = Θ₃ (E₂ + H₂ − H₄)`. -/
theorem D_theta : D Θ₃ = fun z => Θ₃ z * (E₂ z + H₂ z - H₄ z) / 24 := by
  funext z
  have h4 : H₃ = Θ₃ * Θ₃ * (Θ₃ * Θ₃) := by funext w; show Θ₃ w ^ 4 = Θ₃ w * Θ₃ w * (Θ₃ w * Θ₃ w); ring
  have t := theta_diff
  have a : D H₃ z = 4 * Θ₃ z ^ 3 * D Θ₃ z := by
    rw [h4, D_mul _ _ (t.mul t) (t.mul t), D_mul _ _ t t]; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have s := congrFun serre_D_two_H₃ z
  simp only [serre_D, Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul] at s
  have j := congrFun jacobi_identity z
  simp only [Pi.add_apply] at j
  have hz : H₃ z = Θ₃ z ^ 4 := rfl
  have n := theta_ne z
  have k : 4 * Θ₃ z ^ 3 * (D Θ₃ z - Θ₃ z * (E₂ z + H₂ z - H₄ z) / 24) = 0 := by
    rw [← j] at hz
    rw [a, ← j] at s
    linear_combination s + (E₂ z + H₂ z - H₄ z) / 6 * hz
  exact sub_eq_zero.1 ((mul_eq_zero.1 k).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 n)))

theorem D_E₂ (z : ℍ) : D E₂ z = (E₂ z ^ 2 - (H₂ z ^ 2 + H₂ z * H₄ z + H₄ z ^ 2)) / 12 := by
  have h := congrFun ramanujan_E₂ z
  have e := congrFun SpherePacking.ModularForms.E₄_eq_thetaE4 z
  simp only [SpherePacking.ModularForms.thetaE4, Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at e
  rw [← e, h]
  show (12 : ℂ)⁻¹ * (E₂ z * E₂ z - E₄ z) = _
  ring

theorem D_H₂ (z : ℍ) : D H₂ z = (E₂ z * H₂ z + H₂ z ^ 2 + 2 * H₂ z * H₄ z) / 6 := by
  have s := congrFun serre_D_two_H₂ z
  simp only [serre_D, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul] at s
  linear_combination s

theorem D_H₄ (z : ℍ) : D H₄ z = (E₂ z * H₄ z - 2 * H₂ z * H₄ z - H₄ z ^ 2) / 6 := by
  have s := congrFun serre_D_two_H₄ z
  simp only [serre_D, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul] at s
  linear_combination s

/-- **The second bracket of the theta function**: `2 Θ₃ D²Θ₃ − 6 (DΘ₃)² = Θ₃² H₂ H₄ / 16`. -/
theorem theta_bracket (z : ℍ) : 2 * Θ₃ z * D (D Θ₃) z - 6 * D Θ₃ z ^ 2 = Θ₃ z ^ 2 * H₂ z * H₄ z / 16 := by
  have f : D Θ₃ = (1 / 24 : ℂ) • (Θ₃ * (E₂ + H₂ - H₄)) := by
    rw [D_theta]; funext w; simp only [Pi.smul_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have t := theta_diff
  have m := (E₂_holo'.add mdifferentiable_H₂).sub mdifferentiable_H₄
  have d : D (D Θ₃) z = 1 / 24 * (D Θ₃ z * (E₂ z + H₂ z - H₄ z) + Θ₃ z * (D E₂ z + D H₂ z - D H₄ z)) := by
    conv_lhs => rw [f]
    rw [D_smul, D_mul _ _ t m, D_sub _ _ (E₂_holo'.add mdifferentiable_H₂) mdifferentiable_H₄, D_add _ _ E₂_holo' mdifferentiable_H₂]
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  have e : D Θ₃ z = Θ₃ z * (E₂ z + H₂ z - H₄ z) / 24 := congrFun D_theta z
  rw [d, D_E₂, D_H₂, D_H₄, e]; ring

/-! ## 3. The numbers of the rungs -/

/-- The four sums of a site: one for each axis. -/
theorem lattice_sum (k : Fin 4 → ℕ) (z : ℍ) : HasSum (fun x : Fin 4 → ℤ => (∏ i, (x i : ℂ) ^ k i) * Complex.exp (Real.pi * Complex.I * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 : ℤ) : ℂ) * z)) (∏ i, moment (k i) z) := by
  have h := (RH.E8Harmonic.hasSum_prod_pi (fun (i : Fin 4) (n : ℤ) => (n : ℂ) ^ k i * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z)) fun i => moment_summable (k i) z.im_pos).2
  refine h.congr_fun fun x => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]; congr 2
  rw [Fin.sum_univ_four]; push_cast; ring

/-- **The numbers of the rungs as a function**: `Σ N(m) e^{πi m τ} = H₂ H₃ H₄ / 4`, the product of the fourth powers of Jacobi's three theta functions. -/
theorem rung_theta (z : ℍ) : HasSum (fun m : ℕ => (rungNum m : ℂ) * Complex.exp (Real.pi * Complex.I * m * z)) (H₂ z * H₃ z * H₄ z / 4) := by
  have a := lattice_sum ![4, 0, 0, 0] z; have b := lattice_sum ![2, 2, 0, 0] z; have c := lattice_sum ![0, 4, 0, 0] z
  have s := (a.sub (b.mul_left 6)).add c
  have m0 : moment 0 z = Θ₃ z := (theta_moment z).symm
  have m2 : moment 2 z = 2 * D Θ₃ z := by
    have h := D_moment 0 z
    rw [show (fun w : ℍ => moment 0 w) = Θ₃ from funext fun w => (theta_moment w).symm] at h
    rw [h]; ring
  have m4 : moment 4 z = 4 * D (D Θ₃) z := by
    have h := D_moment 2 z
    have g : D Θ₃ = (1 / 2 : ℂ) • fun w : ℍ => moment 2 w := by
      funext w; have k := D_moment 0 w
      rw [show (fun w : ℍ => moment 0 w) = Θ₃ from funext fun w => (theta_moment w).symm] at k
      rw [k]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [g, D_smul, Pi.smul_apply, h, smul_eq_mul]; ring
  have v : ∏ i, moment ((![4, 0, 0, 0] : Fin 4 → ℕ) i) z - 6 * ∏ i, moment ((![2, 2, 0, 0] : Fin 4 → ℕ) i) z + ∏ i, moment ((![0, 4, 0, 0] : Fin 4 → ℕ) i) z = H₂ z * H₃ z * H₄ z / 4 := by
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [m0, m2, m4, show H₃ z = Θ₃ z ^ 4 from rfl]
    linear_combination 4 * Θ₃ z ^ 2 * theta_bracket z
  rw [v] at s
  let g : V4 → ℕ := fun x => (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2).toNat
  have gc : ∀ x, ((g x : ℕ) : ℤ) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := fun x => Int.toNat_of_nonneg (by positivity)
  have t := s.tsum_fiberwise g
  refine t.congr_fun fun m => ?_
  have e : g ⁻¹' {m} = ((four m : Finset V4) : Set V4) := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, mem_four, ← gc]; exact Nat.cast_inj.symm
  let F : V4 → ℂ := fun x => (∏ i, (x i : ℂ) ^ (![4, 0, 0, 0] : Fin 4 → ℕ) i) * Complex.exp (Real.pi * Complex.I * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 : ℤ) : ℂ) * z) -
    6 * ((∏ i, (x i : ℂ) ^ (![2, 2, 0, 0] : Fin 4 → ℕ) i) * Complex.exp (Real.pi * Complex.I * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 : ℤ) : ℂ) * z)) + (∏ i, (x i : ℂ) ^ (![0, 4, 0, 0] : Fin 4 → ℕ) i) * Complex.exp (Real.pi * Complex.I * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 : ℤ) : ℂ) * z)
  have q : ∑' b : ((four m : Finset V4) : Set V4), F b = ∑ x ∈ four m, F x := Finset.tsum_subtype' (four m) F
  rw [e]; refine Eq.trans ?_ q.symm
  rw [rungNum]; push_cast; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have n := mem_four.1 hx
  simp only [F]; rw [n]; simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

/-- **The square of the rungs is Ramanujan's form.** `(Σ N(m) e^{πi m τ})² = 16 Δ(τ)`. -/
theorem rung_square (z : ℍ) : (∑' m : ℕ, (rungNum m : ℂ) * Complex.exp (Real.pi * Complex.I * m * z)) ^ 2 = 16 * ModularForm.discriminant z := by
  have p : SPPort.Δ z = ModularForm.discriminant z := RH.LadderRing.portDelta_eq_vendored z
  have := Delta_eq_H₂_H₃_H₄ z
  rw [(rung_theta z).tsum_eq, ← p, show SPPort.Δ z = Delta z from (Delta_apply z).symm, this]; ring

/-- `e^{πi τ}`, the variable of the rungs: its square is that of `Δ`. -/
theorem q_two (z : ℍ) (m : ℕ) : Function.Periodic.qParam 2 z ^ m = Complex.exp (Real.pi * Complex.I * m * z) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- **The rungs, two by two, are Ramanujan's numbers**: `Σ_{i + j = N} N(i) N(j)` is `16 τ(N/2)` for even `N` and 0 for odd `N`. -/
theorem rung_tau (N : ℕ) : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, (rungNum p.1 : ℂ) * rungNum p.2 = if 2 ∣ N then 16 * RH.LeechLock.tau (N / 2) else 0 := by
  have one : (1 : ℝ) ∈ (𝒮ℒ).strictPeriods := by simp
  have two : (2 : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    have := AddSubgroup.nsmul_mem _ one 2; simpa using this
  have an := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant (h := 2) (by norm_num) two
  -- the square of the sum over the rungs
  have c1 : ∀ z : ℍ, HasSum (fun M : ℕ => ((∑ p ∈ Finset.HasAntidiagonal.antidiagonal M, (rungNum p.1 : ℂ) * rungNum p.2) / 16) • Function.Periodic.qParam 2 z ^ M) (CuspForm.discriminant z) := fun z => by
    have s := (rung_theta z).summable.norm
    have t := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s s
    have u := (summable_norm_sum_mul_antidiagonal_of_summable_norm s s).of_norm.hasSum
    rw [← t, ← sq, rung_square] at u
    have w := u.div_const 16
    rw [mul_div_cancel_left₀ _ (by norm_num : (16 : ℂ) ≠ 0)] at w
    refine w.congr_fun fun M => ?_
    rw [smul_eq_mul, div_mul_eq_mul_div, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have e := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [← q_two, ← q_two, ← e, pow_add]; ring
  -- the expansion of the discriminant, in the square of the same variable
  have c2 : ∀ z : ℍ, HasSum (fun M : ℕ => (if 2 ∣ M then RH.LeechLock.tau (M / 2) else 0) • Function.Periodic.qParam 2 z ^ M) (CuspForm.discriminant z) := fun z => by
    have : Fact (IsCusp OnePoint.infty 𝒮ℒ) := ⟨(𝒮ℒ).isCusp_of_mem_strictPeriods one_pos one⟩
    have h := ModularForm.hasSum_qExpansion (Γ := 𝒮ℒ) CuspForm.discriminant one_pos one z
    have inj : Function.Injective fun n : ℕ => 2 * n := fun a b h => by simpa using h
    refine (inj.hasSum_iff fun M hM => ?_).1 (h.congr_fun fun n => ?_)
    · rw [if_neg fun d => hM ?_, zero_smul]
      obtain ⟨n, rfl⟩ := d; exact ⟨n, rfl⟩
    · show (if 2 ∣ 2 * n then RH.LeechLock.tau (2 * n / 2) else 0) • Function.Periodic.qParam 2 z ^ (2 * n) = _
      rw [if_pos (dvd_mul_right 2 n), Nat.mul_div_cancel_left n two_pos, pow_mul]
      have : Function.Periodic.qParam 2 z ^ 2 = Function.Periodic.qParam 1 z := by
        rw [q_two, Function.Periodic.qParam]; congr 1; push_cast; ring
      rw [this]; rfl
  have a := qExpansion_coeff_unique (f := CuspForm.discriminant) (by norm_num : (0 : ℝ) < 2) an c1 N
  have b := qExpansion_coeff_unique (f := CuspForm.discriminant) (by norm_num : (0 : ℝ) < 2) an c2 N
  have c := a.trans b.symm
  split_ifs at c ⊢ <;> linear_combination 16 * c

theorem rung_one : rungNum 1 = 4 := by decide +kernel

/-- **The first rungs, read off Ramanujan's numbers** `1, −24, 252, −1472`: `4, −48, 216, −352` at `1, 3, 5, 7`, four times `1, −12, 54, −88`, and 0 at `2, 4, 6`. -/
theorem rung_first : rungNum 1 = 4 ∧ rungNum 2 = 0 ∧ rungNum 3 = -48 ∧ rungNum 4 = 0 ∧ rungNum 5 = 216 ∧ rungNum 6 = 0 ∧ rungNum 7 = -352 := by
  have t1 := rung_one
  have t0 : rungNum 0 = 0 := by decide +kernel
  have h : ∀ N, ∑ k ∈ Finset.range (N + 1), (rungNum k : ℂ) * rungNum (N - k) = if 2 ∣ N then 16 * RH.LeechLock.tau (N / 2) else 0 := fun N => by
    rw [← rung_tau, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have u2 : RH.LeechLock.tau 2 = -24 := by rw [RH.LeechLock.tau_eq_tauc (by norm_num), show RH.LadderRing.tauc 2 = -24 by decide +kernel]; norm_num
  have u3 : RH.LeechLock.tau 3 = 252 := by rw [RH.LeechLock.tau_eq_tauc (by norm_num), show RH.LadderRing.tauc 3 = 252 by decide +kernel]; norm_num
  have u4 : RH.LeechLock.tau 4 = -1472 := by rw [RH.LeechLock.tau_eq_tauc (by norm_num), show RH.LadderRing.tauc 4 = -1472 by decide +kernel]; norm_num
  have a3 := h 3; have a4 := h 4; have a5 := h 5; have a6 := h 6; have a7 := h 7; have a8 := h 8
  norm_num [Finset.sum_range_succ, t0, t1, u2, u3, u4] at a3 a4 a5 a6 a7 a8
  have c2 : (rungNum 2 : ℂ) = 0 := by linear_combination a3 / 8
  rw [c2] at a4 a5 a6 a7 a8
  have c3 : (rungNum 3 : ℂ) = -48 := by linear_combination a4 / 8
  rw [c3] at a5 a6 a7 a8
  have c4 : (rungNum 4 : ℂ) = 0 := by linear_combination a5 / 8
  rw [c4] at a6 a7 a8
  have c5 : (rungNum 5 : ℂ) = 216 := by linear_combination a6 / 8
  rw [c5] at a7 a8
  have c6 : (rungNum 6 : ℂ) = 0 := by linear_combination a7 / 8
  have c7 : (rungNum 7 : ℂ) = -352 := by linear_combination a8 / 8
  exact ⟨t1, by exact_mod_cast c2, by exact_mod_cast c3, by exact_mod_cast c4, by exact_mod_cast c5, by exact_mod_cast c6, by exact_mod_cast c7⟩

end RH.WaysJoins
