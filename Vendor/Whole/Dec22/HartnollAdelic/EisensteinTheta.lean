import Vendor.Nov01.Scattering
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The continuation of the Eisenstein series `E(z, s)`, by Riemann's theta method

For `z` in the upper half plane let `Q_z(m, n) = |mz + n|²/Im z`, a positive definite form of determinant `1`, and
`Θ_z(t) = ∑_{(m,n) ∈ ℤ²} e^{−π t Q_z(m,n)}`.

* `latQ_eq`, `latQ_lower`: `Q_z(m, n) = (mx + n)²/y + m²y ≥ c_z (m² + n²)` with `c_z > 0`.
* `poisson_shift`: `∑_n e^{−πa(n + c)²} = a^{−½} ∑_k e^{−πk²/a + 2πick}` (Poisson summation, Mathlib's
  `Complex.tsum_exp_neg_quadratic`).
* `latTheta_inv`: **`Θ_z(1/t) = t Θ_z(t)`**: Poisson in `n` turns `Θ_z(t)` into `√(y/t) ∑_{m,k} e^{−π(tm²y + k²y/t) + 2πixmk}`,
  which is symmetric under `t ↦ 1/t` with `m ↔ k`.
* `norm_latTheta_sub_one_le`, `latTheta_sub_one_isBigO`: `Θ_z(t) − 1` decays like `e^{−πc_z t}`.
* `latPair z`: the weak functional-equation pair `(Θ_z, Θ_z)` of weight `1`, root number `1`, constant terms `1`
  (Mathlib's `WeakFEPair`).
* `mellin_latTheta`: for `Re s > 1`, `∫₀^∞ (Θ_z(t) − 1) t^{s−1} dt = 2 Λ(2s) E(z, s)`, `Λ` the completed Riemann zeta and
  `E = RH.Paths.Scattering.eisensteinE` (Mathlib's `hasSum_mellin`, `eisensteinStar_eq_zeta_mul`).
* `eisStar z s = Λ(z-pair, s)/2`, the completed Eisenstein series `E*(z, s) = Λ(2s) E(z, s)` continued:
  `eisStar_eq` (it is `Λ(2s) E(z, s)` for `Re s > 1`), `differentiableAt_eisStar` (holomorphic off `s = 0, 1`),
  `eisStar_one_sub` (**`E*(z, 1 − s) = E*(z, s)`**), `eisStar_residue_one`, `eisStar_residue_zero` (simple poles with
  residues `½` and `−½`), and `eisensteinE_residue` (**`(s − 1) E(z, s) → 3/π`** as `s → 1` from `Re s > 1`).

On the proof path: the Rankin–Selberg integral of a Hecke wave against `E(z, s)` (`RH.BilliardBound.HeckeWave.rankin_symSq`)
is `ζ(s) L(Sym², s)/ζ(2s)` on `σ > 1`; the continuation and functional equation of `E(z, s)` and its pole at `s = 1`, with the
residue `3/π` at every point, are what carry it past `σ = 1`.
-/

set_option autoImplicit false

namespace RH.Paths.Scattering

open Complex Real Filter Topology Asymptotics MeasureTheory Set UpperHalfPlane

/-! ## 1. The quadratic form -/

/-- `Q_z(m, n) = |mz + n|²/Im z`. -/
noncomputable def latQ (z : ℍ) (p : ℤ × ℤ) : ℝ := Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im

theorem latQ_eq (z : ℍ) (p : ℤ × ℤ) :
    latQ z p = ((p.1 : ℝ) * z.re + p.2) ^ 2 / z.im + (p.1 : ℝ) ^ 2 * z.im := by
  have hy : z.im ≠ 0 := z.im_pos.ne'
  unfold latQ
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, Complex.add_im, Complex.mul_im]
  field_simp
  ring

theorem latQ_nonneg (z : ℍ) (p : ℤ × ℤ) : 0 ≤ latQ z p :=
  div_nonneg (Complex.normSq_nonneg _) z.im_pos.le

/-- The constant of the lower bound, `c_z = 1/((2 + (1 + 2x²)/y²) y)`. -/
noncomputable def latC (z : ℍ) : ℝ := 1 / ((2 + (1 + 2 * z.re ^ 2) / z.im ^ 2) * z.im)

theorem latC_pos (z : ℍ) : 0 < latC z := by
  have hy := z.im_pos
  unfold latC
  positivity

/-- `Q_z(m, n) ≥ c_z (m² + n²)`. -/
theorem latQ_lower (z : ℍ) (p : ℤ × ℤ) : latC z * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ latQ z p := by
  have hy := z.im_pos
  rw [latQ_eq]
  set x := z.re
  set y := z.im
  set m : ℝ := (p.1 : ℝ)
  set n : ℝ := (p.2 : ℝ)
  set K := 2 + (1 + 2 * x ^ 2) / y ^ 2 with hKdef
  have hK : 0 < K := by positivity
  have h1 : n ^ 2 ≤ 2 * (m * x + n) ^ 2 + 2 * m ^ 2 * x ^ 2 := by nlinarith [sq_nonneg (m * x + n + m * x)]
  have h2 : (1 + 2 * x ^ 2) / y ^ 2 * (m ^ 2 * y ^ 2) = (1 + 2 * x ^ 2) * m ^ 2 := by field_simp
  have h3 : 0 ≤ (1 + 2 * x ^ 2) / y ^ 2 * (m * x + n) ^ 2 := by positivity
  have key : m ^ 2 + n ^ 2 ≤ K * ((m * x + n) ^ 2 + m ^ 2 * y ^ 2) := by
    rw [hKdef]
    nlinarith [sq_nonneg (m * x + n), sq_nonneg (m * y)]
  have hrhs : (m * x + n) ^ 2 / y + m ^ 2 * y = ((m * x + n) ^ 2 + m ^ 2 * y ^ 2) / y := by
    field_simp
  unfold latC
  rw [hrhs, ← hKdef, show 1 / (K * y) * (m ^ 2 + n ^ 2) = (m ^ 2 + n ^ 2) / K / y by field_simp,
    div_le_div_iff_of_pos_right hy, div_le_iff₀ hK]
  linarith

/-- For `(m, n) ≠ 0`, `Q_z(m, n) ≥ c_z`. -/
theorem latQ_ge_of_ne (z : ℍ) {p : ℤ × ℤ} (hp : p ≠ 0) : latC z ≤ latQ z p := by
  have hone : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hp (Prod.ext h.1 h.2)
    rcases this with h | h
    · have := Int.one_le_abs h
      have h' : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast this
      nlinarith [sq_abs (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
    · have := Int.one_le_abs h
      have h' : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast this
      nlinarith [sq_abs (p.2 : ℝ), sq_nonneg (p.1 : ℝ)]
  have := latQ_lower z p
  nlinarith [latC_pos z]

/-! ## 2. The theta function and its modularity -/

/-- `∑_n e^{−πan²}` converges for `a > 0`. -/
theorem summable_gauss {a : ℝ} (ha : 0 < a) : Summable fun n : ℤ => rexp (-π * a * (n : ℝ) ^ 2) := by
  have h := (summable_jacobiTheta₂_term_iff 0 ((a : ℂ) * Complex.I)).2 (by simpa using ha)
  refine h.norm.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp
  ring

theorem summable_latTerm (z : ℍ) {t : ℝ} (ht : 0 < t) : Summable fun p : ℤ × ℤ => rexp (-π * t * latQ z p) := by
  have hc := latC_pos z
  have hg := summable_gauss (mul_pos ht hc)
  refine Summable.of_nonneg_of_le (fun p => (Real.exp_pos _).le) (fun p => ?_)
    (hg.mul_of_nonneg hg (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h := mul_le_mul_of_nonneg_left (latQ_lower z p) (le_of_lt (mul_pos Real.pi_pos ht))
  nlinarith

/-- The lattice theta of `z`: `Θ_z(t) = ∑_{(m,n)} e^{−π t |mz + n|²/y}`. -/
noncomputable def latTheta (z : ℍ) (t : ℝ) : ℂ := ∑' p : ℤ × ℤ, ((rexp (-π * t * latQ z p) : ℝ) : ℂ)

/-- **Poisson summation with a shift**: `∑_n e^{−πa(n + c)²} = a^{−½} ∑_k e^{−πk²/a + 2πick}` for `a > 0`. -/
theorem poisson_shift {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∑' n : ℤ, ((rexp (-π * a * ((n : ℝ) + c) ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt a)⁻¹ : ℝ) * ∑' k : ℤ, cexp (-π / a * (k : ℂ) ^ 2 + 2 * π * Complex.I * c * k) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hP := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha) (-(a * c : ℝ))
  set E : ℂ := cexp (-(π * a * c ^ 2 : ℝ)) with hE
  have hL : ∀ n : ℤ, ((rexp (-π * a * ((n : ℝ) + c) ^ 2) : ℝ) : ℂ) =
      cexp (-π * a * (n : ℂ) ^ 2 + 2 * π * (-((a * c : ℝ) : ℂ)) * n) * E := by
    intro n
    rw [hE, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hR : ∀ k : ℤ, cexp (-π / a * ((k : ℂ) + Complex.I * (-((a * c : ℝ) : ℂ))) ^ 2) * E =
      cexp (-π / a * (k : ℂ) ^ 2 + 2 * π * Complex.I * c * k) := by
    intro k
    rw [hE, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination (-((a : ℂ) ^ 2 * (c : ℂ) ^ 2)) * Complex.I_sq
  have hsq : ((Real.sqrt a)⁻¹ : ℝ) = (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_inv, Complex.ofReal_cpow ha.le]
    push_cast
    exact (one_div _).symm
  simp_rw [hL]
  rw [tsum_mul_right, hP, hsq, mul_assoc, ← tsum_mul_right]
  congr 1
  exact tsum_congr hR

/-- The exponent after Poisson in `n`: `−πt y m² − π(y/t) k² + 2πi x m k`. -/
noncomputable def latExp (z : ℍ) (t : ℝ) (m k : ℤ) : ℂ :=
  ((-(π * t * z.im) * (m : ℝ) ^ 2 - π * (z.im / t) * (k : ℝ) ^ 2 : ℝ) : ℂ) +
    2 * π * Complex.I * ((z.re * m * k : ℝ) : ℂ)

theorem norm_cexp_latExp (z : ℍ) (t : ℝ) (m k : ℤ) :
    ‖cexp (latExp z t m k)‖ = rexp (-π * (t * z.im) * (m : ℝ) ^ 2) * rexp (-π * (z.im / t) * (k : ℝ) ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  unfold latExp
  rw [Complex.add_re, Complex.ofReal_re]
  have h0 : (2 * (π : ℂ) * Complex.I * ((z.re * m * k : ℝ) : ℂ)).re = 0 := by
    rw [Complex.mul_re]
    simp
  rw [h0]
  ring

theorem summable_latExp (z : ℍ) {t : ℝ} (ht : 0 < t) : Summable fun p : ℤ × ℤ => cexp (latExp z t p.1 p.2) := by
  have hy := z.im_pos
  refine Summable.of_norm ?_
  simp_rw [norm_cexp_latExp]
  exact (summable_gauss (mul_pos ht hy)).mul_of_nonneg (summable_gauss (div_pos hy ht))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

theorem latQ_mk (z : ℍ) (m n : ℤ) :
    latQ z (m, n) = ((m : ℝ) * z.re + n) ^ 2 / z.im + (m : ℝ) ^ 2 * z.im := latQ_eq z (m, n)

/-- **Poisson in `n`**: `Θ_z(t) = √(t/y)⁻¹ ∑_m ∑_k e^{−πt y m² − π(y/t)k² + 2πixmk}`. -/
theorem latTheta_eq (z : ℍ) {t : ℝ} (ht : 0 < t) :
    latTheta z t = ((Real.sqrt (t / z.im))⁻¹ : ℝ) * ∑' m : ℤ, ∑' k : ℤ, cexp (latExp z t m k) := by
  have hy := z.im_pos
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hyc : ((z.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have hS : Summable fun p : ℤ × ℤ => ((rexp (-π * t * latQ z p) : ℝ) : ℂ) :=
    Complex.summable_ofReal.2 (summable_latTerm z ht)
  unfold latTheta
  rw [hS.tsum_prod' fun m => hS.prod_factor m, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hrow : ∀ n : ℤ, ((rexp (-π * t * latQ z (m, n)) : ℝ) : ℂ) =
      ((rexp (-(π * t * z.im) * (m : ℝ) ^ 2) : ℝ) : ℂ) *
        ((rexp (-π * (t / z.im) * ((n : ℝ) + (m : ℝ) * z.re) ^ 2) : ℝ) : ℂ) := by
    intro n
    rw [← Complex.ofReal_mul, ← Real.exp_add, latQ_mk]
    congr 2
    field_simp
    ring
  simp_rw [hrow]
  rw [tsum_mul_left, poisson_shift (div_pos ht hy) ((m : ℝ) * z.re), mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k => ?_
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold latExp
  push_cast
  field_simp
  ring

/-- **The theta of `z` is modular**: `Θ_z(1/t) = t Θ_z(t)` for `t > 0`. -/
theorem latTheta_inv (z : ℍ) {t : ℝ} (ht : 0 < t) : latTheta z (1 / t) = (t : ℂ) * latTheta z t := by
  have hy := z.im_pos
  have ht' : 0 < 1 / t := one_div_pos.2 ht
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  rw [latTheta_eq z ht', latTheta_eq z ht]
  have hswap : ∀ m k : ℤ, latExp z (1 / t) m k = latExp z t k m := by
    intro m k
    unfold latExp
    push_cast
    field_simp
    ring
  simp_rw [hswap]
  have hs := summable_latExp z ht
  rw [Summable.tsum_comm' (f := fun b c => cexp (latExp z t b c)) hs (fun b => hs.prod_factor b)
    (fun c => hs.prod_symm.prod_factor c), ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  rw [← sq_eq_sq₀ (by positivity) (mul_nonneg ht.le (by positivity)), inv_pow,
    Real.sq_sqrt (div_nonneg (div_nonneg zero_le_one ht.le) hy.le), mul_pow, inv_pow,
    Real.sq_sqrt (div_nonneg ht.le hy.le)]
  field_simp

/-! ## 3. Continuity and decay -/

theorem continuousOn_latTheta (z : ℍ) : ContinuousOn (latTheta z) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀0 : (0 : ℝ) < t₀ := ht₀
  have hh : (0 : ℝ) < t₀ / 2 := by linarith
  have hcont : ContinuousOn (latTheta z) (Ioi (t₀ / 2)) := by
    unfold latTheta
    refine continuousOn_tsum (u := fun p => rexp (-π * (t₀ / 2) * latQ z p)) (fun p => ?_)
      (summable_latTerm z hh) (fun p t ht => ?_)
    · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).continuousOn
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.2
      have hq := latQ_nonneg z p
      have htt : t₀ / 2 < t := ht
      have := mul_le_mul_of_nonneg_right htt.le hq
      nlinarith [Real.pi_pos]
  exact (hcont.continuousAt (Ioi_mem_nhds (by linarith : t₀ / 2 < t₀))).continuousWithinAt

/-- `|Θ_z(t) − 1| ≤ e^{πc_z} (∑ e^{−πQ_z}) e^{−πc_z t}` for `t ≥ 1`. -/
theorem norm_latTheta_sub_one_le (z : ℍ) {t : ℝ} (ht : 1 ≤ t) :
    ‖latTheta z t - 1‖ ≤ rexp (π * latC z) * (∑' p : ℤ × ℤ, rexp (-π * 1 * latQ z p)) * rexp (-(π * latC z) * t) := by
  classical
  have ht0 : 0 < t := by linarith
  set f : ℤ × ℤ → ℂ := fun p => ((rexp (-π * t * latQ z p) : ℝ) : ℂ) with hf
  have hS : HasSum f (latTheta z t) := (Complex.summable_ofReal.2 (summable_latTerm z ht0)).hasSum
  have h0 : f 0 = 1 := by simp [hf, latQ]
  have hU := hS.update 0 0
  rw [h0, zero_sub, neg_add_eq_sub] at hU
  set g : ℤ × ℤ → ℝ := fun p => rexp (-(π * latC z) * (t - 1)) * rexp (-π * 1 * latQ z p) with hg
  have hgs : Summable g := (summable_latTerm z one_pos).mul_left _
  have hb : ∀ p, ‖Function.update f 0 0 p‖ ≤ g p := by
    intro p
    by_cases hp : p = 0
    · subst hp; simp only [Function.update_self, norm_zero, hg]; positivity
    · rw [Function.update_of_ne hp, hf, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hg]
      beta_reduce
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hc := latQ_ge_of_ne z hp
      have h1 : 0 ≤ t - 1 := by linarith
      have := mul_le_mul_of_nonneg_left hc h1
      nlinarith [Real.pi_pos]
  have hnorm : Summable fun p => ‖Function.update f 0 0 p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hgs
  calc ‖latTheta z t - 1‖ = ‖∑' p, Function.update f 0 0 p‖ := by rw [hU.tsum_eq]
    _ ≤ ∑' p, ‖Function.update f 0 0 p‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' p, g p := hnorm.tsum_le_tsum hb hgs
    _ = rexp (-(π * latC z) * (t - 1)) * ∑' p : ℤ × ℤ, rexp (-π * 1 * latQ z p) := by rw [hg, tsum_mul_left]
    _ = _ := by
      rw [show -(π * latC z) * (t - 1) = π * latC z + -(π * latC z) * t by ring, Real.exp_add]
      ring

theorem latTheta_sub_one_isBigO (z : ℍ) (r : ℝ) : (fun t => latTheta z t - 1) =O[atTop] (· ^ r) := by
  have hc := mul_pos Real.pi_pos (latC_pos z)
  have h1 : (fun t => latTheta z t - 1) =O[atTop] (fun t => rexp (-(π * latC z) * t)) := by
    refine IsBigO.of_bound (rexp (π * latC z) * ∑' p : ℤ × ℤ, rexp (-π * 1 * latQ z p)) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact norm_latTheta_sub_one_le z ht
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO

/-! ## 4. The functional-equation pair -/

/-- `(Θ_z, Θ_z)` is a weak functional-equation pair of weight `1`, root number `1`, constant terms `1`. -/
noncomputable def latPair (z : ℍ) : WeakFEPair ℂ where
  f := latTheta z
  g := latTheta z
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (continuousOn_latTheta z).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_latTheta z).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun x hx => by rw [latTheta_inv z hx]; simp
  hf_top := latTheta_sub_one_isBigO z
  hg_top := latTheta_sub_one_isBigO z

theorem latPair_symm_Λ (z : ℍ) : (latPair z).symm.Λ = (latPair z).Λ := by
  funext s
  simp [WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, WeakFEPair.symm, latPair]


/-! ## 5. The Mellin transform is the Eisenstein series -/

theorem latQ_pos (z : ℍ) {p : ℤ × ℤ} (hp : p ≠ 0) : 0 < latQ z p :=
  lt_of_lt_of_le (latC_pos z) (latQ_ge_of_ne z hp)

/-- `Λ(2s) = π^{−s} Γ(s) ζ(2s)` for `Re s > 0`. -/
theorem completedZeta_two_mul {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta (2 * s) = (π : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s) := by
  have h2s : (2 * s) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hG : Gammaℝ (2 * s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hGd : Gammaℝ (2 * s) = (π : ℂ) ^ (-s) * Complex.Gamma s := by
    rw [Gammaℝ_def, show -(2 * s) / 2 = -s by ring, show 2 * s / 2 = s by ring]
  rw [riemannZeta_def_of_ne_zero h2s, ← hGd]
  field_simp

/-- **The Mellin transform of `Θ_z − 1` is the Eisenstein series**: for `Re s > 1`,
`∫₀^∞ (Θ_z(t) − 1) t^{s−1} dt = 2 Λ(2s) E(z, s)`. -/
theorem mellin_latTheta (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ => latTheta z t - 1) s = 2 * (completedRiemannZeta (2 * s) * eisensteinE s z) := by
  classical
  have hy := z.im_pos
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
    linarith
  have hσ : s.re ≠ 0 := hs0.ne'
  let e : ℤ × ℤ ≃ (Fin 2 → ℤ) := (finTwoArrowEquiv ℤ).symm
  have he : ∀ i : ℤ × ℤ, e i 0 = i.1 ∧ e i 1 = i.2 := fun i => ⟨rfl, rfl⟩
  set a : ℤ × ℤ → ℂ := fun p => if p = 0 then 0 else 1 with ha
  set P : ℤ × ℤ → ℝ := fun p => π * latQ z p with hP
  have hp : ∀ i, a i = 0 ∨ 0 < P i := by
    intro i
    by_cases h : i = 0
    · left
      simp [ha, h]
    · right
      exact mul_pos Real.pi_pos (latQ_pos z h)
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun i => a i * rexp (-P i * t)) (latTheta z t - 1) := by
    intro t ht
    have hS : HasSum (fun p : ℤ × ℤ => ((rexp (-π * t * latQ z p) : ℝ) : ℂ)) (latTheta z t) :=
      (Complex.summable_ofReal.2 (summable_latTerm z ht)).hasSum
    have h := hS.update 0 0
    have h0 : ((rexp (-π * t * latQ z 0) : ℝ) : ℂ) = 1 := by simp [latQ]
    rw [h0, zero_sub, neg_add_eq_sub] at h
    refine h.congr_fun fun i => ?_
    by_cases hi : i = 0
    · subst hi
      simp [ha]
    · rw [Function.update_of_ne hi]
      simp only [ha, hP, if_neg hi, one_mul]
      congr 2
      ring
  -- the lattice sum, as a real sum
  have hR : Summable fun v : Fin 2 → ℤ => (z.im / Complex.normSq ((v 0 : ℂ) * z + v 1)) ^ s.re := by
    have h := summable_eisSummandS_vendored (s := (s.re : ℂ)) (by simpa using hs) z
    have e1 : ∀ v : Fin 2 → ℤ, eisSummandS (s.re : ℂ) z v =
        (((z.im / Complex.normSq ((v 0 : ℂ) * z + v 1)) ^ s.re : ℝ) : ℂ) := fun v => by
      unfold eisSummandS
      rw [Complex.ofReal_cpow (div_nonneg z.im_pos.le (Complex.normSq_nonneg _))]
      rfl
    exact Complex.summable_ofReal.1 (h.congr e1)
  have hN : ∀ i : ℤ × ℤ, i ≠ 0 →
      z.im / Complex.normSq (((e i 0 : ℤ) : ℂ) * z + ((e i 1 : ℤ) : ℂ)) = (latQ z i)⁻¹ := by
    intro i _
    rw [(he i).1, (he i).2, latQ, inv_div]
  have hN' : ∀ i : ℤ × ℤ, i ≠ 0 →
      (z : ℂ).im / Complex.normSq (((e i 0 : ℤ) : ℂ) * z + ((e i 1 : ℤ) : ℂ)) = (latQ z i)⁻¹ := hN
  have h_sum : Summable fun i => ‖a i‖ / (P i) ^ s.re := by
    refine ((e.summable_iff.2 hR).mul_left ((π : ℝ) ^ (-s.re))).congr fun i => ?_
    by_cases hi : i = 0
    · subst hi
      simp only [Function.comp_apply, ha, if_pos rfl, norm_zero, zero_div]
      rw [(he 0).1, (he 0).2]
      simp [Real.zero_rpow hσ]
    · simp only [Function.comp_apply, ha, if_neg hi, norm_one, hP]
      rw [hN i hi, Real.inv_rpow (latQ_nonneg z i), Real.mul_rpow Real.pi_pos.le (latQ_nonneg z i),
        Real.rpow_neg Real.pi_pos.le]
      have h1 : 0 < π ^ s.re := Real.rpow_pos_of_pos Real.pi_pos _
      have h2 : 0 < latQ z i ^ s.re := Real.rpow_pos_of_pos (latQ_pos z hi) _
      field_simp
  have hM := (hasSum_mellin hp hs0 hF h_sum).tsum_eq
  rw [← hM]
  have hterm : ∀ i : ℤ × ℤ, Complex.Gamma s * a i / ((P i : ℝ) : ℂ) ^ s =
      Complex.Gamma s * (π : ℂ) ^ (-s) * eisSummandS s z (e i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [ha, if_pos rfl, mul_zero, zero_div]
      unfold eisSummandS
      rw [(he 0).1, (he 0).2]
      simp [Complex.zero_cpow hsne]
    · simp only [ha, if_neg hi, mul_one, hP]
      unfold eisSummandS
      rw [hN' i hi]
      have hQ : 0 < latQ z i := latQ_pos z hi
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hQ.le, Complex.ofReal_inv,
        Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hQ.le]; exact Real.pi_pos.ne),
        Complex.cpow_neg]
      have h1 : (π : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
      have h2 : ((latQ z i : ℝ) : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; simp [hQ.ne']
      field_simp
  rw [tsum_congr hterm, tsum_mul_left, e.tsum_eq (eisSummandS s z)]
  have hstar : ∑' v, eisSummandS s z v = 2 * eisensteinStar s z := by
    unfold eisensteinStar
    ring
  rw [hstar, eisensteinStar_eq_zeta_mul_vendored hs z, completedZeta_two_mul hs0]
  ring

/-! ## 6. The completed Eisenstein series on the plane -/

/-- **The completed Eisenstein series, continued**: `E*(z, s) = Λ_z(s)/2`, with `Λ_z` the completed `L`-function of the
pair `(Θ_z, Θ_z)`. -/
noncomputable def eisStar (z : ℍ) (s : ℂ) : ℂ := (latPair z).Λ s / 2

/-- For `Re s > 1`, `E*(z, s) = Λ(2s) E(z, s)`. -/
theorem eisStar_eq (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    eisStar z s = completedRiemannZeta (2 * s) * eisensteinE s z := by
  have h := ((latPair z).hasMellin (s := s) (by simpa [latPair] using hs)).2
  have h' : mellin (fun t => latTheta z t - 1) s = (latPair z).Λ s := h
  unfold eisStar
  rw [← h', mellin_latTheta z hs]
  ring

/-- `E*(z, ·)` is holomorphic off `s = 0, 1`. -/
theorem differentiableAt_eisStar (z : ℍ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (eisStar z) s := by
  have h := (latPair z).differentiableAt_Λ (s := s) (Or.inl hs0) (Or.inl (by simpa [latPair] using hs1))
  exact h.div_const 2

/-- **The functional equation**: `E*(z, 1 − s) = E*(z, s)`. -/
theorem eisStar_one_sub (z : ℍ) (s : ℂ) : eisStar z (1 - s) = eisStar z s := by
  have h := (latPair z).functional_equation s
  rw [latPair_symm_Λ] at h
  have hk : ((latPair z).k : ℂ) = 1 := by simp [latPair]
  have hε : (latPair z).ε = 1 := rfl
  rw [hk, hε, one_smul] at h
  unfold eisStar
  rw [h]

/-- The pole at `s = 1`: `(s − 1) E*(z, s) → ½`. -/
theorem eisStar_residue_one (z : ℍ) : Tendsto (fun s : ℂ => (s - 1) * eisStar z s) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
  have h := (latPair z).Λ_residue_k
  have hk : ((latPair z).k : ℂ) = 1 := by simp [latPair]
  have h2 : (latPair z).ε • (latPair z).g₀ = 1 := by simp [latPair]
  rw [hk, h2] at h
  refine (h.div_const 2).congr fun s => ?_
  unfold eisStar
  rw [smul_eq_mul]
  ring

/-- The pole at `s = 0`: `s E*(z, s) → −½`. -/
theorem eisStar_residue_zero (z : ℍ) : Tendsto (fun s : ℂ => s * eisStar z s) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  have h := (latPair z).Λ_residue_zero
  have h2 : -(latPair z).f₀ = -1 := by simp [latPair]
  rw [h2] at h
  refine (h.div_const 2).congr fun s => ?_
  unfold eisStar
  rw [smul_eq_mul]
  ring

/-- `Λ(2) = π/6`. -/
theorem completedZeta_two : completedRiemannZeta 2 = (π : ℂ) / 6 := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hG2 : Gammaℝ 2 = (π : ℂ)⁻¹ := by
    rw [Gammaℝ_def]
    norm_num [Complex.Gamma_one, Complex.cpow_neg_one]
  have h := riemannZeta_def_of_ne_zero (s := 2) two_ne_zero
  rw [riemannZeta_two, hG2, eq_div_iff (inv_ne_zero hπ)] at h
  rw [← h]
  field_simp

/-- **The residue of `E(z, s)` at `s = 1` is `3/π` at every point**: `(s − 1) E(z, s) → 3/π` as `s → 1` with `Re s > 1`. -/
theorem eisensteinE_residue (z : ℍ) :
    Tendsto (fun s : ℂ => (s - 1) * eisensteinE s z) (𝓝[{s | 1 < s.re}] 1) (𝓝 (3 / π)) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hsub : {s : ℂ | 1 < s.re} ⊆ {1}ᶜ := by
    intro s hs h
    rw [Set.mem_singleton_iff] at h
    have hs1 : 1 < s.re := hs
    rw [h] at hs1
    simp at hs1
  have h1 := (eisStar_residue_one z).mono_left (nhdsWithin_mono _ hsub)
  have hcont : ContinuousAt (fun s : ℂ => completedRiemannZeta (2 * s)) 1 :=
    ContinuousAt.comp_of_eq (differentiableAt_completedZeta (s := 2) two_ne_zero (by norm_num)).continuousAt
      (by fun_prop) (by norm_num)
  have hc : Tendsto (fun s : ℂ => completedRiemannZeta (2 * s)) (𝓝[{s | 1 < s.re}] 1) (𝓝 ((π : ℂ) / 6)) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {s : ℂ | 1 < s.re}))
    simpa [completedZeta_two] using this
  have hq := h1.div hc (div_ne_zero hπ (by norm_num))
  have hlim : (1 / 2 : ℂ) / ((π : ℂ) / 6) = 3 / π := by
    field_simp
    ring
  rw [hlim] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < s.re := hs
  have hs0 : 0 < s.re := by linarith
  rw [Pi.div_apply, eisStar_eq z hs']
  have hne : completedRiemannZeta (2 * s) ≠ 0 := by
    rw [completedZeta_two_mul hs0]
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos hs0)) ?_
    · rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero]
    · exact riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  rw [mul_comm (completedRiemannZeta (2 * s)), ← mul_assoc, mul_div_assoc, div_self hne, mul_one]

end RH.Paths.Scattering
