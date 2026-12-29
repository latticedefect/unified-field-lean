import Vendor.Whole.Dec24.DensityFunctional.HohenbergKohn
import Vendor.Nov08.ConnesQuadProp41
import Theorems.Thm_RH_Hammer_WeilCohnElkies_hasSum_tower
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The densities of the primes in Connes and van Suijlekom's quadratic form

Tom, 2026-12-28: "Join to Connes–vS / Wire the densities' functional to the tree's Connes–van Suijlekom ground states and
theorem_6_1".

Connes and van Suijlekom (arXiv:2511.23257, §4) give a real density `D` on `[0, L]` the matrix
`q_{mn} = ∫₀ᴸ D(y) ((U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)) dy` in the basis `U_n = L^{−1/2} e^{2πinx/L}` (`RH.ConnesVSQuad.qDensity`);
Proposition 4.1 (`specialQ_continuousOn`) puts it in the special form that their Theorem 6.1 (`RH.ConnesVS.theorem_6_1`) asks for,
and Theorem 6.1 says that the Fourier transform of a ground state of such a form, under the hypotheses H1–H3, has only real zeros.
Here the density is the density of a prime, `ρ_p(θ) = P_r(θ − θ_p)`, `r = p^{−σ}` (`RH.DensityFunctional.density`).

* **`qDensity_reflect_off`, `qDensity_reflect_diag`.** If `D(L − y) = D(y)`, the matrix is diagonal and its `n`-th entry is the
  `n`-th cosine coefficient `∫₀ᴸ D(y) cos(2πny/L) dy`: the sine coefficients, which carry the off-diagonal entries through
  equation (8), vanish under the reflection.
* **`integral_cos_mul_poissonK_shift`.** The harmonics of the turned kernel: `∫₀^{2π} cos(nθ) P_r(θ − a) dθ = 2π rⁿ cos(na)`
  (three-term recurrence from `(1 − 2r cos θ + r²) P_r = 1 − r²`).
* **`classDensity`** `= (ρ_p(θ) + ρ_p(−θ))/2`, the density of the class `{θ_p, −θ_p}`: the Satake parameters `α_p, β_p` are an
  unordered pair, so this is the density on the conjugacy classes. It satisfies the reflection at `L = 2π`.
* **`qDensity_class`.** At `L = 2π` the Connes–van Suijlekom matrix of the prime's density is diagonal, with
  `q_{nn} = 2π p^{−σ|n|} cos(|n| θ_p)` (`classEnergy`). Inside the light cone, `q_{nn} = 2π p^{−σ|n|} T_{|n|}(Re λ_p/(2√p))`
  (`qDensity_class_chebyshev`): the entries are the traces of the powers of the Satake matrix, `π (α_pⁿ + β_pⁿ) p^{−n(σ + ½)}`.
  The first is the Hecke eigenvalue, `q_{11} = π Re λ_p p^{−σ}/√p` (`qDensity_class_one`).
* **`class_trace`.** The trace of the matrix is `Σ_{n ∈ ℤ} q_{nn} = 2π ρ_p(0)`.
* **`wave_trace`.** So the wave's `L`-function is `ζ(2σ)` times the product over the primes of the traces over `2π`:
  `L(ψ, σ) = ζ(2σ) ∏_p tr Q_p / 2π` for `σ > 1`. The functional of the densities (`wave_functional`) is the product of the traces of
  their Connes–van Suijlekom forms.
* **`class_form`, `classEnergy_le`, `classEnergy_le_of_ne`.** The form is `Σ_n q_{nn} v_n²`; its top is `q_{00} = 2π`, every other
  entry is at most `2π p^{−σ}`.
* **`class_theorem_6_1`.** Theorem 6.1 for the form `−Q_p`, with every hypothesis proved: `SpecialQ` (`class_specialQ`), H1 at
  `λ = −2π` (`class_H1`), H2 with the gap `δ = 2π(1 − p^{−σ})` above it on the vectors orthogonal to `e₀` (`class_H2`), H3 at
  `e₀` (`class_H3`), and `ftl2 e₀ i ≠ 0`. Hence every zero of `ftl2 e₀` is real.
* **`class_odd_partner`, `class_H2_fails`, `negClass_H2_fails`.** For `k ≠ 0` the odd vector `e_k − e_{−k}` is orthogonal to
  `ξ = e_k + e_{−k}` and has the same energy, so the gap hypothesis fails at `ξ` for every `δ > 0`, for `Q_p` and for `−Q_p`. The
  levels `n` and `−n` are one doubly degenerate level.

**What it teaches.** On the circle `L = 2π`, Connes and van Suijlekom's form of the class density is diagonal in their own basis,
with the Satake traces `2 cos(nθ_p) p^{−nσ}` (times `π`) on the diagonal: their matrix is the Fourier side of the density. Their
Proposition 4.1 then has `ψ(n) = 0` at every integer. The entries change sign with `cos(nθ_p)`, so the form is not positive. The wave's `L`-function is the product of the
traces. The ground-state theorem holds for this kernel with no hypothesis left open, but only at the top state `e₀`: every other level
is a pair `±n`, and an even ground state needs a level of its own. The gap `2π(1 − p^{−σ})` closes as `σ → 0`, which is `Re s = ½` in
Hartnoll and Yang's variable `s = σ + ½`, where the density becomes the point mass at the Satake angle (`density_tendsto_delta`).

**What is not trivial and what is.** The conclusion of `class_theorem_6_1` is elementary on its own:
`ftl2 e₀ z = (e^{−iz} − 1)/(−iz)` has its zeros at `2πk`, `k ≠ 0`. The content is that the prime's density is a kernel for which all
of Theorem 6.1's hypotheses are proved (for the Weil matrix H2 and H3 remain hypotheses, `theorem_6_1_weil`), together with
`qDensity_class` and `class_trace`. The ground-state door `riemannHypothesis_of_density_ground_states` asks for densities whose ground
states converge to `Ξ`; the ground state here is `e₀` for every prime, so it does not feed that door.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real MeasureTheory Matrix RH.ConnesVS RH.ConnesVSQuad RH.DensityFunctional RH.PrimeLayer
open RH.Hammer.WeilCohnElkies (poissonK)

/-! ## 1. A reflection-symmetric density has a diagonal matrix -/

/-- The reflection `y ↦ L − y` preserves `∫₀ᴸ`. -/
theorem integral_reflect (L : ℝ) (f : ℝ → ℝ) : ∫ y in (0 : ℝ)..L, f (L - y) = ∫ y in (0 : ℝ)..L, f y := by
  rw [intervalIntegral.integral_comp_sub_left (fun y => f y) L]
  simp

/-- The sine coefficients of a reflection-symmetric density vanish. -/
theorem integral_sin_reflect {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : ∀ y, D (L - y) = D y) (n : ℤ) :
    ∫ y in (0 : ℝ)..L, D y * Real.sin (2 * π * n * y / L) = 0 := by
  have h := integral_reflect L (fun y => D y * Real.sin (2 * π * n * y / L))
  have e : ∀ y, D (L - y) * Real.sin (2 * π * n * (L - y) / L) = -(D y * Real.sin (2 * π * n * y / L)) := by
    intro y
    have : 2 * π * n * (L - y) / L = (n : ℝ) * (2 * π) - 2 * π * n * y / L := by field_simp
    rw [hD y, this, Real.sin_int_mul_two_pi_sub]
    ring
  simp only [e, intervalIntegral.integral_neg] at h
  linarith

/-- **Off the diagonal the matrix of a reflection-symmetric density vanishes**: by equation (8) the entry `q_{mn}` is a
difference of two sine coefficients. -/
theorem qDensity_reflect_off {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hDi : IntervalIntegrable D volume 0 L)
    (hD : ∀ y, D (L - y) = D y) {m n : ℤ} (hmn : m ≠ n) : qDensity L D m n = 0 := by
  unfold qDensity
  have e : ∀ y ∈ Set.uIcc (0 : ℝ) L, D y * (qPt L y m n).re =
      (D y * Real.sin (2 * π * m * y / L) - D y * Real.sin (2 * π * n * y / L)) / (π * (n - m)) := by
    intro y hy
    rw [Set.uIcc_of_le hL.le] at hy
    rw [qPt_off_vendored hL hy.1 hy.2 hmn, Complex.ofReal_re]
    ring
  have hi : ∀ k : ℤ, IntervalIntegrable (fun y => D y * Real.sin (2 * π * k * y / L)) volume 0 L :=
    fun k => hDi.mul_continuousOn (by fun_prop)
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_div, intervalIntegral.integral_sub (hi m) (hi n),
    integral_sin_reflect hL hD, integral_sin_reflect hL hD, sub_zero, zero_div]

/-- **On the diagonal the matrix of a reflection-symmetric density is its cosine coefficient**: by equation (9),
`q_{nn} = 2∫₀ᴸ D(y)(1 − y/L) cos(2πny/L) dy`, and the reflection turns the weight `1 − y/L` into `y/L`. -/
theorem qDensity_reflect_diag {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hDi : IntervalIntegrable D volume 0 L)
    (hD : ∀ y, D (L - y) = D y) (n : ℤ) :
    qDensity L D n n = ∫ y in (0 : ℝ)..L, D y * Real.cos (2 * π * n * y / L) := by
  unfold qDensity
  have e : ∀ y ∈ Set.uIcc (0 : ℝ) L, D y * (qPt L y n n).re =
      2 * (D y * Real.cos (2 * π * n * y / L)) - 2 * (y / L * (D y * Real.cos (2 * π * n * y / L))) := by
    intro y hy
    rw [Set.uIcc_of_le hL.le] at hy
    rw [qPt_diag_vendored hL hy.1 hy.2, Complex.ofReal_re]
    ring
  have hg : IntervalIntegrable (fun y => D y * Real.cos (2 * π * n * y / L)) volume 0 L :=
    hDi.mul_continuousOn (by fun_prop)
  have hyg : IntervalIntegrable (fun y => y / L * (D y * Real.cos (2 * π * n * y / L))) volume 0 L :=
    hg.continuousOn_mul (by fun_prop)
  have hr := integral_reflect L (fun y => y / L * (D y * Real.cos (2 * π * n * y / L)))
  have e2 : ∀ y, (L - y) / L * (D (L - y) * Real.cos (2 * π * n * (L - y) / L)) =
      D y * Real.cos (2 * π * n * y / L) - y / L * (D y * Real.cos (2 * π * n * y / L)) := by
    intro y
    have : 2 * π * n * (L - y) / L = (n : ℝ) * (2 * π) - 2 * π * n * y / L := by field_simp
    rw [hD y, this, Real.cos_int_mul_two_pi_sub]
    field_simp
  simp only [e2] at hr
  rw [intervalIntegral.integral_sub hg hyg] at hr
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_sub (hg.const_mul 2) (hyg.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

/-! ## 2. The harmonics of Poisson's kernel -/

theorem integral_cos_nat_mul (k : ℕ) (hk : k ≠ 0) : ∫ θ in (0 : ℝ)..2 * π, Real.cos (k * θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun θ => Real.cos θ) hk', integral_cos, mul_zero, Real.sin_zero,
    show (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring, Real.sin_nat_mul_pi]
  simp

/-- **The harmonics of Poisson's kernel**: `∫₀^{2π} cos(nθ) P_r(θ) dθ = 2π rⁿ`. -/
theorem integral_cos_mul_poissonK {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos (n * θ) * poissonK r θ = 2 * π * r ^ n := by
  have hc := continuous_poissonK h0.le h1
  set I : ℕ → ℝ := fun n => ∫ θ in (0 : ℝ)..2 * π, Real.cos (n * θ) * poissonK r θ with hI
  have hii : ∀ k : ℕ, IntervalIntegrable (fun θ => Real.cos (k * θ) * poissonK r θ) volume 0 (2 * π) :=
    fun k => (by fun_prop : Continuous fun θ => Real.cos (k * θ) * poissonK r θ).intervalIntegrable _ _
  have hrec : ∀ n : ℕ, r * (I (n + 2) + I n) = (1 + r ^ 2) * I (n + 1) := by
    intro n
    have key : ∀ θ, r * (Real.cos ((n + 2 : ℕ) * θ) * poissonK r θ) + r * (Real.cos (n * θ) * poissonK r θ) =
        (1 + r ^ 2) * (Real.cos ((n + 1 : ℕ) * θ) * poissonK r θ) - (1 - r ^ 2) * Real.cos ((n + 1 : ℕ) * θ) := by
      intro θ
      have hm : poissonK r θ * (1 - 2 * r * Real.cos θ + r ^ 2) = 1 - r ^ 2 :=
        div_mul_cancel₀ _ (denom_pos h0.le h1 θ).ne'
      have hcs : Real.cos ((n + 2 : ℕ) * θ) + Real.cos (n * θ) = 2 * Real.cos θ * Real.cos ((n + 1 : ℕ) * θ) := by
        push_cast
        rw [show ((n : ℝ) + 2) * θ = (n + 1) * θ + θ by ring, show (n : ℝ) * θ = (n + 1) * θ - θ by ring,
          Real.cos_add, Real.cos_sub]
        ring
      linear_combination (r * poissonK r θ) * hcs - Real.cos ((n + 1 : ℕ) * θ) * hm
    have hint := congrArg (fun f : ℝ → ℝ => ∫ θ in (0 : ℝ)..2 * π, f θ) (funext key)
    have hcc : IntervalIntegrable (fun θ => (1 - r ^ 2) * Real.cos ((n + 1 : ℕ) * θ)) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add ((hii _).const_mul r) ((hii _).const_mul r),
      intervalIntegral.integral_sub ((hii _).const_mul _) hcc,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_nat_mul (n + 1) (Nat.succ_ne_zero n)] at hint
    simp only [hI]
    linear_combination hint
  have two : ∀ n : ℕ, I n = 2 * π * r ^ n ∧ I (n + 1) = 2 * π * r ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [hI, Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, pow_zero, mul_one]
        exact integral_poissonK h0.le h1
      · simp only [hI, zero_add, Nat.cast_one, one_mul, pow_one]
        exact integral_cos_poissonK h0 h1
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec k
      rw [ih.1, ih.2] at h
      have h' : r * I (k + 2) = r * (2 * π * r ^ (k + 1 + 1)) := by linear_combination h
      exact mul_left_cancel₀ h0.ne' h'
  exact (two n).1

/-- The sine harmonics of Poisson's kernel vanish: the kernel is even. -/
theorem integral_sin_mul_poissonK (r : ℝ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.sin (n * θ) * poissonK r θ = 0 := by
  have h := integral_reflect (2 * π) (fun θ => Real.sin (n * θ) * poissonK r θ)
  have e : ∀ θ, Real.sin (n * (2 * π - θ)) * poissonK r (2 * π - θ) = -(Real.sin (n * θ) * poissonK r θ) := by
    intro θ
    have hP : poissonK r (2 * π - θ) = poissonK r θ := by
      unfold poissonK
      rw [Real.cos_two_pi_sub]
    have hs : (n : ℝ) * (2 * π - θ) = ((n : ℤ) : ℝ) * (2 * π) - n * θ := by push_cast; ring
    rw [hP, hs, Real.sin_int_mul_two_pi_sub]
    ring
  simp only [e, intervalIntegral.integral_neg] at h
  linarith

/-- **The harmonics of the turned kernel**: `∫₀^{2π} cos(nθ) P_r(θ − a) dθ = 2π rⁿ cos(na)`. -/
theorem integral_cos_mul_poissonK_shift {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (n : ℕ) (a : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos (n * θ) * poissonK r (θ - a) = 2 * π * r ^ n * Real.cos (n * a) := by
  have hg : Function.Periodic (fun φ => Real.cos (n * (φ + a)) * poissonK r φ) (2 * π) := fun φ => by
    show Real.cos (n * (φ + 2 * π + a)) * poissonK r (φ + 2 * π) = Real.cos (n * (φ + a)) * poissonK r φ
    rw [periodic_poissonK r φ, show (n : ℝ) * (φ + 2 * π + a) = n * (φ + a) + n * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi]
  have e : (fun θ => Real.cos (n * θ) * poissonK r (θ - a)) =
      fun θ => (fun φ => Real.cos (n * (φ + a)) * poissonK r φ) (θ - a) := by
    funext θ
    show Real.cos (n * θ) * poissonK r (θ - a) = Real.cos (n * (θ - a + a)) * poissonK r (θ - a)
    rw [sub_add_cancel]
  rw [e, integral_shift hg a]
  have e2 : (fun φ => Real.cos (n * (φ + a)) * poissonK r φ) =
      fun φ => Real.cos (n * a) * (Real.cos (n * φ) * poissonK r φ) -
        Real.sin (n * a) * (Real.sin (n * φ) * poissonK r φ) := by
    funext φ
    rw [mul_add, Real.cos_add]; ring
  have hc := continuous_poissonK h0.le h1
  have i1 : IntervalIntegrable (fun φ => Real.cos (n * a) * (Real.cos (n * φ) * poissonK r φ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun φ => Real.cos (n * a) * (Real.cos (n * φ) * poissonK r φ)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun φ => Real.sin (n * a) * (Real.sin (n * φ) * poissonK r φ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun φ => Real.sin (n * a) * (Real.sin (n * φ) * poissonK r φ)).intervalIntegrable _ _
  rw [e2, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_poissonK h0 h1, integral_sin_mul_poissonK]
  ring

/-! ## 3. The density of the class of the Satake parameter -/

theorem poissonK_neg (r θ : ℝ) : poissonK r (-θ) = poissonK r θ := by
  unfold poissonK; rw [Real.cos_neg]

/-- **The density of the class `{θ_p, −θ_p}`**: the mean of the prime's density and its mirror image. The Satake parameters
`α_p, β_p` are an unordered pair, so this is the density on the conjugacy classes. -/
def classDensity (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) (θ : ℝ) : ℝ := (density lam σ p θ + density lam σ p (-θ)) / 2

theorem classDensity_eq (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) (θ : ℝ) :
    classDensity lam σ p θ =
      (poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p) + poissonK ((p : ℝ) ^ (-σ)) (θ - -angle lam p)) / 2 := by
  unfold classDensity density
  rw [show θ - -angle lam p = -(-θ - angle lam p) by ring, poissonK_neg]

theorem continuous_classDensity (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (classDensity lam σ p) := by
  have hc := continuous_poissonK (radius_mem hp hσ).1.le (radius_mem hp hσ).2
  unfold classDensity density
  fun_prop

/-- The class density is symmetric under `θ ↦ 2π − θ`. -/
theorem classDensity_reflect (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) (θ : ℝ) :
    classDensity lam σ p (2 * π - θ) = classDensity lam σ p θ := by
  unfold classDensity density
  have h1 : poissonK ((p : ℝ) ^ (-σ)) (2 * π - θ - angle lam p) = poissonK ((p : ℝ) ^ (-σ)) (-θ - angle lam p) := by
    rw [show 2 * π - θ - angle lam p = -θ - angle lam p + 2 * π by ring, periodic_poissonK]
  have h2 : poissonK ((p : ℝ) ^ (-σ)) (-(2 * π - θ) - angle lam p) = poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p) := by
    rw [show -(2 * π - θ) - angle lam p = θ - angle lam p - 2 * π by ring, (periodic_poissonK _).sub_eq]
  rw [h1, h2, add_comm]

/-- The diagonal entry `2π p^{−σ|n|} cos(|n| θ_p)` of the class density's matrix. -/
def classEnergy (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) (n : ℤ) : ℝ :=
  2 * π * ((p : ℝ) ^ (-σ)) ^ n.natAbs * Real.cos (n.natAbs * angle lam p)

theorem integral_cos_classDensity (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, classDensity lam σ p θ * Real.cos (k * θ) =
      2 * π * ((p : ℝ) ^ (-σ)) ^ k * Real.cos (k * angle lam p) := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  have hc := continuous_poissonK h0.le h1
  have e : ∀ θ, classDensity lam σ p θ * Real.cos (k * θ) =
      (Real.cos (k * θ) * poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p) +
        Real.cos (k * θ) * poissonK ((p : ℝ) ^ (-σ)) (θ - -angle lam p)) / 2 := by
    intro θ; rw [classDensity_eq]; ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ => Real.cos (k * θ) * poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ =>
        Real.cos (k * θ) * poissonK ((p : ℝ) ^ (-σ)) (θ - -angle lam p)).intervalIntegrable _ _),
    integral_cos_mul_poissonK_shift h0 h1, integral_cos_mul_poissonK_shift h0 h1, mul_neg, Real.cos_neg]
  ring

/-- **The Connes–van Suijlekom matrix of the prime's density** at `L = 2π`: diagonal, with `q_{nn} = 2π p^{−σ|n|} cos(|n| θ_p)`. -/
theorem qDensity_class (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (m n : ℤ) :
    qDensity (2 * π) (classDensity lam σ p) m n = if m = n then classEnergy lam σ p n else 0 := by
  have hL : (0 : ℝ) < 2 * π := by positivity
  have hDi : IntervalIntegrable (classDensity lam σ p) volume 0 (2 * π) :=
    (continuous_classDensity lam hp hσ).intervalIntegrable _ _
  have hD : ∀ y, classDensity lam σ p (2 * π - y) = classDensity lam σ p y := classDensity_reflect lam σ p
  split_ifs with hmn
  · subst hmn
    rw [qDensity_reflect_diag hL hDi hD]
    have hcos : ∀ y, Real.cos (2 * π * m * y / (2 * π)) = Real.cos ((m.natAbs : ℕ) * y) := by
      intro y
      rw [show 2 * π * m * y / (2 * π) = (m : ℝ) * y by field_simp, Nat.cast_natAbs, Int.cast_abs]
      rcases abs_choice (m : ℝ) with h | h
      · rw [h]
      · rw [h, neg_mul, Real.cos_neg]
    simp only [hcos]
    rw [integral_cos_classDensity lam hp hσ]
    rfl
  · exact qDensity_reflect_off hL hDi hD hmn

/-- **Inside the light cone the entries are Chebyshev's**: `q_{nn} = 2π p^{−σ|n|} T_{|n|}(Re λ_p/(2√p))`, the trace of the
`|n|`-th power of the Satake matrix, `π(α_pⁿ + β_pⁿ) p^{−n(σ + ½)}`. -/
theorem qDensity_class_chebyshev (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ)
    (hc : (lam p).re ^ 2 ≤ 4 * p) (n : ℤ) :
    qDensity (2 * π) (classDensity lam σ p) n n =
      2 * π * ((p : ℝ) ^ (-σ)) ^ n.natAbs *
        (Polynomial.Chebyshev.T ℝ (n.natAbs : ℤ)).eval ((lam p).re / √(p : ℝ) / 2) := by
  rw [qDensity_class lam hp hσ, if_pos rfl, classEnergy, ← cos_angle hp.pos hc, Polynomial.Chebyshev.T_real_cos,
    Int.cast_natCast]

/-- **The first entry is the Hecke eigenvalue**: `q_{11} = π Re λ_p p^{−σ}/√p`. -/
theorem qDensity_class_one (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ)
    (hc : (lam p).re ^ 2 ≤ 4 * p) :
    qDensity (2 * π) (classDensity lam σ p) 1 1 = π * (lam p).re * (p : ℝ) ^ (-σ) / √(p : ℝ) := by
  rw [qDensity_class lam hp hσ, if_pos rfl, classEnergy]
  simp only [Int.natAbs_one, pow_one, Nat.cast_one, one_mul]
  rw [cos_angle hp.pos hc]
  ring

/-! ## 4. The trace, and the wave's `L`-function -/

/-- **The trace of the class density's matrix is `2π ρ_p(0)`**: `Σ_{n ∈ ℤ} q_{nn} = 2π P_r(θ_p)`. -/
theorem class_trace (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun n : ℤ => qDensity (2 * π) (classDensity lam σ p) n n) (2 * π * density lam σ p 0) := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  have e : ∀ n : ℤ, qDensity (2 * π) (classDensity lam σ p) n n = classEnergy lam σ p n := fun n => by
    rw [qDensity_class lam hp hσ, if_pos rfl]
  simp only [e]
  set r := (p : ℝ) ^ (-σ)
  have ht := (RH.Hammer.WeilCohnElkies.hasSum_tower h0.le h1 (angle lam p)).mul_left (2 * π)
  have hf1 : HasSum (fun n : ℕ => classEnergy lam σ p ((n : ℤ) + 1)) (2 * π * ((poissonK r (angle lam p) - 1) / 2)) := by
    refine ht.congr_fun fun n => ?_
    have hn : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    simp only [classEnergy, hn]
    push_cast; ring
  have hf2 : HasSum (fun n : ℕ => classEnergy lam σ p (-((n : ℤ) + 1)))
      (2 * π * ((poissonK r (angle lam p) - 1) / 2)) := by
    refine ht.congr_fun fun n => ?_
    have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    simp only [classEnergy, hn]
    push_cast; ring
  have h := HasSum.of_add_one_of_neg_add_one hf1 hf2
  convert h using 1
  rw [density_zero]
  simp only [classEnergy, Int.natAbs_zero, pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero]
  ring

/-- **The wave's `L`-function is `ζ(2σ)` times the product of the traces of the Connes–van Suijlekom forms of its densities**,
`L(ψ, σ) = ζ(2σ) ∏_p tr Q_p/2π`, for `σ > 1`, inside the light cone at every prime. -/
theorem wave_trace {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ} (h : RH.BilliardBound.HeckeWave ψ s₀ lam)
    (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 1 < σ) :
    ∃ b : ℕ → ℂ, (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∑' n : ℕ, b n * (n : ℂ) ^ (-(σ : ℂ)) = riemannZeta (2 * (σ : ℂ)) *
        ∏' p : Nat.Primes, ((((∑' n : ℤ, qDensity (2 * π) (classDensity lam σ p) n n) / (2 * π) : ℝ)) : ℂ) := by
  obtain ⟨b, hb, hL⟩ := wave_functional h hcone hσ
  refine ⟨b, hb, ?_⟩
  rw [hL]
  unfold functional
  congr 1
  refine tprod_congr fun p => ?_
  rw [(class_trace lam p.2 (by linarith)).tsum_eq]
  congr 1
  field_simp

/-! ## 5. The form, and Theorem 6.1 -/

/-- **The form of the class density** on `{−N, …, N}`: `v·Q_N v = Σ_n q_{nn} v_n²`. -/
theorem class_form (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (v : Idx N → ℝ) :
    v ⬝ᵥ ConnesVS.trunc (qDensity (2 * π) (classDensity lam σ p)) N *ᵥ v = ∑ i, classEnergy lam σ p i.1 * v i ^ 2 := by
  simp only [dotProduct, mulVec, ConnesVS.trunc, qDensity_class lam hp hσ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]; ring
  · intro j _ hji
    rw [if_neg (fun h => hji (Subtype.ext h).symm)]
    simp
  · simp

theorem classEnergy_zero (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) : classEnergy lam σ p 0 = 2 * π := by
  simp [classEnergy]

theorem classEnergy_neg (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) (n : ℤ) : classEnergy lam σ p (-n) = classEnergy lam σ p n := by
  simp [classEnergy]

/-- Every entry is at most the top one, `2π`. -/
theorem classEnergy_le (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (n : ℤ) :
    classEnergy lam σ p n ≤ 2 * π := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  have hr : ((p : ℝ) ^ (-σ)) ^ n.natAbs ≤ 1 := pow_le_one₀ h0.le h1.le
  have hr0 : 0 ≤ ((p : ℝ) ^ (-σ)) ^ n.natAbs := pow_nonneg h0.le _
  have hcos := Real.cos_le_one (n.natAbs * angle lam p)
  unfold classEnergy
  have : ((p : ℝ) ^ (-σ)) ^ n.natAbs * Real.cos (n.natAbs * angle lam p) ≤ 1 := by
    calc ((p : ℝ) ^ (-σ)) ^ n.natAbs * Real.cos (n.natAbs * angle lam p) ≤ ((p : ℝ) ^ (-σ)) ^ n.natAbs * 1 :=
          mul_le_mul_of_nonneg_left hcos hr0
      _ ≤ 1 := by rw [mul_one]; exact hr
  nlinarith [Real.pi_pos]

/-- Off the top, every entry is at most `2π p^{−σ}`. -/
theorem classEnergy_le_of_ne (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) {n : ℤ} (hn : n ≠ 0) :
    classEnergy lam σ p n ≤ 2 * π * (p : ℝ) ^ (-σ) := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  have hk : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
  have hr : ((p : ℝ) ^ (-σ)) ^ n.natAbs ≤ (p : ℝ) ^ (-σ) := by
    simpa using pow_le_pow_of_le_one h0.le h1.le hk
  have hr0 : 0 ≤ ((p : ℝ) ^ (-σ)) ^ n.natAbs := pow_nonneg h0.le _
  have hcos := Real.cos_le_one (n.natAbs * angle lam p)
  unfold classEnergy
  have : ((p : ℝ) ^ (-σ)) ^ n.natAbs * Real.cos (n.natAbs * angle lam p) ≤ (p : ℝ) ^ (-σ) := by
    calc ((p : ℝ) ^ (-σ)) ^ n.natAbs * Real.cos (n.natAbs * angle lam p) ≤ ((p : ℝ) ^ (-σ)) ^ n.natAbs * 1 :=
          mul_le_mul_of_nonneg_left hcos hr0
      _ ≤ (p : ℝ) ^ (-σ) := by rw [mul_one]; exact hr
  nlinarith [Real.pi_pos]

/-- The form `−Q_p` whose ground state is the top of `Q_p`. -/
def negClass (lam : ℕ → ℂ) (σ : ℝ) (p : ℕ) : ℤ → ℤ → ℝ := fun m n => -qDensity (2 * π) (classDensity lam σ p) m n

/-- The state `e₀`. -/
def topState : ℤ → ℝ := fun k => if k = 0 then 1 else 0

theorem neg_form (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (v : Idx N → ℝ) :
    v ⬝ᵥ ConnesVS.trunc (negClass lam σ p) N *ᵥ v = -∑ i, classEnergy lam σ p i.1 * v i ^ 2 := by
  rw [← class_form lam hp hσ N v]
  simp only [dotProduct, mulVec, ConnesVS.trunc, negClass, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- **Proposition 4.1 for `−Q_p`**: the special form, with `a_n = −q_{nn}` and `b = 0`. -/
theorem class_specialQ (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    SpecialQ (negClass lam σ p) (fun n => -classEnergy lam σ p n) (fun _ => 0) where
  diag n := by simp [negClass, qDensity_class lam hp hσ]
  off m n hmn := by simp [negClass, qDensity_class lam hp hσ, hmn]
  a_even n := by simp [classEnergy_neg]
  b_odd _ := by simp

/-- **H1**: `−Q_p ≥ −2π`. -/
theorem class_H1 (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (v : Idx N → ℝ) :
    -(2 * π) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ConnesVS.trunc (negClass lam σ p) N *ᵥ v := by
  rw [neg_form lam hp hσ, neg_mul, neg_le_neg_iff, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr (classEnergy_le lam hp hσ i.1)) (mul_self_nonneg (v i))]

/-- **H2**: on the vectors orthogonal to `e₀`, `−Q_p ≥ −2π + 2π(1 − p^{−σ})`. -/
theorem class_H2 (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (v : Idx N → ℝ)
    (hv : (∑ i, v i * topState i.1) = 0) :
    (-(2 * π) + 2 * π * (1 - (p : ℝ) ^ (-σ))) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ConnesVS.trunc (negClass lam σ p) N *ᵥ v := by
  have h0 : v ⟨0, by simp⟩ = 0 := by
    rw [Finset.sum_eq_single ⟨0, by simp⟩] at hv
    · simpa [topState] using hv
    · intro j _ hj
      have : j.1 ≠ 0 := fun h => hj (Subtype.ext h)
      simp [topState, this]
    · simp
  rw [neg_form lam hp hσ, show -(2 * π) + 2 * π * (1 - (p : ℝ) ^ (-σ)) = -(2 * π * (p : ℝ) ^ (-σ)) by ring, neg_mul,
    neg_le_neg_iff, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i.1 = 0
  · have : i = ⟨0, by simp⟩ := Subtype.ext hi
    rw [this, h0]; simp
  · nlinarith [mul_nonneg (sub_nonneg.mpr (classEnergy_le_of_ne lam hp hσ hi)) (mul_self_nonneg (v i))]

/-- **H3**: `e₀` itself is an even unit trial vector at the bottom of `−Q_p`. -/
theorem class_H3 (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (extZ u k - topState k) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ ConnesVS.trunc (negClass lam σ p) N *ᵥ u < -(2 * π) + ε := by
  have hall : ∀ i : Idx 0, i = ⟨0, by simp⟩ := fun i => Subtype.ext (by have := i.2; simp at this; exact this)
  refine ⟨0, fun _ => 1, fun _ => rfl, ?_, ?_, ?_⟩
  · rw [dotProduct, Finset.sum_eq_single ⟨0, by simp⟩ (fun j _ hj => absurd (hall j) hj) (by simp)]
    simp
  · have : ∀ k, extZ (fun _ : Idx 0 => (1 : ℝ)) k - topState k = 0 := by
      intro k
      simp only [extZ, topState, Finset.mem_Icc, CharP.cast_eq_zero, neg_zero]
      by_cases hk : k = 0
      · simp [hk]
      · have : ¬(0 ≤ k ∧ k ≤ 0) := fun h => hk (le_antisymm h.2 h.1)
        simp [hk, this]
    simp only [this, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero]
    positivity
  · rw [neg_form lam hp hσ, Finset.sum_eq_single ⟨0, by simp⟩ (fun j _ hj => absurd (hall j) hj) (by simp),
      classEnergy_zero]
    simp only [one_pow, mul_one]
    linarith

theorem ftl2_topState (z : ℂ) : ftl2 topState z = hk z 0 := by
  unfold ftl2
  rw [tsum_eq_single 0 (fun k hk => by simp [topState, hk])]
  simp [topState]

/-- **Theorem 6.1 for the density of a prime, with every hypothesis proved**: the form `−Q_p` of the class density has the
special form, is bounded below by `−2π`, has the gap `2π(1 − p^{−σ})` above it on the vectors orthogonal to `e₀`, and `e₀` is
its ground state; `ftl2 e₀` does not vanish at `i`. So every zero of `ftl2 e₀` is real. -/
theorem class_theorem_6_1 (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    ∀ z : ℂ, ftl2 topState z = 0 → z.im = 0 := by
  obtain ⟨h0, h1⟩ := radius_mem hp hσ
  have hδ : 0 < 2 * π * (1 - (p : ℝ) ^ (-σ)) := by have := Real.pi_pos; nlinarith
  have hsum : Summable fun k => topState k ^ 2 :=
    (hasSum_single 0 (fun k hk => by simp [topState, hk])).summable
  have hev : ∀ k, topState (-k) = topState k := fun k => by simp [topState]
  have hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ ftl2 topState z₁ ≠ 0 := by
    refine ⟨Complex.I, by simp, ?_⟩
    rw [ftl2_topState]
    unfold hk
    have hI : -(Complex.I * Complex.I) = 1 := by rw [Complex.I_mul_I]; ring
    have hd : Complex.I * (2 * (π : ℂ) * ((0 : ℤ) : ℂ) - Complex.I) = 1 := by
      push_cast
      rw [mul_zero, zero_sub, mul_neg, Complex.I_mul_I, neg_neg]
    rw [hI, hd, div_one, sub_ne_zero]
    intro h
    have h2 : Complex.exp ((1 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h
    rw [← Complex.ofReal_exp] at h2
    have h3 := Complex.ofReal_injective h2
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  exact theorem_6_1 (class_specialQ lam hp hσ) (-(2 * π)) (2 * π * (1 - (p : ℝ) ^ (-σ))) hδ topState hsum
    (class_H1 lam hp hσ) (class_H2 lam hp hσ) (class_H3 lam hp hσ) hev hU

/-! ## 6. Every other level is a pair -/

/-- The even state `e_k + e_{−k}`. -/
def pairState (k : ℤ) : ℤ → ℝ := fun j => if j = k ∨ j = -k then 1 else 0

/-- **The odd partner**: for `k ≠ 0` the vector `e_k − e_{−k}` is orthogonal to `e_k + e_{−k}` and has the same energy `q_{kk}`
under `Q_p`. -/
theorem class_odd_partner (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) {k : ℤ} (hk : k ≠ 0) :
    ∃ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * pairState k i.1) = 0 ∧ v ⬝ᵥ v = 2 ∧
      v ⬝ᵥ ConnesVS.trunc (qDensity (2 * π) (classDensity lam σ p)) N *ᵥ v = classEnergy lam σ p k * (v ⬝ᵥ v) := by
  have hkk : k ≠ -k := fun h => hk (by omega)
  let a : Idx k.natAbs := ⟨k, by simp only [Finset.mem_Icc]; omega⟩
  let b : Idx k.natAbs := ⟨-k, by simp only [Finset.mem_Icc]; omega⟩
  have hab : a ≠ b := fun h => hkk (congrArg Subtype.val h)
  let v : Idx k.natAbs → ℝ := fun i => if i.1 = k then 1 else if i.1 = -k then -1 else 0
  have hva : v a = 1 := by simp [v, a]
  have hvb : v b = -1 := by simp [v, b, hkk.symm]
  have hv0 : ∀ i : Idx k.natAbs, i ≠ a ∧ i ≠ b → v i = 0 := by
    intro i hi
    have h1 : i.1 ≠ k := fun h => hi.1 (Subtype.ext h)
    have h2 : i.1 ≠ -k := fun h => hi.2 (Subtype.ext h)
    simp [v, h1, h2]
  have hsum : ∀ f : Idx k.natAbs → ℝ, (∀ i, v i = 0 → f i = 0) → ∑ i, f i = f a + f b := fun f hf =>
    Finset.sum_eq_add a b hab (fun i _ hi => hf i (hv0 i hi)) (by simp) (by simp)
  have hvv : v ⬝ᵥ v = 2 := by
    rw [dotProduct, hsum _ (fun i h => by rw [h, mul_zero]), hva, hvb]; norm_num
  refine ⟨k.natAbs, v, ?_, hvv, ?_⟩
  · rw [hsum _ (fun i h => by rw [h, zero_mul]), hva, hvb]
    simp [pairState, a, b]
  · rw [class_form lam hp hσ, hsum _ (fun i h => by rw [h]; ring), hva, hvb, hvv]
    show classEnergy lam σ p k * 1 ^ 2 + classEnergy lam σ p (-k) * (-1) ^ 2 = classEnergy lam σ p k * 2
    rw [classEnergy_neg]; ring

/-- **H2 fails at every level but the top.** For `k ≠ 0`, `ξ = e_k + e_{−k}` and any `δ > 0`, no `λ` at or above the level
`−q_{kk}` of `ξ` under `−Q_p` has the gap `δ` on the vectors orthogonal to `ξ`. -/
theorem negClass_H2_fails (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) {k : ℤ} (hk : k ≠ 0)
    {l : ℝ} (hl : -classEnergy lam σ p k ≤ l) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * pairState k i.1) = 0 →
      (l + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ConnesVS.trunc (negClass lam σ p) N *ᵥ v := by
  intro h
  obtain ⟨N, v, hv, hvv, hQ⟩ := class_odd_partner lam hp hσ hk
  have := h N v hv
  rw [neg_form lam hp hσ, ← class_form lam hp hσ, hQ, hvv] at this
  linarith

/-- The same for `Q_p`: for `k ≠ 0` no `λ` at or above `q_{kk}` has a gap on the vectors orthogonal to `e_k + e_{−k}`. -/
theorem class_H2_fails (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) {k : ℤ} (hk : k ≠ 0)
    {l : ℝ} (hl : classEnergy lam σ p k ≤ l) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * pairState k i.1) = 0 →
      (l + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ConnesVS.trunc (qDensity (2 * π) (classDensity lam σ p)) N *ᵥ v := by
  intro h
  obtain ⟨N, v, hv, hvv, hQ⟩ := class_odd_partner lam hp hσ hk
  have := h N v hv
  rw [hQ, hvv] at this
  linarith

end RH.DensityFabric
