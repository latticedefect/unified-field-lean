import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisFourierWhit
import Vendor.Whole.Dec25.SymSqEntire.Shimura.ThetaSymbol
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# The Fourier expansion at `∞` of the weight-½ Eisenstein series

`fourierExpansion : FourierExpansion` (the interface's intermediate of piece 5): for `Re u > 1`,
`E(z, u) = y^u + y^{½−u} ∑_n Z(n, u) v(ny, u) e(nx)`. The terms of a row `c` are
`κ(c,d) c^{−½−2u} y^{−½−u} h((x + d/c)/y)` with `h(s) = (s + i)^{−½}(s² + 1)^{−u}` (`eisTerm_eq`); `κ(c, ·)` is periodic
modulo `c` on the integers prime to `c` (`kappa_add_mul`); Poisson summation in `d = r + cm` over `m` (`poisson_row`) turns
the row into `∑_n K(n, c) c^{−½−2u} v(ny, u) e(nx)` (`row_sum`), and the double sum over `(c, n)` converges absolutely.

**Used by name.** `jacobi_natAbs_congr` (`ThetaSymbol.lean` in this folder: `J(c | |d|)` depends on `d` mod `c`);
`EisF.vS_eq`, `EisF.vS_bound`, `EisF.whitInt_eq` (`EisFourierWhit.lean`); Mathlib's
`Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`, `EisensteinSeries.summand_bound`,
`EisensteinSeries.summable_one_div_norm_rpow`. The tree's weight-0 model is `poisson_shift`
(`Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean`), which is Poisson for the Gaussian and does not apply to `h`.
**New**: the rest.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura.EisF

open Complex MeasureTheory Filter Topology Set FourierTransform

noncomputable section

/-! ## The symbol -/

theorem odd_of_coprime {c d : ℤ} (h4 : 4 ∣ c) (h : IsCoprime c d) : d % 2 = 1 := by
  obtain ⟨k, rfl⟩ := h4
  obtain ⟨a, b, hab⟩ := h
  rcases Int.emod_two_eq_zero_or_one d with h | h
  · exfalso
    obtain ⟨e, rfl⟩ := Int.dvd_of_emod_eq_zero h
    have : 2 * (a * (2 * k) + b * e) = 1 := by linear_combination hab
    omega
  · exact h

/-- `κ(c, ·)` is periodic modulo `c` on the integers prime to `c`. -/
theorem kappa_add_mul {c d : ℤ} (hc : 0 < c) (h4 : 4 ∣ c) (h : IsCoprime c d) (m : ℤ) :
    kappa c (m * c + d) = kappa c d := by
  have h' : IsCoprime c (m * c + d) := by
    rw [add_comm]; exact IsCoprime.add_mul_right_right h m
  unfold kappa
  rw [jacobi_natAbs_congr hc h4 (odd_of_coprime h4 h') (odd_of_coprime h4 h) ⟨-m, by ring⟩]
  have : (m * c + d) % 4 = d % 4 := by
    obtain ⟨k, rfl⟩ := h4
    rw [show m * (4 * k) + d = d + 4 * (m * k) by ring, Int.add_mul_emod_self_left]
  unfold epsD
  rw [this]

theorem norm_kappa_le (c d : ℤ) : ‖kappa c d‖ ≤ 1 := by
  have h1 : ‖(jacobiSym c d.natAbs : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy c d.natAbs with h | h | h <;> rw [h] <;> simp
  have h2 : ‖epsD d‖ = 1 := by unfold epsD; split_ifs <;> simp
  unfold kappa
  rw [norm_mul, h2, mul_one]
  exact h1

/-! ## The terms -/

theorem rcpow {r : ℝ} (hr : 0 < r) (w : ℂ) : (r : ℂ) ^ w = cexp ((Real.log r : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.2 hr.ne'), Complex.ofReal_log hr.le]

theorem real_mul_cpow {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (e : ℂ) :
    ((r : ℂ) * w) ^ e = (r : ℂ) ^ e * w ^ e := by
  rw [rcpow hr, Complex.cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') hw), Complex.log_ofReal_mul hr hw,
    Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add, add_mul]

/-- `h(s) = (s + i)^{−½} (s² + 1)^{−u}`. -/
def hH (u : ℂ) (s : ℝ) : ℂ := hW (1 / 2 + u) (0 + u) s

theorem hH_eq (u : ℂ) (s : ℝ) : hH u s = ((s : ℂ) + I) ^ (-(1 / 2 : ℂ)) * ((s ^ 2 + 1 : ℝ) : ℂ) ^ (-u) := by
  unfold hH hW
  rw [tI_cpow, zero_add, show -(1 / 2 + u) = -(1 / 2) + -u by ring, Complex.cpow_add _ _ (tI_ne s)]
  ring

theorem eisTerm_eq {z : ℂ} (hz : 0 < z.im) (u : ℂ) {c : ℕ} (hc : 0 < c) (d : ℤ) :
    eisTerm z u ((c : ℤ), d) = kappa c d * ((c : ℂ) ^ (-(1 / 2 + 2 * u)) *
      ((z.im : ℂ) ^ (-(1 / 2 + u)) * hH u ((z.re + d / c) / z.im))) := by
  have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  set y := z.im with hy
  set s : ℝ := (z.re + d / c) / y with hs
  have hP : 0 < (c : ℝ) * y := mul_pos hcR hz
  have hQ : 0 < s ^ 2 + 1 := by positivity
  have hw : (c : ℂ) * z + d = (((c : ℝ) * y : ℝ) : ℂ) * ((s : ℂ) + I) := by
    have e1 : (c : ℝ) * y * s = c * z.re + d := by rw [hs]; field_simp
    apply Complex.ext
    · simp [hy]; linarith [e1]
    · simp [hy]
  have hn : Complex.normSq ((c : ℂ) * z + d) = ((c : ℝ) * y) ^ 2 * (s ^ 2 + 1) := by
    rw [hw, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
    simp
    ring
  unfold eisTerm
  simp only [Int.cast_natCast]
  rw [hn, hw, real_mul_cpow hP (tI_ne s), hH_eq, ← ofReal_natCast, rcpow hP, rcpow (by positivity), rcpow hQ, rcpow hcR,
    rcpow hz, Real.log_div hz.ne' (by positivity), Real.log_mul (by positivity) hQ.ne', Real.log_pow,
    Real.log_mul hcR.ne' hz.ne']
  have : cexp (((Real.log c + Real.log y : ℝ) : ℂ) * (-(1 / 2 : ℂ))) *
      cexp (((Real.log y - (((2 : ℕ) : ℝ) * (Real.log c + Real.log y) + Real.log (s ^ 2 + 1)) : ℝ) : ℂ) * u) =
      cexp ((Real.log c : ℂ) * (-(1 / 2 + 2 * u))) * cexp ((Real.log y : ℂ) * (-(1 / 2 + u))) *
        cexp ((Real.log (s ^ 2 + 1) : ℂ) * -u) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (kappa c d * ((s : ℂ) + I) ^ (-(1 / 2 : ℂ))) * this

/-! ## Poisson summation in a row -/

theorem summable_int_inv_sq : Summable fun n : ℤ => (|(n : ℝ)| ^ 2)⁻¹ := by
  refine (Real.summable_abs_int_rpow (b := 2) (by norm_num)).congr fun n => ?_
  rw [Real.rpow_neg (abs_nonneg _)]
  norm_num

/-- `∑_n |v(ny, u)| < ∞` for `Re u > 1`. -/
theorem summable_whit {y : ℝ} (hy : 0 < y) {u : ℂ} (hu : 1 < u.re) :
    Summable fun n : ℤ => ‖whitInt (n * y) u‖ := by
  obtain ⟨C, hC, h⟩ := vS_bound 1 ‖u‖
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => C * (y ^ 2)⁻¹ * (|(n : ℝ)| ^ 2)⁻¹)
    (summable_int_inv_sq.mul_left _) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by simpa using hn)
  rw [norm_norm, ← vS_eq _ _ hu]
  refine (h _ u (mul_ne_zero hn0 hy.ne') (by linarith) le_rfl).trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos hy, mul_pow, mul_inv]
  ring

theorem fourier_hH {y : ℝ} (hy : 0 < y) (u : ℂ) (w : ℝ) :
    𝓕 (fun t : ℝ => hH u (t / y)) w = y * whitInt (w * y) u := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have := Measure.integral_comp_div (fun s : ℝ => cexp (((-2 * Real.pi * (y * s) * w : ℝ) : ℂ) * I) • hH u s) y
  rw [abs_of_pos hy] at this
  rw [whitInt_eq, whW, ← Complex.real_smul]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun v => ?_)) (this.trans ?_)
  · simp only
    rw [mul_div_cancel₀ v hy.ne']
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hH, eN, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring

theorem poisson_row {y : ℝ} (hy : 0 < y) {u : ℂ} (hu : 1 < u.re) (X : ℝ) :
    ∑' m : ℤ, hH u ((X + m) / y) =
      ∑' n : ℤ, y * whitInt (n * y) u * cexp (2 * Real.pi * I * (((n : ℝ) * X : ℝ) : ℂ)) := by
  have hc : Continuous fun t : ℝ => hH u (t / y) := (continuous_hW _ _).comp (by fun_prop)
  have hO : (fun t : ℝ => hH u (t / y)) =O[cocompact ℝ] fun t : ℝ => |t| ^ (-2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound
      (Real.exp (Real.pi * (|(1 / 2 + u).im| + |(0 + u).im|)) * y ^ 2) ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with t ht
    have ht0 : t ≠ 0 := by simpa using ht
    refine (norm_hW_le _ _ _ (r := 2) (by simp; norm_num; linarith)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      sq_abs, Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : y ^ 2 * (1 + (t / y) ^ 2) = y ^ 2 + t ^ 2 := by field_simp
    nlinarith [sq_nonneg y]
  have hs : Summable fun n : ℤ => 𝓕 (fun t : ℝ => hH u (t / y)) n := by
    simp only [fourier_hH hy]
    exact (Summable.of_norm (summable_whit hy hu)).mul_left _
  rw [Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc (by norm_num : (1 : ℝ) < 2) hO hs X]
  refine tsum_congr fun n => ?_
  rw [fourier_hH hy, fourier_coe_apply]
  congr 2
  push_cast
  ring

theorem norm_e (r : ℝ) : ‖cexp (2 * Real.pi * I * (r : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem gaussK_eq (n : ℤ) (c : ℕ) :
    gaussK n c = ∑ r : Fin c, (if IsCoprime (c : ℤ) ((r : ℕ) : ℤ) then kappa c ((r : ℕ) : ℤ) else 0) *
      cexp (2 * Real.pi * I * (((n : ℝ) * (r : ℕ) / c : ℝ) : ℂ)) := by
  unfold gaussK
  rw [Finset.sum_filter, Finset.sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : Nat.Coprime (r : ℕ) c ↔ IsCoprime (c : ℤ) ((r : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime, Nat.coprime_comm]
  simp only [this, ite_mul, zero_mul]

theorem norm_gaussK_le (n : ℤ) (c : ℕ) : ‖gaussK n c‖ ≤ c := by
  unfold gaussK
  refine (norm_sum_le_of_le _ (fun d _ => ?_ : ∀ d ∈ _, _ ≤ (1 : ℝ))).trans ?_
  · rw [norm_mul, norm_e, mul_one]
    exact norm_kappa_le _ _
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range c).le

/-- One row `c` of `E(z, u)`. -/
theorem row_sum {z : ℂ} (hz : 0 < z.im) {u : ℂ} (hu : 1 < u.re) {c : ℕ} (hc : 0 < c) (h4 : 4 ∣ (c : ℤ))
    (hs : Summable fun d : ℤ => if IsCoprime (c : ℤ) d then eisTerm z u ((c : ℤ), d) else 0) :
    ∑' d : ℤ, (if IsCoprime (c : ℤ) d then eisTerm z u ((c : ℤ), d) else 0) =
      ∑' n : ℤ, (z.im : ℂ) ^ (1 / 2 - u) * (gaussK n c * (c : ℂ) ^ (-(1 / 2 + 2 * u)) * whitInt (n * z.im) u *
        cexp (2 * Real.pi * I * (((n : ℝ) * z.re : ℝ) : ℂ))) := by
  haveI : NeZero c := ⟨hc.ne'⟩
  have hcZ : (0 : ℤ) < c := Int.natCast_pos.2 hc
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hyC : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
  set K : ℂ := (c : ℂ) ^ (-(1 / 2 + 2 * u)) with hK
  set Y : ℂ := (z.im : ℂ) ^ (-(1 / 2 + u)) with hY
  set A : ℤ → ℂ := fun d => if IsCoprime (c : ℤ) d then kappa c d else 0 with hA
  have hterm : ∀ (m : ℤ) (r : Fin c), (if IsCoprime (c : ℤ) (m * c + ((r : ℕ) : ℤ)) then
      eisTerm z u ((c : ℤ), m * c + ((r : ℕ) : ℤ)) else 0) =
      A ((r : ℕ) : ℤ) * (K * (Y * hH u ((z.re + (r : ℕ) / c + m) / z.im))) := by
    intro m r
    have hiff : IsCoprime (c : ℤ) (m * c + ((r : ℕ) : ℤ)) ↔ IsCoprime (c : ℤ) ((r : ℕ) : ℤ) := by
      rw [add_comm]; exact IsCoprime.add_mul_right_right_iff
    simp only [hA, hiff]
    split_ifs with h
    · rw [eisTerm_eq hz u hc, kappa_add_mul hcZ h4 h]
      have : (z.re + ((m * c + ((r : ℕ) : ℤ) : ℤ) : ℝ) / c) / z.im = (z.re + (r : ℕ) / c + m) / z.im := by
        push_cast
        field_simp
        ring
      rw [this]
    · rw [zero_mul]
  have hs' := (Int.divModEquiv c).symm.summable_iff.2 hs
  have hs2 := (Equiv.prodComm (Fin c) ℤ).summable_iff.2 hs'
  rw [← (Int.divModEquiv c).symm.tsum_eq, ← (Equiv.prodComm (Fin c) ℤ).tsum_eq]
  refine (Summable.tsum_prod hs2).trans ?_
  rw [tsum_fintype]
  have hrow : ∀ r : Fin c, ∑' m : ℤ, (fun d : ℤ => if IsCoprime (c : ℤ) d then eisTerm z u ((c : ℤ), d) else 0)
      ((Int.divModEquiv c).symm (Equiv.prodComm (Fin c) ℤ (r, m))) =
      ∑' n : ℤ, A ((r : ℕ) : ℤ) * (K * (Y * (z.im * whitInt (n * z.im) u *
        cexp (2 * Real.pi * I * (((n : ℝ) * (z.re + (r : ℕ) / c) : ℝ) : ℂ))))) := by
    intro r
    rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, ← poisson_row hz hu, ← tsum_mul_left, ← tsum_mul_left,
      ← tsum_mul_left]
    exact tsum_congr fun m => hterm m r
  have hsn : ∀ X : ℝ, Summable fun n : ℤ => z.im * whitInt (n * z.im) u *
      cexp (2 * Real.pi * I * (((n : ℝ) * X : ℝ) : ℂ)) := fun X => by
    refine Summable.of_norm (((summable_whit hz hu).mul_left |z.im|).congr fun n => ?_)
    rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine (Finset.sum_congr rfl fun r _ => hrow r).trans ?_
  rw [← Summable.tsum_finsetSum fun r _ => (((hsn _).mul_left _).mul_left _).mul_left _]
  refine tsum_congr fun n => ?_
  have hyy : Y * z.im = (z.im : ℂ) ^ (1 / 2 - u) := by
    rw [hY, show (1 / 2 - u : ℂ) = -(1 / 2 + u) + 1 by ring, Complex.cpow_add _ _ hyC, Complex.cpow_one]
  rw [gaussK_eq, ← hyy, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hexp : cexp (2 * Real.pi * I * (((n : ℝ) * (z.re + (r : ℕ) / c) : ℝ) : ℂ)) =
      cexp (2 * Real.pi * I * (((n : ℝ) * (r : ℕ) / c : ℝ) : ℂ)) *
        cexp (2 * Real.pi * I * (((n : ℝ) * z.re : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  simp only [hA]
  ring

/-! ## The double sum -/

/-- The terms of `E(z, u)`, extended by zero to all `(c, d)`. -/
def eisT (z u : ℂ) (p : ℕ × ℤ) : ℂ :=
  if (0 < p.1 ∧ 4 ∣ p.1) ∧ IsCoprime (p.1 : ℤ) p.2 then eisTerm z u ((p.1 : ℤ), p.2) else 0

theorem summable_eisT {z : ℂ} (hz : 0 < z.im) {u : ℂ} (hu : 1 < u.re) : Summable (eisT z u) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hk : (2 : ℝ) < 1 / 2 + 2 * u.re := by linarith
  have h0 := (EisensteinSeries.summable_one_div_norm_rpow hk).mul_left
    (z.im ^ u.re * EisensteinSeries.r τ ^ (-(1 / 2 + 2 * u.re)))
  have hinj : Function.Injective fun p : ℕ × ℤ => (![(p.1 : ℤ), p.2] : Fin 2 → ℤ) := by
    intro p q h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    simp at h1 h2
    exact Prod.ext h1 h2
  refine Summable.of_norm_bounded (h0.comp_injective hinj) fun p => ?_
  obtain ⟨c, d⟩ := p
  simp only [Function.comp, eisT]
  split_ifs with h
  · have hcR : (0 : ℝ) < c := Nat.cast_pos.2 h.1.1
    have hb := EisensteinSeries.summand_bound τ (by linarith : (0 : ℝ) ≤ 1 / 2 + 2 * u.re) ![(c : ℤ), d]
    have hτ : ((τ : UpperHalfPlane) : ℂ) = z := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hτ, Int.cast_natCast] at hb
    have hw : (c : ℂ) * z + d ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
      rcases this with h' | h'
      · exact hcR.ne' (by exact_mod_cast h')
      · exact hz.ne' h'
    have hwn : 0 < ‖(c : ℂ) * z + d‖ := norm_pos_iff.2 hw
    have hnq : 0 < Complex.normSq ((c : ℂ) * z + d) := Complex.normSq_pos.2 hw
    have hhalf := norm_cpow_bound hw (1 / 2)
    have e1 : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    have e2 : ((1 / 2 : ℂ)).im = 0 := by norm_num
    rw [e1, e2, abs_zero, mul_zero, Real.exp_zero, mul_one] at hhalf
    have hpow : ‖((z.im / Complex.normSq ((c : ℂ) * z + d) : ℝ) : ℂ) ^ u‖ =
        z.im ^ u.re * ‖(c : ℂ) * z + d‖ ^ (-(2 * u.re)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hz hnq), Real.div_rpow hz.le hnq.le, Complex.normSq_eq_norm_sq,
        ← Real.rpow_two, ← Real.rpow_mul hwn.le, Real.rpow_neg hwn.le, div_eq_mul_inv]
    unfold eisTerm
    simp only [Int.cast_natCast]
    rw [norm_mul, norm_mul, hpow, mul_assoc (z.im ^ u.re)]
    calc _ ≤ 1 * ‖(c : ℂ) * z + d‖ ^ (-(1 / 2 : ℝ)) * (z.im ^ u.re * ‖(c : ℂ) * z + d‖ ^ (-(2 * u.re))) := by
          gcongr
          exact norm_kappa_le _ _
      _ = z.im ^ u.re * ‖(c : ℂ) * z + d‖ ^ (-(1 / 2 + 2 * u.re)) := by
          rw [show -(1 / 2 + 2 * u.re) = -(1 / 2) + -(2 * u.re) by ring, Real.rpow_add hwn]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  · rw [norm_zero]
    have := EisensteinSeries.r_pos τ
    positivity

theorem eisHalf_eq_tsum (z u : ℂ) : eisHalf z u = ((z.im : ℝ) : ℂ) ^ u + ∑' p : ℕ × ℤ, eisT z u p := by
  unfold eisHalf
  congr 1
  rw [tsum_subtype bottomRows (eisTerm z u)]
  have hinj : Function.Injective fun p : ℕ × ℤ => ((p.1 : ℤ), p.2) := by
    intro p q h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun p => ?_
    unfold eisT Set.indicator bottomRows
    have : (4 : ℤ) ∣ (p.1 : ℤ) ↔ 4 ∣ p.1 := by exact_mod_cast Int.natCast_dvd_natCast (m := 4) (n := p.1)
    simp only [mem_setOf_eq, this, Int.natCast_pos, and_assoc]
  · intro p hp
    have hp' : p ∈ bottomRows := by
      by_contra h
      exact hp (Set.indicator_of_notMem h _)
    refine ⟨(p.1.toNat, p.2), ?_⟩
    simp only [Int.toNat_of_nonneg hp'.1.le]

/-- **The Fourier expansion at `∞`** of the weight-½ Eisenstein series of `Γ₀(4)`, for `Re u > 1`. -/
theorem fourierExpansion : FourierExpansion := by
  intro z hz u hu
  rw [eisHalf_eq_tsum]
  congr 1
  have hsT := summable_eisT hz hu
  rw [hsT.tsum_prod]
  set S : ℕ → ℤ → ℂ := fun c n => (z.im : ℂ) ^ (1 / 2 - u) *
    ((if 0 < c ∧ 4 ∣ c then gaussK n c * (c : ℂ) ^ (-(1 / 2 + 2 * u)) else 0) * whitInt (n * z.im) u *
      cexp (2 * Real.pi * I * (((n : ℝ) * z.re : ℝ) : ℂ))) with hS
  have hrow : ∀ c : ℕ, ∑' d : ℤ, eisT z u (c, d) = ∑' n : ℤ, S c n := by
    intro c
    by_cases hc : 0 < c ∧ 4 ∣ c
    · have h1 : ∀ d : ℤ, eisT z u (c, d) = if IsCoprime (c : ℤ) d then eisTerm z u ((c : ℤ), d) else 0 := fun d => by
        simp only [eisT, hc, true_and, and_self]
      have h2 := hsT.prod_factor c
      simp only [h1] at h2 ⊢
      rw [row_sum hz hu hc.1 (by exact_mod_cast hc.2) h2]
      simp only [hS, hc, and_self, if_true]
    · simp only [eisT, hS, hc, false_and, if_false, zero_mul, mul_zero]
  have hcs : Summable fun c : ℕ => (c : ℝ) ^ (1 / 2 - 2 * u.re) := Real.summable_nat_rpow.2 (by linarith)
  have hSs : Summable (Function.uncurry S) := by
    refine Summable.of_norm_bounded
      ((hcs.mul_of_nonneg (summable_whit hz hu) (fun c => by positivity) (fun n => norm_nonneg _)).mul_left
        ‖(z.im : ℂ) ^ (1 / 2 - u)‖) fun p => ?_
    obtain ⟨c, n⟩ := p
    simp only [Function.uncurry, hS]
    rw [norm_mul, norm_mul, norm_mul, norm_e, mul_one]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
    split_ifs with hc
    · have hcR : (0 : ℝ) < c := Nat.cast_pos.2 hc.1
      rw [norm_mul, ← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hcR]
      refine (mul_le_mul_of_nonneg_right (norm_gaussK_le n c) (by positivity)).trans (le_of_eq ?_)
      have : (-(1 / 2 + 2 * u)).re = -(1 / 2 + 2 * u.re) := by simp
      rw [this, show (1 / 2 - 2 * u.re : ℝ) = 1 + -(1 / 2 + 2 * u.re) by ring, Real.rpow_add hcR, Real.rpow_one]
    · rw [norm_zero]; positivity
  rw [tsum_congr hrow, ← Summable.tsum_comm hSs, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [hS]
  rw [tsum_mul_left, tsum_mul_right, tsum_mul_right]
  rfl

end

end RH.GravityLaw.SymSqEntireProof.Shimura.EisF

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.EisF.fourierExpansion
