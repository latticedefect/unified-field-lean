import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.MultOne
import Vendor.Whole.Dec22.HartnollAdelic.WaveLOne
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Multiplicity one for the odd Hecke waves, the spectral part

Two odd Hecke waves with the same `λ_p` at every prime have the same `b(n)` (`heckeRec_eq`), so the same `L(u)`, and
their completed functions are `Λᵢ(w) = 4πi Cᵢ (2π)^{−(w+½)} 2^{w−½} Γ((w+½+νᵢ)/2) Γ((w+½−νᵢ)/2) L(w − ½)` on
`Re w > 3/2` (`HeckeWave.euler_one`), `νᵢ = sᵢ − ½`. With `Rᵢ(w) = Γ((w+½+νᵢ)/2)⁻¹ Γ((w+½−νᵢ)/2)⁻¹` (entire):

* `C₂ Λ₁ R₁ = C₁ Λ₂ R₂` on `Re w > 3/2`, hence on `ℂ` (identity theorem);
* with `Λᵢ(2 − w) = −Λᵢ(w)` (`HeckeWave.fe`), `C₂ Λ₁(w) (R₁(w)R₂(2−w) − R₁(2−w)R₂(w)) = 0`;
* `Λ₁ ≠ 0` somewhere (`L(x) → b(1) = 1` as `x → ∞`, `LSeries.tendsto_atTop`), so `R₁(w)R₂(2−w) = R₁(2−w)R₂(w)` on `ℂ`;
* at `w = −½ − ν₁`, `R₁ = 0` and `R₁(2 − w) ≠ 0`, so `R₂(−½ − ν₁) = 0`: `(ν₂ ∓ ν₁)/2` is a pole of `Γ`, and with
  `Re νᵢ = 0` (`HeckeWave.half`) it is `0`, so `s₂ = s₁` or `s₂ = 1 − s₁`.

`multiplicityOne` proves `MultiplicityOne`; `exists_lam_ne_full` and `exists_lam_ne_basis` are the separation of waves
by their eigenvalues at primes.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex Filter Topology

/-- The reciprocal of the archimedean Gamma factor of `Λ` at `w`: `Γ((w+½+ν)/2)⁻¹ Γ((w+½−ν)/2)⁻¹`. -/
noncomputable def recG (ν w : ℂ) : ℂ := (Gamma ((w + 1 / 2 + ν) / 2))⁻¹ * (Gamma ((w + 1 / 2 - ν) / 2))⁻¹

theorem recG_differentiable (ν : ℂ) : Differentiable ℂ (recG ν) := by
  have h1 : Differentiable ℂ fun w : ℂ => (Gamma ((w + 1 / 2 + ν) / 2))⁻¹ := fun w =>
    (differentiable_one_div_Gamma _).comp w (by fun_prop)
  have h2 : Differentiable ℂ fun w : ℂ => (Gamma ((w + 1 / 2 - ν) / 2))⁻¹ := fun w =>
    (differentiable_one_div_Gamma _).comp w (by fun_prop)
  exact h1.mul h2

theorem gamma_arg_ne {ν w : ℂ} (hν : ν.re = 0) (hw : -1 / 2 < w.re) :
    Gamma ((w + 1 / 2 + ν) / 2) ≠ 0 ∧ Gamma ((w + 1 / 2 - ν) / 2) ≠ 0 := by
  constructor <;> apply Complex.Gamma_ne_zero_of_re_pos <;> simp [hν] <;> linarith

/-- `M_ν(w + ½) R_ν(w) = 2^{w − ½}` where the Gamma factors do not vanish. -/
theorem besselMellin_mul_recG {ν w : ℂ} (hν : ν.re = 0) (hw : -1 / 2 < w.re) :
    besselMellin ν (w + 1 / 2) * recG ν w = (2 : ℂ) ^ (w + 1 / 2 - 1) := by
  obtain ⟨g1, g2⟩ := gamma_arg_ne hν hw
  unfold besselMellin recG
  calc (2 : ℂ) ^ (w + 1 / 2 - 1) * Gamma ((w + 1 / 2 + ν) / 2) * Gamma ((w + 1 / 2 - ν) / 2) *
        ((Gamma ((w + 1 / 2 + ν) / 2))⁻¹ * (Gamma ((w + 1 / 2 - ν) / 2))⁻¹)
      = (2 : ℂ) ^ (w + 1 / 2 - 1) * (Gamma ((w + 1 / 2 + ν) / 2) * (Gamma ((w + 1 / 2 + ν) / 2))⁻¹) *
          (Gamma ((w + 1 / 2 - ν) / 2) * (Gamma ((w + 1 / 2 - ν) / 2))⁻¹) := by ring
    _ = (2 : ℂ) ^ (w + 1 / 2 - 1) := by rw [mul_inv_cancel₀ g1, mul_inv_cancel₀ g2, mul_one, mul_one]

/-- Two entire functions equal on `Re w > a` are equal. -/
theorem entire_eq_of_eq_re_gt {Z Z' : ℂ → ℂ} (a : ℝ) (hZ : Differentiable ℂ Z) (hZ' : Differentiable ℂ Z')
    (h : ∀ w : ℂ, a < w.re → Z w = Z' w) : Z = Z' := by
  have hU : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : ((a + 1 : ℝ) : ℂ) ∈ {w : ℂ | a < w.re} := by simp
  have hev : Z =ᶠ[𝓝 ((a + 1 : ℝ) : ℂ)] Z' := Filter.eventually_of_mem (hU.mem_nhds h2) (fun w hw => h w hw)
  funext w
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun x _ => hZ.analyticAt x)
    (fun x _ => hZ'.analyticAt x) isPreconnected_univ (Set.mem_univ _) hev (Set.mem_univ w)

/-- **The completed function of a wave is not identically zero.** Its `L(x) = ∑ b(n) n^{−x}` tends to `b(1) = 1` as
`x → ∞`, and the other factors of `Λ(x + ½)` do not vanish. -/
theorem exists_lambda_ne {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ w : ℂ, mellin (gx ψ) w ≠ 0 := by
  obtain ⟨C₁, b, hC1, hHR, hb0, -, -, hsum, -, hmel⟩ := h.euler_one
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  have hLS : LSeriesSummable b 2 := by
    refine Summable.of_norm ?_
    refine (hsum 2 (by norm_num)).congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · simp [hn, hb0]
    · rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  have hab : LSeries.abscissaOfAbsConv b < ⊤ :=
    lt_of_le_of_lt hLS.abscissaOfAbsConv_le (EReal.coe_lt_top _)
  have ht := LSeries.tendsto_atTop hab
  rw [hHR.one] at ht
  have hev : ∀ᶠ x : ℝ in atTop, LSeries b x ≠ 0 ∧ 1 < x :=
    (ht.eventually_ne one_ne_zero).and (eventually_gt_atTop 1)
  obtain ⟨x, hx0, hx1⟩ := hev.exists
  refine ⟨(x : ℂ) + 1 / 2, ?_⟩
  have hre : 3 / 2 < ((x : ℂ) + 1 / 2).re := by simp; linarith
  rw [hmel _ hre]
  have hL : ∑' n : ℕ, b n * (n : ℂ) ^ (-((x : ℂ) + 1 / 2 - 1 / 2)) = LSeries b x := by
    rw [show (x : ℂ) + 1 / 2 - 1 / 2 = x by ring, LSeries]
    exact tsum_congr fun n => (LSeries.term_def₀ hb0 _ n).symm
  rw [hL]
  obtain ⟨g1, g2⟩ := gamma_arg_ne hν (w := (x : ℂ) + 1 / 2) (by simp; linarith)
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hB : besselMellin (s - 1 / 2) ((x : ℂ) + 1 / 2 + 1 / 2) ≠ 0 := by
    unfold besselMellin
    refine mul_ne_zero (mul_ne_zero ?_ g1) g2
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith)).2 two_ne_zero
  have hP : ((2 * Real.pi : ℝ) : ℂ) ^ (-((x : ℂ) + 1 / 2 + 1 / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h0 => hpi h0.1
  have h4 : (4 : ℂ) * Real.pi * I * C₁ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) I_ne_zero) hC1
    exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hP) hB) hx0

/-- **Multiplicity one, the spectral part**: two odd Hecke waves with the same eigenvalue at every prime have spectral
parameters equal up to `s ↦ 1 − s`. -/
theorem multiplicityOne : MultiplicityOne := by
  intro ψ₁ ψ₂ s₁ s₂ lam₁ lam₂ h₁ h₂ hl
  obtain ⟨C₁, b, hC1, hHR, hb0, -, hbp, -, -, hmel⟩ := h₁.euler_one
  obtain ⟨C₂, b', hC2, hHR', hb0', -, hbp', -, -, hmel'⟩ := h₂.euler_one
  have hbb : b' = b := heckeRec_eq hHR' hHR (by rw [hb0, hb0']) fun p hp => by
    rw [hbp p hp, hbp' p hp, hl p hp]
  subst hbb
  set ν₁ := s₁ - 1 / 2 with hν₁d
  set ν₂ := s₂ - 1 / 2 with hν₂d
  have hν₁ : ν₁.re = 0 := by simp [hν₁d, h₁.half]
  have hν₂ : ν₂.re = 0 := by simp [hν₂d, h₂.half]
  set Λ₁ := mellin (gx ψ₁) with hΛ₁
  set Λ₂ := mellin (gx ψ₂) with hΛ₂
  have hd₁ : Differentiable ℂ Λ₁ := fun w => (h₁.lambda.choose_spec.choose_spec.2.2.2.2.2.2.2.1) w
  have hd₂ : Differentiable ℂ Λ₂ := fun w => (h₂.lambda.choose_spec.choose_spec.2.2.2.2.2.2.2.1) w
  have hR₁ := recG_differentiable ν₁
  have hR₂ := recG_differentiable ν₂
  -- (I) on `ℂ`
  have hI : (fun w => C₂ * Λ₁ w * recG ν₁ w) = fun w => C₁ * Λ₂ w * recG ν₂ w := by
    refine entire_eq_of_eq_re_gt (3 / 2) (((hd₁.const_mul C₂)).mul hR₁) ((hd₂.const_mul C₁).mul hR₂)
      fun w hw => ?_
    have hw' : -1 / 2 < w.re := by linarith
    rw [hmel w hw, hmel' w hw]
    have e1 := besselMellin_mul_recG hν₁ hw'
    have e2 := besselMellin_mul_recG hν₂ hw'
    linear_combination (C₂ * (4 * Real.pi * I * C₁ * ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2)) *
        ∑' n : ℕ, b' n * (n : ℂ) ^ (-(w - 1 / 2)))) * e1 -
      (C₁ * (4 * Real.pi * I * C₂ * ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2)) *
        ∑' n : ℕ, b' n * (n : ℂ) ^ (-(w - 1 / 2)))) * e2
  have hIw : ∀ w, C₂ * Λ₁ w * recG ν₁ w = C₁ * Λ₂ w * recG ν₂ w := fun w => congrFun hI w
  -- (II) by the functional equation
  have hII : ∀ w, C₂ * Λ₁ w * recG ν₁ (2 - w) = C₁ * Λ₂ w * recG ν₂ (2 - w) := by
    intro w
    have e := hIw (2 - w)
    have f1 : Λ₁ (2 - w) = -Λ₁ w := by rw [hΛ₁, h₁.fe w]; ring
    have f2 : Λ₂ (2 - w) = -Λ₂ w := by rw [hΛ₂, h₂.fe w]; ring
    rw [f1, f2] at e
    linear_combination -e
  set D : ℂ → ℂ := fun w => recG ν₁ w * recG ν₂ (2 - w) - recG ν₁ (2 - w) * recG ν₂ w with hD
  have hDd : Differentiable ℂ D := by
    have a : Differentiable ℂ fun w : ℂ => recG ν₂ (2 - w) := fun w => (hR₂ _).comp w (by fun_prop)
    have c : Differentiable ℂ fun w : ℂ => recG ν₁ (2 - w) := fun w => (hR₁ _).comp w (by fun_prop)
    exact (hR₁.mul a).sub (c.mul hR₂)
  have hDΛ : ∀ w, C₂ * Λ₁ w * D w = 0 := by
    intro w
    simp only [hD]
    linear_combination (recG ν₂ (2 - w)) * hIw w - (recG ν₂ w) * hII w
  -- `D = 0` on `ℂ`
  obtain ⟨w₀, hw₀⟩ := exists_lambda_ne h₁
  have hnear : ∀ᶠ w in 𝓝 w₀, Λ₁ w ≠ 0 := (hd₁.continuous.continuousAt).eventually_ne hw₀
  have hD0 : D =ᶠ[𝓝 w₀] 0 := by
    filter_upwards [hnear] with w hw
    have := hDΛ w
    simpa [hC2, hw] using this
  have hDz : ∀ w, D w = 0 := fun w =>
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun x _ => hDd.analyticAt x)
      isPreconnected_univ (Set.mem_univ w₀) hD0 (Set.mem_univ w)
  -- evaluate at `−½ − ν₁`
  have hz := hDz (-1 / 2 - ν₁)
  have r1 : recG ν₁ (-1 / 2 - ν₁) = 0 := by
    unfold recG
    rw [show (-1 / 2 - ν₁ + 1 / 2 + ν₁) / 2 = 0 by ring, Complex.Gamma_zero, inv_zero, zero_mul]
  have r2 : recG ν₁ (2 - (-1 / 2 - ν₁)) ≠ 0 := by
    obtain ⟨g1, g2⟩ := gamma_arg_ne hν₁ (w := 2 - (-1 / 2 - ν₁)) (by simp [hν₁]; norm_num)
    unfold recG
    exact mul_ne_zero (inv_ne_zero g1) (inv_ne_zero g2)
  simp only [hD, r1, zero_mul, zero_sub, neg_eq_zero] at hz
  have hz2 : recG ν₂ (-1 / 2 - ν₁) = 0 := (mul_eq_zero.1 hz).resolve_left r2
  unfold recG at hz2
  have pole : ∀ u : ℂ, u.re = 0 → (Gamma (u / 2))⁻¹ = 0 → u = 0 := by
    intro u hu h0
    obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).1 (inv_eq_zero.1 h0)
    have hre := congrArg Complex.re hm
    simp [hu] at hre
    subst hre
    simpa using hm
  rcases mul_eq_zero.1 hz2 with h0 | h0
  · have e : (-1 / 2 - ν₁ + 1 / 2 + ν₂) = ν₂ - ν₁ := by ring
    rw [e] at h0
    have := pole _ (by simp [hν₁, hν₂]) h0
    left
    linear_combination this
  · have e : (-1 / 2 - ν₁ + 1 / 2 - ν₂) = -(ν₁ + ν₂) := by ring
    rw [e] at h0
    have := pole _ (by simp [hν₁, hν₂]) h0
    right
    linear_combination -this

/-- **Non-proportional waves differ in some eigenvalue**: two odd Hecke waves that are not proportional on `ℍ` have
different `λ_p` at some prime. On the path: the eigenvalues at primes label the waves up to scale. -/
theorem exists_lam_ne_full {ψ₁ ψ₂ : ℂ → ℂ} {s₁ s₂ : ℂ} {lam₁ lam₂ : ℕ → ℂ}
    (h₁ : HeckeWave ψ₁ s₁ lam₁) (h₂ : HeckeWave ψ₂ s₂ lam₂)
    (hnp : ¬∃ c : ℂ, ∀ z : ℂ, 0 < z.im → ψ₂ z = c * ψ₁ z) : ∃ p : ℕ, p.Prime ∧ lam₁ p ≠ lam₂ p :=
  exists_lam_ne_of_mult multiplicityOne h₁ h₂ hnp

/-- **Distinct basis waves differ in some eigenvalue**: the orthogonal waves of `exists_heckeWave_seq` have, for every two
different indices, different `λ_p` at some prime. -/
theorem exists_lam_ne_basis : ∃ (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    (∀ j, HeckeWave (ψ j) (s j) (lam j)) ∧
    ∀ i j, i ≠ j → ∃ p : ℕ, p.Prime ∧ lam i p ≠ lam j p := by
  obtain ⟨ψ, s, lam, hW, horth⟩ := exists_heckeWave_seq
  exact ⟨ψ, s, lam, hW, fun i j hij =>
    exists_lam_ne_full (hW i) (hW j) (not_proportional_of_orth (hW i) (hW j) (horth i j hij))⟩

end RH.GravityLaw.WaveRamanujan
