import Vendor.Whole.Dec29.DimensionVelocity.Eighth
import Vendor.Whole.Dec29.GLnGalois.Bound

/-!
# Every moment of every view of every shell of `E₈` is round to `σ₀(n)/n^{3/2}`

Tom, 2026-12-29: "Wire the bound: eigenform instances for ΔE₄, ΔE₆, ΔE₈, then every moment's departure is O(d(n)n^(−3/2))".

The departures of the views' moments from round are carried by the level-one cusp forms `Δ` (fourth moment), `Δ, ΔE₄` (sixth) and
`Δ, ΔE₄, ΔE₆, ΔE₈` (eighth): `mean_departure`, `mean_six`, `mean_eight`. Each of these forms spans its cusp space (weights 12, 16, 18, 20
are one-dimensional), so it is a Hecke eigenform, and constantterm/gln's Ramanujan bound applies to it.

* **`hecke_rel_of_span`**: for a level-one cusp form `D` spanning the cusp forms of its weight `k`, with `a(1) = 1`,
  `a(pn) + p^{k−1} a(n/p) = a(p) a(n)` at every prime: `T_p D` is a cusp form of weight `k` (`RH.HeckeTau.heckeMF`), so a multiple of `D`,
  read at `q¹`. This is `RH.HeckeTau.hecke_eigen`'s argument, in every weight.
* **`isEigenform_of_rel`**: such a `D` is an eigenform of kind `.hol (k − 1)` in constantterm/gln's sense, with eigenvalues
  `a(p)/p^{(k−1)/2}`; `RH.GLnGalois.isEigenform_delta`'s argument in every weight. **`isEigenform_deltaE4`**, **`_deltaE6`**,
  **`_deltaE8`**.
* **`abs_le_sigma_of_hecke`**: a real sequence with `x(1) = 1`, Hecke's relation at every prime and `|x(p)| ≤ 2p^{w/2}` has
  `|x(n)| ≤ σ₀(n) n^{w/2}` for every `n ≥ 1`: it is OpenAI's Euler product (`eq_euler_iff`), multiplicative, with
  `x(pᵉ) = Σ_{i ≤ e} αⁱβ^{e−i}`, `|α| = |β| = p^{w/2}` (`norm_eulerCoeff_le`).
* On `EigenformRepresentation` and `RepresentationRamanujan` (constantterm/gln's theorems as named statements, `RH.GLnGalois`):
  **`tauQ_le`**, **`aQ_le`**, **`bQ_le`**, **`cQ_le`**: `|τ(n)| ≤ σ₀(n) n^{11/2}`, `|a(n)| ≤ σ₀(n) n^{15/2}`, `|b(n)| ≤ σ₀(n) n^{17/2}`,
  `|c(n)| ≤ σ₀(n) n^{19/2}`, and **`mean_departure_le`**, **`mean_six_le`**, **`mean_eight_le`**: for every orthogonal projection the
  mean fourth, sixth and eighth powers of the velocity on `S_n` are within `σ₀(n)/(n√n)` times a constant of the view of round.

**What it says.** Each harmonic degree `d` enters the `2m`-th moment as `n^{m − d/2}` times a coefficient of size `n^{(d+3)/2}`, so all
parts are of size `n^{m + 3/2}` and, divided by the round size `n^m σ₃(n) ≥ n^{m+3}`, decay at the one rate `n^{−3/2}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DimensionVelocity

open UpperHalfPlane hiding I
open ModularForm Complex CongruenceSubgroup
open RH.GluedGenus RH.E8Anisotropy RH.LisiTriality
open RH.GLnWaves (Kind IsEigenform)
open RH.HeckeTau (heckeT heckeCoeff hasSum_heckeT heckeMF heckeMF_coeff up down coe_up coe_down hS_of)
open OAI.NumberTheory.Transcendence.Modularity (euler eulerCoeff eq_euler_iff isMultiplicative_euler euler_prime_pow
  eulerCoeff_succ_split eulerCoeff_map)
open scoped MatrixGroups Real

/-! ## 1. A cusp form spanning its space is a Hecke eigenform -/

section Hecke

variable {k : ℕ}

/-- **Hecke's relation for a cusp form that spans its space.** -/
theorem hecke_rel_of_span (hk : 1 ≤ k) (D : CuspForm 𝒮ℒ (k : ℤ))
    (h1 : PowerSeries.coeff 1 (qExpansion 1 ⇑D) = 1)
    (hspan : ∀ g : ModularForm 𝒮ℒ (k : ℤ), PowerSeries.coeff 0 (qExpansion 1 ⇑g) = 0 →
      ∃ c : ℂ, qExpansion 1 ⇑g = c • qExpansion 1 ⇑D)
    (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    PowerSeries.coeff (p * n) (qExpansion 1 ⇑D) +
        (p : ℂ) ^ (k - 1) * (if p ∣ n then PowerSeries.coeff (n / p) (qExpansion 1 ⇑D) else 0) =
      PowerSeries.coeff p (qExpansion 1 ⇑D) * PowerSeries.coeff n (qExpansion 1 ⇑D) := by
  set g := heckeMF (p := p) D hk
  have hgc : ∀ m, PowerSeries.coeff m (qExpansion 1 ⇑g) = PowerSeries.coeff (p * m) (qExpansion 1 ⇑D) +
      (p : ℂ) ^ (k - 1) * (if p ∣ m then PowerSeries.coeff (m / p) (qExpansion 1 ⇑D) else 0) := fun m ↦ by
    rw [heckeMF_coeff]; rfl
  have hz : PowerSeries.coeff 0 (qExpansion 1 ⇑D) = 0 :=
    CuspFormClass.qExpansion_coeff_zero D one_pos one_mem_strictPeriods_SL
  have h0 : PowerSeries.coeff 0 (qExpansion 1 ⇑g) = 0 := by
    rw [hgc]; simp [hz]
  obtain ⟨c, hc⟩ := hspan g h0
  have hcoef : ∀ m, PowerSeries.coeff (p * m) (qExpansion 1 ⇑D) +
      (p : ℂ) ^ (k - 1) * (if p ∣ m then PowerSeries.coeff (m / p) (qExpansion 1 ⇑D) else 0) =
        c * PowerSeries.coeff m (qExpansion 1 ⇑D) := fun m ↦ by
    rw [← hgc, hc, map_smul, smul_eq_mul]
  have hc1 : c = PowerSeries.coeff p (qExpansion 1 ⇑D) := by
    have h := hcoef 1
    rw [if_neg (Nat.Prime.not_dvd_one hp.out), mul_zero, add_zero, mul_one, h1, mul_one] at h
    exact h.symm
  rw [hcoef, hc1]

/-- `T_p D = a(p) D` as functions, from Hecke's relation on the coefficients. -/
theorem heckeT_eq_of_rel (D : CuspForm 𝒮ℒ (k : ℤ)) (p : ℕ) [Fact p.Prime]
    (hrel : ∀ n, PowerSeries.coeff (p * n) (qExpansion 1 ⇑D) +
        (p : ℂ) ^ (k - 1) * (if p ∣ n then PowerSeries.coeff (n / p) (qExpansion 1 ⇑D) else 0) =
      PowerSeries.coeff p (qExpansion 1 ⇑D) * PowerSeries.coeff n (qExpansion 1 ⇑D)) (z : ℍ) :
    heckeT p k ⇑D z = PowerSeries.coeff p (qExpansion 1 ⇑D) * D z := by
  have h1 := hasSum_heckeT (p := p) (k := k) D z
  have h2 := (ModularForm.hasSum_qExpansion D one_pos one_mem_strictPeriods_SL z).mul_left
    (PowerSeries.coeff p (qExpansion 1 ⇑D))
  have hc : ∀ m, heckeCoeff p k D m =
      PowerSeries.coeff p (qExpansion 1 ⇑D) * PowerSeries.coeff m (qExpansion 1 ⇑D) := fun m ↦ by
    rw [heckeCoeff]; exact hrel m
  exact h1.unique (h2.congr_fun fun m ↦ by rw [hc m, smul_eq_mul]; ring)

end Hecke

theorem cuspForm_of_eq' {Γ : Subgroup (GL (Fin 2) ℝ)} {k k' : ℤ} (hΓ : Γ = 𝒮ℒ) (hk : k' = k) (D : CuspForm 𝒮ℒ k) :
    ∃ g : CuspForm Γ k', ⇑g = ⇑D := by
  subst hΓ hk
  exact ⟨D, rfl⟩

/-- **A level-one cusp form with `T_p D = a(p) D` at every prime is an eigenform in constantterm/gln's sense.** -/
theorem isEigenform_of_rel (w : ℕ) (D : CuspForm 𝒮ℒ ((w + 1 : ℕ) : ℤ)) (hne : (⇑D : ℍ → ℂ) ≠ 0)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (z : ℍ), heckeT p (w + 1) ⇑D z = PowerSeries.coeff p (qExpansion 1 ⇑D) * D z) :
    IsEigenform (.hol w) (1 : DirichletCharacter ℂ 1) ⇑D
      (fun p => PowerSeries.coeff p (qExpansion 1 ⇑D) / (√(p : ℝ) : ℂ) ^ w) where
  pos := one_pos
  form := by
    refine ⟨cuspForm_of_eq' RH.GLnGalois.gamma1_one (by push_cast; ring) D, fun γ _ z => ?_⟩
    rw [Subsingleton.elim (((γ 1 1 : ℤ)) : ZMod 1) 1, map_one, one_mul]
    exact hS_of (k := w + 1) D γ z
  ne := hne
  eigen p hp _ := by
    have : Fact p.Prime := ⟨hp⟩
    funext z
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have e1 : (ofComplex ((p : ℂ) * z) : ℍ) = up p z := by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa using mul_pos hp0 z.im_pos)]
      rfl
    have e2 : ∀ j : ℕ, (ofComplex (((z : ℂ) + j) / p) : ℍ) = down p (j : ℤ) z := fun j => by
      ext
      rw [ofComplex_apply_of_im_pos (by simpa [Complex.div_natCast_im] using div_pos z.im_pos hp0)]
      simp [coe_down]
    have h := hT p z
    rw [heckeT, Nat.add_sub_cancel] at h
    rw [RH.GLnWaves.hecke, Subsingleton.elim ((p : ℕ) : ZMod 1) 1, map_one, one_mul, e1]
    simp only [e2, Kind.k, Pi.smul_apply, smul_eq_mul]
    rw [show (w : ℤ) + 1 - 1 = (w : ℤ) by ring, zpow_natCast, zpow_natCast,
      show (PowerSeries.coeff p (qExpansion 1 ⇑D) / (√(p : ℝ) : ℂ) ^ w) * D z =
        (PowerSeries.coeff p (qExpansion 1 ⇑D) * D z) / (√(p : ℝ) : ℂ) ^ w by ring, ← h]
    congr 1
    rw [div_eq_inv_mul]

/-! ## 2. `ΔE₄`, `ΔE₆`, `ΔE₈` span their spaces -/

theorem span_deltaE4 (g : ModularForm 𝒮ℒ ((16 : ℕ) : ℤ)) (h0 : PowerSeries.coeff 0 (qExpansion 1 ⇑g) = 0) :
    ∃ c : ℂ, qExpansion 1 ⇑g = c • qExpansion 1 ⇑HarmTheta.deltaE4 := by
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul g h0
  set G := CuspForm.discriminantEquiv (ModularForm.toCuspForm g h0)
  set g4 : ModularForm 𝒮ℒ 4 := ModularForm.mcast (by norm_num) G
  have hrank : Module.finrank ℂ (ModularForm 𝒮ℒ 4) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_four_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ HarmTheta.E4_ne_zero).mp hrank g4
  have hfun : (⇑G : ℍ → ℂ) = c • ⇑ModularForm.E₄ := by
    have : (⇑g4 : ℍ → ℂ) = ⇑G := rfl
    rw [← this, ← hc]
    rfl
  refine ⟨c, ?_⟩
  rw [hq, hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, HarmTheta.qExpansion_deltaE4, mul_smul_comm]

theorem span_deltaE6 (g : ModularForm 𝒮ℒ ((18 : ℕ) : ℤ)) (h0 : PowerSeries.coeff 0 (qExpansion 1 ⇑g) = 0) :
    ∃ c : ℂ, qExpansion 1 ⇑g = c • qExpansion 1 ⇑HarmTheta.deltaE6 := by
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul g h0
  set G := CuspForm.discriminantEquiv (ModularForm.toCuspForm g h0)
  set g6 : ModularForm 𝒮ℒ 6 := ModularForm.mcast (by norm_num) G
  have hrank : Module.finrank ℂ (ModularForm 𝒮ℒ 6) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_six_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ HarmTheta.E6_ne_zero).mp hrank g6
  have hfun : (⇑G : ℍ → ℂ) = c • ⇑ModularForm.E₆ := by
    have : (⇑g6 : ℍ → ℂ) = ⇑G := rfl
    rw [← this, ← hc]
    rfl
  refine ⟨c, ?_⟩
  rw [hq, hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, HarmTheta.qExpansion_deltaE6, mul_smul_comm]

theorem span_deltaE8 (g : ModularForm 𝒮ℒ ((20 : ℕ) : ℤ)) (h0 : PowerSeries.coeff 0 (qExpansion 1 ⇑g) = 0) :
    ∃ c : ℂ, qExpansion 1 ⇑g = c • qExpansion 1 ⇑HarmTheta.deltaE8 := by
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul g h0
  set G := CuspForm.discriminantEquiv (ModularForm.toCuspForm g h0)
  set g8 : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by norm_num) G
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ HarmTheta.E8_ne_zero).mp RH.Doubling.finrank_weight_eight g8
  have hfun : (⇑G : ℍ → ℂ) = c • ⇑RH.Doubling.E8 := by
    have : (⇑g8 : ℍ → ℂ) = ⇑G := rfl
    rw [← this, ← hc]
    rfl
  refine ⟨c, ?_⟩
  rw [hq, hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, HarmTheta.qExpansion_deltaE8, mul_smul_comm]

/-! ## 3. The three eigenforms -/

/-- **`T_p(ΔE₄) = a(p) ΔE₄`**, coefficientwise. -/
theorem hecke_deltaE4 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    HarmTheta.aDE (p * n) + (p : ℂ) ^ 15 * (if p ∣ n then HarmTheta.aDE (n / p) else 0) =
      HarmTheta.aDE p * HarmTheta.aDE n :=
  hecke_rel_of_span (k := 16) (by norm_num) HarmTheta.deltaE4 HarmTheta.aDE_one span_deltaE4 p n

/-- **`T_p(ΔE₆) = b(p) ΔE₆`**, coefficientwise. -/
theorem hecke_deltaE6 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    HarmTheta.bDE (p * n) + (p : ℂ) ^ 17 * (if p ∣ n then HarmTheta.bDE (n / p) else 0) =
      HarmTheta.bDE p * HarmTheta.bDE n :=
  hecke_rel_of_span (k := 18) (by norm_num) HarmTheta.deltaE6 HarmTheta.bDE_one span_deltaE6 p n

/-- **`T_p(ΔE₈) = c(p) ΔE₈`**, coefficientwise. -/
theorem hecke_deltaE8 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    HarmTheta.cDE (p * n) + (p : ℂ) ^ 19 * (if p ∣ n then HarmTheta.cDE (n / p) else 0) =
      HarmTheta.cDE p * HarmTheta.cDE n :=
  hecke_rel_of_span (k := 20) (by norm_num) HarmTheta.deltaE8 HarmTheta.cDE_one span_deltaE8 p n

theorem ne_zero_of_coeff_one {k : ℤ} (D : CuspForm 𝒮ℒ k) (h1 : PowerSeries.coeff 1 (qExpansion 1 ⇑D) = 1) :
    (⇑D : ℍ → ℂ) ≠ 0 := fun h => by
  rw [h] at h1
  simp [UpperHalfPlane.qExpansion_zero] at h1

/-- **`ΔE₄` is an eigenform of weight 16 in constantterm/gln's sense**, eigenvalues `a(p)/p^{15/2}`. -/
theorem isEigenform_deltaE4 : IsEigenform (.hol 15) (1 : DirichletCharacter ℂ 1) ⇑HarmTheta.deltaE4
    (fun p => HarmTheta.aDE p / (√(p : ℝ) : ℂ) ^ 15) :=
  isEigenform_of_rel 15 HarmTheta.deltaE4 (ne_zero_of_coeff_one _ HarmTheta.aDE_one) fun p _ z =>
    heckeT_eq_of_rel (k := 16) HarmTheta.deltaE4 p (hecke_deltaE4 p) z

/-- **`ΔE₆` is an eigenform of weight 18 in constantterm/gln's sense**, eigenvalues `b(p)/p^{17/2}`. -/
theorem isEigenform_deltaE6 : IsEigenform (.hol 17) (1 : DirichletCharacter ℂ 1) ⇑HarmTheta.deltaE6
    (fun p => HarmTheta.bDE p / (√(p : ℝ) : ℂ) ^ 17) :=
  isEigenform_of_rel 17 HarmTheta.deltaE6 (ne_zero_of_coeff_one _ HarmTheta.bDE_one) fun p _ z =>
    heckeT_eq_of_rel (k := 18) HarmTheta.deltaE6 p (hecke_deltaE6 p) z

/-- **`ΔE₈` is an eigenform of weight 20 in constantterm/gln's sense**, eigenvalues `c(p)/p^{19/2}`. -/
theorem isEigenform_deltaE8 : IsEigenform (.hol 19) (1 : DirichletCharacter ℂ 1) ⇑HarmTheta.deltaE8
    (fun p => HarmTheta.cDE p / (√(p : ℝ) : ℂ) ^ 19) :=
  isEigenform_of_rel 19 HarmTheta.deltaE8 (ne_zero_of_coeff_one _ HarmTheta.cDE_one) fun p _ z =>
    heckeT_eq_of_rel (k := 20) HarmTheta.deltaE8 p (hecke_deltaE8 p) z

/-! ## 4. From the primes to every `n` -/

/-- `eulerCoeff (α + β) (αβ) e = Σ_{i ≤ e} αⁱ β^{e−i}`. -/
theorem eulerCoeff_eq_sum' (α β : ℂ) : ∀ e : ℕ,
    eulerCoeff (α + β) (α * β) e = ∑ i ∈ Finset.range (e + 1), α ^ i * β ^ (e - i)
  | 0 => by simp
  | e + 1 => by
    rw [add_comm α β, mul_comm α β, eulerCoeff_succ_split, ← mul_comm α β, ← add_comm α β,
      eulerCoeff_eq_sum' α β e, Finset.sum_range_succ (fun i => α ^ i * β ^ (e + 1 - i)) (e + 1), Nat.sub_self,
      pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), pow_succ]
    ring

/-- **Inside `t² ≤ 4d` the coefficients of `1/(1 − tX + dX²)` grow at most like `(e + 1) d^{e/2}`.** -/
theorem abs_eulerCoeff_le {t d : ℝ} (hd : 0 < d) (ht : t ^ 2 ≤ 4 * d) (e : ℕ) :
    |eulerCoeff t d e| ≤ (e + 1) * √d ^ e := by
  set s := √(d - t ^ 2 / 4)
  have hs2 : s ^ 2 = d - t ^ 2 / 4 := Real.sq_sqrt (by linarith)
  set α : ℂ := (t / 2 : ℝ) + (s : ℂ) * Complex.I
  set β : ℂ := (t / 2 : ℝ) - (s : ℂ) * Complex.I
  have hsum : α + β = ((t : ℝ) : ℂ) := by simp only [α, β]; push_cast; ring
  have hprod : α * β = ((d : ℝ) : ℂ) := by
    simp only [α, β]
    have : (s : ℂ) ^ 2 = ((d - t ^ 2 / 4 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, hs2]
    push_cast at this ⊢
    linear_combination this - (s : ℂ) ^ 2 * Complex.I_sq
  have hnα : ‖α‖ = √d := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [α, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im]
    nlinarith [hs2]
  have hnβ : ‖β‖ = √d := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [β, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.mul_im]
    nlinarith [hs2]
  have hmap : ((eulerCoeff t d e : ℝ) : ℂ) = ∑ i ∈ Finset.range (e + 1), α ^ i * β ^ (e - i) := by
    rw [← eulerCoeff_eq_sum', hsum, hprod]
    exact eulerCoeff_map Complex.ofRealHom t d e
  have hn : |eulerCoeff t d e| = ‖∑ i ∈ Finset.range (e + 1), α ^ i * β ^ (e - i)‖ := by
    rw [← hmap, Complex.norm_real, Real.norm_eq_abs]
  rw [hn]
  calc ‖∑ i ∈ Finset.range (e + 1), α ^ i * β ^ (e - i)‖ ≤ ∑ i ∈ Finset.range (e + 1), ‖α ^ i * β ^ (e - i)‖ :=
        norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (e + 1), √d ^ e := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [norm_mul, norm_pow, norm_pow, hnα, hnβ, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    _ = (e + 1) * √d ^ e := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- A multiplicative function bounded by another at every prime power is bounded by it everywhere. -/
theorem le_of_prime_pow {f g : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hf0 : ∀ n, 0 ≤ f n) (hpp : ∀ p e : ℕ, p.Prime → f (p ^ e) ≤ g (p ^ e)) {n : ℕ} (hn : n ≠ 0) : f n ≤ g n := by
  rw [hf.multiplicative_factorization f hn, hg.multiplicative_factorization g hn]
  exact Finset.prod_le_prod (fun p _ => hf0 _) fun p hp => hpp p _ (Nat.prime_of_mem_primeFactors hp)

/-- `√(xᵏ) = (√x)ᵏ`. -/
theorem sqrt_pow' (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : √(x ^ k) = √x ^ k := by
  rw [show x ^ k = (√x ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx], Real.sqrt_sq (by positivity)]

/-- **Deligne's bound at the primes gives the divisor bound at every `n`.** A real sequence with `x(1) = 1`, Hecke's relation
`x(p) x(n) = x(pn) + p^w x(n/p)` at every prime and `|x(p)| ≤ 2 p^{w/2}` has `|x(n)| ≤ σ₀(n) n^{w/2}`. -/
theorem abs_le_sigma_of_hecke (w : ℕ) (x : ℕ → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 1)
    (hrel : ∀ p : ℕ, p.Prime → ∀ n : ℕ, x p * x n = x (p * n) + (p : ℝ) ^ w * (if p ∣ n then x (n / p) else 0))
    (hbd : ∀ p : ℕ, p.Prime → |x p| ≤ 2 * √(p : ℝ) ^ w) {n : ℕ} (hn : n ≠ 0) :
    |x n| ≤ (ArithmeticFunction.sigma 0 n : ℝ) * √(n : ℝ) ^ w := by
  set a : ArithmeticFunction ℝ := ⟨x, h0⟩
  have ha : a = euler (fun p : Nat.Primes => x p) (fun p => ((p : ℕ) : ℝ) ^ w) :=
    (eq_euler_iff _ _ a).mpr ⟨h1, fun p n => hrel p.val p.prop n⟩
  have hmul : a.IsMultiplicative := ha ▸ isMultiplicative_euler _ _
  set f : ArithmeticFunction ℝ := ⟨fun n => |x n|, by simp [h0]⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f, h1], fun {m n} hmn => ?_⟩
    show |x (m * n)| = |x m| * |x n|
    have := hmul.map_mul_of_coprime hmn
    change x (m * n) = x m * x n at this
    rw [this, abs_mul]
  set g : ArithmeticFunction ℝ := ⟨fun n => (ArithmeticFunction.sigma 0 n : ℝ) * √(n : ℝ) ^ w, by simp⟩
  have hg : g.IsMultiplicative := by
    refine ⟨by simp [g], fun {m n} hmn => ?_⟩
    show (ArithmeticFunction.sigma 0 (m * n) : ℝ) * √((m * n : ℕ) : ℝ) ^ w =
      ((ArithmeticFunction.sigma 0 m : ℝ) * √(m : ℝ) ^ w) * ((ArithmeticFunction.sigma 0 n : ℝ) * √(n : ℝ) ^ w)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hmn, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg m), mul_pow]
    ring
  have hpp : ∀ p e : ℕ, p.Prime → f (p ^ e) ≤ g (p ^ e) := by
    intro p e hp
    show |x (p ^ e)| ≤ (ArithmeticFunction.sigma 0 (p ^ e) : ℝ) * √((p ^ e : ℕ) : ℝ) ^ w
    have hx : x (p ^ e) = eulerCoeff (x p) ((p : ℝ) ^ w) e := by
      have := congrArg (fun F : ArithmeticFunction ℝ => F (p ^ e)) ha
      simpa [a] using this.trans (euler_prime_pow _ _ ⟨p, hp⟩ e)
    have hp0 : (0 : ℝ) < (p : ℝ) ^ w := pow_pos (by exact_mod_cast hp.pos) w
    have ht : (x p) ^ 2 ≤ 4 * (p : ℝ) ^ w := by
      have h2 : |x p| ^ 2 ≤ (2 * √(p : ℝ) ^ w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd p hp) 2
      rw [sq_abs] at h2
      calc (x p) ^ 2 ≤ (2 * √(p : ℝ) ^ w) ^ 2 := h2
        _ = 4 * (√(p : ℝ) ^ 2) ^ w := by ring
        _ = 4 * (p : ℝ) ^ w := by rw [Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [hx, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    refine (abs_eulerCoeff_le hp0 ht e).trans (le_of_eq ?_)
    rw [sqrt_pow' _ (Nat.cast_nonneg p), Nat.cast_pow, sqrt_pow' _ (Nat.cast_nonneg p), ← pow_mul, ← pow_mul, mul_comm w e]
    push_cast
    ring
  exact le_of_prime_pow hf hg (fun n => abs_nonneg _) hpp hn

/-! ## 5. Deligne's bound for `τ`, `ΔE₄`, `ΔE₆`, `ΔE₈`, and the moments of the views -/

open RH.GLnGalois (EigenformRepresentation RepresentationRamanujan eigenvalue_le_two)

/-- From constantterm/gln's bound in the unitary normalisation to the classical one. -/
theorem abs_le_of_norm_div_le {x : ℝ} {c : ℂ} (hc : (x : ℂ) = c) {p w : ℕ} (hp : 0 < p)
    (h : ‖c / (√(p : ℝ) : ℂ) ^ w‖ ≤ 2) : |x| ≤ 2 * √(p : ℝ) ^ w := by
  have hs : (0 : ℝ) < √(p : ℝ) ^ w := pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hp)) w
  rw [← hc, norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hs] at h
  exact h

/-- A rational sequence whose complex image satisfies Hecke's relation satisfies it in `ℝ`. -/
theorem real_rel {q : ℕ → ℚ} {c : ℕ → ℂ} (hq : ∀ n, ((q n : ℚ) : ℂ) = c n) {p w : ℕ}
    (h : ∀ n, c (p * n) + (p : ℂ) ^ w * (if p ∣ n then c (n / p) else 0) = c p * c n) (n : ℕ) :
    (q p : ℝ) * (q n : ℝ) = (q (p * n) : ℝ) + (p : ℝ) ^ w * (if p ∣ n then (q (n / p) : ℝ) else 0) := by
  have h' := h n
  simp only [← hq] at h'
  by_cases hpn : p ∣ n
  · simp only [hpn, if_true] at h' ⊢
    exact_mod_cast h'.symm
  · simp only [hpn, if_false, mul_zero, add_zero] at h' ⊢
    exact_mod_cast h'.symm

theorem not_dvd_one_of_prime {p : ℕ} (hp : p.Prime) : ¬p ∣ 1 := fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)

theorem tauQ_zero : tauQ 0 = 0 := by
  have h := tauQ_hecke 0
  rw [RH.HeckeTau.tau_zero] at h
  exact_mod_cast h

theorem aQ_zero : aQ 0 = 0 := by
  have h := aQ_eq 0
  rw [HarmTheta.aDE, CuspFormClass.qExpansion_coeff_zero HarmTheta.deltaE4 one_pos one_mem_strictPeriods_SL] at h
  exact_mod_cast h

theorem bQ_zero : bQ 0 = 0 := by
  have h := bQ_eq 0
  rw [HarmTheta.bDE, CuspFormClass.qExpansion_coeff_zero HarmTheta.deltaE6 one_pos one_mem_strictPeriods_SL] at h
  exact_mod_cast h

theorem cQ_zero : cQ 0 = 0 := by
  have h := cQ_eq 0
  rw [HarmTheta.cDE, CuspFormClass.qExpansion_coeff_zero HarmTheta.deltaE8 one_pos one_mem_strictPeriods_SL] at h
  exact_mod_cast h

section Bounds

variable (hR : EigenformRepresentation) (hT : RepresentationRamanujan)
include hR hT

/-- **`|τ(n)| ≤ σ₀(n) n^{11/2}`** for every `n ≥ 1`. -/
theorem tauQ_le {n : ℕ} (hn : n ≠ 0) : |(tauQ n : ℝ)| ≤ (ArithmeticFunction.sigma 0 n : ℝ) * √(n : ℝ) ^ 11 := by
  refine abs_le_sigma_of_hecke 11 (fun n => (tauQ n : ℝ)) (by simp [tauQ_zero]) (by simp [tauQ_one])
    (fun p hp m => ?_) (fun p hp => ?_) hn
  · have : Fact p.Prime := ⟨hp⟩
    exact real_rel tauQ_hecke (RH.HeckeTau.hecke_eigen p) m
  · have h := eigenvalue_le_two hR hT RH.GLnGalois.isEigenform_delta hp (not_dvd_one_of_prime hp)
    exact abs_le_of_norm_div_le (by rw [Complex.ofReal_ratCast, tauQ_hecke]) hp.pos h

/-- **`|a(n)| ≤ σ₀(n) n^{15/2}`**, `a` the coefficients of `ΔE₄`. -/
theorem aQ_le {n : ℕ} (hn : n ≠ 0) : |(aQ n : ℝ)| ≤ (ArithmeticFunction.sigma 0 n : ℝ) * √(n : ℝ) ^ 15 := by
  refine abs_le_sigma_of_hecke 15 (fun n => (aQ n : ℝ)) (by simp [aQ_zero]) (by simp [aQ_values.1])
    (fun p hp m => ?_) (fun p hp => ?_) hn
  · have : Fact p.Prime := ⟨hp⟩
    exact real_rel aQ_eq (hecke_deltaE4 p) m
  · have h := eigenvalue_le_two hR hT isEigenform_deltaE4 hp (not_dvd_one_of_prime hp)
    exact abs_le_of_norm_div_le (by rw [Complex.ofReal_ratCast, aQ_eq]) hp.pos h

/-- **`|b(n)| ≤ σ₀(n) n^{17/2}`**, `b` the coefficients of `ΔE₆`. -/
theorem bQ_le {n : ℕ} (hn : n ≠ 0) : |(bQ n : ℝ)| ≤ (ArithmeticFunction.sigma 0 n : ℝ) * √(n : ℝ) ^ 17 := by
  refine abs_le_sigma_of_hecke 17 (fun n => (bQ n : ℝ)) (by simp [bQ_zero]) (by simp [bQ_values.1])
    (fun p hp m => ?_) (fun p hp => ?_) hn
  · have : Fact p.Prime := ⟨hp⟩
    exact real_rel bQ_eq (hecke_deltaE6 p) m
  · have h := eigenvalue_le_two hR hT isEigenform_deltaE6 hp (not_dvd_one_of_prime hp)
    exact abs_le_of_norm_div_le (by rw [Complex.ofReal_ratCast, bQ_eq]) hp.pos h

/-- **`|c(n)| ≤ σ₀(n) n^{19/2}`**, `c` the coefficients of `ΔE₈`. -/
theorem cQ_le {n : ℕ} (hn : n ≠ 0) : |(cQ n : ℝ)| ≤ (ArithmeticFunction.sigma 0 n : ℝ) * √(n : ℝ) ^ 19 := by
  refine abs_le_sigma_of_hecke 19 (fun n => (cQ n : ℝ)) (by simp [cQ_zero]) (by simp [cQ_values.1])
    (fun p hp m => ?_) (fun p hp => ?_) hn
  · have : Fact p.Prime := ⟨hp⟩
    exact real_rel cQ_eq (hecke_deltaE8 p) m
  · have h := eigenvalue_le_two hR hT isEigenform_deltaE8 hp (not_dvd_one_of_prime hp)
    exact abs_le_of_norm_div_le (by rw [Complex.ofReal_ratCast, cQ_eq]) hp.pos h

end Bounds

/-- `σ₃(n) ≥ n³`. -/
theorem pow_three_le_sigma {n : ℕ} (hn : n ≠ 0) : (n : ℝ) ^ 3 ≤ (ArithmeticFunction.sigma 3 n : ℝ) := by
  have h : n ^ 3 ≤ ArithmeticFunction.sigma 3 n := by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.single_le_sum (f := fun d => d ^ 3) (fun d _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)
  exact_mod_cast h

/-- **A coefficient of size `σ₀(n) n^{m + 3/2}`, over the round size `n^m σ₃(n)`, is at most `σ₀(n)/(n√n)`.** -/
theorem div_bound (m : ℕ) {n : ℕ} (hn : n ≠ 0) {x s : ℝ} (hs : 0 ≤ s) (hx : |x| ≤ s * √(n : ℝ) ^ (2 * m + 3)) :
    |x / ((n : ℝ) ^ m * (ArithmeticFunction.sigma 3 n : ℝ))| ≤ s / (n * √(n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsq : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hσ := pow_three_le_sigma hn
  have hpow : √(n : ℝ) ^ (2 * m + 3) = (n : ℝ) ^ (m + 1) * √(n : ℝ) := by
    rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul, Real.sq_sqrt hn0.le]
  have hden : 0 < (n : ℝ) ^ m * (ArithmeticFunction.sigma 3 n : ℝ) :=
    mul_pos (pow_pos hn0 m) (lt_of_lt_of_le (pow_pos hn0 3) hσ)
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (mul_pos hn0 hsq)]
  calc |x| * (n * √(n : ℝ)) ≤ s * √(n : ℝ) ^ (2 * m + 3) * (n * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
    _ = s * (n : ℝ) ^ (m + 1) * n * (√(n : ℝ) * √(n : ℝ)) := by rw [hpow]; ring
    _ = s * ((n : ℝ) ^ m * (n : ℝ) ^ 3) := by rw [Real.mul_self_sqrt hn0.le]; ring
    _ ≤ s * ((n : ℝ) ^ m * (ArithmeticFunction.sigma 3 n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ (by positivity)) hs

section Moments

variable (hR : EigenformRepresentation) (hT : RepresentationRamanujan)
include hR hT

/-- **The fourth moment of every view of shell `n` is round to `σ₀(n)/(n√n)`** times the view's departure on the roots. -/
theorem mean_departure_le {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} (hn : n ≠ 0) :
    |(∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 4) / (e8ShellDbl n).card - rndV P| ≤
      (ArithmeticFunction.sigma 0 n : ℝ) / (n * √(n : ℝ)) * |(∑ y ∈ e8ShellDbl 1, vel P (yR y) ^ 4) / 240 - rndV P| := by
  rw [mean_departure hP hn, abs_mul]
  exact mul_le_mul_of_nonneg_right (div_bound 4 hn (Nat.cast_nonneg _) (tauQ_le hR hT hn)) (abs_nonneg _)

/-- **The sixth moment of every view of shell `n` is round to `σ₀(n)/(n√n)`.** -/
theorem mean_six_le {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} (hn : n ≠ 0) :
    |(∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 6) / (e8ShellDbl n).card - R6V P| ≤
      (ArithmeticFunction.sigma 0 n : ℝ) / (n * √(n : ℝ)) * ((|X6 P| + |Y6 P|) / 240) := by
  rw [mean_six hP hn]
  have h1 := div_bound 4 hn (Nat.cast_nonneg _) (tauQ_le hR hT hn)
  have h2 := div_bound 6 hn (Nat.cast_nonneg _) (aQ_le hR hT hn)
  set e := (ArithmeticFunction.sigma 0 n : ℝ) / (n * √(n : ℝ))
  calc _ ≤ |(tauQ n : ℝ) / (n ^ 4 * ArithmeticFunction.sigma 3 n) * (X6 P / 240)| +
        |(aQ n : ℝ) / (n ^ 6 * ArithmeticFunction.sigma 3 n) * (Y6 P / 240)| := abs_add_le _ _
    _ = |(tauQ n : ℝ) / (n ^ 4 * ArithmeticFunction.sigma 3 n)| * (|X6 P| / 240) +
        |(aQ n : ℝ) / (n ^ 6 * ArithmeticFunction.sigma 3 n)| * (|Y6 P| / 240) := by
        rw [abs_mul, abs_mul, abs_div (X6 P), abs_div (Y6 P), abs_of_pos (by norm_num : (0 : ℝ) < 240)]
    _ ≤ e * (|X6 P| / 240) + e * (|Y6 P| / 240) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (div_nonneg (abs_nonneg _) (by norm_num)))
          (mul_le_mul_of_nonneg_right h2 (div_nonneg (abs_nonneg _) (by norm_num)))
    _ = e * ((|X6 P| + |Y6 P|) / 240) := by ring

/-- **The eighth moment of every view of shell `n` is round to `σ₀(n)/(n√n)`**: all four parts, `τ`, `ΔE₄`, `ΔE₆`, `ΔE₈`, decay at the
same rate. -/
theorem mean_eight_le {P : Matrix (Fin 8) (Fin 8) ℝ} (hP : IsOrthProj P) {n : ℕ} (hn : n ≠ 0) :
    |(∑ y ∈ e8ShellDbl n, vel P (yR y) ^ 8) / (e8ShellDbl n).card - R8V P| ≤
      (ArithmeticFunction.sigma 0 n : ℝ) / (n * √(n : ℝ)) * ((|X8 P| + |Y8 P| + |Z8 P| + |U8 P|) / 240) := by
  rw [mean_eight hP hn]
  have h1 := div_bound 4 hn (Nat.cast_nonneg _) (tauQ_le hR hT hn)
  have h2 := div_bound 6 hn (Nat.cast_nonneg _) (aQ_le hR hT hn)
  have h3 := div_bound 7 hn (Nat.cast_nonneg _) (bQ_le hR hT hn)
  have h4 := div_bound 8 hn (Nat.cast_nonneg _) (cQ_le hR hT hn)
  set e := (ArithmeticFunction.sigma 0 n : ℝ) / (n * √(n : ℝ))
  have h240 : (0 : ℝ) < 240 := by norm_num
  calc _ ≤ |(tauQ n : ℝ) / (n ^ 4 * ArithmeticFunction.sigma 3 n) * (X8 P / 240)| +
        |(aQ n : ℝ) / (n ^ 6 * ArithmeticFunction.sigma 3 n) * (Y8 P / 240)| +
        |(bQ n : ℝ) / (n ^ 7 * ArithmeticFunction.sigma 3 n) * (Z8 P / 240)| +
        |(cQ n : ℝ) / (n ^ 8 * ArithmeticFunction.sigma 3 n) * (U8 P / 240)| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ = |(tauQ n : ℝ) / (n ^ 4 * ArithmeticFunction.sigma 3 n)| * (|X8 P| / 240) +
        |(aQ n : ℝ) / (n ^ 6 * ArithmeticFunction.sigma 3 n)| * (|Y8 P| / 240) +
        |(bQ n : ℝ) / (n ^ 7 * ArithmeticFunction.sigma 3 n)| * (|Z8 P| / 240) +
        |(cQ n : ℝ) / (n ^ 8 * ArithmeticFunction.sigma 3 n)| * (|U8 P| / 240) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div (X8 P), abs_div (Y8 P), abs_div (Z8 P), abs_div (U8 P),
          abs_of_pos h240]
    _ ≤ e * (|X8 P| / 240) + e * (|Y8 P| / 240) + e * (|Z8 P| / 240) + e * (|U8 P| / 240) :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (div_nonneg (abs_nonneg _) h240.le))
          (mul_le_mul_of_nonneg_right h2 (div_nonneg (abs_nonneg _) h240.le)))
          (mul_le_mul_of_nonneg_right h3 (div_nonneg (abs_nonneg _) h240.le)))
          (mul_le_mul_of_nonneg_right h4 (div_nonneg (abs_nonneg _) h240.le))
    _ = e * ((|X8 P| + |Y8 P| + |Z8 P| + |U8 P|) / 240) := by ring

end Moments

end RH.DimensionVelocity
