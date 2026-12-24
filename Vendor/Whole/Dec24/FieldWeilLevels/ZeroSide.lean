import Vendor.Whole.Dec24.FieldWeilLevels.Hadamard
import Vendor.Whole.Dec24.FieldWeilLevels.WindowB

/-!
# The zero side of the explicit formula on windows, for `Ξ` of the shape of `ξ`

The thesis's zero-side swap and zero-line collapse (`Vendor/Whole/Nov05/EFBridge.lean`) with `ξ` replaced by any `Ξ`
with `ZeroData Ξ`: `Σ_ρ m_ρ log(2 + ‖ρ‖)/‖ρ‖² < ∞`, the swap of the vertical integral with the zero series, the reflection
`ρ ↦ 1 − ρ` of the zeros with their multiplicities, the constant `B = −½ Σ_ρ m_ρ (1/ρ + 1/(1 − ρ))`, and the collapse
`B·I₀ + Σ_ρ m_ρ ∫ M(σ+iτ)(1/(s − ρ) + 1/ρ) dτ = π Σ_ρ m_ρ Z_g(ρ)`. On the proof path it is the zero side of the explicit
formula on windows of `L(s, χ₋₄)`, `L(s, χ₋₃)`, `L(s, χ₅)`.
-/

set_option autoImplicit false

section
namespace RH.FieldWeilLevels.Xi
open RH.Thesis

variable (Ξ : ℂ → ℂ) [RH.FieldWeilLevels.Xi.ZeroData Ξ]

open MeasureTheory Complex Filter
open RH.Thesis RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.GuinandWeil
noncomputable instance instCountableXiZeros : Countable (XiZeros Ξ) := (xiZeroSet_countable Ξ).to_subtype

/-- The per-zero integrand of the zero-side swap: the window transform on the
vertical line `Re = σ` times the `ρ`-summand of `ξ′/ξ`'s zero series. -/
noncomputable def zeroTerm (g : ℝ → ℝ) (σ : ℝ) (u : (XiZeros Ξ)) : ℝ → ℂ :=
  fun τ => mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
    (((xiDivisor Ξ) u.val : ℂ) *
      (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val))

/-- Each zero term is integrable in `τ`: the window's `C/(1+τ²)` decay against
the bounded factor `1/(s−ρ)+1/ρ` (bounded because the line `Re = σ` avoids the
zero, so `‖s−ρ‖ ≥ |σ−ρ.re| > 0`). -/
lemma zeroTerm_integrable
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : ∀ u : (XiZeros Ξ), (u.val).re ≠ σ) (u : (XiZeros Ξ)) :
    Integrable ((zeroTerm Ξ) g σ u) := by
  obtain ⟨C, hC⟩ := mellinWindow_decay x hx g hg σ
  set δ : ℝ := |σ - (u.val).re| with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]; exact abs_pos.mpr (sub_ne_zero.mpr (hσ u).symm)
  have hsu_ne : ∀ τ : ℝ, (σ : ℂ) + (τ : ℂ) * Complex.I - u.val ≠ 0 := by
    intro τ h
    apply hσ u
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, mul_zero, mul_one,
      sub_zero, add_zero] at hre
    linarith
  have hden_cont : Continuous (fun τ : ℝ => ((xiDivisor Ξ) u.val : ℂ) *
      (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val)) := by
    refine continuous_const.mul (Continuous.add ?_ continuous_const)
    exact Continuous.div continuous_const (by fun_prop) hsu_ne
  have hcont : Continuous ((zeroTerm Ξ) g σ u) :=
    (mellinWindow_vertical_continuous x g hg σ).mul hden_cont
  set Bu : ℝ := ‖((xiDivisor Ξ) u.val : ℂ)‖ * (1 / δ + 1 / ‖u.val‖) with hBudef
  have hbound : ∀ τ : ℝ, ‖(zeroTerm Ξ) g σ u τ‖ ≤ (C * Bu) / (1 + τ ^ 2) := by
    intro τ
    have hδle : δ ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I - u.val‖ := by
      have hre : (((σ : ℂ) + (τ : ℂ) * Complex.I - u.val)).re = σ - (u.val).re := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      calc δ = |(((σ : ℂ) + (τ : ℂ) * Complex.I - u.val)).re| := by rw [hre, hδdef]
        _ ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I - u.val‖ := Complex.abs_re_le_norm _
    have hden_bd : ‖((xiDivisor Ξ) u.val : ℂ) *
        (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val)‖ ≤ Bu := by
      rw [norm_mul, hBudef]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val‖
          ≤ ‖(1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val)‖ + ‖(1 : ℂ) / u.val‖ :=
            norm_add_le _ _
        _ = 1 / ‖(σ : ℂ) + (τ : ℂ) * Complex.I - u.val‖ + 1 / ‖u.val‖ := by
            rw [norm_div, norm_div, norm_one]
        _ ≤ 1 / δ + 1 / ‖u.val‖ :=
            add_le_add (one_div_le_one_div_of_le hδpos hδle) le_rfl
    have hCnn : 0 ≤ C / (1 + τ ^ 2) := le_trans (norm_nonneg _) (hC τ)
    calc ‖(zeroTerm Ξ) g σ u τ‖
        = ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            ‖((xiDivisor Ξ) u.val : ℂ) *
              (1 / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val)‖ := by
          simp only [zeroTerm, norm_mul]
      _ ≤ (C / (1 + τ ^ 2)) * Bu :=
          mul_le_mul (hC τ) hden_bd (norm_nonneg _) hCnn
      _ = (C * Bu) / (1 + τ ^ 2) := by ring
  refine Integrable.mono' (g := fun τ => (C * Bu) / (1 + τ ^ 2)) ?_
    hcont.aestronglyMeasurable (ae_of_all _ hbound)
  have hrw : (fun τ : ℝ => (C * Bu) / (1 + τ ^ 2)) = fun τ : ℝ => (C * Bu) * (1 + τ ^ 2)⁻¹ := by
    funext τ; rw [div_eq_mul_inv]
  rw [hrw]
  exact integrable_inv_one_add_sq.const_mul (C * Bu)

/-- **Weighted square-summability with a `log` factor**:
`Σ_ρ m_ρ·log(2+‖ρ‖)/‖ρ‖² < ∞`. The exact dyadic bucket argument of
`(xiZeros_summable_divisor_inv_sq Ξ)`, with the extra `log(2+‖ρ‖) ≤ (σ(ρ)+2)·log 2`
factor per bucket (`σ(ρ) = Nat.log 2 ⌊‖ρ‖⌋₊`), so the comparison series becomes
`Σ (n+2)(n+1)(1/2)ⁿ` (still convergent). This is what the per-zero `L¹`-in-`τ`
estimate of the zero-side swap consumes. -/
theorem xiZeros_summable_divisor_log_inv_sq :
    Summable (fun u : (XiZeros Ξ) =>
      ((xiDivisor Ξ) u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (xi_zeroCount Ξ)
  obtain ⟨r₀, hr₀pos, hr₀⟩ := (exists_xi_zeroFree_ball Ξ)
  have hnorm_ge : ∀ u : (XiZeros Ξ), r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  set σf : (XiZeros Ξ) → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  have hpoint : ∀ u : (XiZeros Ξ), 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : (XiZeros Ξ), ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  -- the extra log factor: bucket-`n` zeros satisfy `log(2+‖u‖) ≤ (n+2)·log 2`
  have hlogbd : ∀ u : (XiZeros Ξ),
      Real.log (2 + ‖u.val‖) ≤ ((σf u : ℝ) + 2) * Real.log 2 := by
    intro u
    have hb := hbucket u
    have he1 : (2 : ℝ) ^ (σf u + 1) = (2 : ℝ) ^ σf u * 2 := by rw [pow_add]; norm_num
    have he2 : (2 : ℝ) ^ (σf u + 2) = (2 : ℝ) ^ σf u * 4 := by rw [pow_add]; norm_num
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ σf u := one_le_pow₀ (by norm_num)
    have hle : 2 + ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 2) := by
      rw [he2]; rw [he1] at hb; nlinarith [h1, hb]
    calc Real.log (2 + ‖u.val‖) ≤ Real.log ((2 : ℝ) ^ (σf u + 2)) :=
          Real.log_le_log (by positivity) hle
      _ = ((σf u : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hser : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
    have hb2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_eq_abs]; norm_num)
    have hb1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)
    have hb0 : Summable (fun n : ℕ => (1/2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have key := (hb2.add (hb1.mul_left 3)).add (hb0.mul_left 2)
    refine key.congr (fun n => ?_)
    ring
  set T : ℝ := ∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n with hTdef
  apply summable_of_sum_le (c := B * (2 * C * (Real.log 2) ^ 2 * T))
    (by
      intro u
      refine div_nonneg (mul_nonneg ((xiDivisor_nonneg Ξ) u.val) ?_) (by positivity)
      exact Real.log_nonneg (by have := norm_nonneg u.val; linarith))
  intro F
  -- the bucket MASS bound at R = 2^(n+1) (identical to the un-logged version)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      refine Eq.trans ?_ (Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)).symm
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [(xiDivisor_eq_ball_divisor Ξ) (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor Ξ (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply (divisorSum_le_of_zeros_in_ball Ξ) hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  have hlog2_nonneg : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc ∑ u ∈ F, ((xiDivisor Ξ) u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, ((xiDivisor Ξ) u.val : ℝ) *
          (((σf u : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ σf u)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hm := (xiDivisor_nonneg Ξ) u.val
        have hstep : Real.log (2 + ‖u.val‖) * (1 / ‖u.val‖ ^ 2)
            ≤ (((σf u : ℝ) + 2) * Real.log 2) * (B * (1/4 : ℝ) ^ σf u) :=
          mul_le_mul (hlogbd u) (hpoint u) (by positivity)
            (mul_nonneg (by positivity) hlog2_nonneg)
        calc ((xiDivisor Ξ) u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2
            = ((xiDivisor Ξ) u.val : ℝ) * (Real.log (2 + ‖u.val‖) * (1 / ‖u.val‖ ^ 2)) := by ring
          _ ≤ ((xiDivisor Ξ) u.val : ℝ) *
              ((((σf u : ℝ) + 2) * Real.log 2) * (B * (1/4 : ℝ) ^ σf u)) :=
              mul_le_mul_of_nonneg_left hstep hm
          _ = ((xiDivisor Ξ) u.val : ℝ) *
              (((σf u : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ σf u)) := by ring
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          ((xiDivisor Ξ) u.val : ℝ) * (((σf u : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ σf u)) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (((n : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ n)) *
          ∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor Ξ) u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (((n : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ n)) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine mul_le_mul_of_nonneg_left (hmass n) ?_
        exact mul_nonneg (mul_nonneg (by positivity) hlog2_nonneg) (by positivity)
    _ = ∑ n ∈ F.image σf,
          (B * (2 * C * (Real.log 2) ^ 2)) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have h24 : (2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n = 2 * (1/2 : ℝ) ^ n := by
          rw [pow_succ, show ((1/2 : ℝ)) ^ n = (2 * (1/4 : ℝ)) ^ n by norm_num, mul_pow]
          ring
        calc (((n : ℝ) + 2) * Real.log 2 * (B * (1/4 : ℝ) ^ n)) *
              (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2)
            = B * C * (Real.log 2) ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) *
                ((2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n) := by ring
          _ = B * C * (Real.log 2) ^ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (2 * (1/2 : ℝ) ^ n) := by
              rw [h24]
          _ = (B * (2 * C * (Real.log 2) ^ 2)) *
                (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by ring
    _ = (B * (2 * C * (Real.log 2) ^ 2)) *
          ∑ n ∈ F.image σf, (((n : ℝ) + 2) * ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        rw [Finset.mul_sum]
    _ ≤ (B * (2 * C * (Real.log 2) ^ 2)) * T := by
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg hBpos.le (mul_nonneg (mul_nonneg (by norm_num) hCpos.le) (sq_nonneg _)))
        rw [hTdef]
        exact hser.sum_le_tsum _ (fun n _ => by positivity)
    _ = B * (2 * C * (Real.log 2) ^ 2 * T) := by ring

/-- **The per-zero `L¹`-in-`τ` bound.** From the two-parameter residue, each
zero's integrated mass is controlled by `K·m_ρ·log(2+‖ρ‖)/‖ρ‖²` — reduce
`‖(zeroTerm Ξ)‖` to `m_ρ·(‖M_g‖·‖s‖/(‖s−ρ‖‖ρ‖))` via the cancellation, pull the
real constant `m_ρ` out of the integral, and apply the residue. -/
lemma zeroTerm_integral_norm_le
    (g : ℝ → ℝ) (σ : ℝ) (hσ : 1 < σ) {K : ℝ}
    (hKbd : ∀ ρ : ℂ, ρ.re < 1 → 2 ≤ ‖ρ‖ →
      (∫ τ : ℝ, ‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
          ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
          (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - ρ‖ * ‖ρ‖))
        ≤ K * Real.log (2 + ‖ρ‖) / ‖ρ‖ ^ 2)
    (u : (XiZeros Ξ)) (hu : 2 ≤ ‖u.val‖) :
    (∫ τ : ℝ, ‖(zeroTerm Ξ) g σ u τ‖)
      ≤ K * (((xiDivisor Ξ) u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) := by
  have hre : (u.val).re < 1 := ((xi_strip Ξ) u.val u.property).2
  have hu_ne : (u.val : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; norm_num at hu
  -- pointwise: ‖(zeroTerm Ξ)‖ = m_ρ · (‖M_g‖·‖s‖ / (‖s−ρ‖·‖ρ‖))
  have hpt : ∀ τ : ℝ, ‖(zeroTerm Ξ) g σ u τ‖
      = ((xiDivisor Ξ) u.val : ℝ) *
        (‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
          ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
          (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val‖ * ‖u.val‖)) := by
    intro τ
    have hs_ne : (σ : ℂ) + (τ : ℂ) * Complex.I - u.val ≠ 0 := by
      intro h
      have hre2 := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.zero_re] at hre2
      linarith [hre, hσ]
    have hcancel : (1 : ℂ) / ((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) + 1 / u.val
        = ((σ : ℂ) + (τ : ℂ) * Complex.I) /
            (((σ : ℂ) + (τ : ℂ) * Complex.I - u.val) * u.val) := by
      field_simp
      ring
    have hnorm_m : ‖((xiDivisor Ξ) u.val : ℂ)‖ = ((xiDivisor Ξ) u.val : ℝ) := by
      rw [Complex.norm_intCast]; exact abs_of_nonneg ((xiDivisor_nonneg Ξ) u.val)
    simp only [zeroTerm]
    rw [hcancel, norm_mul, norm_mul, hnorm_m, norm_div, norm_mul]
    ring
  calc (∫ τ : ℝ, ‖(zeroTerm Ξ) g σ u τ‖)
      = ∫ τ : ℝ, ((xiDivisor Ξ) u.val : ℝ) *
          (‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
            (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val‖ * ‖u.val‖)) := by
        congr 1; funext τ; exact hpt τ
    _ = ((xiDivisor Ξ) u.val : ℝ) * ∫ τ : ℝ,
          (‖mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ /
            (‖((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val‖ * ‖u.val‖)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ ((xiDivisor Ξ) u.val : ℝ) * (K * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hKbd u.val hre hu) ((xiDivisor_nonneg Ξ) u.val)
    _ = K * (((xiDivisor Ξ) u.val : ℝ) * Real.log (2 + ‖u.val‖) / ‖u.val‖ ^ 2) := by ring

/-- **W3 stage 3b, summability input.** The absolute `L¹`-in-`τ` masses of the
zero terms are summable over the zeros: reduce to the two-parameter window–pole
estimate (`window_pole_integral_bound`) per zero and compare against the
log-weighted square-summable series (`(xiZeros_summable_divisor_log_inv_sq Ξ)`),
discarding the finitely many zeros with `‖ρ‖ < 2`. -/
lemma zeroTerm_summable_integral_norm
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun u : (XiZeros Ξ) => ∫ τ : ℝ, ‖(zeroTerm Ξ) g σ u τ‖) := by
  obtain ⟨K, hK0, hKbd⟩ := window_pole_integral_bound x hx g hg σ hσ
  -- zeros with `‖ρ‖ < 2` are finitely many; drop them
  have hs_fin : {u : (XiZeros Ξ) | ‖u.val‖ < 2}.Finite :=
    ((xiZeros_finite_norm_le Ξ) 2).subset (fun u hu => by
      simp only [Set.mem_setOf_eq] at hu ⊢; linarith)
  rw [← Set.Finite.summable_compl_iff hs_fin]
  have hmaj := (Set.Finite.summable_compl_iff hs_fin).mpr
      ((xiZeros_summable_divisor_log_inv_sq Ξ).mul_left K)
  refine Summable.of_nonneg_of_le
    (fun v => integral_nonneg (fun τ => norm_nonneg _)) (fun v => ?_) hmaj
  have hv2 : 2 ≤ ‖(v.val).val‖ := not_lt.mp v.property
  exact (zeroTerm_integral_norm_le Ξ) g σ hσ hKbd v.val hv2

/-- **W3 stage 3b — the zero-side swap.** On a vertical line `Re = σ` avoiding
every zero of `ξ`, the `τ`-integral of the window transform against the zero
series of `ξ′/ξ` swaps with the sum over zeros. -/
theorem mellinWindow_zero_tsum_swap
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    (∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' u : (XiZeros Ξ), ((xiDivisor Ξ) u.val : ℂ) *
          (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val)))
      = ∑' u : (XiZeros Ξ), ((xiDivisor Ξ) u.val : ℂ) *
          ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
            (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val) := by
  -- every zero has `re < 1 < σ`, so the line `Re = σ` avoids all of them
  have hσ_ne : ∀ u : (XiZeros Ξ), (u.val).re ≠ σ := fun u =>
    ne_of_lt (lt_trans ((xi_strip Ξ) u.val u.property).2 hσ)
  have hint := integral_tsum_of_summable_integral_norm
    (F := (zeroTerm Ξ) g σ)
    (fun u => (zeroTerm_integrable Ξ) x hx g hg σ hσ_ne u)
    ((zeroTerm_summable_integral_norm Ξ) x hx g hg σ hσ)
  have hLHS : (∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' u : (XiZeros Ξ), ((xiDivisor Ξ) u.val : ℂ) *
          (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val)))
      = ∫ τ : ℝ, ∑' u : (XiZeros Ξ), (zeroTerm Ξ) g σ u τ := by
    congr 1
    funext τ
    simp only [zeroTerm]
    rw [← tsum_mul_left]
  have hRHS : (∑' u : (XiZeros Ξ), ((xiDivisor Ξ) u.val : ℂ) *
          ∫ τ : ℝ, mellinWindow g ((σ : ℂ) + (τ : ℂ) * Complex.I) *
            (1 / (((σ : ℂ) + (τ : ℂ) * Complex.I) - u.val) + 1 / u.val))
      = ∑' u : (XiZeros Ξ), ∫ τ : ℝ, (zeroTerm Ξ) g σ u τ := by
    apply tsum_congr
    intro u
    rw [← integral_const_mul]
    congr 1
    funext τ
    simp only [zeroTerm]
    ring
  rw [hLHS, hRHS]
  exact hint.symm

end RH.FieldWeilLevels.Xi
end
section
open Complex MeasureTheory
open RH.Thesis RH.FieldWeilLevels.Xi
open RH.FieldWeilLevels.ExplicitFormulaWindows RH.FieldWeilLevels.GuinandWeil
open scoped ArithmeticFunction
namespace RH.FieldWeilLevels.Assembly
open RH.Thesis

variable (Ξ : ℂ → ℂ) [RH.FieldWeilLevels.Xi.ZeroData Ξ]

section PrivateBricks
open scoped ArithmeticFunction
end PrivateBricks
section LegCBricks
/-- ξ's divisor is `ρ ↦ 1−ρ` symmetric — the functional equation `(xi_one_sub Ξ)`
carried through Mathlib's `analyticOrderAt_comp_of_deriv_ne_zero` at the affine
involution `z ↦ 1−z`. -/
lemma xiDivisor_one_sub (ρ : ℂ) : (xiDivisor Ξ) (1 - ρ) = (xiDivisor Ξ) ρ := by
  have hord : analyticOrderAt Ξ (1 - ρ) = analyticOrderAt Ξ ρ := by
    have hganalytic : AnalyticAt ℂ (fun z : ℂ => 1 - z) ρ := by fun_prop
    have hg' : deriv (fun z : ℂ => 1 - z) ρ ≠ 0 := by
      have h : HasDerivAt (fun z : ℂ => (1:ℂ) - z) (-1) ρ := by
        exact ((hasDerivAt_const ρ (1:ℂ)).sub (hasDerivAt_id ρ)).congr_deriv (by simp)
      rw [h.deriv]
      norm_num
    have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := Ξ) hganalytic hg'
    have hfun : Ξ ∘ (fun z : ℂ => 1 - z) = Ξ := funext fun z => (xi_one_sub Ξ) z
    rw [hfun] at hcomp
    exact hcomp.symm
  have hmero : MeromorphicOn Ξ (Set.univ : Set ℂ) :=
    fun w _ => ((xi_differentiable Ξ).analyticAt w).meromorphicAt
  unfold xiDivisor
  rw [MeromorphicOn.divisor_apply hmero (Set.mem_univ _),
    MeromorphicOn.divisor_apply hmero (Set.mem_univ _),
    ((xi_differentiable Ξ).analyticAt (1-ρ)).meromorphicOrderAt_eq,
    ((xi_differentiable Ξ).analyticAt ρ).meromorphicOrderAt_eq, hord]

/-- The `ρ ↦ 1−ρ` involution on ξ's zero set (`(xi_one_sub Ξ)`). -/
def xiZerosReflect : (XiZeros Ξ) ≃ (XiZeros Ξ) where
  toFun u := ⟨1 - u.val, by rw [(xi_one_sub Ξ)]; exact u.property⟩
  invFun u := ⟨1 - u.val, by rw [(xi_one_sub Ξ)]; exact u.property⟩
  left_inv u := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)

/-- S4′'s per-point absolute summability (Hadamard's inline block, exported):
for `s` off the zero set, `Σ_ρ m_ρ·(1/(s−ρ)+1/ρ)` converges absolutely. -/
lemma S4_summable_at (s : ℂ) (hs : Ξ s ≠ 0) :
    Summable (fun u : (XiZeros Ξ) =>
      ((xiDivisor Ξ) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by
  have hne : ∀ u : (XiZeros Ξ), s ≠ u.val := fun u h => hs (h ▸ u.property)
  apply Summable.of_norm_bounded_eventually
    (g := fun u : (XiZeros Ξ) => (2 * ‖s‖) * (((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2))
    ((xiZeros_summable_divisor_inv_sq Ξ).mul_left (2 * ‖s‖))
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset ((xiZeros_finite_norm_le Ξ) (2 * ‖s‖ + 2))
  intro u hu
  simp only [Set.mem_setOf_eq] at hu ⊢
  by_contra hN
  push_neg at hN
  apply hu
  have hu0 : (0 : ℝ) < ‖u.val‖ := by linarith [norm_nonneg s]
  have hsu' : (s : ℂ) - u.val ≠ 0 := sub_ne_zero.mpr (hne u)
  have hu0' : (u.val : ℂ) ≠ 0 := (xiZero_ne_zero Ξ) u
  have hcollapse : (1 / (s - u.val) + 1 / u.val) = s / (u.val * (s - u.val)) := by
    field_simp
    ring
  have hlower : ‖u.val‖ / 2 ≤ ‖s - u.val‖ := by
    have h1 : ‖s - u.val‖ ≥ ‖u.val‖ - ‖s‖ := by
      calc ‖s - u.val‖ = ‖u.val - s‖ := by rw [norm_sub_rev]
        _ ≥ ‖u.val‖ - ‖s‖ := norm_sub_norm_le _ _
    linarith [hN.le]
  have hZnn : (0 : ℝ) ≤ ((xiDivisor Ξ) u.val : ℝ) := (xiDivisor_nonneg Ξ) u.val
  calc ‖((xiDivisor Ξ) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)‖
      = ((xiDivisor Ξ) u.val : ℝ) * ‖(1 / (s - u.val) + 1 / u.val)‖ := by
        rw [norm_mul]
        congr 1
        rw [show (((xiDivisor Ξ) u.val : ℤ) : ℂ) = ((((xiDivisor Ξ) u.val : ℤ) : ℝ) : ℂ) by
            push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hZnn]
    _ = ((xiDivisor Ξ) u.val : ℝ) * (‖s‖ / (‖u.val‖ * ‖s - u.val‖)) := by
        rw [hcollapse, norm_div, norm_mul]
    _ ≤ ((xiDivisor Ξ) u.val : ℝ) * (‖s‖ / (‖u.val‖ * (‖u.val‖ / 2))) := by
        apply mul_le_mul_of_nonneg_left _ hZnn
        apply div_le_div_of_nonneg_left (norm_nonneg s) (by positivity)
        exact mul_le_mul_of_nonneg_left hlower (norm_nonneg _)
    _ = (2 * ‖s‖) * (((xiDivisor Ξ) u.val : ℝ) / ‖u.val‖ ^ 2) := by
        field_simp

/-- **The Hadamard constant from the functional equation**:
`B = −(1/2)·Σ_ρ m_ρ·(1/ρ + 1/(1−ρ))` — S4′ evaluated at `s = 2` and `s = −1`,
the oddness `logDeriv ξ(1−s) = −logDeriv ξ(s)`, and the `ρ ↦ 1−ρ` reindex. -/
lemma B_eq_neg_half_sum (B : ℂ)
    (hBS4 : ∀ s : ℂ, Ξ s ≠ 0 → logDeriv Ξ s = B + ∑' u : (XiZeros Ξ),
      (((xiDivisor Ξ) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    B = -(1/2) * ∑' u : (XiZeros Ξ),
      ((xiDivisor Ξ) u.val : ℂ) * (1 / u.val + 1 / (1 - u.val)) := by
  have hxi2 : Ξ (2:ℂ) ≠ 0 := RH.FieldWeilLevels.Xi.xi_two_ne_zero Ξ
  have hximinus : Ξ (-1:ℂ) ≠ 0 := by
    rw [show (-1:ℂ) = 1 - 2 by ring, (xi_one_sub Ξ)]
    exact hxi2
  have h2 := hBS4 2 hxi2
  have hm1 := hBS4 (-1) hximinus
  have hodd : logDeriv Ξ (-1:ℂ) = - logDeriv Ξ 2 := by
    rw [show (-1:ℂ) = 1 - 2 by ring]
    exact (logDeriv_xi_one_sub Ξ) 2
  have hS1 := (S4_summable_at Ξ) 2 hxi2
  have hS2 := (S4_summable_at Ξ) (-1) hximinus
  have hS2' : Summable (fun u : (XiZeros Ξ) =>
      ((xiDivisor Ξ) u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val))) := by
    have h := ((xiZerosReflect Ξ).summable_iff (f := fun u : (XiZeros Ξ) =>
      ((xiDivisor Ξ) u.val : ℂ) * (1 / ((-1:ℂ) - u.val) + 1 / u.val))).mpr hS2
    refine h.congr fun u => ?_
    simp only [Function.comp_apply]
    show ((xiDivisor Ξ) ((xiZerosReflect Ξ) u).val : ℂ)
        * (1 / ((-1:ℂ) - ((xiZerosReflect Ξ) u).val) + 1 / ((xiZerosReflect Ξ) u).val) = _
    rw [show ((xiZerosReflect Ξ) u).val = 1 - u.val from rfl, (xiDivisor_one_sub Ξ),
      show (-1:ℂ) - (1 - u.val) = u.val - 2 from by ring]
  have hreidx : (∑' u : (XiZeros Ξ),
        ((xiDivisor Ξ) u.val : ℂ) * (1 / ((-1:ℂ) - u.val) + 1 / u.val))
      = ∑' u : (XiZeros Ξ),
        ((xiDivisor Ξ) u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val)) := by
    rw [← Equiv.tsum_eq (xiZerosReflect Ξ) (fun u : (XiZeros Ξ) =>
      ((xiDivisor Ξ) u.val : ℂ) * (1 / ((-1:ℂ) - u.val) + 1 / u.val))]
    apply tsum_congr
    intro u
    rw [show ((xiZerosReflect Ξ) u).val = 1 - u.val from rfl, (xiDivisor_one_sub Ξ),
      show (-1:ℂ) - (1 - u.val) = u.val - 2 from by ring]
  have hcomb : (∑' u : (XiZeros Ξ),
        ((xiDivisor Ξ) u.val : ℂ) * (1 / ((2:ℂ) - u.val) + 1 / u.val))
      + (∑' u : (XiZeros Ξ),
        ((xiDivisor Ξ) u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val)))
      = ∑' u : (XiZeros Ξ), ((xiDivisor Ξ) u.val : ℂ) * (1 / u.val + 1 / (1 - u.val)) := by
    rw [← Summable.tsum_add hS1 hS2']
    apply tsum_congr
    intro u
    have hkey : (1:ℂ) / (u.val - 2) = -(1 / ((2:ℂ) - u.val)) := by
      rw [show u.val - 2 = -((2:ℂ) - u.val) from by ring, one_div, inv_neg, one_div]
    rw [hkey]
    ring
  have h3 : logDeriv Ξ 2 + logDeriv Ξ (-1:ℂ) = 0 := by
    rw [hodd]
    ring
  rw [h2, hm1, hreidx] at h3
  have h4 : 2 * B + ((∑' u : (XiZeros Ξ),
        ((xiDivisor Ξ) u.val : ℂ) * (1 / ((2:ℂ) - u.val) + 1 / u.val))
      + (∑' u : (XiZeros Ξ),
        ((xiDivisor Ξ) u.val : ℂ) * (1 / (u.val - 2) + 1 / (1 - u.val)))) = 0 := by
    linear_combination h3
  rw [hcomb] at h4
  linear_combination h4 / 2

end LegCBricks
/-- **Leg (C) — the zero-line collapse (the genuinely NEW piece).**  Each per-zero
integral `∫τ M_A(σ+iτ)·(1/(s−ρ)+1/ρ)` evaluates, via
`1/(s−ρ) = ∫_{Ioi 0} e^{−(s−ρ)u}` (`Re(s−ρ) > 0`) + Fubini + the inner
`τ`-integral (`PoleTerms.inner_tau_integral` for the window `autocorr g`), to a
HALF-line Mellin root `2π·∫_{Ioi 0} A_g(u) e^{(ρ−½)u} du` plus a `1/ρ` moment.
The `ρ ↔ 1−ρ` reflection (`ExplicitFormulaWindows.zeroTransform_reflect`, and
`autocorr` evenness) pairs the half-line at `ρ` with the half-line at `1−ρ` to
rebuild the FULL-line transform `zeroTransform g ρ`, halving the count — so
`Σ_ρ m_ρ·(half-line) = ½·Σ_ρ m_ρ·zeroTransform g ρ`.  The `B`-term `B·I₀` and the
`1/ρ` moments `2π A_g(0)·Σ m_ρ/ρ` are the ξ-Hadamard constant terms; they cancel
(the `B + Σ m_ρ/ρ` bookkeeping of the completed ζ).  Net constant: `π`.

Stands on: `PoleTerms.pole_lineIntegral_pos`/`pole_lineIntegral_twin`,
`PoleTerms.inner_tau_integral`, `LineShift.lineShift_of_differentiable`,
`ExplicitFormulaWindows.zeroTransform_reflect`.
-/
lemma zeroLine_collapse (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) (B : ℂ)
    (hBS4 : ∀ s : ℂ, Ξ s ≠ 0 →
      logDeriv Ξ s = B + ∑' u : (XiZeros Ξ),
        (((xiDivisor Ξ) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    B * lineMass g (1+ε)
      + ∑' ρ : (XiZeros Ξ), ((xiDivisor Ξ) ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val
      = (Real.pi:ℂ) * ∑' ρ : (XiZeros Ξ), ((xiDivisor Ξ) ρ.val:ℂ) * zeroTransform g ρ.val := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  -- the strip facts per zero
  have hstrip : ∀ u : (XiZeros Ξ), 0 < (u.val).re ∧ (u.val).re < 1 := by
    intro u
    exact (xi_strip Ξ) u.val u.property
  -- Σ m·perZero converges absolutely (the swap machinery's L¹ masses)
  have hterm_val : ∀ u : (XiZeros Ξ),
      ((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val
        = ∫ τ : ℝ, (zeroTerm Ξ) (autocorr g) (1+ε) u τ := by
    intro u
    unfold perZeroIntegral zeroTerm
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext τ
    simp only [mellinWindow_autocorr_eq]
    ring
  have hpersum : Summable (fun u : (XiZeros Ξ) =>
      ((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val) := by
    refine Summable.of_norm_bounded
      ((zeroTerm_summable_integral_norm Ξ) (x^2) hx2 (autocorr g) hgW (1+ε) hσ1) ?_
    intro u
    rw [hterm_val u]
    exact norm_integral_le_integral_norm _
  have hfι : Summable (fun u : (XiZeros Ξ) =>
      ((xiDivisor Ξ) ((xiZerosReflect Ξ) u).val : ℂ)
        * perZeroIntegral g (1+ε) ((xiZerosReflect Ξ) u).val) :=
    ((xiZerosReflect Ξ).summable_iff (f := fun u : (XiZeros Ξ) =>
      ((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val)).mpr hpersum
  -- the pairing: Σ f = ½·Σ (f + f∘ι)
  have hpair : (∑' u : (XiZeros Ξ), ((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val)
      = (1/2) * ∑' u : (XiZeros Ξ),
          (((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val
            + ((xiDivisor Ξ) ((xiZerosReflect Ξ) u).val : ℂ)
                * perZeroIntegral g (1+ε) ((xiZerosReflect Ξ) u).val) := by
    have hι : (∑' u : (XiZeros Ξ), ((xiDivisor Ξ) ((xiZerosReflect Ξ) u).val : ℂ)
          * perZeroIntegral g (1+ε) ((xiZerosReflect Ξ) u).val)
        = ∑' u : (XiZeros Ξ), ((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val :=
      Equiv.tsum_eq (xiZerosReflect Ξ) (fun u : (XiZeros Ξ) =>
        ((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val)
    have hadd : (∑' u : (XiZeros Ξ),
          (((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val
            + ((xiDivisor Ξ) ((xiZerosReflect Ξ) u).val : ℂ)
                * perZeroIntegral g (1+ε) ((xiZerosReflect Ξ) u).val))
        = (∑' u : (XiZeros Ξ), ((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val)
          + ∑' u : (XiZeros Ξ), ((xiDivisor Ξ) ((xiZerosReflect Ξ) u).val : ℂ)
              * perZeroIntegral g (1+ε) ((xiZerosReflect Ξ) u).val :=
      Summable.tsum_add hpersum hfι
    rw [hadd, hι]
    ring
  -- the per-pair evaluation: half-lines pair into the full transform
  have hpaireval : ∀ u : (XiZeros Ξ),
      ((xiDivisor Ξ) u.val : ℂ) * perZeroIntegral g (1+ε) u.val
        + ((xiDivisor Ξ) ((xiZerosReflect Ξ) u).val : ℂ)
            * perZeroIntegral g (1+ε) ((xiZerosReflect Ξ) u).val
      = 2 * (Real.pi:ℂ) * (((xiDivisor Ξ) u.val:ℂ) * zeroTransform g u.val)
        + lineMass g (1+ε) * (((xiDivisor Ξ) u.val:ℂ) * (1/u.val + 1/(1 - u.val))) := by
    intro u
    rw [show ((xiZerosReflect Ξ) u).val = 1 - u.val from rfl, (xiDivisor_one_sub Ξ)]
    rw [perZero_eq_halfline_add_moment x hx g hg ε hε u.val (hstrip u).2,
      perZero_eq_halfline_add_moment x hx g hg ε hε (1 - u.val)
        (by rw [Complex.sub_re, Complex.one_re]; linarith [(hstrip u).1])]
    have hhp := halfline_pair x hx g hg u.val
    push_cast
    linear_combination (2 * (Real.pi:ℂ)) * (((xiDivisor Ξ) u.val : ℂ)) * hhp
  -- the two split summabilities
  have hxi1 : Ξ (1:ℂ) ≠ 0 := by
    rw [show (1:ℂ) = 1 - 0 by ring, (xi_one_sub Ξ), (xi_zero Ξ)]
    norm_num
  have hsuminv : Summable (fun u : (XiZeros Ξ) =>
      ((xiDivisor Ξ) u.val:ℂ) * (1/u.val + 1/(1 - u.val))) := by
    refine ((S4_summable_at Ξ) 1 hxi1).congr fun u => ?_
    ring
  -- Σ m·zT summable (the leg-2 window-decay bucket argument, re-run in place:
  -- `(zeroSum_summable_complex Ξ)` is declared below this lemma in file order)
  have hztsum : Summable (fun ρ : (XiZeros Ξ) =>
      ((xiDivisor Ξ) ρ.val:ℂ) * zeroTransform g ρ.val) := by
    obtain ⟨C, hC⟩ := mellinWindow_decay_uniform (x ^ 2) hx2 (autocorr g) hgW 0 1
    have hbound : ∀ ρ : (XiZeros Ξ), ‖zeroTransform g ρ.val‖ ≤ C / ‖ρ.val‖ ^ 2 := by
      intro ρ
      obtain ⟨hre0, hre1⟩ := hstrip ρ
      have hmem : ρ.val.re ∈ Set.Icc (0:ℝ) 1 := ⟨hre0.le, hre1.le⟩
      have hz : (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I = ρ.val := Complex.re_add_im ρ.val
      have hstep := hC ρ.val.re hmem ρ.val.im
      rw [hz] at hstep
      have hCnn : 0 ≤ C := by
        have hnonneg : 0 ≤ C / (1 + ρ.val.im ^ 2) := le_trans (norm_nonneg _) hstep
        by_contra hneg
        push_neg at hneg
        exact absurd hnonneg (not_le.mpr (div_neg_of_neg_of_pos hneg (by positivity)))
      have hnormsq : ‖ρ.val‖ ^ 2 = ρ.val.re ^ 2 + ρ.val.im ^ 2 := by
        have h := Complex.sq_norm_sub_sq_re ρ.val
        linarith
      have hle : ‖ρ.val‖ ^ 2 ≤ 1 + ρ.val.im ^ 2 := by
        rw [hnormsq]
        nlinarith [hre0, hre1]
      have hnormpos : (0:ℝ) < ‖ρ.val‖ := norm_pos_iff.mpr ((xiZero_ne_zero Ξ) ρ)
      calc ‖zeroTransform g ρ.val‖ = ‖mellinWindow (autocorr g) ρ.val‖ := by
            rw [mellinWindow_autocorr_eq]
        _ ≤ C / (1 + ρ.val.im ^ 2) := hstep
        _ ≤ C / ‖ρ.val‖ ^ 2 := div_le_div_of_nonneg_left hCnn (pow_pos hnormpos 2) hle
    refine Summable.of_norm_bounded ((xiZeros_summable_divisor_inv_sq Ξ).mul_left C) ?_
    intro ρ
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg ((xiDivisor_nonneg Ξ) ρ.val)]
    calc ((xiDivisor Ξ) ρ.val:ℝ) * ‖zeroTransform g ρ.val‖
        ≤ ((xiDivisor Ξ) ρ.val:ℝ) * (C / ‖ρ.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound ρ) ((xiDivisor_nonneg Ξ) ρ.val)
      _ = C * (((xiDivisor Ξ) ρ.val:ℝ) / ‖ρ.val‖ ^ 2) := by ring
  have hsumzT : Summable (fun u : (XiZeros Ξ) =>
      2 * (Real.pi:ℂ) * (((xiDivisor Ξ) u.val:ℂ) * zeroTransform g u.val)) :=
    hztsum.mul_left _
  -- assemble: pair, evaluate, split, and cancel the constant legs
  rw [hpair, tsum_congr hpaireval,
    Summable.tsum_add hsumzT (hsuminv.mul_left (lineMass g (1+ε))),
    tsum_mul_left, tsum_mul_left, (B_eq_neg_half_sum Ξ) B hBS4]
  ring

/-- **Complex summability of the weighted zero transforms.**  Same dyadic-mass
bucket argument as `Hadamard.xiZeros_summable_divisor_inv_sq` /
`ZeroSideSwap.xiZeros_summable_divisor_log_inv_sq`, with the bounded transform
`‖zeroTransform g ρ‖` (window decay) in place of `1/‖ρ‖²`. -/
lemma zeroSum_summable_complex (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Summable (fun ρ : (XiZeros Ξ) => ((xiDivisor Ξ) ρ.val:ℂ) * zeroTransform g ρ.val) := by
  have hx2 : 1 < x ^ 2 := by nlinarith
  have hgW : IsWindow (x ^ 2) (autocorr g) := autocorr_isWindow x hx g hg
  obtain ⟨C, hC⟩ := mellinWindow_decay_uniform (x ^ 2) hx2 (autocorr g) hgW 0 1
  have hbound : ∀ ρ : (XiZeros Ξ), ‖zeroTransform g ρ.val‖ ≤ C / ‖ρ.val‖ ^ 2 := by
    intro ρ
    obtain ⟨hre0, hre1⟩ := (xi_strip Ξ) ρ.val ρ.property
    have hmem : ρ.val.re ∈ Set.Icc (0:ℝ) 1 := ⟨hre0.le, hre1.le⟩
    have hz : (ρ.val.re : ℂ) + (ρ.val.im : ℂ) * Complex.I = ρ.val := Complex.re_add_im ρ.val
    have hstep := hC ρ.val.re hmem ρ.val.im
    rw [hz] at hstep
    have hCnn : 0 ≤ C := by
      have hnonneg : 0 ≤ C / (1 + ρ.val.im ^ 2) := le_trans (norm_nonneg _) hstep
      have hpos : (0:ℝ) < 1 + ρ.val.im ^ 2 := by positivity
      by_contra hneg
      push_neg at hneg
      exact absurd hnonneg (not_le.mpr (div_neg_of_neg_of_pos hneg hpos))
    have hnormsq : ‖ρ.val‖ ^ 2 = ρ.val.re ^ 2 + ρ.val.im ^ 2 := by
      have h := Complex.sq_norm_sub_sq_re ρ.val
      linarith
    have hre_sq_le : ρ.val.re ^ 2 ≤ 1 := by nlinarith [hre0, hre1]
    have hle : ‖ρ.val‖ ^ 2 ≤ 1 + ρ.val.im ^ 2 := by rw [hnormsq]; linarith
    have hρ_ne : ρ.val ≠ 0 := by
      intro h0
      rw [h0] at hre0
      simp at hre0
    have hnormpos : (0:ℝ) < ‖ρ.val‖ := norm_pos_iff.mpr hρ_ne
    have hposρ : (0:ℝ) < ‖ρ.val‖ ^ 2 := pow_pos hnormpos 2
    calc ‖zeroTransform g ρ.val‖ = ‖mellinWindow (autocorr g) ρ.val‖ := by
          rw [mellinWindow_autocorr_eq]
      _ ≤ C / (1 + ρ.val.im ^ 2) := hstep
      _ ≤ C / ‖ρ.val‖ ^ 2 := div_le_div_of_nonneg_left hCnn hposρ hle
  have hnormle : ∀ ρ : (XiZeros Ξ), ‖((xiDivisor Ξ) ρ.val:ℂ) * zeroTransform g ρ.val‖
      ≤ C * (((xiDivisor Ξ) ρ.val:ℝ) / ‖ρ.val‖ ^ 2) := by
    intro ρ
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg ((xiDivisor_nonneg Ξ) ρ.val)]
    calc ((xiDivisor Ξ) ρ.val:ℝ) * ‖zeroTransform g ρ.val‖
        ≤ ((xiDivisor Ξ) ρ.val:ℝ) * (C / ‖ρ.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound ρ) ((xiDivisor_nonneg Ξ) ρ.val)
      _ = C * (((xiDivisor Ξ) ρ.val:ℝ) / ‖ρ.val‖ ^ 2) := by ring
  exact Summable.of_norm_bounded ((xiZeros_summable_divisor_inv_sq Ξ).mul_left C) hnormle

/-- **Real summability** of `Σ_ρ m_ρ Re Z_g(ρ)`: the real
part of the complex summand, via `Complex.reCLM`. -/
lemma zeroSum_summable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Summable (fun ρ : (XiZeros Ξ) => ((xiDivisor Ξ) ρ.val:ℝ) * (zeroTransform g ρ.val).re) := by
  have h := ((zeroSum_summable_complex Ξ) x hx g hg).map Complex.reCLM.toAddMonoidHom
    Complex.reCLM.continuous
  refine h.congr (fun ρ => ?_)
  simp [Complex.mul_re, Complex.intCast_re, Complex.intCast_im]

end RH.FieldWeilLevels.Assembly
