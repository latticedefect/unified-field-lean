import Vendor.Whole.Dec22.HartnollAdelic.ShimuraMellin
import Vendor.Whole.Dec22.HartnollAdelic.WaveMellin

/-!
# Ramanujan on average for an odd Hecke wave

For an odd Hecke wave `ψ` (`RH.BilliardBound.HeckeWave`) with coefficients `a_n(y) = C_n √y K_{s−½}(2π|n|y)`:

* `HeckeWave.coeff_decay`, `HeckeWave.cusp_decay`: `|a_n(y)| ≤ K |n|³ e^{−π|n|} √y e^{−πy}` and
  `|ψ(x + iy)| ≤ D √y e^{−πy}` for `y ≥ 1`, from `|b(n)| ≤ n³` and the decay of `K_ν`;
* `HeckeWave.bounded`: `ψ` is bounded on `ℍ` (the standard fundamental domain, `ModularGroup.exists_smul_mem_fd`);
* `sum_fc_sq_le`: on a line where `|ψ| ≤ M`, `∑_n |a_n(y)|² ≤ M²` (Parseval);
* `HeckeWave.lintegral_lt_top`: for `σ > 1`, `2 ∫_tile |ψ|² E(·, σ) dμ = ∫_0^∞ y^{σ−2} ∑_n |a_n(y)|² dy` is finite, the
  part `y ≤ 1` because `y^{σ−2}` is integrable at `0`, the part `y ≥ 1` by the decay;
* `HeckeWave.rankin_average`, `wave_rankin_average`: so, by `rankin_selberg_of_coeff`, `∑_n |C_n|² |n|^{−σ}` converges
  for every `σ > 1`, and `∑_{1 ≤ n ≤ N} |C_n|² ≤ A N^σ`.

On the proof path: this is the Rankin–Selberg bound for the wave's Hecke coefficients, Ramanujan–Petersson on average,
the convergence on `σ > 1` that the Euler product `ζ(w) L(Sym², w)/ζ(2w)` of `HeckeWave.symSq` (proved for `Re w > 7`)
needs to reach the line `σ = 1`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Real

open scoped ENNReal MatrixGroups ContDiff

/-- `√y e^{−πy} ≤ 1` for `y ≥ 1`. -/
theorem sqrt_mul_exp_neg_pi_le_one {y : ℝ} (hy : 1 ≤ y) : √y * Real.exp (-π * y) ≤ 1 := by
  have h1 : √y ≤ y := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h2 : y ≤ Real.exp (π * y) :=
    le_trans (by linarith [Real.add_one_le_exp y]) (Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three]))
  calc √y * Real.exp (-π * y) ≤ Real.exp (π * y) * Real.exp (-π * y) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show π * y + -π * y = 0 by ring, Real.exp_zero]

/-! ## 1. Decay at the cusp -/

/-- **The coefficients decay at the cusp**: `|a_n(y)| ≤ K |n|³ e^{−π|n|} √y e^{−πy}` for `y ≥ 1`. -/
theorem HeckeWave.coeff_decay {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℤ) (y : ℝ), 1 ≤ y →
      ‖coeffLine ψ n y‖ ≤ K * (|(n : ℝ)| ^ 3 * Real.exp (-π * |(n : ℝ)|)) * (√y * Real.exp (-π * y)) := by
  obtain ⟨C₁, b, -, -, -, hco, -, hb, -⟩ := h.euler
  set K := ‖C₁‖ * Real.exp 1 * besselConst (s - 1 / 2).re with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (besselConst_nonneg _)
  refine ⟨K, hK0, fun n y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hnat : ∀ m : ℕ, ‖coeffLine ψ (m : ℤ) y‖ ≤
      K * ((m : ℝ) ^ 3 * Real.exp (-π * m)) * (√y * Real.exp (-π * y)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 := wave_coeff_odd h.smooth h.inv h.odd hy0 0
      rw [neg_zero] at h0
      have hz : coeffLine ψ 0 y = 0 := by linear_combination h0 / 2
      simp [hz]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [hco m hm y hy0]
      have hfr : freq (m : ℤ) = 2 * π * m := by simp [freq]
      have hcy : 1 ≤ freq (m : ℤ) * y := by
        rw [hfr]
        have hmy : (1 : ℝ) ≤ m * y := by nlinarith
        nlinarith [Real.pi_gt_three]
      have hp := norm_prof_le (s - 1 / 2) hcy hy0
      have hbm := hb m hm
      have hexp : Real.exp (1 - freq (m : ℤ) * y) ≤ Real.exp 1 * (Real.exp (-π * m) * Real.exp (-π * y)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        rw [hfr]
        have e1 : 0 ≤ ((m : ℝ) - 1) * (y - 1) := mul_nonneg (by linarith) (by linarith)
        have e2 : 0 ≤ (m : ℝ) * y - 1 := by nlinarith
        nlinarith [mul_nonneg Real.pi_pos.le (add_nonneg e1 e2)]
      calc ‖C₁ * b m * RH.BilliardBound.prof (s - 1 / 2) (freq (m : ℤ)) y‖
          = ‖C₁‖ * ‖b m‖ * ‖RH.BilliardBound.prof (s - 1 / 2) (freq (m : ℤ)) y‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖C₁‖ * (m : ℝ) ^ 3 * (√y * (Real.exp (1 - freq (m : ℤ) * y) * besselConst (s - 1 / 2).re)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbm (norm_nonneg _)) hp (norm_nonneg _) (by positivity)
        _ ≤ ‖C₁‖ * (m : ℝ) ^ 3 *
              (√y * ((Real.exp 1 * (Real.exp (-π * m) * Real.exp (-π * y))) * besselConst (s - 1 / 2).re)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp (besselConst_nonneg _)) (Real.sqrt_nonneg _)) (by positivity)
        _ = K * ((m : ℝ) ^ 3 * Real.exp (-π * m)) * (√y * Real.exp (-π * y)) := by rw [hK]; ring
  have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  rcases Int.natAbs_eq n with hn | hn
  · have := hnat n.natAbs
    rwa [← hn] at this
  · have hneg : coeffLine ψ n y = -coeffLine ψ (n.natAbs : ℤ) y := by
      have := wave_coeff_odd h.smooth h.inv h.odd hy0 (n.natAbs : ℤ)
      rwa [← hn] at this
    rw [hneg, norm_neg]
    exact hnat n.natAbs

/-- **The wave decays at the cusp**: `|ψ(x + iy)| ≤ D √y e^{−πy}` for `y ≥ 1`. -/
theorem HeckeWave.cusp_decay {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x y : ℝ), 1 ≤ y →
      ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ D * (√y * Real.exp (-π * y)) := by
  obtain ⟨K, hK0, hK⟩ := h.coeff_decay
  have hgs : Summable fun n : ℤ => |(n : ℝ)| ^ 3 * Real.exp (-π * |(n : ℝ)|) := by
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ 3 * Real.exp (-π * n) :=
      Real.summable_pow_mul_exp_neg_nat_mul 3 Real.pi_pos
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using h1
    · simpa using h1
  refine ⟨K * ∑' n : ℤ, |(n : ℝ)| ^ 3 * Real.exp (-π * |(n : ℝ)|),
    mul_nonneg hK0 (tsum_nonneg fun n => by positivity), fun x y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hs := wave_hasSum h.smooth h.inv hy0 x
  have hb : ∀ n : ℤ, ‖coeffLine ψ n y * Complex.exp (2 * π * Complex.I * n * x)‖ ≤
      K * (|(n : ℝ)| ^ 3 * Real.exp (-π * |(n : ℝ)|)) * (√y * Real.exp (-π * y)) := by
    intro n
    have he : ‖Complex.exp (2 * π * Complex.I * n * x)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, he, mul_one]
    exact hK n y hy
  exact hs.norm_le_of_bounded ((hgs.hasSum.mul_left K).mul_right (√y * Real.exp (-π * y))) hb

/-- **The wave is bounded on `ℍ`.** -/
theorem HeckeWave.bounded {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℍ, ‖ψ z‖ ≤ B := by
  obtain ⟨D, hD0, hD⟩ := h.cusp_decay
  set Kc : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) 1) with hKc
  have hKcc : IsCompact Kc := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKu : Kc ⊆ upper := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_upper (by linarith [hp.2.1])
  obtain ⟨B₁, hB₁⟩ := hKcc.exists_bound_of_continuousOn ((h.smooth 0).continuousOn.mono hKu)
  refine ⟨max D B₁, le_max_of_le_left hD0, fun z => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← h.inv g z]
  obtain ⟨hn, hre⟩ : 1 ≤ Complex.normSq ((g • z : ℍ) : ℂ) ∧ |(g • z).re| ≤ 1 / 2 := hg
  generalize g • z = w at hn hre ⊢
  have hw : (w : ℂ) = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im (w : ℂ)).symm
  by_cases hy : 1 ≤ w.im
  · rw [hw]
    calc ‖ψ ((w.re : ℂ) + (w.im : ℂ) * Complex.I)‖ ≤ D * (√w.im * Real.exp (-π * w.im)) := hD _ _ hy
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left (sqrt_mul_exp_neg_pi_le_one hy) hD0
      _ ≤ max D B₁ := by rw [mul_one]; exact le_max_left _ _
  · rw [not_le] at hy
    have hns : Complex.normSq (w : ℂ) = w.re * w.re + w.im * w.im := Complex.normSq_apply _
    have hre' := abs_le.1 hre
    have him : 1 / 2 ≤ w.im := by nlinarith [w.im_pos]
    have hmem : (w : ℂ) ∈ Kc :=
      ⟨(w.re, w.im), ⟨⟨by linarith [hre'.1], hre'.2⟩, him, hy.le⟩, hw.symm⟩
    exact (hB₁ _ hmem).trans (le_max_right _ _)

/-! ## 2. The integral is finite for `σ > 1` -/

/-- **Parseval on a line**: if `|ψ| ≤ M` on the line at height `y`, then `∑_n |a_n(y)|² ≤ M²`. -/
theorem sum_fc_sq_le {ψ : ℂ → ℂ} (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z)
    (hodd : ∀ z : ℍ, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) {y : ℝ} (hy : 0 < y) {M : ℝ}
    (hM : ∀ x : ℝ, ‖ψ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M) :
    ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
  have hslice : Continuous (slice ψ y) := (contDiff_slice hsm hy).continuous
  have hev : ∀ x, ‖slice ψ y (-x)‖ = ‖slice ψ y x‖ := fun x => by rw [slice_odd hodd hy, norm_neg]
  rw [← two_mul_lintegral_half hslice (slice_periodic hinv hy) hev]
  have hpt : ∀ x, ‖slice ψ y x‖ₑ ^ 2 ≤ ENNReal.ofReal (M ^ 2) := fun x => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 - 0) = 1 := by
    rw [sub_zero, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc 2 * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ‖slice ψ y x‖ₑ ^ 2
      ≤ 2 * ∫⁻ _ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (M ^ 2) := mul_le_mul_right (lintegral_mono hpt) 2
    _ = ENNReal.ofReal (M ^ 2) := by
      rw [setLIntegral_const, Real.volume_Ioo, mul_left_comm, h2, mul_one]

/-- **The Rankin–Selberg integral of an odd Hecke wave is finite for `σ > 1`.** -/
theorem HeckeWave.lintegral_lt_top {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {σ : ℝ}
    (hσ : 1 < σ) : 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z < ⊤ := by
  obtain ⟨B, -, hB⟩ := h.bounded
  obtain ⟨D, -, hD⟩ := h.cusp_decay
  rw [shimura_unfold h.smooth h.inv h.odd σ, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · have hle : ∀ y ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (y ^ (σ - 2)) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 ≤
        ENNReal.ofReal (y ^ (σ - 2) * B ^ 2) := by
      intro y hy
      have hy0 : 0 < y := hy.1
      have hb := sum_fc_sq_le h.smooth h.inv h.odd hy0 (M := B) (fun x => hB ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy0]⟩)
      calc ENNReal.ofReal (y ^ (σ - 2)) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2
          ≤ ENNReal.ofReal (y ^ (σ - 2)) * ENNReal.ofReal (B ^ 2) := mul_le_mul_right hb _
        _ = _ := (ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le _)).symm
    refine (setLIntegral_mono' measurableSet_Ioc hle).trans_lt ?_
    have hint : IntegrableOn (fun y : ℝ => y ^ (σ - 2) * B ^ 2) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < σ - 2)).1).mul_const _
    exact Integrable.lintegral_lt_top hint
  · have hle : ∀ y ∈ Ioi (1 : ℝ), ENNReal.ofReal (y ^ (σ - 2)) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2 ≤
        ENNReal.ofReal (D ^ 2 * (y ^ (σ - 1) * Real.exp (-(2 * π) * y ^ (1 : ℝ)))) := by
      intro y hy
      have hy1 : 1 ≤ y := le_of_lt hy
      have hy0 : 0 < y := by linarith
      have hb := sum_fc_sq_le h.smooth h.inv h.odd hy0 (M := D * (√y * Real.exp (-π * y)))
        (fun x => hD x y hy1)
      have e1 : Real.exp (-π * y) ^ 2 = Real.exp (-(2 * π) * y) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : y ^ (σ - 2) * y = y ^ (σ - 1) := by
        rw [show σ - 1 = (σ - 2) + 1 by ring, Real.rpow_add_one hy0.ne']
      calc ENNReal.ofReal (y ^ (σ - 2)) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2
          ≤ ENNReal.ofReal (y ^ (σ - 2)) * ENNReal.ofReal ((D * (√y * Real.exp (-π * y))) ^ 2) :=
            mul_le_mul_right hb _
        _ = ENNReal.ofReal (y ^ (σ - 2) * (D * (√y * Real.exp (-π * y))) ^ 2) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le _)).symm
        _ = _ := by
          congr 1
          rw [Real.rpow_one, mul_pow, mul_pow, Real.sq_sqrt hy0.le, e1, ← e2]
          ring
    refine (setLIntegral_mono' measurableSet_Ioi hle).trans_lt ?_
    have hint : IntegrableOn (fun y : ℝ => D ^ 2 * (y ^ (σ - 1) * Real.exp (-(2 * π) * y ^ (1 : ℝ)))) (Ioi 1) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < σ - 1) one_pos
        (by positivity : (0 : ℝ) < 2 * π)).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
    exact Integrable.lintegral_lt_top hint

/-! ## 3. The Rankin–Selberg series converges for `σ > 1` -/

/-- `∫₀^∞ t^{σ−1} |K_ν(t)|² dt > 0` for `Re ν = 0`, `σ > 0`: the Γ-quotient of `besselSq_eq` has no zero there. -/
theorem besselSq_pos {ν : ℂ} (hν : ν.re = 0) {σ : ℝ} (hσ : 0 < σ) : 0 < besselSq ν σ := by
  refine lt_of_le_of_ne (besselSq_nonneg ν σ) fun h0 => ?_
  have h := (besselSq_eq hν hσ).2
  rw [← h0, Complex.ofReal_zero] at h
  have hre : ∀ w : ℂ, w.re = σ / 2 → Complex.Gamma w ≠ 0 := fun w hw =>
    Complex.Gamma_ne_zero_of_re_pos (by rw [hw]; positivity)
  have h1 : Complex.Gamma ((σ + ν + starRingEnd ℂ ν) / 2) ≠ 0 := hre _ (by simp [hν])
  have h2 : Complex.Gamma ((σ + ν - starRingEnd ℂ ν) / 2) ≠ 0 := hre _ (by simp [hν])
  have h3 : Complex.Gamma ((σ - ν + starRingEnd ℂ ν) / 2) ≠ 0 := hre _ (by simp [hν])
  have h4 : Complex.Gamma ((σ - ν - starRingEnd ℂ ν) / 2) ≠ 0 := hre _ (by simp [hν])
  have h2c : (2 : ℂ) ^ ((σ : ℂ) - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; norm_num
  have hG : Complex.Gamma σ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hσ)
  exact (div_ne_zero (mul_ne_zero h2c (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)) hG) h.symm

/-- **Ramanujan on average for an odd Hecke wave**: with `a_n(y) = C_n √y K_{s−½}(2π|n|y)` and Hecke's recursion,
for every `σ > 1` the integral `2 ∫_tile |ψ|² E(·, σ) dμ` is finite, `∑_n |C_n|² |n|^{−σ}` converges, and
`∑_{1 ≤ n ≤ N} |C_n|² ≤ A N^σ`. -/
theorem HeckeWave.rankin_average {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ C : ℤ → ℂ,
      (∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → ∀ n : ℤ, n ≠ 0 →
        lam p * C n = (√(p : ℝ) : ℂ) * (C (n * p) + if (p : ℤ) ∣ n then C (n / p) else 0)) ∧
      (∀ σ : ℝ, 1 < σ → 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z < ⊤) ∧
      (∀ σ : ℝ, 1 < σ → Summable fun n : ℤ => ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) ∧
      ∀ σ : ℝ, 1 < σ → ∃ A : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.Icc (1 : ℤ) N, ‖C n‖ ^ 2 ≤ A * (N : ℝ) ^ σ := by
  obtain ⟨C, hC, hrec⟩ := h.coeff_numbers
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  have hsum : ∀ σ : ℝ, 1 < σ → Summable fun n : ℤ => ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ) := by
    intro σ hσ
    have hσ0 : 0 < σ := by linarith
    have hfin := h.lintegral_lt_top hσ
    rw [rankin_selberg_of_coeff h.smooth h.inv h.odd h.half hC hσ0] at hfin
    have hc : ENNReal.ofReal ((2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (besselSq_pos hν hσ0))).ne'
    have hS : ∑' n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ)) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top hc] at hfin
      exact lt_irrefl _ hfin
    have e : ∀ n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ)) =
        ENNReal.ofReal (‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) := fun n => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    simp only [e] at hS
    refine (ENNReal.summable_toReal hS).congr fun n => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))]
  refine ⟨C, hC, hrec, fun σ hσ => h.lintegral_lt_top hσ, hsum, fun σ hσ => ?_⟩
  have hσ0 : 0 ≤ σ := by linarith
  refine ⟨∑' n : ℤ, ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ), fun N => ?_⟩
  have hle : ∀ n ∈ Finset.Icc (1 : ℤ) N, ‖C n‖ ^ 2 ≤ (N : ℝ) ^ σ * (‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : (0 : ℤ) < n)
    have hnN : |(n : ℝ)| ≤ N := by
      rw [abs_of_pos hn0]
      exact_mod_cast hn.2
    have hpos : 0 < |(n : ℝ)| ^ σ := Real.rpow_pos_of_pos (abs_pos.2 hn0.ne') _
    have hratio : 1 ≤ (N : ℝ) ^ σ * |(n : ℝ)| ^ (-σ) := by
      rw [Real.rpow_neg (abs_nonneg _), ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
      exact Real.rpow_le_rpow (abs_nonneg _) hnN hσ0
    calc ‖C n‖ ^ 2 = ‖C n‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖C n‖ ^ 2 * ((N : ℝ) ^ σ * |(n : ℝ)| ^ (-σ)) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (N : ℝ) ^ σ * (‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) := by ring
  calc ∑ n ∈ Finset.Icc (1 : ℤ) N, ‖C n‖ ^ 2
      ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, (N : ℝ) ^ σ * (‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) := Finset.sum_le_sum hle
    _ = (N : ℝ) ^ σ * ∑ n ∈ Finset.Icc (1 : ℤ) N, ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) ^ σ * ∑' n : ℤ, ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ) :=
        mul_le_mul_of_nonneg_left ((hsum σ hσ).sum_le_tsum _ fun n _ =>
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (∑' n : ℤ, ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) * (N : ℝ) ^ σ := mul_comm _ _

/-- **Ramanujan on average for Hartnoll–Yang's wave** (the wave of `exists_heckeWave`): `∑_n |C_n|² |n|^{−σ}` converges
for every `σ > 1`, and `∑_{1 ≤ n ≤ N} |C_n|² ≤ A N^σ`. -/
theorem wave_rankin_average : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (C : ℤ → ℂ),
    HeckeWave ψ s lam ∧ (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    (∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y) ∧
    (∀ p : ℕ, p.Prime → ∀ n : ℤ, n ≠ 0 →
      lam p * C n = (√(p : ℝ) : ℂ) * (C (n * p) + if (p : ℤ) ∣ n then C (n / p) else 0)) ∧
    (∀ σ : ℝ, 1 < σ → Summable fun n : ℤ => ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) ∧
    ∀ σ : ℝ, 1 < σ → ∃ A : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.Icc (1 : ℤ) N, ‖C n‖ ^ 2 ≤ A * (N : ℝ) ^ σ := by
  obtain ⟨ψ, s, lam, h, hreal⟩ := exists_heckeWave
  obtain ⟨C, hC, hrec, -, h1, h2⟩ := h.rankin_average
  exact ⟨ψ, s, lam, C, h, hreal, hC, hrec, h1, h2⟩

end RH.BilliardBound
