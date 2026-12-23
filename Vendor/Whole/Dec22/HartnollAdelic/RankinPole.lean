import Vendor.Whole.Dec22.HartnollAdelic.SymSqJoin

/-!
# The pole of the Rankin–Selberg series of an odd Hecke wave at `σ = 1`

* `lintegral_Ioc_rpow_mul_sq`: `∫₀¹ y^{σ−2} B² dy = B²/(σ − 1)`;
* `HeckeWave.lintegral_pole_le`: `2 ∫_tile |ψ|² E(·, σ) dμ ≤ B²/(σ − 1) + Q` for `σ ∈ (1, 2]`;
* `besselSq_lower`: `∫₀^∞ t^{σ−1} |K_ν(t)|² dt ≥ β > 0` uniformly in `σ ∈ [1, 2]`;
* `HeckeWave.rankin_pole_bound`: `(σ − 1) ∑_n |b(n)|² n^{−σ} ≤ M` for `σ ∈ (1, 2]`;
* `tsum_int_shift_bounds`, `row_bounds`: a row `∑_{n ∈ ℤ} ((n + θ)² + A²)^{−σ}` lies within `2A^{−2σ}` of
  `2A^{1−2σ} J(σ)`, `J(σ) = ∫₀^∞ (u² + 1)^{−σ} du`, `J(1) = π/2` (`halfJ_one`);
* `epsteinR_bounds`, `tendsto_epsteinR`: so `(σ − 1) ∑_{(m,n)} (y/|mz + n|²)^σ / (2ζ(2σ)) → 3/π`;
* `eisW_eq_epsteinR`, `eisW_residue`: `E(z, σ) = ∑_{(m,n)} (y/|mz + n|²)^σ / (2ζ(2σ))` at generic `z`, and
  `(σ − 1) E(z, σ) → 3/π`; `eisW_pole_le`: `(σ − 1) E(z, σ) ≤ 29 + y²` for `σ ∈ (1, 2]`, `y > ½`;
* `tendsto_besselSq`: `∫₀^∞ t^{σ−1} |K_ν|² dt` is continuous from the right at `σ = 1`;
* `HeckeWave.rankin_pole`: `(σ − 1) ∑_n |b(n)|² n^{−σ} → 6 ‖ψ‖²_tile / (∫₀^∞ |K_{s−½}|² dt · |C₁|²) > 0`.

On the proof path: the Rankin–Selberg series `∑ |b(n)|² n^{−σ} = ζ(σ) L(Sym² b, σ)/ζ(2σ)` of an odd Hecke wave has a
simple pole at `σ = 1`, with residue the residue `3/π` of the Eisenstein series times the wave's mass on the table, so no
odd Hecke wave has coefficients of Eisenstein type, whose series would have a double pole there.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Real Filter Topology RH.Bessel.ArchBessel

open scoped ENNReal MatrixGroups ContDiff

/-! ## 1. The unfolded integral near `σ = 1` -/

/-- `∫₀¹ y^{σ−2} B² dy = B²/(σ − 1)` for `σ > 1`. -/
theorem lintegral_Ioc_rpow_mul_sq {σ : ℝ} (hσ : 1 < σ) (B : ℝ) :
    ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (y ^ (σ - 2) * B ^ 2) = ENNReal.ofReal (B ^ 2 / (σ - 1)) := by
  have hint : IntegrableOn (fun y : ℝ => y ^ (σ - 2) * B ^ 2) (Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < σ - 2)).1).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
    fun y hy => mul_nonneg (Real.rpow_nonneg hy.1.le _) (sq_nonneg _))]
  congr 1
  rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < σ - 2)), show σ - 2 + 1 = σ - 1 by ring, Real.one_rpow,
    Real.zero_rpow (by linarith : σ - 1 ≠ 0), sub_zero]
  ring

/-- **The unfolded integral near its pole**: for an odd Hecke wave there are `B` and `Q ≥ 0` with
`2 ∫_tile |ψ|² E(·, σ) dμ ≤ B²/(σ − 1) + Q` for every `σ ∈ (1, 2]`; the part `y ≤ 1` of
`∫_0^∞ y^{σ−2} ∑_n |a_n(y)|² dy` gives the pole, the part `y ≥ 1` stays bounded by the decay at the cusp. -/
theorem HeckeWave.lintegral_pole_le {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ B Q : ℝ, 0 ≤ Q ∧ ∀ σ ∈ Ioc (1 : ℝ) 2,
      2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z ≤ ENNReal.ofReal (B ^ 2 / (σ - 1) + Q) := by
  obtain ⟨B, -, hB⟩ := h.bounded
  obtain ⟨D, -, hD⟩ := h.cusp_decay
  set Qe : ℝ≥0∞ := ∫⁻ y in Ioi (1 : ℝ),
    ENNReal.ofReal (D ^ 2 * (y ^ (1 : ℝ) * Real.exp (-(2 * π) * y ^ (1 : ℝ)))) with hQe
  have hQ : Qe ≠ ⊤ := by
    have hint : IntegrableOn (fun y : ℝ => D ^ 2 * (y ^ (1 : ℝ) * Real.exp (-(2 * π) * y ^ (1 : ℝ)))) (Ioi 1) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1) one_pos
        (by positivity : (0 : ℝ) < 2 * π)).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
    exact (Integrable.lintegral_lt_top hint).ne
  refine ⟨B, Qe.toReal, ENNReal.toReal_nonneg, fun σ hσ => ?_⟩
  obtain ⟨hσ1, hσ2⟩ := hσ
  rw [shimura_unfold h.smooth h.inv h.odd σ, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (by linarith)) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hQ]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  · rw [← lintegral_Ioc_rpow_mul_sq hσ1 B]
    refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
    have hy0 : 0 < y := hy.1
    have hb := sum_fc_sq_le h.smooth h.inv h.odd hy0 (M := B)
      (fun x => hB ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simp [hy0]⟩)
    calc ENNReal.ofReal (y ^ (σ - 2)) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2
        ≤ ENNReal.ofReal (y ^ (σ - 2)) * ENNReal.ofReal (B ^ 2) := mul_le_mul_right hb _
      _ = _ := (ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le _)).symm
  · refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
    have hy1 : 1 ≤ y := le_of_lt hy
    have hy0 : 0 < y := by linarith
    have hb := sum_fc_sq_le h.smooth h.inv h.odd hy0 (M := D * (√y * Real.exp (-π * y)))
      (fun x => hD x y hy1)
    have e1 : Real.exp (-π * y) ^ 2 = Real.exp (-(2 * π) * y) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : y ^ (σ - 2) * y = y ^ (σ - 1) := by
      rw [show σ - 1 = (σ - 2) + 1 by ring, Real.rpow_add_one hy0.ne']
    have e3 : y ^ (σ - 1) ≤ y := by
      have := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith : σ - 1 ≤ 1)
      rwa [Real.rpow_one] at this
    calc ENNReal.ofReal (y ^ (σ - 2)) * ∑' n : ℤ, ‖fc (slice ψ y) n‖ₑ ^ 2
        ≤ ENNReal.ofReal (y ^ (σ - 2)) * ENNReal.ofReal ((D * (√y * Real.exp (-π * y))) ^ 2) :=
          mul_le_mul_right hb _
      _ = ENNReal.ofReal (D ^ 2 * (y ^ (σ - 1) * Real.exp (-(2 * π) * y))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le _)]
          congr 1
          rw [mul_pow, mul_pow, Real.sq_sqrt hy0.le, e1, ← e2]
          ring
      _ ≤ ENNReal.ofReal (D ^ 2 * (y ^ (1 : ℝ) * Real.exp (-(2 * π) * y ^ (1 : ℝ)))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le) (sq_nonneg D)

/-! ## 2. A lower bound for the Bessel integral, uniform near `σ = 1` -/

/-- **`∫₀^∞ t^{σ−1} |K_ν(t)|² dt` is bounded below on `σ ∈ [1, 2]`**, for `Re ν = 0`: by `β = ∫₀^∞ min(1, t) |K_ν(t)|² dt`,
which is positive because `∫₀^∞ |K_ν(t)|² dt` is (`besselSq_pos`). -/
theorem besselSq_lower {ν : ℂ} (hν : ν.re = 0) :
    ∃ β : ℝ, 0 < β ∧ ∀ σ ∈ Icc (1 : ℝ) 2, β ≤ besselSq ν σ := by
  set g : ℝ → ℝ := fun t => t ^ ((1 : ℝ) - 1) * ‖besselKernel ν t‖ ^ 2 with hg
  have hgi : IntegrableOn g (Ioi 0) := (besselSq_eq hν one_pos).1
  have hg0 : ∀ t : ℝ, 0 ≤ g t := fun t => by
    simp only [hg, sub_self, Real.rpow_zero, one_mul]; positivity
  set f : ℝ → ℝ := fun t => min 1 |t| * g t with hf
  have hm0 : ∀ t : ℝ, 0 ≤ min 1 |t| := fun t => le_min zero_le_one (abs_nonneg t)
  have hf0 : ∀ t : ℝ, 0 ≤ f t := fun t => mul_nonneg (hm0 t) (hg0 t)
  have hfi : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' hgi ((continuous_const.min continuous_abs).aestronglyMeasurable.mul
      hgi.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    simp only [hf, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hm0 t), abs_of_nonneg (hg0 t)]
    exact mul_le_of_le_one_left (hg0 t) (min_le_left _ _)
  refine ⟨∫ t in Ioi 0, f t, ?_, fun σ hσ => ?_⟩
  · refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi fun t _ => hf0 t) fun h0 => ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf0) hfi).1 h0.symm
    have hgz : g =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with t ht ht0
      have hm : 0 < min 1 |t| := lt_min one_pos (abs_pos.2 (ne_of_gt ht0))
      exact (mul_eq_zero.1 ht).resolve_left hm.ne'
    have hpos := besselSq_pos hν one_pos
    rw [besselSq, integral_congr_ae hgz] at hpos
    simp at hpos
  · refine integral_mono_of_nonneg (Eventually.of_forall hf0) (besselSq_eq hν (by linarith [hσ.1])).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    simp only [hf, hg, sub_self, Real.rpow_zero, one_mul, abs_of_pos ht0]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases le_or_gt 1 t with h1 | h1
    · exact (min_le_left _ _).trans (Real.one_le_rpow h1 (by linarith [hσ.1]))
    · refine (min_le_right _ _).trans ?_
      have := Real.rpow_le_rpow_of_exponent_ge ht0 h1.le (by linarith [hσ.2] : σ - 1 ≤ 1)
      rwa [Real.rpow_one] at this

/-! ## 3. The pole is at most simple -/

/-- **The Rankin–Selberg series of an odd Hecke wave has at most a simple pole at `σ = 1`**: with `HeckeWave.euler`'s
`C₁ ≠ 0` and `b` (Hecke's recursion, `b(0) = 0`, `b(p) = λ_p/√p`), `∑_n |b(n)|² n^{−σ}` converges for `σ > 1` and
`(σ − 1) ∑_n |b(n)|² n^{−σ}` is bounded on `σ ∈ (1, 2]`. -/
theorem HeckeWave.rankin_pole_bound {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y →
        coeffLine ψ n y = C₁ * b n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      (∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) ∧
      ∃ M : ℝ, ∀ σ ∈ Ioc (1 : ℝ) 2, (σ - 1) * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) ≤ M := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, -, hsum, hI⟩ := h.symSq_bridge
  obtain ⟨B, Q, hQ, hle⟩ := h.lintegral_pole_le
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  obtain ⟨β, hβ, hβle⟩ := besselSq_lower hν
  have hC : 0 < 2 * ‖C₁‖ ^ 2 := by have := norm_pos_iff.2 hC1; positivity
  set P0 : ℝ := (2 * π) ^ (-(2 : ℝ)) * β with hP0d
  have hP0 : 0 < P0 := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hβ
  refine ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hsum, (B ^ 2 + Q) / (P0 * (2 * ‖C₁‖ ^ 2)), fun σ hσ => ?_⟩
  obtain ⟨hσ1, hσ2⟩ := hσ
  have hσ0 : 0 < σ - 1 := by linarith
  set S := ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ) with hSd
  have hS0 : 0 ≤ S := tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hP : P0 ≤ (2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ :=
    mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith))
      (hβle σ ⟨hσ1.le, hσ2⟩) hβ.le (Real.rpow_nonneg (by positivity) _)
  have h1 := (hI σ hσ1).symm.trans_le (hle σ ⟨hσ1, hσ2⟩)
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg (div_nonneg (sq_nonneg _) hσ0.le) hQ)] at h1
  rw [le_div_iff₀ (mul_pos hP0 hC)]
  calc (σ - 1) * S * (P0 * (2 * ‖C₁‖ ^ 2))
      = P0 * ((σ - 1) * (2 * ‖C₁‖ ^ 2 * S)) := by ring
    _ ≤ ((2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ) * ((σ - 1) * (2 * ‖C₁‖ ^ 2 * S)) :=
        mul_le_mul_of_nonneg_right hP (by positivity)
    _ = (σ - 1) * ((2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ * (2 * ‖C₁‖ ^ 2 * S)) := by ring
    _ ≤ (σ - 1) * (B ^ 2 / (σ - 1) + Q) := mul_le_mul_of_nonneg_left h1 hσ0.le
    _ = B ^ 2 + (σ - 1) * Q := by field_simp
    _ ≤ B ^ 2 + Q := by nlinarith

/-! ## 4. A row of the lattice against its integral -/

theorem indicator_Ioi_comp_add (f : ℝ → ℝ) (c t : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun u => f (u + c)) t = (Ioi c).indicator f (t + c) := by
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
      indicator_of_mem (show t + c ∈ Ioi c by rw [mem_Ioi]; linarith)]
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
      indicator_of_notMem (show t + c ∉ Ioi c by rw [mem_Ioi]; linarith)]

theorem integrableOn_Ioi_comp_add {f : ℝ → ℝ} {c : ℝ} (hf : IntegrableOn f (Ioi c)) :
    IntegrableOn (fun u => f (u + c)) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hf ⊢
  exact (hf.comp_add_right c).congr (Eventually.of_forall fun t => (indicator_Ioi_comp_add f c t).symm)

theorem integral_Ioi_comp_add (f : ℝ → ℝ) (c : ℝ) : ∫ u in Ioi 0, f (u + c) = ∫ t in Ioi c, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  simp_rw [indicator_Ioi_comp_add f c]
  exact integral_add_right_eq_self _ c

/-- For `f ≥ 0` antitone on `[0, ∞)` and integrable on `(0, ∞)`, and `0 ≤ c ≤ 1`:
`∫_{(0,∞)} f − f(0) ≤ ∑_{k ≥ 0} f(k + c) ≤ f(0) + ∫_{(0,∞)} f`. -/
theorem tsum_shift_half {f : ℝ → ℝ} (hnn : ∀ t, 0 ≤ f t) (hanti : AntitoneOn f (Ici 0))
    (hint : IntegrableOn f (Ioi 0)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Summable (fun k : ℕ => f (k + c)) ∧ (∫ t in Ioi 0, f t) - f 0 ≤ ∑' k : ℕ, f (k + c) ∧
      ∑' k : ℕ, f (k + c) ≤ f 0 + ∫ t in Ioi 0, f t := by
  set g : ℝ → ℝ := fun u => f (u + c) with hg
  have hganti : AntitoneOn g (Ici 0) := fun a ha b hb hab =>
    hanti (show a + c ∈ Ici 0 by rw [mem_Ici] at ha ⊢; linarith)
      (show b + c ∈ Ici 0 by rw [mem_Ici] at hb ⊢; linarith) (by linarith)
  have hgint : IntegrableOn g (Ioi 0) := integrableOn_Ioi_comp_add (hint.mono_set (Ioi_subset_Ioi hc0))
  have hgnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t _ => hnn _
  have hsum := hganti.summable_of_integrableOn_Ioi_zero hgint hgnn
  have hup := hganti.tsum_le_integral hgint hgnn
  have hlo := hganti.integral_le_tsum hsum hgnn
  rw [hg, integral_Ioi_comp_add] at hup hlo
  have hsplit : ∫ t in Ioi 0, f t = (∫ t in Ioc 0 c, f t) + ∫ t in Ioi c, f t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi hc0)), Ioc_union_Ioi_eq_Ioi hc0]
  have hIoc : ∫ t in Ioc 0 c, f t ≤ f 0 := by
    calc ∫ t in Ioc 0 c, f t ≤ ∫ _ in Ioc 0 c, f 0 :=
          setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
            fun t ht => hanti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) (show t ∈ Ici (0 : ℝ) from ht.1.le) ht.1.le
      _ = c * f 0 := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
            sub_zero, smul_eq_mul]
      _ ≤ f 0 := by nlinarith [hnn 0]
  have hIoc0 : 0 ≤ ∫ t in Ioc 0 c, f t := setIntegral_nonneg measurableSet_Ioc fun t _ => hnn t
  have hfc : f c ≤ f 0 := hanti (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) (show c ∈ Ici (0 : ℝ) from hc0) hc0
  have hle : ∫ t in Ioi c, f t ≤ ∫ t in Ioi 0, f t := by linarith
  refine ⟨hsum, ?_, ?_⟩
  · have : ∫ t in Ioi c, f t ≤ ∑' k : ℕ, f (k + c) := hlo
    linarith
  · have : ∑' k : ℕ, f (k + c) ≤ f (0 + c) + ∫ t in Ioi c, f t := hup
    rw [zero_add] at this
    linarith

/-- **A two-sided row against its integral**: for `f` even, nonnegative, antitone on `[0, ∞)` and integrable on
`(0, ∞)`, and every shift `θ`, `∑_{n ∈ ℤ} f(n + θ)` converges and
`2 ∫_{(0,∞)} f − 2 f(0) ≤ ∑_n f(n + θ) ≤ 2 f(0) + 2 ∫_{(0,∞)} f`. -/
theorem tsum_int_shift_bounds {f : ℝ → ℝ} (heven : ∀ t, f (-t) = f t) (hnn : ∀ t, 0 ≤ f t)
    (hanti : AntitoneOn f (Ici 0)) (hint : IntegrableOn f (Ioi 0)) (θ : ℝ) :
    Summable (fun n : ℤ => f (n + θ)) ∧
      2 * (∫ t in Ioi 0, f t) - 2 * f 0 ≤ ∑' n : ℤ, f (n + θ) ∧
      ∑' n : ℤ, f (n + θ) ≤ 2 * f 0 + 2 * ∫ t in Ioi 0, f t := by
  have h0 : 0 ≤ Int.fract θ := Int.fract_nonneg θ
  have h1 : Int.fract θ < 1 := Int.fract_lt_one θ
  obtain ⟨hs₀, hl₀, hu₀⟩ := tsum_shift_half hnn hanti hint h0 h1.le
  obtain ⟨hs₁, hl₁, hu₁⟩ := tsum_shift_half hnn hanti hint (by linarith : 0 ≤ 1 - Int.fract θ)
    (by linarith : 1 - Int.fract θ ≤ 1)
  set F : ℤ → ℝ := fun n => f (n + Int.fract θ) with hFd
  have hpos : ∀ k : ℕ, F k = f (k + Int.fract θ) := fun k => by simp [hFd]
  have hneg : ∀ k : ℕ, F (-(k + 1 : ℤ)) = f (k + (1 - Int.fract θ)) := fun k => by
    simp only [hFd]
    rw [← heven]
    congr 1
    push_cast
    ring
  have hF : HasSum F (∑' k : ℕ, f (k + Int.fract θ) + ∑' k : ℕ, f (k + (1 - Int.fract θ))) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · simpa only [hpos] using hs₀.hasSum
    · simpa only [hneg] using hs₁.hasSum
  have hθ : ∀ n : ℤ, F (n + ⌊θ⌋) = f (n + θ) := fun n => by
    simp only [hFd]
    congr 1
    rw [Int.cast_add, add_assoc, Int.floor_add_fract]
  have hF' : HasSum (fun n : ℤ => f (n + θ))
      (∑' k : ℕ, f (k + Int.fract θ) + ∑' k : ℕ, f (k + (1 - Int.fract θ))) := by
    have := (Equiv.addRight ⌊θ⌋).hasSum_iff.2 hF
    simpa only [Function.comp_def, Equiv.coe_addRight, hθ] using this
  refine ⟨hF'.summable, ?_, ?_⟩ <;> rw [hF'.tsum_eq] <;> linarith

/-! ## 5. One row of the Epstein sum -/

/-- `J(σ) = ∫_0^∞ (u² + 1)^{−σ} du`. -/
noncomputable def halfJ (σ : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), (u ^ 2 + 1) ^ (-σ)

theorem continuous_rpow_neg_sq_add_one (σ : ℝ) : Continuous fun u : ℝ => (u ^ 2 + 1) ^ (-σ) :=
  ((continuous_pow 2).add continuous_const).rpow_const fun u =>
    Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg u) one_pos).ne'

theorem rpow_neg_sq_add_one_le {σ : ℝ} (hσ : 1 ≤ σ) (u : ℝ) : (u ^ 2 + 1) ^ (-σ) ≤ (1 + u ^ 2)⁻¹ := by
  rw [add_comm (u ^ 2), ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)

theorem integrable_rpow_neg_sq_add_one {σ : ℝ} (hσ : 1 ≤ σ) :
    Integrable fun u : ℝ => (u ^ 2 + 1) ^ (-σ) := by
  refine integrable_inv_one_add_sq.mono' (continuous_rpow_neg_sq_add_one σ).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact rpow_neg_sq_add_one_le hσ u

theorem halfJ_one : halfJ 1 = π / 2 := by
  have e : ∀ u : ℝ, (u ^ 2 + 1) ^ (-(1 : ℝ)) = (1 + u ^ 2)⁻¹ := fun u => by
    rw [Real.rpow_neg_one, add_comm]
  rw [halfJ]
  simp_rw [e]
  rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]

theorem halfJ_nonneg (σ : ℝ) : 0 ≤ halfJ σ :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => Real.rpow_nonneg (by positivity) _

theorem halfJ_le {σ : ℝ} (hσ : 1 ≤ σ) : halfJ σ ≤ π / 2 := by
  rw [← halfJ_one]
  refine setIntegral_mono (integrable_rpow_neg_sq_add_one hσ).integrableOn
    (integrable_rpow_neg_sq_add_one le_rfl).integrableOn fun u => ?_
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)

/-- `J(σ) → J(1) = π/2` as `σ → 1⁺`. -/
theorem tendsto_halfJ : Tendsto halfJ (𝓝[>] 1) (𝓝 (π / 2)) := by
  rw [← halfJ_one]
  show Tendsto (fun σ : ℝ => ∫ u in Ioi (0 : ℝ), (u ^ 2 + 1) ^ (-σ)) (𝓝[>] 1)
    (𝓝 (∫ u in Ioi (0 : ℝ), (u ^ 2 + 1) ^ (-(1 : ℝ))))
  refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => (1 + u ^ 2)⁻¹)
    (Eventually.of_forall fun σ => (continuous_rpow_neg_sq_add_one σ).aestronglyMeasurable) ?_
    integrable_inv_one_add_sq.integrableOn (Eventually.of_forall fun u => ?_)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact rpow_neg_sq_add_one_le (le_of_lt hσ) u
  · exact (continuousAt_const.rpow continuousAt_id.neg (Or.inl (by positivity))).tendsto.mono_left
      nhdsWithin_le_nhds

theorem rowF_comp_mul (σ : ℝ) {A : ℝ} (hA : 0 < A) (u : ℝ) :
    ((A * u) ^ 2 + A ^ 2) ^ (-σ) = A ^ (-(2 * σ)) * (u ^ 2 + 1) ^ (-σ) := by
  rw [show (A * u) ^ 2 + A ^ 2 = A ^ 2 * (u ^ 2 + 1) by ring, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
  push_cast
  ring_nf

theorem integrableOn_rowF {σ : ℝ} (hσ : 1 ≤ σ) {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ)) 0 hA).1
  rw [mul_zero] at h
  refine h ?_
  simp only [rowF_comp_mul σ hA]
  exact (integrable_rpow_neg_sq_add_one hσ).integrableOn.const_mul _

theorem integral_rowF (σ : ℝ) {A : ℝ} (hA : 0 < A) :
    ∫ t in Ioi (0 : ℝ), (t ^ 2 + A ^ 2) ^ (-σ) = A ^ (1 - 2 * σ) * halfJ σ := by
  have hA0 := hA.ne'
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ)) 0 hA
  rw [mul_zero] at h
  simp only [rowF_comp_mul σ hA, integral_const_mul, smul_eq_mul] at h
  rw [halfJ, show 1 - 2 * σ = 1 + -(2 * σ) by ring, Real.rpow_add hA, Real.rpow_one, mul_assoc, h]
  field_simp

/-- **One row of the Epstein sum against its integral**: for `σ ≥ 1`, `A > 0` and every `θ`,
`2 A^{1−2σ} J(σ) − 2 A^{−2σ} ≤ ∑_n ((n + θ)² + A²)^{−σ} ≤ 2 A^{−2σ} + 2 A^{1−2σ} J(σ)`. -/
theorem row_bounds {σ : ℝ} (hσ : 1 ≤ σ) {A : ℝ} (hA : 0 < A) (θ : ℝ) :
    Summable (fun n : ℤ => (((n : ℝ) + θ) ^ 2 + A ^ 2) ^ (-σ)) ∧
      2 * (A ^ (1 - 2 * σ) * halfJ σ) - 2 * A ^ (-(2 * σ)) ≤ ∑' n : ℤ, (((n : ℝ) + θ) ^ 2 + A ^ 2) ^ (-σ) ∧
      ∑' n : ℤ, (((n : ℝ) + θ) ^ 2 + A ^ 2) ^ (-σ) ≤ 2 * A ^ (-(2 * σ)) + 2 * (A ^ (1 - 2 * σ) * halfJ σ) := by
  have hanti : AntitoneOn (fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ)) (Ici 0) := fun a ha b _ hab =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [mem_Ici.1 ha]) (by linarith)
  have h0 : ((0 : ℝ) ^ 2 + A ^ 2) ^ (-σ) = A ^ (-(2 * σ)) := by
    have := rowF_comp_mul σ hA 0
    simpa using this
  obtain ⟨hs, hl, hu⟩ := tsum_int_shift_bounds (f := fun t : ℝ => (t ^ 2 + A ^ 2) ^ (-σ))
    (fun t => by simp only [neg_sq]) (fun t => Real.rpow_nonneg (by positivity) _) hanti
    (integrableOn_rowF hσ hA) θ
  simp only [integral_rowF σ hA, h0] at hl hu
  exact ⟨hs, hl, hu⟩

/-! ## 6. The Epstein sum near `σ = 1` -/

/-- `ζ(p) = ∑_n n^{−p}` as a real series. -/
noncomputable def zetaR (p : ℝ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ p

theorem hasSum_succ_rpow {p : ℝ} (hp : 1 < p) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-p)) (zetaR p) := by
  have hs := Real.summable_one_div_nat_rpow.2 hp
  rw [zetaR, hs.tsum_eq_zero_add]
  have h0 : 1 / ((0 : ℕ) : ℝ) ^ p = 0 := by simp [Real.zero_rpow (by linarith : p ≠ 0)]
  rw [h0, zero_add]
  refine ((summable_nat_add_iff 1).2 hs).hasSum.congr_fun fun k => ?_
  push_cast
  rw [Real.rpow_neg (by positivity), one_div]

theorem one_le_zetaR {p : ℝ} (hp : 1 < p) : 1 ≤ zetaR p := by
  have h := (Real.summable_one_div_nat_rpow.2 hp).le_tsum 1 fun j _ => by positivity
  simpa [zetaR] using h

theorem zetaR_le {p : ℝ} (hp : 1 < p) : zetaR p ≤ 1 + 1 / (p - 1) := by
  rw [← (hasSum_succ_rpow hp).tsum_eq]
  have hanti : AntitoneOn (fun t : ℝ => (t + 1) ^ (-p)) (Ici 0) := fun a ha b _ hab =>
    Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.1 ha]) (by linarith) (by linarith)
  have hint : IntegrableOn (fun t : ℝ => (t + 1) ^ (-p)) (Ioi 0) :=
    integrableOn_Ioi_comp_add (f := fun t : ℝ => t ^ (-p)) (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
  have h := hanti.tsum_le_integral hint fun t ht => Real.rpow_nonneg (by linarith [mem_Ioi.1 ht]) _
  have hI : ∫ u in Ioi (0 : ℝ), (u + 1) ^ (-p) = ∫ t in Ioi (1 : ℝ), t ^ (-p) :=
    integral_Ioi_comp_add (fun t : ℝ => t ^ (-p)) 1
  beta_reduce at h
  rw [hI, integral_Ioi_rpow_of_lt (by linarith) one_pos, zero_add, Real.one_rpow, Real.one_rpow] at h
  have e : -(1 : ℝ) / (-p + 1) = 1 / (p - 1) := by
    rw [show -p + 1 = -(p - 1) by ring, div_neg, neg_div, neg_neg]
  linarith [e]

theorem hasSum_int_natAbs {w : ℕ → ℝ} {a : ℝ} (hw : HasSum (fun k : ℕ => w (k + 1)) a) :
    HasSum (fun m : ℤ => w m.natAbs) (w 0 + 2 * a) := by
  have h1 : HasSum (fun k : ℕ => w ((k : ℤ).natAbs)) (w 0 + a) := by
    simp only [Int.natAbs_natCast]
    refine (hasSum_nat_add_iff' 1).1 ?_
    rw [Finset.sum_range_one, add_sub_cancel_left]
    exact hw
  have h2 : HasSum (fun k : ℕ => w (-((k : ℤ) + 1)).natAbs) a := by
    have e : ∀ k : ℕ, (-((k : ℤ) + 1)).natAbs = k + 1 := fun k => by omega
    simp only [e]
    exact hw
  have := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => w m.natAbs) h1 h2
  rwa [add_assoc, ← two_mul] at this

/-- The row `m = 0`: `∑_{n ∈ ℤ} (n²)^{−σ} = 2ζ(2σ)`. -/
theorem hasSum_row_zero {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℤ => ((n : ℝ) ^ 2) ^ (-σ)) (2 * zetaR (2 * σ)) := by
  have hw : HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2) ^ (-σ)) (zetaR (2 * σ)) := by
    refine (hasSum_succ_rpow (by linarith : 1 < 2 * σ)).congr_fun fun k => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    ring_nf
  have h := hasSum_int_natAbs (w := fun j : ℕ => ((j : ℝ) ^ 2) ^ (-σ)) hw
  have e0 : ((0 : ℝ) ^ 2) ^ (-σ) = 0 := by simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  simp only [Nat.cast_zero, e0, zero_add] at h
  refine h.congr_fun fun n => ?_
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The real Epstein sum `∑_{(m, n) ∈ ℤ²} (Im z/|mz + n|²)^σ`. -/
noncomputable def epsteinR (σ : ℝ) (z : ℍ) : ℝ :=
  ∑' v : Fin 2 → ℤ, (z.im / Complex.normSq ((v 0 : ℂ) * z + v 1)) ^ σ

theorem normSq_lattice (z : ℍ) (m n : ℤ) :
    Complex.normSq ((m : ℂ) * z + n) = ((n : ℝ) + m * z.re) ^ 2 + (m * z.im) ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.add_im,
    Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

theorem div_rpow_eq {y q : ℝ} (hy : 0 ≤ y) (hq : 0 ≤ q) (σ : ℝ) : (y / q) ^ σ = y ^ σ * q ^ (-σ) := by
  rw [Real.div_rpow hy hq, Real.rpow_neg hq, div_eq_mul_inv]

/-- **The Epstein sum, row by row**: for `σ > 1`, with `y = Im z`,
`y^σ (2ζ(2σ) + 4ζ(2σ−1) y^{1−2σ} J(σ) − 4ζ(2σ) y^{−2σ}) ≤ ∑_{(m,n)} (y/|mz + n|²)^σ
≤ y^σ (2ζ(2σ) + 4ζ(2σ) y^{−2σ} + 4ζ(2σ−1) y^{1−2σ} J(σ))`. -/
theorem epsteinR_bounds {σ : ℝ} (hσ : 1 < σ) (z : ℍ) :
    z.im ^ σ * (2 * zetaR (2 * σ) + 2 * (2 * (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ) * halfJ σ) -
        2 * (zetaR (2 * σ) * z.im ^ (-(2 * σ))))) ≤ epsteinR σ z ∧
      epsteinR σ z ≤ z.im ^ σ * (2 * zetaR (2 * σ) + 2 * (2 * (zetaR (2 * σ) * z.im ^ (-(2 * σ))) +
        2 * (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ) * halfJ σ))) := by
  have hy : 0 < z.im := z.im_pos
  have hσ1 : 1 ≤ σ := hσ.le
  set R : ℤ × ℤ → ℝ := fun p => (((p.2 : ℝ) + p.1 * z.re) ^ 2 + (p.1 * z.im) ^ 2) ^ (-σ) with hR
  have hR0 : ∀ p, 0 ≤ R p := fun p => Real.rpow_nonneg (by positivity) _
  set WU : ℕ → ℝ := fun k => if k = 0 then 2 * zetaR (2 * σ) else
    2 * ((k : ℝ) * z.im) ^ (-(2 * σ)) + 2 * (((k : ℝ) * z.im) ^ (1 - 2 * σ) * halfJ σ) with hWU
  set WL : ℕ → ℝ := fun k => if k = 0 then 2 * zetaR (2 * σ) else
    2 * (((k : ℝ) * z.im) ^ (1 - 2 * σ) * halfJ σ) - 2 * ((k : ℝ) * z.im) ^ (-(2 * σ)) with hWL
  have hp2 : HasSum (fun k : ℕ => (((k : ℝ) + 1) * z.im) ^ (-(2 * σ))) (zetaR (2 * σ) * z.im ^ (-(2 * σ))) := by
    refine ((hasSum_succ_rpow (by linarith : 1 < 2 * σ)).mul_right (z.im ^ (-(2 * σ)))).congr_fun fun k => ?_
    rw [Real.mul_rpow (by positivity) hy.le]
  have hp1 : HasSum (fun k : ℕ => (((k : ℝ) + 1) * z.im) ^ (1 - 2 * σ))
      (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ)) := by
    refine ((hasSum_succ_rpow (by linarith : 1 < 2 * σ - 1)).mul_right (z.im ^ (1 - 2 * σ))).congr_fun fun k => ?_
    rw [Real.mul_rpow (by positivity) hy.le, neg_sub]
  have hU1 : HasSum (fun k : ℕ => WU (k + 1)) (2 * (zetaR (2 * σ) * z.im ^ (-(2 * σ))) +
      2 * (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ) * halfJ σ)) := by
    refine ((hp2.mul_left 2).add ((hp1.mul_right (halfJ σ)).mul_left 2)).congr_fun fun k => ?_
    simp only [hWU, Nat.add_one_ne_zero, if_false]
    push_cast
    ring
  have hL1 : HasSum (fun k : ℕ => WL (k + 1)) (2 * (zetaR (2 * σ - 1) * z.im ^ (1 - 2 * σ) * halfJ σ) -
      2 * (zetaR (2 * σ) * z.im ^ (-(2 * σ)))) := by
    refine (((hp1.mul_right (halfJ σ)).mul_left 2).sub (hp2.mul_left 2)).congr_fun fun k => ?_
    simp only [hWL, Nat.add_one_ne_zero, if_false]
    push_cast
    ring
  have hU0 : WU 0 = 2 * zetaR (2 * σ) := by simp [hWU]
  have hL0 : WL 0 = 2 * zetaR (2 * σ) := by simp [hWL]
  have hsU := hasSum_int_natAbs (w := WU) hU1
  have hsL := hasSum_int_natAbs (w := WL) hL1
  rw [hU0] at hsU
  rw [hL0] at hsL
  -- the rows
  have hrow : ∀ m : ℤ, Summable (fun n : ℤ => R (m, n)) ∧ WL m.natAbs ≤ ∑' n : ℤ, R (m, n) ∧
      ∑' n : ℤ, R (m, n) ≤ WU m.natAbs := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 : HasSum (fun n : ℤ => R (0, n)) (2 * zetaR (2 * σ)) := by
        refine (hasSum_row_zero hσ).congr_fun fun n => ?_
        simp only [hR, Int.cast_zero, zero_mul, add_zero]
        ring_nf
      rw [Int.natAbs_zero, hU0, hL0, h0.tsum_eq]
      exact ⟨h0.summable, le_rfl, le_rfl⟩
    · have hA : 0 < |(m : ℝ)| * z.im := mul_pos (abs_pos.2 (Int.cast_ne_zero.2 hm)) hy
      obtain ⟨hs, hl, hu⟩ := row_bounds hσ1 hA (m * z.re)
      have hk : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
      have hkA : ((m.natAbs : ℕ) : ℝ) * z.im = |(m : ℝ)| * z.im := by rw [Nat.cast_natAbs, Int.cast_abs]
      have hRm : (fun n : ℤ => R (m, n)) =
          fun n : ℤ => (((n : ℝ) + m * z.re) ^ 2 + (|(m : ℝ)| * z.im) ^ 2) ^ (-σ) := by
        funext n
        simp only [hR]
        rw [mul_pow, mul_pow, sq_abs]
      have eU : WU m.natAbs = 2 * (|(m : ℝ)| * z.im) ^ (-(2 * σ)) +
          2 * ((|(m : ℝ)| * z.im) ^ (1 - 2 * σ) * halfJ σ) := by
        simp only [hWU, hk, if_false, hkA]
      have eL : WL m.natAbs = 2 * ((|(m : ℝ)| * z.im) ^ (1 - 2 * σ) * halfJ σ) -
          2 * (|(m : ℝ)| * z.im) ^ (-(2 * σ)) := by
        simp only [hWL, hk, if_false, hkA]
      rw [hRm, eU, eL]
      exact ⟨hs, hl, hu⟩
  have hRowS : Summable fun m : ℤ => ∑' n : ℤ, R (m, n) :=
    Summable.of_nonneg_of_le (fun m => tsum_nonneg fun n => hR0 _) (fun m => (hrow m).2.2) hsU.summable
  have hRS : Summable R := (summable_prod_of_nonneg (fun p => hR0 p)).2 ⟨fun m => (hrow m).1, hRowS⟩
  have hprod : ∑' p : ℤ × ℤ, R p = ∑' m : ℤ, ∑' n : ℤ, R (m, n) := hRS.tsum_prod' fun m => (hrow m).1
  have hZ : epsteinR σ z = z.im ^ σ * ∑' p : ℤ × ℤ, R p := by
    rw [epsteinR, ← tsum_mul_left, ← (finTwoArrowEquiv ℤ).symm.tsum_eq
      (fun v : Fin 2 → ℤ => (z.im / Complex.normSq ((v 0 : ℂ) * z + v 1)) ^ σ)]
    refine tsum_congr fun p => ?_
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [normSq_lattice, div_rpow_eq hy.le (by positivity)]
  have hlo := hsL.summable.tsum_le_tsum (fun m => (hrow m).2.1) hRowS
  have hup := hRowS.tsum_le_tsum (fun m => (hrow m).2.2) hsU.summable
  rw [hZ, hprod]
  constructor
  · rw [← hsL.tsum_eq]
    exact mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hy.le _)
  · rw [← hsU.tsum_eq]
    exact mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hy.le _)

/-! ## 7. The residue of the Epstein sum -/

/-- `ζ(2σ) → ζ(2) = π²/6` as `σ → 1⁺`. -/
theorem tendsto_zetaR_two_mul : Tendsto (fun σ : ℝ => zetaR (2 * σ)) (𝓝[>] 1) (𝓝 (π ^ 2 / 6)) := by
  rw [← hasSum_zeta_two.tsum_eq]
  show Tendsto (fun σ : ℝ => ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * σ)) (𝓝[>] 1) (𝓝 (∑' n : ℕ, 1 / (n : ℝ) ^ 2))
  refine tendsto_tsum_of_dominated_convergence (bound := fun n : ℕ => 1 / (n : ℝ) ^ 2)
    hasSum_zeta_two.summable (fun n => ?_) ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have h2 : (2 : ℝ) * σ ≠ 0 := by have : (1 : ℝ) < σ := hσ; positivity
      simp [Real.zero_rpow h2]
    · have hc : ContinuousAt (fun σ : ℝ => 1 / (n : ℝ) ^ (2 * σ)) 1 :=
        continuousAt_const.div (continuousAt_const.rpow (continuousAt_const.mul continuousAt_id)
          (Or.inl (by positivity))) (by positivity)
      have h1 : Tendsto (fun σ : ℝ => 1 / (n : ℝ) ^ (2 * σ)) (𝓝 1) (𝓝 (1 / (n : ℝ) ^ 2)) := by
        simpa using hc.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : (1 : ℝ) < σ := hσ
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by positivity : (2 : ℝ) * σ ≠ 0)]
    · apply one_div_le_one_div_of_le (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by push_cast; linarith)

/-- `(σ − 1) ζ(2σ − 1) → ½` as `σ → 1⁺`. -/
theorem tendsto_sub_mul_zetaR : Tendsto (fun σ : ℝ => (σ - 1) * zetaR (2 * σ - 1)) (𝓝[>] 1) (𝓝 (1 / 2)) := by
  have hmap : Tendsto (fun σ : ℝ => 2 * σ - 1) (𝓝[>] 1) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun σ : ℝ => 2 * σ - 1) (𝓝 1) (𝓝 (2 * 1 - 1)) :=
        ((continuous_const.mul continuous_id).sub continuous_const).tendsto 1
      rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ1 : (1 : ℝ) < σ := hσ
      show (1 : ℝ) < 2 * σ - 1
      linarith
  have h := (tendsto_sub_mul_tsum_nat_rpow.comp hmap).const_mul (1 / 2)
  rw [mul_one] at h
  refine h.congr fun σ => ?_
  simp only [Function.comp_apply, zetaR]
  ring

theorem rpow_le_rpow_add_rpow {y a b e : ℝ} (hy : 0 < y) (ha : a ≤ e) (hb : e ≤ b) :
    y ^ e ≤ y ^ a + y ^ b := by
  rcases le_or_gt 1 y with h | h
  · exact (Real.rpow_le_rpow_of_exponent_le h hb).trans (le_add_of_nonneg_left (Real.rpow_nonneg hy.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge hy h.le ha).trans (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _))

theorem zetaR_sub_mul_le {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) : (σ - 1) * zetaR (2 * σ - 1) ≤ 3 / 2 := by
  have h := zetaR_le (by linarith : 1 < 2 * σ - 1)
  have hs : 0 < σ - 1 := by linarith
  have hs' : σ - 1 ≠ 0 := hs.ne'
  calc (σ - 1) * zetaR (2 * σ - 1) ≤ (σ - 1) * (1 + 1 / (2 * σ - 1 - 1)) := mul_le_mul_of_nonneg_left h hs.le
    _ = σ - 1 + 1 / 2 := by rw [show 2 * σ - 1 - 1 = 2 * (σ - 1) by ring]; field_simp
    _ ≤ 3 / 2 := by linarith

/-- The two sides of `epsteinR_bounds`, times `σ − 1`, over `2ζ(2σ)`. -/
theorem epsteinR_sandwich {σ : ℝ} (hσ : 1 < σ) (z : ℍ) :
    ((σ - 1) * (2 * z.im ^ σ * zetaR (2 * σ) + (-4) * (z.im ^ (-σ) * zetaR (2 * σ))) +
        4 * (z.im ^ (1 - σ) * halfJ σ * ((σ - 1) * zetaR (2 * σ - 1)))) / (2 * zetaR (2 * σ)) ≤
      (σ - 1) * epsteinR σ z / (2 * zetaR (2 * σ)) ∧
    (σ - 1) * epsteinR σ z / (2 * zetaR (2 * σ)) ≤
      ((σ - 1) * (2 * z.im ^ σ * zetaR (2 * σ) + 4 * (z.im ^ (-σ) * zetaR (2 * σ))) +
        4 * (z.im ^ (1 - σ) * halfJ σ * ((σ - 1) * zetaR (2 * σ - 1)))) / (2 * zetaR (2 * σ)) := by
  have hy : 0 < z.im := z.im_pos
  obtain ⟨hl, hu⟩ := epsteinR_bounds hσ z
  have e1 : z.im ^ σ * z.im ^ (1 - 2 * σ) = z.im ^ (1 - σ) := by rw [← Real.rpow_add hy]; ring_nf
  have e2 : z.im ^ σ * z.im ^ (-(2 * σ)) = z.im ^ (-σ) := by rw [← Real.rpow_add hy]; ring_nf
  have hZ : 0 < 2 * zetaR (2 * σ) := by linarith [one_le_zetaR (by linarith : 1 < 2 * σ)]
  have hs : 0 ≤ σ - 1 := by linarith
  have hlo := mul_le_mul_of_nonneg_left hl hs
  have hup := mul_le_mul_of_nonneg_left hu hs
  set Z2 := zetaR (2 * σ)
  set Z1 := zetaR (2 * σ - 1)
  set J := halfJ σ
  have eL : (σ - 1) * (z.im ^ σ * (2 * Z2 + 2 * (2 * (Z1 * z.im ^ (1 - 2 * σ) * J) -
      2 * (Z2 * z.im ^ (-(2 * σ)))))) = (σ - 1) * (2 * z.im ^ σ * Z2 + (-4) * (z.im ^ (-σ) * Z2)) +
        4 * (z.im ^ (1 - σ) * J * ((σ - 1) * Z1)) := by
    rw [← e1, ← e2]; ring
  have eU : (σ - 1) * (z.im ^ σ * (2 * Z2 + 2 * (2 * (Z2 * z.im ^ (-(2 * σ))) +
      2 * (Z1 * z.im ^ (1 - 2 * σ) * J)))) = (σ - 1) * (2 * z.im ^ σ * Z2 + 4 * (z.im ^ (-σ) * Z2)) +
        4 * (z.im ^ (1 - σ) * J * ((σ - 1) * Z1)) := by
    rw [← e1, ← e2]; ring
  rw [eL] at hlo
  rw [eU] at hup
  exact ⟨div_le_div_of_nonneg_right hlo hZ.le, div_le_div_of_nonneg_right hup hZ.le⟩

/-- **The residue of the Epstein sum**: `(σ − 1) ∑_{(m,n)} (y/|mz + n|²)^σ / (2ζ(2σ)) → 3/π` as `σ → 1⁺`. -/
theorem tendsto_epsteinR (z : ℍ) :
    Tendsto (fun σ : ℝ => (σ - 1) * epsteinR σ z / (2 * zetaR (2 * σ))) (𝓝[>] 1) (𝓝 (3 / π)) := by
  have hy : 0 < z.im := z.im_pos
  have t1 : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝 0) := by
    have : Tendsto (fun σ : ℝ => σ - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have tY : Tendsto (fun σ : ℝ => z.im ^ σ) (𝓝[>] 1) (𝓝 (z.im ^ (1 : ℝ))) :=
    (continuousAt_const.rpow continuousAt_id (Or.inl hy.ne')).tendsto.mono_left nhdsWithin_le_nhds
  have tYn : Tendsto (fun σ : ℝ => z.im ^ (-σ)) (𝓝[>] 1) (𝓝 (z.im ^ (-(1 : ℝ)))) :=
    (continuousAt_const.rpow continuousAt_id.neg (Or.inl hy.ne')).tendsto.mono_left nhdsWithin_le_nhds
  have tY1 : Tendsto (fun σ : ℝ => z.im ^ (1 - σ)) (𝓝[>] 1) (𝓝 (z.im ^ ((1 : ℝ) - 1))) :=
    (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (Or.inl hy.ne')).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [sub_self, Real.rpow_zero] at tY1
  have hlim : ∀ c : ℝ, Tendsto (fun σ : ℝ => ((σ - 1) * (2 * z.im ^ σ * zetaR (2 * σ) +
      c * (z.im ^ (-σ) * zetaR (2 * σ))) + 4 * (z.im ^ (1 - σ) * halfJ σ * ((σ - 1) * zetaR (2 * σ - 1)))) /
      (2 * zetaR (2 * σ))) (𝓝[>] 1) (𝓝 (3 / π)) := by
    intro c
    have h := ((t1.mul (((tY.const_mul 2).mul tendsto_zetaR_two_mul).add
      ((tYn.mul tendsto_zetaR_two_mul).const_mul c))).add
      (((tY1.mul tendsto_halfJ).mul tendsto_sub_mul_zetaR).const_mul 4)).div
      (tendsto_zetaR_two_mul.const_mul 2) (by positivity)
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have hv : (0 * (2 * z.im ^ (1 : ℝ) * (π ^ 2 / 6) + c * (z.im ^ (-(1 : ℝ)) * (π ^ 2 / 6))) +
        4 * (1 * (π / 2) * (1 / 2))) / (2 * (π ^ 2 / 6)) = 3 / π := by
      field_simp
      ring
    rw [hv] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-4)) (hlim 4) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (epsteinR_sandwich hσ z).1
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (epsteinR_sandwich hσ z).2

/-- **A bound uniform near `σ = 1`**: for `σ ∈ (1, 2]` and `Im z > ½`,
`(σ − 1) ∑_{(m,n)} (y/|mz + n|²)^σ / (2ζ(2σ)) ≤ 29 + y²`. -/
theorem epsteinR_pole_le {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) {z : ℍ} (hy : 1 / 2 < z.im) :
    (σ - 1) * epsteinR σ z / (2 * zetaR (2 * σ)) ≤ 29 + z.im ^ 2 := by
  have hy0 : 0 < z.im := z.im_pos
  have hu := (epsteinR_sandwich hσ z).2
  refine hu.trans ?_
  have hZ2 : 1 ≤ zetaR (2 * σ) := one_le_zetaR (by linarith)
  have hZ1 : 0 ≤ (σ - 1) * zetaR (2 * σ - 1) :=
    mul_nonneg (by linarith) (by linarith [one_le_zetaR (by linarith : 1 < 2 * σ - 1)])
  have hZ1' := zetaR_sub_mul_le hσ hσ2
  have hJ0 := halfJ_nonneg σ
  have hJ : halfJ σ ≤ 2 := (halfJ_le hσ.le).trans (by linarith [Real.pi_lt_four])
  have hyσ : z.im ^ σ ≤ 1 + z.im ^ 2 := by
    have := rpow_le_rpow_add_rpow hy0 (show (0 : ℝ) ≤ σ by linarith) hσ2
    rwa [Real.rpow_zero, Real.rpow_two] at this
  have h2 : z.im ^ (-2 : ℝ) ≤ 4 := by
    rw [Real.rpow_neg hy0.le, Real.rpow_two, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 : z.im ^ (-1 : ℝ) ≤ 2 := by
    rw [Real.rpow_neg_one, inv_le_comm₀ hy0 (by norm_num)]
    linarith
  have hyn : z.im ^ (-σ) ≤ 5 := by
    have := rpow_le_rpow_add_rpow hy0 (show (-2 : ℝ) ≤ -σ by linarith) (show -σ ≤ 0 by linarith)
    rw [Real.rpow_zero] at this
    linarith
  have hy1 : z.im ^ (1 - σ) ≤ 3 := by
    have := rpow_le_rpow_add_rpow hy0 (show (-1 : ℝ) ≤ 1 - σ by linarith) (show 1 - σ ≤ 0 by linarith)
    rw [Real.rpow_zero] at this
    linarith
  have hyσ0 := Real.rpow_nonneg hy0.le σ
  have hyn0 := Real.rpow_nonneg hy0.le (-σ)
  have hy10 := Real.rpow_nonneg hy0.le (1 - σ)
  have a1 : (σ - 1) * z.im ^ σ ≤ 1 + z.im ^ 2 := by nlinarith
  have a2 : (σ - 1) * z.im ^ (-σ) ≤ 5 := by nlinarith
  have a3 : z.im ^ (1 - σ) * halfJ σ ≤ 6 := by nlinarith
  have a4 : z.im ^ (1 - σ) * halfJ σ * ((σ - 1) * zetaR (2 * σ - 1)) ≤ 9 := by
    have := mul_le_mul a3 hZ1' hZ1 (by norm_num)
    linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (σ - 1) * (2 * z.im ^ σ * zetaR (2 * σ) + 4 * (z.im ^ (-σ) * zetaR (2 * σ))) =
      2 * zetaR (2 * σ) * ((σ - 1) * z.im ^ σ) + 4 * zetaR (2 * σ) * ((σ - 1) * z.im ^ (-σ)) := by ring
  rw [e]
  nlinarith

/-! ## 8. The residue of the Eisenstein series -/

/-- At a generic point and for `σ > 1`, `E(z, σ) = ∑_{(m,n)} (y/|mz + n|²)^σ / (2ζ(2σ))`
(`RH.Paths.Scattering.eisensteinStar_eq_zeta_mul_vendored`). -/
theorem eisW_eq_epsteinR {σ : ℝ} (hσ : 1 < σ) {z : ℍ} (hz : z ∈ generic) :
    eisW σ z = ENNReal.ofReal (epsteinR σ z / (2 * zetaR (2 * σ))) := by
  rw [(eisW_eq_eisensteinE hσ hz).1]
  congr 1
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hS : ∀ v : Fin 2 → ℤ, RH.Paths.Scattering.eisSummandS σ z v =
      (((z.im / Complex.normSq ((v 0 : ℂ) * z + v 1)) ^ σ : ℝ) : ℂ) := fun v => by
    unfold RH.Paths.Scattering.eisSummandS
    rw [Complex.ofReal_cpow (div_nonneg (by simpa using z.im_pos.le) (Complex.normSq_nonneg _))]
    simp
  have hstar : RH.Paths.Scattering.eisensteinStar σ z = ((epsteinR σ z / 2 : ℝ) : ℂ) := by
    unfold RH.Paths.Scattering.eisensteinStar epsteinR
    simp only [hS]
    rw [← Complex.ofReal_tsum]
    push_cast
    ring
  have hζ : riemannZeta (2 * (σ : ℂ)) = ((zetaR (2 * σ) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simp; linarith), zetaR, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    ring_nf
  have hζ0 : zetaR (2 * σ) ≠ 0 := (lt_of_lt_of_le one_pos (one_le_zetaR (by linarith))).ne'
  have h := RH.Paths.Scattering.eisensteinStar_eq_zeta_mul_vendored hs z
  rw [hstar, hζ] at h
  have hE : RH.Paths.Scattering.eisensteinE σ z = ((epsteinR σ z / (2 * zetaR (2 * σ)) : ℝ) : ℂ) := by
    have hc : ((zetaR (2 * σ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hζ0
    apply mul_left_cancel₀ hc
    rw [← h]
    push_cast
    field_simp
  rw [hE, Complex.ofReal_re]

/-- **The residue of the Eisenstein series at `σ = 1`**: at every generic point,
`(σ − 1) E(z, σ) → 3/π` as `σ → 1⁺`, the reciprocal of the area `π/3` of `SL₂(ℤ)\ℍ`. -/
theorem eisW_residue {z : ℍ} (hz : z ∈ generic) :
    Tendsto (fun σ : ℝ => ENNReal.ofReal (σ - 1) * eisW σ z) (𝓝[>] 1) (𝓝 (ENNReal.ofReal (3 / π))) := by
  refine (ENNReal.tendsto_ofReal (tendsto_epsteinR z)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ1 : (1 : ℝ) < σ := hσ
  rw [eisW_eq_epsteinR hσ1 hz, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- `(σ − 1) E(z, σ) ≤ 29 + y²` for `σ ∈ (1, 2]`, `z` generic with `Im z > ½`. -/
theorem eisW_pole_le {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) {z : ℍ} (hz : z ∈ generic) (hy : 1 / 2 < z.im) :
    ENNReal.ofReal (σ - 1) * eisW σ z ≤ ENNReal.ofReal (29 + z.im ^ 2) := by
  rw [eisW_eq_epsteinR hσ hz, ← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc]
  exact epsteinR_pole_le hσ hσ2 hy

/-! ## 9. The tile against `E(·, 2)` -/

theorem tile_im_gt {z : ℍ} (hz : z ∈ tile) : 1 / 2 < z.im := by
  obtain ⟨h1, h2, h3⟩ := hz
  rw [Complex.normSq_apply] at h3
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h3
  nlinarith [z.im_pos]

/-- `y² ≤ E(z, 2)` at a generic point: the terms `(c, d) = (0, ±1)`. -/
theorem ofReal_im_sq_le_eisW {z : ℍ} (hz : z ∈ generic) : ENNReal.ofReal (z.im ^ 2) ≤ eisW 2 z := by
  rw [eisW_eq_half_tsum 2 hz]
  have hmem : ∀ e : ℤ, IsUnit e → (![0, e] : Fin 2 → ℤ) ∈ EisensteinSeries.gammaSet 1 1 0 := fun e he => by
    rw [EisensteinSeries.mem_gammaSet_one]
    simpa [isCoprime_zero_left] using he
  have hla : latS 2 z ![0, 1] = ENNReal.ofReal (z.im ^ 2) := by simp [latS]
  have hlb : latS 2 z ![0, -1] = ENNReal.ofReal (z.im ^ 2) := by simp [latS]
  have hab : (⟨![0, 1], hmem 1 isUnit_one⟩ : EisensteinSeries.gammaSet 1 1 0) ≠
      ⟨![0, -1], hmem (-1) isUnit_one.neg⟩ := by
    intro h
    have := congrArg (fun v : EisensteinSeries.gammaSet 1 1 0 => (v : Fin 2 → ℤ) 1) h
    simp at this
  have hsum : latS 2 z ![0, 1] + latS 2 z ![0, -1] ≤ ∑' v : EisensteinSeries.gammaSet 1 1 0, latS 2 z v := by
    have := ENNReal.sum_le_tsum (f := fun v : EisensteinSeries.gammaSet 1 1 0 => latS 2 z v)
      {⟨![0, 1], hmem 1 isUnit_one⟩, ⟨![0, -1], hmem (-1) isUnit_one.neg⟩}
    rwa [Finset.sum_pair hab] at this
  rw [hla, hlb] at hsum
  calc ENNReal.ofReal (z.im ^ 2) = 2⁻¹ * (ENNReal.ofReal (z.im ^ 2) + ENNReal.ofReal (z.im ^ 2)) := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, latS 2 z v := mul_le_mul_right hsum _

theorem measurable_eisW (σ : ℝ) : Measurable (eisW σ) := by
  unfold eisW
  exact Measurable.tsum fun g =>
    ((measurable_im_rpow σ).indicator measurableSet_halfStrip).comp (measurable_const_smul g)

/-! ## 10. The residue of the Rankin–Selberg series -/

/-- `∫₀^∞ t^{σ−1} |K_ν(t)|² dt → ∫₀^∞ |K_ν(t)|² dt` as `σ → 1⁺`, for `Re ν = 0`. -/
theorem tendsto_besselSq {ν : ℂ} (hν : ν.re = 0) : Tendsto (besselSq ν) (𝓝[>] 1) (𝓝 (besselSq ν 1)) := by
  have hg1 := (besselSq_eq hν one_pos).1
  have hg2 := (besselSq_eq hν two_pos).1
  show Tendsto (fun σ : ℝ => ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * ‖besselKernel ν t‖ ^ 2) (𝓝[>] 1)
    (𝓝 (∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * ‖besselKernel ν t‖ ^ 2))
  have hb : Integrable (fun t : ℝ => t ^ ((1 : ℝ) - 1) * ‖besselKernel ν t‖ ^ 2 +
      t ^ ((2 : ℝ) - 1) * ‖besselKernel ν t‖ ^ 2) (volume.restrict (Ioi 0)) := Integrable.add hg1 hg2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => t ^ ((1 : ℝ) - 1) * ‖besselKernel ν t‖ ^ 2 + t ^ ((2 : ℝ) - 1) * ‖besselKernel ν t‖ ^ 2) ?_ ?_
    hb ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : (1 : ℝ) < σ := hσ
    exact (besselSq_eq hν (by linarith : (0 : ℝ) < σ)).1.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (sq_nonneg _))]
    have := rpow_le_rpow_add_rpow ht0 (show (1 : ℝ) - 1 ≤ σ - 1 by linarith [hσ.1])
      (show σ - 1 ≤ (2 : ℝ) - 1 by linarith [hσ.2])
    calc t ^ (σ - 1) * ‖besselKernel ν t‖ ^ 2
        ≤ (t ^ ((1 : ℝ) - 1) + t ^ ((2 : ℝ) - 1)) * ‖besselKernel ν t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = _ := add_mul _ _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    exact ((continuousAt_const.rpow (continuousAt_id.sub continuousAt_const) (Or.inl ht0.ne')).mul
      continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds

/-- **The residue of the Rankin–Selberg series of an odd Hecke wave at `σ = 1`**: with `HeckeWave.euler`'s `C₁ ≠ 0`
and `b` (Hecke's recursion, `b(0) = 0`, `b(p) = λ_p/√p`), `∑_n |b(n)|² n^{−σ}` converges for `σ > 1` and
`(σ − 1) ∑_n |b(n)|² n^{−σ} → 6 ‖ψ‖²_tile / (∫₀^∞ |K_{s−½}(t)|² dt · |C₁|²) > 0` as `σ → 1⁺`: the pole at `σ = 1` is
simple, with the residue of `E(·, σ)` (`eisW_residue`) times the wave's mass on the table. -/
theorem HeckeWave.rankin_pole {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y →
        coeffLine ψ n y = C₁ * b n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      (∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) ∧
      0 < 6 * (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2).toReal / (besselSq (s - 1 / 2) 1 * ‖C₁‖ ^ 2) ∧
      Tendsto (fun σ : ℝ => (σ - 1) * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) (𝓝[>] 1)
        (𝓝 (6 * (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2).toReal / (besselSq (s - 1 / 2) 1 * ‖C₁‖ ^ 2))) := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, -, hsum, hI⟩ := h.symSq_bridge
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  have hC : 0 < ‖C₁‖ := norm_pos_iff.2 hC1
  have hβ := besselSq_pos hν one_pos
  have hE2 : ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW 2 z ≠ ⊤ :=
    ne_top_of_le_ne_top (h.lintegral_lt_top (σ := 2) (by norm_num)).ne
      (le_mul_of_one_le_left zero_le one_le_two)
  have hc_eis : ∀ c : ℝ≥0∞, c ≠ ⊤ → ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * (c * eisW 2 z) ≠ ⊤ := fun c hc => by
    have e : ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * (c * eisW 2 z) = c * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW 2 z := by
      rw [← lintegral_const_mul' c _ hc]
      exact lintegral_congr fun z => by ring
    rw [e]
    exact ENNReal.mul_ne_top hc hE2
  set m : ℝ≥0∞ := ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 with hm
  have hm_top : m ≠ ⊤ := by
    refine ne_top_of_le_ne_top (hc_eis 4 (by norm_num)) (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_of_ae ae_generic, ae_restrict_mem measurableSet_tile] with z hz hzt
    have hy := tile_im_gt hzt
    have h1 : (1 : ℝ≥0∞) ≤ 4 * eisW 2 z :=
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (4 * z.im ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = 4 * ENNReal.ofReal (z.im ^ 2) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ 4 * eisW 2 z := mul_le_mul_right (ofReal_im_sq_le_eisW hz) _
    calc ‖ψ z‖ₑ ^ 2 = ‖ψ z‖ₑ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖ψ z‖ₑ ^ 2 * (4 * eisW 2 z) := mul_le_mul_right h1 _
  have hm0 : m ≠ 0 := h.lintegral_tile_ne_zero
  have hmpos : 0 < m.toReal := ENNReal.toReal_pos hm0 hm_top
  -- dominated convergence over the tile
  have hψm : Measurable fun z : ℍ => ‖ψ z‖ₑ ^ 2 := (h.continuous_upper.measurable.enorm).pow_const 2
  have hlim : Tendsto (fun σ : ℝ => ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * (ENNReal.ofReal (σ - 1) * eisW σ z))
      (𝓝[>] 1) (𝓝 (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * ENNReal.ofReal (3 / π))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun z => ‖ψ z‖ₑ ^ 2 * (117 * eisW 2 z))
      (Eventually.of_forall fun σ => (hψm.mul (measurable_const.mul (measurable_eisW σ))).aemeasurable) ?_
      (hc_eis 117 (by norm_num)) ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ
      filter_upwards [ae_restrict_of_ae ae_generic, ae_restrict_mem measurableSet_tile] with z hz hzt
      have hy := tile_im_gt hzt
      refine mul_le_mul_right ?_ _
      calc ENNReal.ofReal (σ - 1) * eisW σ z ≤ ENNReal.ofReal (29 + z.im ^ 2) :=
            eisW_pole_le hσ.1 hσ.2.le hz hy
        _ ≤ ENNReal.ofReal (117 * z.im ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = 117 * ENNReal.ofReal (z.im ^ 2) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ 117 * eisW 2 z := mul_le_mul_right (ofReal_im_sq_le_eisW hz) _
    · filter_upwards [ae_restrict_of_ae ae_generic] with z hz
      exact ENNReal.Tendsto.const_mul (eisW_residue hz) (Or.inr (ENNReal.pow_ne_top enorm_ne_top))
  -- in real numbers
  have hIσ : ∀ σ : ℝ, 1 < σ → 2 * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * (ENNReal.ofReal (σ - 1) * eisW σ z) =
      ENNReal.ofReal ((σ - 1) * ((2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ *
        (2 * ‖C₁‖ ^ 2 * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)))) := by
    intro σ hσ
    have e : ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * (ENNReal.ofReal (σ - 1) * eisW σ z) =
        ENNReal.ofReal (σ - 1) * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun z => by ring
    rw [e, mul_left_comm, hI σ hσ, ← ENNReal.ofReal_mul (by linarith)]
  have hT : Tendsto (fun σ : ℝ => (σ - 1) * ((2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ *
      (2 * ‖C₁‖ ^ 2 * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)))) (𝓝[>] 1) (𝓝 (2 * (m.toReal * (3 / π)))) := by
    have h2 := ENNReal.Tendsto.const_mul hlim (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h2
    have hfin : 2 * (m * ENNReal.ofReal (3 / π)) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hm_top ENNReal.ofReal_ne_top)
    have h3 := (ENNReal.tendsto_toReal hfin).comp h2
    have hv : (2 * (m * ENNReal.ofReal (3 / π))).toReal = 2 * (m.toReal * (3 / π)) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      norm_num
    rw [hv] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : (1 : ℝ) < σ := hσ
    simp only [Function.comp_apply]
    rw [hIσ σ hσ1, ENNReal.toReal_ofReal]
    exact mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (besselSq_nonneg _ _)) (mul_nonneg (by positivity) (tsum_nonneg fun n => by positivity)))
  have hP : Tendsto (fun σ : ℝ => (2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ * (2 * ‖C₁‖ ^ 2)) (𝓝[>] 1)
      (𝓝 ((2 * π) ^ (-(1 : ℝ)) * besselSq (s - 1 / 2) 1 * (2 * ‖C₁‖ ^ 2))) := by
    have t1 : Tendsto (fun σ : ℝ => (2 * π) ^ (-σ)) (𝓝[>] 1) (𝓝 ((2 * π) ^ (-(1 : ℝ)))) :=
      (continuousAt_const.rpow continuousAt_id.neg (Or.inl (by positivity))).tendsto.mono_left
        nhdsWithin_le_nhds
    exact (t1.mul (tendsto_besselSq hν)).mul_const _
  have hP0 : (2 * π) ^ (-(1 : ℝ)) * besselSq (s - 1 / 2) 1 * (2 * ‖C₁‖ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) hβ.ne') (mul_pos two_pos (pow_pos hC 2)).ne'
  have hfinal := hT.div hP hP0
  have hv : 2 * (m.toReal * (3 / π)) / ((2 * π) ^ (-(1 : ℝ)) * besselSq (s - 1 / 2) 1 * (2 * ‖C₁‖ ^ 2)) =
      6 * m.toReal / (besselSq (s - 1 / 2) 1 * ‖C₁‖ ^ 2) := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have hβ0 := hβ.ne'
    have hC0 := hC.ne'
    rw [Real.rpow_neg_one]
    field_simp
    ring
  rw [hv] at hfinal
  refine ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hsum,
    div_pos (mul_pos (by norm_num) hmpos) (mul_pos hβ (pow_pos hC 2)), hfinal.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ1 : (1 : ℝ) < σ := hσ
  have hPσ : (2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ * (2 * ‖C₁‖ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (besselSq_pos hν (by linarith)).ne')
      (mul_pos two_pos (pow_pos hC 2)).ne'
  rw [Pi.div_apply, div_eq_iff hPσ]
  ring

end RH.BilliardBound
