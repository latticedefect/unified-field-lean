import Mathlib
import Vendor.Whole.Dec24.ThetaEveryRank.Weighted

/-!
# Weighted theta series with a weight of polynomial growth: holomorphy, `q`-expansion, the cusp, period `2`

Part B3 of Eichler's link at level 2 (the analytic layer). `ThetaEveryRank/Weighted.lean` proves holomorphy and the
`q`-expansion of `wSeries L c = Σ_{v ∈ L} c(v) e^{πiτ‖v‖²}` for a weight with `‖c(v)‖ ≤ K (1 + ‖v‖²)`; a weight of degree
`n` needs `(1 + ‖v‖²)ⁿ`. The proofs are that file's with one more power.

**Used by name.** `RH.ThetaEveryRank.wTerm`, `wSeries`, `shell`, `mem_shell`, `thetaTerm_eq_qParam`
(`ThetaEveryRank/Weighted.lean`); the corpus' `thetaTerm`, `norm_thetaTerm`, `summable_thetaTerm`
(`WittSixteen/RankEight/SPn/ThetaAnalytic.lean`); Mathlib's `tendsto_tsum_of_dominated_convergence` (Tannery).

**Here.**
* `pow_mul_exp_le`: `(1 + s)^N e^{−πsy} ≤ (1 + 2(N+1)/(πy))^N e^{−πs y/2}`.
* `norm_wTerm_le_pow`, `summable_wTerm_pow`, **`wSeries_differentiableAt_pow`** (holomorphic on `Im τ > 0`),
  **`hasSum_wSeries_pow`** (for `L` even, the `q^m` coefficient is `Σ_{‖v‖² = 2m} c(v)`).
* **`tendsto_wSeries`**: `wSeries L c τ → c(0)` as `Im τ → ∞`, for every full lattice (dominated convergence).
* **`wSeries_add_two`**: a lattice with integral norms has a theta series of period `2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerTheta

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.ThetaEveryRank
open Complex UpperHalfPlane Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

theorem pow_mul_exp_le {y : ℝ} (hy : 0 < y) {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    (1 + s) ^ N * Real.exp (-Real.pi * s * y) ≤
      (1 + 2 * (N + 1) / (Real.pi * y)) ^ N * Real.exp (-Real.pi * s * (y / 2)) := by
  set a : ℝ := Real.pi * y / (2 * (N + 1)) with ha
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hapos : 0 < a := by positivity
  have h1 : 1 + s ≤ (1 + 1 / a) * Real.exp (a * s) := by
    have key : (1 + 1 / a) * (1 + a * s) = 1 + s + (a * s + 1 / a) := by
      field_simp
      ring
    have hle : 1 + a * s ≤ Real.exp (a * s) := by linarith [Real.add_one_le_exp (a * s)]
    calc 1 + s ≤ (1 + 1 / a) * (1 + a * s) := by
          rw [key]
          have : 0 ≤ a * s + 1 / a := by positivity
          linarith
      _ ≤ (1 + 1 / a) * Real.exp (a * s) := mul_le_mul_of_nonneg_left hle (by positivity)
  have h2 : (1 + s) ^ N ≤ (1 + 1 / a) ^ N * Real.exp (N * (a * s)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 N
  have h3 : 1 / a = 2 * (N + 1) / (Real.pi * y) := by
    rw [ha]
    field_simp
  have hNa : (N : ℝ) * a ≤ Real.pi * y / 2 := by
    have e : (N : ℝ) * a = Real.pi * y / 2 * (N / (N + 1)) := by
      rw [ha]
      field_simp
    rw [e]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_le_one hN]
    linarith
  have h4 : Real.exp (N * (a * s)) * Real.exp (-Real.pi * s * y) ≤ Real.exp (-Real.pi * s * (y / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hNa hs]
  calc (1 + s) ^ N * Real.exp (-Real.pi * s * y)
      ≤ (1 + 1 / a) ^ N * Real.exp (N * (a * s)) * Real.exp (-Real.pi * s * y) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (1 + 1 / a) ^ N * (Real.exp (N * (a * s)) * Real.exp (-Real.pi * s * y)) := by ring
    _ ≤ (1 + 1 / a) ^ N * Real.exp (-Real.pi * s * (y / 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [h3]

variable (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) {c : EuclideanSpace ℝ (Fin d) → ℂ} {K : ℝ} {N : ℕ}

/-- **The weighted terms are dominated by a Gaussian**, uniformly on `Im τ ≥ y`, for a weight of polynomial growth. -/
theorem norm_wTerm_le_pow (hc : ∀ v, ‖c v‖ ≤ K * (1 + ‖v‖ ^ 2) ^ N) {y : ℝ} (hy : 0 < y) {τ : ℂ} (hτ : y ≤ τ.im)
    (z : L) :
    ‖wTerm L c τ z‖ ≤
      K * (1 + 2 * (N + 1) / (Real.pi * y)) ^ N * Real.exp (-Real.pi * (‖(z : ℝᵈ)‖ ^ 2) * (y / 2)) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hc 0)
  have hs : 0 ≤ ‖(z : ℝᵈ)‖ ^ 2 := by positivity
  have hθ : ‖thetaTerm L τ z‖ ≤ Real.exp (-Real.pi * (‖(z : ℝᵈ)‖ ^ 2) * y) := by
    rw [norm_thetaTerm]
    apply Real.exp_le_exp.2
    have : 0 ≤ Real.pi * ‖(z : ℝᵈ)‖ ^ 2 := by positivity
    nlinarith
  rw [wTerm, norm_mul]
  calc ‖c (z : ℝᵈ)‖ * ‖thetaTerm L τ z‖
      ≤ (K * (1 + ‖(z : ℝᵈ)‖ ^ 2) ^ N) * Real.exp (-Real.pi * (‖(z : ℝᵈ)‖ ^ 2) * y) :=
        mul_le_mul (hc _) hθ (norm_nonneg _) (by positivity)
    _ = K * ((1 + ‖(z : ℝᵈ)‖ ^ 2) ^ N * Real.exp (-Real.pi * (‖(z : ℝᵈ)‖ ^ 2) * y)) := by ring
    _ ≤ K * ((1 + 2 * (N + 1) / (Real.pi * y)) ^ N * Real.exp (-Real.pi * (‖(z : ℝᵈ)‖ ^ 2) * (y / 2))) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_le hy hs N) hK
    _ = _ := by ring

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem summable_gauss_majorant (C : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable fun z : L => C * Real.exp (-Real.pi * (‖(z : ℝᵈ)‖ ^ 2) * (y / 2)) := by
  have h := (summable_thetaTerm (L := L) (τ := (Complex.I : ℂ) * ((y / 2 : ℝ) : ℂ)) (by simpa using hy)).norm
  refine Summable.mul_left _ (h.congr fun z => ?_)
  rw [norm_thetaTerm]
  simp

theorem summable_wTerm_pow (hc : ∀ v, ‖c v‖ ≤ K * (1 + ‖v‖ ^ 2) ^ N) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (wTerm L c τ) :=
  Summable.of_norm_bounded (summable_gauss_majorant L _ hτ) (norm_wTerm_le_pow L hc hτ le_rfl)

/-- **The weighted theta series is holomorphic** on `Im τ > 0`, for a weight of polynomial growth. -/
theorem wSeries_differentiableAt_pow (hc : ∀ v, ‖c v‖ ≤ K * (1 + ‖v‖ ^ 2) ^ N) (z : ℂ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (wSeries L c) z := by
  have hy : 0 < z.im / 2 := by linarith
  let U : Set ℂ := {w : ℂ | z.im / 2 < w.im}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := by show z.im / 2 < z.im; linarith
  have hterm : ∀ x : L, DifferentiableOn ℂ (fun w : ℂ => wTerm L c w x) U := by
    intro x
    unfold wTerm thetaTerm
    fun_prop
  exact ((Complex.differentiableOn_tsum_of_summable_norm (summable_gauss_majorant L _ hy) hterm hUopen
    fun x w hw => norm_wTerm_le_pow L hc hy (le_of_lt hw) x) z hzU).differentiableAt (hUopen.mem_nhds hzU)

/-- **The `q`-expansion**, for `L` even and a weight of polynomial growth: the `q^m` coefficient is `Σ_{‖v‖² = 2m} c(v)`. -/
theorem hasSum_wSeries_pow (hE : EvenNormSq L) (hc : ∀ v, ‖c v‖ ≤ K * (1 + ‖v‖ ^ 2) ^ N) (τ : ℍ) :
    HasSum (fun m : ℕ => (∑ v ∈ shell L m, c v) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (wSeries L c τ) := by
  choose f hf using fun x : L => hE x x.2
  have h := ((summable_wTerm_pow L hc τ.im_pos).hasSum).tsum_fiberwise f
  refine h.congr_fun fun m => ?_
  have h1 : ∀ b : (f ⁻¹' {m}), wTerm L c τ b = c ((b : L) : ℝᵈ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
    rintro ⟨b, hb⟩
    have hb' : f b = m := hb
    rw [wTerm, thetaTerm_eq_qParam L (m := m) (by rw [hf b, hb'])]
  rw [tsum_congr h1, tsum_mul_right, smul_eq_mul]
  congr 1
  let e : (f ⁻¹' {m}) ≃ {v // v ∈ shell L m} :=
    ⟨fun y => ⟨y.1.1, (mem_shell L).2 ⟨y.1.2, by
        have hy : f y.1 = m := y.2
        rw [hf y.1, hy]⟩⟩,
      fun y => ⟨⟨y.1, ((mem_shell L).1 y.2).1⟩, by
        have h2 := (hf ⟨y.1, ((mem_shell L).1 y.2).1⟩).symm.trans ((mem_shell L).1 y.2).2
        have h3 : (f ⟨y.1, ((mem_shell L).1 y.2).1⟩ : ℝ) = m := by linarith
        exact (by exact_mod_cast h3 : f ⟨y.1, ((mem_shell L).1 y.2).1⟩ = m)⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Finset.tsum_subtype (shell L m) c, ← e.tsum_eq]
  rfl

/-- **At the cusp `i∞`**: `wSeries L c τ → c(0)` as `Im τ → ∞`. -/
theorem tendsto_wSeries (hc : ∀ v, ‖c v‖ ≤ K * (1 + ‖v‖ ^ 2) ^ N) :
    Tendsto (fun τ : ℍ => wSeries L c τ) atImInfty (𝓝 (c 0)) := by
  classical
  have hsum : Summable fun z : L => ‖wTerm L c Complex.I z‖ :=
    (summable_wTerm_pow L hc (by simp : (0 : ℝ) < Complex.I.im)).norm
  have him : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := tendsto_comap
  have hnorm : ∀ (τ : ℂ) (z : L),
      ‖wTerm L c τ z‖ = ‖c (z : ℝᵈ)‖ * Real.exp (-Real.pi * (‖(z : ℝᵈ)‖ ^ 2) * τ.im) := by
    intro τ z
    rw [wTerm, norm_mul, norm_thetaTerm]
  have hlim : ∀ z : L, Tendsto (fun τ : ℍ => wTerm L c τ z) atImInfty
      (𝓝 (if z = 0 then c 0 else 0)) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr fun τ => ?_
      simp [wTerm, thetaTerm]
    · rw [if_neg hz]
      have hz' : (z : ℝᵈ) ≠ 0 := fun h => hz (Subtype.ext h)
      have hpos : 0 < Real.pi * ‖(z : ℝᵈ)‖ ^ 2 := by positivity
      have hexp : Tendsto (fun τ : ℍ => Real.exp (-Real.pi * (‖(z : ℝᵈ)‖ ^ 2) * τ.im)) atImInfty (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have := him.const_mul_atTop_of_neg (show -(Real.pi * ‖(z : ℝᵈ)‖ ^ 2) < 0 by linarith)
        refine this.congr fun τ => ?_
        ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := hexp.const_mul ‖c (z : ℝᵈ)‖
      rw [mul_zero] at this
      exact this.congr fun τ => (hnorm τ z).symm
  have hbd : ∀ᶠ τ : ℍ in atImInfty, ∀ z : L, ‖wTerm L c τ z‖ ≤ ‖wTerm L c Complex.I z‖ := by
    filter_upwards [him.eventually (eventually_ge_atTop 1)] with τ hτ z
    rw [hnorm, hnorm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h0 : 0 ≤ Real.pi * ‖(z : ℝᵈ)‖ ^ 2 := by positivity
    have hτ' : (1 : ℝ) ≤ (τ : ℂ).im := hτ
    simp only [Complex.I_im]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hτ')]
  have h := tendsto_tsum_of_dominated_convergence hsum hlim hbd
  rwa [tsum_ite_eq] at h

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **Period `2`** for a lattice with integral norms. -/
theorem wSeries_add_two (hI : ∀ v ∈ L, ∃ k : ℤ, ‖v‖ ^ 2 = k) (τ : ℂ) : wSeries L c (τ + 2) = wSeries L c τ := by
  refine tsum_congr fun z => ?_
  rw [wTerm, wTerm, thetaTerm, thetaTerm]
  obtain ⟨k, hk⟩ := hI z z.2
  congr 1
  rw [show (Real.pi : ℂ) * Complex.I * ((‖(z : ℝᵈ)‖ ^ 2 : ℝ) : ℂ) * (τ + 2) =
      (Real.pi : ℂ) * Complex.I * ((‖(z : ℝᵈ)‖ ^ 2 : ℝ) : ℂ) * τ + (k : ℂ) * (2 * Real.pi * Complex.I) by
        rw [hk]; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end RH.EichlerTheta

#print axioms RH.EichlerTheta.pow_mul_exp_le
#print axioms RH.EichlerTheta.norm_wTerm_le_pow
#print axioms RH.EichlerTheta.summable_wTerm_pow
#print axioms RH.EichlerTheta.wSeries_differentiableAt_pow
#print axioms RH.EichlerTheta.hasSum_wSeries_pow
#print axioms RH.EichlerTheta.tendsto_wSeries
#print axioms RH.EichlerTheta.wSeries_add_two
