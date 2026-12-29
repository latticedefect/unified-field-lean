import Vendor.Whole.Dec28.DensityFabric.DensityFabric

/-!
# The tempered gas condenses only on the critical line, and there the density is a delta

Tom, 2026-12-28: "Prove it", of the reading of `DensityFabric.lean`: for a tempered eigenvalue the gap `cosh ε − cos φ` closes only at
`ε = 0`, `φ = 0`, that is at `s = ½`, the extremal hole, where the density narrows to a delta at `θ_p`.

**Used by name.** `factor_temps`, `poissonK_exp`, `density_fabric` (`DensityFabric.lean`); `RH.DensityFunctional.density`, `angle`,
`integral_poissonK_shift`, `integral_shift`, `periodic_poissonK`, `poissonK_pos` (`Dec24/DensityFunctional/HohenbergKohn.lean`);
`RH.PrimeLayer.integral_poissonK`, `continuous_poissonK`; `RH.FabricEntropy.edge_entropy`, `cardy_eq_add`.

**1. The gap closes only at the extremal hole.**
* `cosh_sub_cos_eq_zero_iff`: `cosh ε − cos φ = 0` exactly when `ε = 0` and `cos φ = 1`.
* **`tempered_factor_eq_zero_iff`**: for `|λ| ≤ 2√q` and `ρ > 0`, `1 − λρ + qρ² = (1 − √qρ)² + (2√q − λ)ρ` vanishes exactly at
  `√q ρ = 1`, `λ = 2√q`. **`tempered_gap_eq_zero_iff`**: the gap of left temperatures between the hole of `1/ρ + qρ` and the hole of
  `λ` closes only there.
* **`tempered_real_zero_iff`**: on the real axis a tempered Euler factor `1 − λq^{−s} + q·q^{−2s}` vanishes exactly at `s = ½`, and
  only for `λ = 2√q`. **`real_potential_zero_iff`**: for `λ = 2√q cosh m` it vanishes exactly at `|s − ½| log q = |m|`. The
  condensation point is `|Re w|/log q` off the line for the potential `w`, on the line exactly for a tempered one.
* **`extremal_at_line`**: at `σ = 0` the energy's hole is the extremal hole, `S_R = 0` and `S_L = 2πJ`, so the density's formula
  `S_R/(S_L − 2πJ cos φ)` (`density_fabric`) is `0/(2πJ(1 − cos φ))`: zero off `φ = 0`, undetermined at it.

**2. The density is a delta at the line.**
* **`poissonK_exp_tendsto_zero`**: off `cos φ = 1`, `P_{e^{−ε}}(φ) → 0` as `ε → 0⁺`.
* **`poisson_delta`**: for every continuous `2π`-periodic `f`, `∫₀^{2π} f(θ) P_{e^{−ε}}(θ − a) dθ → 2π f(a)` as `ε → 0⁺`.
* **`density_tendsto_delta`**: `∫₀^{2π} f(θ) ρ_p(θ) dθ → 2π f(θ_p)` as `σ → 0⁺`, that is as `s = σ + ½` reaches the critical line.

**What it teaches.** The tempered gas has one condensation point, the critical line, and only in the limit: inside the strip the
gap is open at every radius, and at the line it closes at the single angle `θ_p`, where the density concentrates its whole mass
`2π`. On the fabric this is the energy's hole becoming extremal, `S_R → 0`, `S_L → 2πJ`. Above the bound the same gap closes at
`|s − ½| = |m|/log q`, off the line by the real part of the potential: `RH.ChemicalPotential.pole_re` read at a real `s`.

**Triviality check.** `tempered_factor_eq_zero_iff` is a sum of two nonnegative terms; `poisson_delta` is the approximate-identity
property of Poisson's kernel, proved here from its positivity, its mass `2π` and the bound `sinh ε/(1 − cos δ)` away from `0`.
`density_tendsto_delta` is `poisson_delta` at `ε = σ log p`. Not here: the complex zeros (`RH.ChemicalPotential.pole_line` has them
on `Re s = ½` for every tempered factor). The product over the primes is `AllPrimes.lean` and `TorusLaw.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Filter Topology Set
open RH.Hammer.WeilCohnElkies (poissonK)
open RH.DensityFunctional (density angle)
open RH.KerrCFT (tL)
open RH.FabricEntropy (entropyL entropyR angMom)

/-! ## 1. The gap closes only at the extremal hole -/

/-- `cosh ε − cos φ` vanishes exactly at `ε = 0`, `cos φ = 1`. -/
theorem cosh_sub_cos_eq_zero_iff (ε φ : ℝ) : Real.cosh ε - Real.cos φ = 0 ↔ ε = 0 ∧ Real.cos φ = 1 := by
  constructor
  · intro h
    have h1 := Real.one_le_cosh ε
    have h2 := Real.cos_le_one φ
    have hc : Real.cosh ε = 1 := by linarith
    refine ⟨?_, by linarith⟩
    by_contra hne
    have := Real.one_lt_cosh.2 hne
    linarith
  · rintro ⟨rfl, h⟩
    rw [Real.cosh_zero, h, sub_self]

/-- **A tempered eigenvalue's factor vanishes only at the extremal radius**: for `|λ| ≤ 2√q` and `ρ > 0`, `1 − λρ + qρ² = 0` exactly
when `√q ρ = 1` and `λ = 2√q`. -/
theorem tempered_factor_eq_zero_iff {q ρ lam : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hl : |lam| ≤ 2 * √q) :
    1 - lam * ρ + q * ρ ^ 2 = 0 ↔ √q * ρ = 1 ∧ lam = 2 * √q := by
  have hss : √q ^ 2 = q := Real.sq_sqrt hq.le
  have h1 : lam ≤ 2 * √q := (abs_le.1 hl).2
  have e : 1 - lam * ρ + q * ρ ^ 2 = (1 - √q * ρ) ^ 2 + (2 * √q - lam) * ρ := by
    linear_combination (-(ρ ^ 2)) * hss
  have a : 0 ≤ (1 - √q * ρ) ^ 2 := sq_nonneg _
  have b : 0 ≤ (2 * √q - lam) * ρ := mul_nonneg (by linarith) hρ.le
  rw [e]
  constructor
  · intro h
    have ha : (1 - √q * ρ) ^ 2 = 0 := by linarith
    have hb : (2 * √q - lam) * ρ = 0 := by linarith
    have ha' := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ha
    refine ⟨by linarith, ?_⟩
    rcases mul_eq_zero.1 hb with h' | h'
    · linarith
    · exact absurd h' hρ.ne'
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- **The gap of left temperatures closes only at the extremal hole**: for a tempered `λ`, the hole of `1/ρ + qρ` and the hole of
`λ` have the same left temperature exactly when `√q ρ = 1` and `λ = 2√q`. -/
theorem tempered_gap_eq_zero_iff {q ρ lam : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hl : |lam| ≤ 2 * √q) :
    2 * π * tL ((1 / ρ + q * ρ) / 4) (√q / 2) - 2 * π * tL (lam / 4) (√q / 2) = 0 ↔ √q * ρ = 1 ∧ lam = 2 * √q := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hk : 2 * √q * ρ ≠ 0 := by positivity
  rw [← tempered_factor_eq_zero_iff hq hρ hl, factor_temps hq hρ lam]
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    exact (mul_eq_zero.1 h).resolve_left hk

/-- **On the real axis a tempered Euler factor vanishes only at `s = ½`**, and only at the edge `λ = 2√q`. -/
theorem tempered_real_zero_iff {q lam : ℝ} (hq : 1 < q) (hl : |lam| ≤ 2 * √q) (s : ℝ) :
    1 - lam * q ^ (-s) + q * (q ^ (-s)) ^ 2 = 0 ↔ s = 1 / 2 ∧ lam = 2 * √q := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  have e : √q * q ^ (-s) = q ^ (1 / 2 - s) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]
    congr 1
  rw [tempered_factor_eq_zero_iff hq0 (Real.rpow_pos_of_pos hq0 _) hl, e]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have h3 := congrArg Real.log h1
    rw [Real.log_rpow hq0, Real.log_one] at h3
    rcases mul_eq_zero.1 h3 with h' | h'
    · linarith
    · exact absurd h' hlog.ne'
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1, sub_self, Real.rpow_zero]

/-- **Above the bound the real zero is off the line by the potential**: for `λ = 2√q cosh m` and real `s`, the factor
`1 − λq^{−s} + q·q^{−2s}` vanishes exactly when `|s − ½| log q = |m|`. -/
theorem real_potential_zero_iff {q m : ℝ} (hq : 1 < q) (s : ℝ) :
    1 - 2 * √q * Real.cosh m * q ^ (-s) + q * (q ^ (-s)) ^ 2 = 0 ↔ |s - 1 / 2| * Real.log q = |m| := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hr : √q * q ^ (-s) = Real.exp (-((s - 1 / 2) * Real.log q)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0, Real.rpow_def_of_pos hq0]
    congr 1
    ring
  have hx : Real.exp (-((s - 1 / 2) * Real.log q)) * Real.exp ((s - 1 / 2) * Real.log q) = 1 := by
    rw [← Real.exp_add]; simp
  have e : 1 - 2 * √q * Real.cosh m * q ^ (-s) + q * (q ^ (-s)) ^ 2 =
      2 * Real.exp (-((s - 1 / 2) * Real.log q)) * (Real.cosh ((s - 1 / 2) * Real.log q) - Real.cosh m) := by
    have h2 : q * (q ^ (-s)) ^ 2 = (√q * q ^ (-s)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq0.le]
    rw [h2, show 2 * √q * Real.cosh m * q ^ (-s) = 2 * Real.cosh m * (√q * q ^ (-s)) by ring, hr,
      Real.cosh_eq ((s - 1 / 2) * Real.log q)]
    linear_combination (-1 : ℝ) * hx
  have key : Real.cosh ((s - 1 / 2) * Real.log q) = Real.cosh m ↔ |(s - 1 / 2) * Real.log q| = |m| := by
    rw [le_antisymm_iff, le_antisymm_iff, Real.cosh_le_cosh, Real.cosh_le_cosh]
  rw [e, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero, key, abs_mul, abs_of_pos hlog]

/-- **At the line the energy's hole is extremal**: the hole of `2√q` has `S_R = 0` and `S_L = 2πJ`, so the density's formula
`S_R/(S_L − 2πJ cos φ)` is `0/(2πJ(1 − cos φ))` there. -/
theorem extremal_at_line {q : ℝ} (hq : 0 < q) :
    2 * √q * Real.cosh (0 * Real.log q) = 2 * √q ∧ entropyR (2 * √q / 4) (√q / 2) = 0 ∧
      entropyL (2 * √q / 4) (√q / 2) = 2 * π * angMom (2 * √q / 4) (√q / 2) := by
  obtain ⟨h1, h2, -⟩ := RH.FabricEntropy.edge_entropy hq
  have h3 := RH.FabricEntropy.cardy_eq_add (2 * √q / 4) (√q / 2)
  refine ⟨by rw [zero_mul, Real.cosh_zero, mul_one], h2, ?_⟩
  linarith

/-! ## 2. The density is a delta at the line -/

/-- **Off its centre the density vanishes at the line**: for `cos φ ≠ 1`, `P_{e^{−ε}}(φ) → 0` as `ε → 0⁺`. -/
theorem poissonK_exp_tendsto_zero {φ : ℝ} (hφ : Real.cos φ ≠ 1) :
    Tendsto (fun ε => poissonK (Real.exp (-ε)) φ) (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < 1 - Real.cos φ := sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one φ) hφ)
  have hcont : ContinuousAt (fun ε => Real.sinh ε / (Real.cosh ε - Real.cos φ)) 0 := by
    refine ContinuousAt.div Real.continuous_sinh.continuousAt (Real.continuous_cosh.continuousAt.sub continuousAt_const) ?_
    show Real.cosh 0 - Real.cos φ ≠ 0
    rw [Real.cosh_zero]
    exact hc.ne'
  have h := hcont.tendsto
  simp only [Real.sinh_zero, zero_div] at h
  exact (h.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun ε hε => (poissonK_exp hε φ).symm)

/-- Poisson's kernel has the mass `2π` over `[−π, π]`. -/
theorem integral_poissonK_sym {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ∫ φ in (-π)..π, poissonK r φ = 2 * π := by
  have h := (RH.DensityFunctional.periodic_poissonK r).intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  rw [h, RH.PrimeLayer.integral_poissonK h0 h1]

/-- **Poisson's kernel is an approximate identity as the energy goes to zero**: for every continuous `2π`-periodic `f` and every
`a`, `∫₀^{2π} f(θ) P_{e^{−ε}}(θ − a) dθ → 2π f(a)` as `ε → 0⁺`. -/
theorem poisson_delta {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f (2 * π)) (a : ℝ) :
    Tendsto (fun ε => ∫ θ in (0 : ℝ)..2 * π, f θ * poissonK (Real.exp (-ε)) (θ - a)) (𝓝[>] 0) (𝓝 (2 * π * f a)) := by
  have hπ := Real.pi_pos
  set g : ℝ → ℝ := fun φ => f (φ + a) - f a with hgdef
  have hg : Continuous g := (hf.comp (continuous_id.add continuous_const)).sub continuous_const
  have hg0 : g 0 = 0 := by simp [hgdef]
  -- the error is the integral of `g` against the kernel over `[−π, π]`
  have herr : ∀ ε : ℝ, 0 < ε → (∫ θ in (0 : ℝ)..2 * π, f θ * poissonK (Real.exp (-ε)) (θ - a)) - 2 * π * f a =
      ∫ φ in (-π)..π, g φ * poissonK (Real.exp (-ε)) φ := by
    intro ε hε
    have r0 : 0 ≤ Real.exp (-ε) := (Real.exp_pos _).le
    have r1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hP := RH.PrimeLayer.continuous_poissonK r0 r1
    set H : ℝ → ℝ := fun φ => g φ * poissonK (Real.exp (-ε)) φ with hHdef
    have hHp : Function.Periodic H (2 * π) := fun φ => by
      simp only [hHdef, hgdef]
      rw [RH.DensityFunctional.periodic_poissonK _ φ, show φ + 2 * π + a = φ + a + 2 * π by ring, hper]
    have i1 : IntervalIntegrable (fun θ => f θ * poissonK (Real.exp (-ε)) (θ - a)) MeasureTheory.volume 0 (2 * π) :=
      (hf.mul (hP.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => f a * poissonK (Real.exp (-ε)) (θ - a)) MeasureTheory.volume 0 (2 * π) :=
      (continuous_const.mul (hP.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hmass : 2 * π * f a = ∫ θ in (0 : ℝ)..2 * π, f a * poissonK (Real.exp (-ε)) (θ - a) := by
      rw [intervalIntegral.integral_const_mul, RH.DensityFunctional.integral_poissonK_shift r0 r1]
      ring
    have hshift : (∫ θ in (0 : ℝ)..2 * π, H (θ - a)) = ∫ φ in (-π)..π, H φ := by
      rw [RH.DensityFunctional.integral_shift hHp a]
      have h := hHp.intervalIntegral_add_eq (-π) 0
      rw [show -π + 2 * π = π by ring, zero_add] at h
      exact h.symm
    rw [hmass, ← intervalIntegral.integral_sub i1 i2, ← hshift]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hHdef, hgdef, sub_add_cancel]
    ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  -- continuity of `g` at `0`
  obtain ⟨δ0, hδ0, hcont⟩ := Metric.continuousAt_iff.1 hg.continuousAt (η / (8 * π)) (by positivity)
  set δ := min δ0 π with hδdef
  have hδpos : 0 < δ := lt_min hδ0 hπ
  have hδπ : δ ≤ π := min_le_right _ _
  have hcosδ : Real.cos δ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ hδpos
    rwa [Real.cos_zero] at this
  have hC : 0 < 1 - Real.cos δ := by linarith
  have hnear : ∀ φ : ℝ, |φ| < δ → |g φ| ≤ η / (8 * π) := fun φ hφ => by
    have h := hcont (x := φ) (by rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hφ (min_le_left _ _))
    rw [Real.dist_eq, hg0, sub_zero] at h
    exact h.le
  -- a bound for `g` on `[−π, π]`
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (-π) π)).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, by linarith⟩)
  -- `sinh` is small near `0`
  obtain ⟨δ1, hδ1, hsinh⟩ := Metric.continuousAt_iff.1 Real.continuous_sinh.continuousAt
    (η * (1 - Real.cos δ) / (8 * π * (M + 1))) (by positivity)
  refine ⟨δ1, hδ1, fun {ε} hε hdist => ?_⟩
  have hε0 : 0 < ε := hε
  have r0 : 0 ≤ Real.exp (-ε) := (Real.exp_pos _).le
  have r1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hP := RH.PrimeLayer.continuous_poissonK r0 r1
  have hsh0 : 0 ≤ Real.sinh ε := (Real.sinh_pos_iff.2 hε0).le
  have hsh : Real.sinh ε < η * (1 - Real.cos δ) / (8 * π * (M + 1)) := by
    have h := hsinh (x := ε) hdist
    rw [Real.dist_eq, Real.sinh_zero, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  set B := Real.sinh ε / (1 - Real.cos δ) with hBdef
  have hB0 : 0 ≤ B := div_nonneg hsh0 hC.le
  -- the pointwise bound
  have hpt : ∀ φ ∈ Icc (-π) π, |g φ * poissonK (Real.exp (-ε)) φ| ≤ η / (8 * π) * poissonK (Real.exp (-ε)) φ + M * B := by
    intro φ hφ
    have hPpos := (RH.DensityFunctional.poissonK_pos r0 r1 φ).le
    rw [abs_mul, abs_of_nonneg hPpos]
    rcases lt_or_ge |φ| δ with h | h
    · have := mul_le_mul_of_nonneg_right (hnear φ h) hPpos
      have : 0 ≤ M * B := mul_nonneg hM0 hB0
      linarith
    · have hφπ : |φ| ≤ π := abs_le.2 ⟨hφ.1, hφ.2⟩
      have hcos : Real.cos φ ≤ Real.cos δ := by
        rw [← Real.cos_abs φ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hδpos.le hφπ h
      have hD : 1 - Real.cos δ ≤ Real.cosh ε - Real.cos φ := by linarith [Real.one_le_cosh ε]
      have hPB : poissonK (Real.exp (-ε)) φ ≤ B := by
        rw [poissonK_exp hε0, hBdef, div_le_div_iff₀ (by linarith) hC]
        exact mul_le_mul_of_nonneg_left hD hsh0
      have hgM : |g φ| ≤ M := by
        have := hM φ hφ
        rwa [Real.norm_eq_abs] at this
      have h1 : |g φ| * poissonK (Real.exp (-ε)) φ ≤ M * B :=
        mul_le_mul hgM hPB hPpos hM0
      have h2 : 0 ≤ η / (8 * π) * poissonK (Real.exp (-ε)) φ := mul_nonneg (by positivity) hPpos
      linarith
  have hint1 : IntervalIntegrable (fun φ => |g φ * poissonK (Real.exp (-ε)) φ|) MeasureTheory.volume (-π) π :=
    ((hg.mul hP).abs).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun φ => η / (8 * π) * poissonK (Real.exp (-ε)) φ + M * B) MeasureTheory.volume (-π) π :=
    ((continuous_const.mul hP).add continuous_const).intervalIntegrable _ _
  have hle : (∫ φ in (-π)..π, |g φ * poissonK (Real.exp (-ε)) φ|) ≤
      ∫ φ in (-π)..π, (η / (8 * π) * poissonK (Real.exp (-ε)) φ + M * B) :=
    intervalIntegral.integral_mono_on (by linarith) hint1 hint2 hpt
  have hi1 : IntervalIntegrable (fun φ => η / (8 * π) * poissonK (Real.exp (-ε)) φ) MeasureTheory.volume (-π) π :=
    (continuous_const.mul hP).intervalIntegrable _ _
  have hval : (∫ φ in (-π)..π, (η / (8 * π) * poissonK (Real.exp (-ε)) φ + M * B)) = η / 4 + 2 * π * (M * B) := by
    rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_poissonK_sym r0 r1, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  have habs := intervalIntegral.abs_integral_le_integral_abs (f := fun φ => g φ * poissonK (Real.exp (-ε)) φ)
    (μ := MeasureTheory.volume) (show -π ≤ π by linarith)
  have hMB : 2 * π * (M * B) < η / 2 := by
    have hB : B < η / (8 * π * (M + 1)) := by
      rw [hBdef, div_lt_iff₀ hC]
      calc Real.sinh ε < η * (1 - Real.cos δ) / (8 * π * (M + 1)) := hsh
        _ = η / (8 * π * (M + 1)) * (1 - Real.cos δ) := by ring
    have h1 : 2 * π * (M * B) ≤ 2 * π * ((M + 1) * B) := by
      have : M * B ≤ (M + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB0
      nlinarith
    have h2 : 2 * π * ((M + 1) * B) < 2 * π * ((M + 1) * (η / (8 * π * (M + 1)))) := by
      have hM1 : 0 < M + 1 := by linarith
      have := mul_lt_mul_of_pos_left hB hM1
      nlinarith
    have h3 : 2 * π * ((M + 1) * (η / (8 * π * (M + 1)))) = η / 4 := by
      have hM1 : M + 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  rw [Real.dist_eq, herr ε hε0]
  linarith

/-- **The density of a prime is a delta at the critical line**: for every continuous `2π`-periodic `f`,
`∫₀^{2π} f(θ) ρ_p(θ) dθ → 2π f(θ_p)` as `σ → 0⁺`, that is as `s = σ + ½` reaches `½`. -/
theorem density_tendsto_delta (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * π)) :
    Tendsto (fun σ => ∫ θ in (0 : ℝ)..2 * π, f θ * density lam σ p θ) (𝓝[>] 0) (𝓝 (2 * π * f (angle lam p))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hmap : Tendsto (fun σ : ℝ => σ * Real.log p) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun σ hσ => mul_pos hσ hl⟩
    have h : Tendsto (fun σ : ℝ => σ * Real.log p) (𝓝[>] 0) (𝓝 (0 * Real.log p)) :=
      ((continuous_mul_const (Real.log p)).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [zero_mul] at h
  have e : ∀ σ : ℝ, (p : ℝ) ^ (-σ) = Real.exp (-(σ * Real.log p)) := fun σ => by
    rw [Real.rpow_def_of_pos hp0]
    congr 1
    ring
  refine ((poisson_delta hf hper (angle lam p)).comp hmap).congr fun σ => ?_
  simp only [Function.comp_apply, density, e]

end RH.DensityFabric
