import Vendor.Whole.Dec22.YangMillsTheta.ContinuumLimit
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

/-!
# The area transform of the continuum Yang–Mills torus is `ζ`

`heatTrace t = e^{−t} ymTorus t = Σ_{n ≥ 1} e^{−n² t}`: the continuum SU(2) torus of `RH.YangMillsTheta.tendsto_torus`, with
the vacuum energy of the Casimir `n² − 1` put back.

* **The area transform** (`mellin_ymTorus`): for `Re s > 1/2`, its Mellin transform in the area is `Γ(s) ζ(2s)`.
* **The 't Hooft flux is the factor at 2** (`mellin_ymTorusTwisted`): in the twisted sector it is
  `(1 − 2^{1−2s}) Γ(s) ζ(2s)`.
* **Small and large area are exchanged** (`area_duality`): `1 + 2 heatTrace t = √(π/t) (1 + 2 heatTrace (π²/t))`.
* **The strip** (`mellin_ymRenorm`): with the small-area divergence `√(π/t)/2` subtracted, the transform converges for
  `0 < Re s < 1/2` and is again `Γ(s) ζ(2s)`.
* **RH is a statement about the gauge theory** (`riemannHypothesis_iff_ymTorus`): `RiemannHypothesis` holds exactly when that
  transform vanishes in the strip only on `Re s = 1/4`.

On the proof path: a door whose hypothesis is about the continuum limit of the SU(2) lattice partition function alone.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YangMillsTheta

open Real Filter Topology Set MeasureTheory HurwitzZeta

/-- The continuum torus with the Casimir shifted from `n² − 1` to `n²`. -/
def heatTrace (t : ℝ) : ℝ := rexp (-t) * ymTorus t

/-- The twisted continuum torus with the same shift. -/
def heatTraceTwisted (t : ℝ) : ℝ := rexp (-t) * ymTorusTwisted t

theorem summable_casimir {t : ℝ} (ht : 0 < t) : Summable fun k : ℕ => rexp (-((k : ℝ) * (k + 2)) * t) := by
  refine Summable.of_nonneg_of_le (fun k => (exp_pos _).le) (fun k => ?_)
    (summable_geometric_of_lt_one (exp_pos (-t)).le (by rw [exp_lt_one_iff]; linarith))
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg this this, mul_nonneg (mul_nonneg this this) ht.le, mul_nonneg this ht.le]

theorem shift (k : ℕ) (t : ℝ) : rexp (-t) * rexp (-((k : ℝ) * (k + 2)) * t) = rexp (-((k : ℝ) + 1) ^ 2 * t) := by
  rw [← Real.exp_add]; congr 1; ring

/-- `heatTrace t = Σ_{n ≥ 1} e^{−n² t}`. -/
theorem hasSum_heatTrace {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => rexp (-((k : ℝ) + 1) ^ 2 * t)) (heatTrace t) := by
  have h := (summable_casimir ht).hasSum.mul_left (rexp (-t))
  simp only [shift] at h
  exact h

/-- `heatTraceTwisted t = Σ_{n ≥ 1} (−1)^{n−1} e^{−n² t}`. -/
theorem hasSum_heatTraceTwisted {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => (-1) ^ k * rexp (-((k : ℝ) + 1) ^ 2 * t)) (heatTraceTwisted t) := by
  have hs : Summable fun k : ℕ => (-1) ^ k * rexp (-((k : ℝ) * (k + 2)) * t) := by
    refine Summable.of_norm ?_
    simpa [abs_mul, abs_exp] using summable_casimir ht
  have h := hs.hasSum.mul_left (rexp (-t))
  have e : ∀ k : ℕ, rexp (-t) * ((-1) ^ k * rexp (-((k : ℝ) * (k + 2)) * t)) =
      (-1) ^ k * rexp (-((k : ℝ) + 1) ^ 2 * t) := fun k => by rw [← shift]; ring
  simp only [e] at h
  exact h

/-! ## The transform for `Re s > 1/2` -/

theorem sq_cpow (k : ℕ) (s : ℂ) : (((((k : ℝ) + 1) ^ 2 : ℝ)) : ℂ) ^ s = ((k : ℂ) + 1) ^ (2 * s) := by
  have h0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [pow_two, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h0 h0]
  push_cast
  rw [← Complex.cpow_add _ _ h1, two_mul]

theorem summable_sq_rpow {σ : ℝ} (hσ : 1 / 2 < σ) : Summable fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) ^ 2) ^ σ := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (show 1 < 2 * σ by linarith))
  refine h.congr fun k => ?_
  have h0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  rw [Real.rpow_mul (by positivity)]
  push_cast
  norm_num

theorem hasSum_zeta {s : ℂ} (hs : 1 < s.re) : HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ s) (riemannZeta s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have h := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
  refine Summable.hasSum (h.congr fun k => ?_)
  push_cast
  rfl

/-- **The area transform of the continuum Yang–Mills torus is `Γ(s) ζ(2s)`**, for `Re s > 1/2`. -/
theorem mellin_ymTorus {s : ℂ} (hs : 1 / 2 < s.re) :
    mellin (fun t => (heatTrace t : ℂ)) s = Complex.Gamma s * riemannZeta (2 * s) := by
  have hs0 : 0 < s.re := by linarith
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have h := hasSum_mellin (a := fun _ : ℕ => (1 : ℂ)) (p := fun k : ℕ => ((k : ℝ) + 1) ^ 2)
    (F := fun t => (heatTrace t : ℂ)) (fun k => Or.inr (by positivity)) hs0
    (fun t ht => by
      have := Complex.hasSum_ofReal.2 (hasSum_heatTrace ht)
      simpa using this)
    (by simpa using summable_sq_rpow hs)
  refine h.unique ?_
  have hz := (hasSum_zeta hs2).mul_left (Complex.Gamma s)
  refine hz.congr_fun ?_ |> id
  intro k
  rw [sq_cpow]
  ring

/-- `Σ_{n ≥ 1} (−1)^{n−1} n^{−s} = (1 − 2^{1−s}) ζ(s)`, for `Re s > 1`. -/
theorem hasSum_eta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ s) ((1 - 2 ^ (1 - s)) * riemannZeta s) := by
  have hf := hasSum_zeta hs
  have ho : HasSum (fun m : ℕ => 1 / (((2 * m + 1 : ℕ) : ℂ) + 1) ^ s) (2 ^ (-s) * riemannZeta s) := by
    refine (hf.mul_left ((2 : ℂ) ^ (-s))).congr_fun ?_ |> id
    intro m
    have e : (((2 * m + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity), Complex.cpow_neg]
    push_cast
    field_simp
  have hes : Summable fun m : ℕ => 1 / (((2 * m : ℕ) : ℂ) + 1) ^ s :=
    hf.summable.comp_injective (i := fun m : ℕ => 2 * m) (fun a b h => by simpa using h)
  have he : HasSum (fun m : ℕ => 1 / (((2 * m : ℕ) : ℂ) + 1) ^ s) (riemannZeta s - 2 ^ (-s) * riemannZeta s) := by
    have h := HasSum.even_add_odd (f := fun k : ℕ => 1 / ((k : ℂ) + 1) ^ s) hes.hasSum ho
    rw [← eq_sub_of_add_eq (h.unique hf)]
    exact hes.hasSum
  have h := HasSum.even_add_odd (f := fun k : ℕ => (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ s)
    (m := riemannZeta s - 2 ^ (-s) * riemannZeta s) (m' := -(2 ^ (-s) * riemannZeta s))
    (by simpa [pow_mul] using he) (by simpa [pow_succ, pow_mul, neg_div] using ho.neg)
  convert h using 1
  rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_neg, Complex.cpow_one]
  ring

/-- **The 't Hooft flux multiplies the area transform by the factor `1 − 2^{1−2s}` at the prime 2.** -/
theorem mellin_ymTorusTwisted {s : ℂ} (hs : 1 / 2 < s.re) :
    mellin (fun t => (heatTraceTwisted t : ℂ)) s =
      (1 - 2 ^ (1 - 2 * s)) * (Complex.Gamma s * riemannZeta (2 * s)) := by
  have hs0 : 0 < s.re := by linarith
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have h := hasSum_mellin (a := fun k : ℕ => (-1 : ℂ) ^ k) (p := fun k : ℕ => ((k : ℝ) + 1) ^ 2)
    (F := fun t => (heatTraceTwisted t : ℂ)) (fun k => Or.inr (by positivity)) hs0
    (fun t ht => by
      have := Complex.hasSum_ofReal.2 (hasSum_heatTraceTwisted ht)
      simpa using this)
    (by simpa using summable_sq_rpow hs)
  refine h.unique ?_
  have hz := (hasSum_eta hs2).mul_left (Complex.Gamma s)
  rw [show (1 - (2 : ℂ) ^ (1 - 2 * s)) * (Complex.Gamma s * riemannZeta (2 * s)) =
    Complex.Gamma s * ((1 - 2 ^ (1 - 2 * s)) * riemannZeta (2 * s)) by ring]
  refine hz.congr_fun ?_ |> id
  intro k
  rw [sq_cpow]
  ring

/-! ## Duality in the area -/

/-- `Σ_{n ∈ ℤ} e^{−π n² x} = 1 + 2 heatTrace (π x)`. -/
theorem evenKernel_eq {x : ℝ} (hx : 0 < x) : evenKernel 0 x = 1 + 2 * heatTrace (π * x) := by
  have h := hasSum_int_evenKernel 0 hx
  have ht := hasSum_heatTrace (mul_pos pi_pos hx)
  have e : ∀ k : ℕ, rexp (-((k : ℝ) + 1) ^ 2 * (π * x)) = rexp (-π * ((k : ℝ) + 1) ^ 2 * x) := fun k => by
    congr 1; ring
  simp only [e] at ht
  have h1 : HasSum (fun n : ℕ => rexp (-π * ((n : ℤ) + (0 : ℝ)) ^ 2 * x)) (1 + heatTrace (π * x)) := by
    have ht' : HasSum (fun n : ℕ => rexp (-π * (((n + 1 : ℕ) : ℤ) + (0 : ℝ)) ^ 2 * x)) (heatTrace (π * x)) := by
      simpa using ht
    have := (hasSum_nat_add_iff (f := fun n : ℕ => rexp (-π * ((n : ℤ) + (0 : ℝ)) ^ 2 * x)) 1).1 ht'
    simpa [add_comm] using this
  have h2 : HasSum (fun n : ℕ => rexp (-π * (((-(n + 1 : ℤ) : ℤ) : ℝ) + (0 : ℝ)) ^ 2 * x)) (heatTrace (π * x)) := by
    refine ht.congr_fun ?_ |> id
    intro k
    congr 1; push_cast; ring
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => rexp (-π * ((n : ℝ) + (0 : ℝ)) ^ 2 * x))
    (by simpa using h1) (by simpa using h2)
  have h4 := h.unique h3
  rw [show ((0 : ℝ) : UnitAddCircle) = 0 from rfl] at h4
  rw [h4]; ring

/-- **Area duality**: the continuum torus at area `t` is the torus at area `π²/t`, up to the factor `√(π/t)`. -/
theorem area_duality {t : ℝ} (ht : 0 < t) :
    1 + 2 * heatTrace t = √(π / t) * (1 + 2 * heatTrace (π ^ 2 / t)) := by
  have hx : 0 < t / π := div_pos ht pi_pos
  have h := evenKernel_functional_equation 0 (t / π)
  rw [← evenKernel_eq_cosKernel_of_zero, evenKernel_eq hx, evenKernel_eq (one_div_pos.2 hx),
    ← Real.sqrt_eq_rpow, show π * (t / π) = t by field_simp, show π * (1 / (t / π)) = π ^ 2 / t by field_simp] at h
  rw [h, show π / t = (t / π)⁻¹ by rw [inv_div], Real.sqrt_inv, one_div]

/-! ## The transform in the strip -/

/-- `∫_1^∞ x^{s−1−k} dx = 1/(k − s)` as a Mellin transform, for `Re s < k`. -/
theorem hasMellin_cpow_Ioi {k : ℝ} {s : ℂ} (hs : s.re < k) :
    HasMellin (indicator (Ioi 1) fun x : ℝ => (x : ℂ) ^ (-(k : ℂ))) s (1 / (k - s)) := by
  have hre : (s - 1 - k).re < -1 := by simp; linarith
  have aux : (fun x : ℝ => (x : ℂ) ^ (s - 1) • indicator (Ioi 1) (fun x : ℝ => (x : ℂ) ^ (-(k : ℂ))) x) =
      indicator (Ioi 1) fun x : ℝ => (x : ℂ) ^ (s - 1 - k) := by
    ext x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lt_trans one_pos hx).ne'
      rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, ← Complex.cpow_add _ _ hx0]
      rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  constructor
  · unfold MellinConvergent
    rw [aux]
    exact ((integrableOn_Ioi_cpow_of_lt hre one_pos).integrable_indicator measurableSet_Ioi).integrableOn
  · unfold mellin
    rw [aux, setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right hsub,
      integral_Ioi_cpow_of_lt hre one_pos, Complex.ofReal_one, Complex.one_cpow]
    rw [show s - 1 - k + 1 = -((k : ℂ) - s) by ring, neg_div_neg_eq]

/-- For a weak functional-equation pair, the Mellin transform of `f` with both its limit at `∞` and its divergence at `0`
subtracted converges in the strip `0 < Re s < k` to `Λ`. -/
theorem mellin_strip (P : WeakFEPair ℂ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < P.k) :
    mellin (fun x => P.f x - P.f₀ - P.ε * P.g₀ * (x : ℂ) ^ (-(P.k : ℂ))) s = P.Λ s := by
  have hm : MellinConvergent P.f_modif s := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have ha := hasMellin_const_smul (hasMellin_one_Ioc h0).1 P.f₀
  have hb := hasMellin_const_smul (hasMellin_cpow_Ioi h1).1 (P.ε * P.g₀)
  have h2 := hasMellin_sub hm ha.1
  have h3 := hasMellin_sub h2.1 hb.1
  have hcongr : mellin (fun x => P.f x - P.f₀ - P.ε * P.g₀ * (x : ℂ) ^ (-(P.k : ℂ))) s =
      mellin (fun x => P.f_modif x - P.f₀ • indicator (Ioc 0 1) (fun _ => (1 : ℂ)) x -
        (P.ε * P.g₀) • indicator (Ioi 1) (fun x : ℝ => (x : ℂ) ^ (-(P.k : ℂ))) x) s := by
    unfold mellin
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with x hx1 hx
    have hx0 : (0 : ℝ) < x := hx
    congr 1
    unfold WeakFEPair.f_modif
    rcases lt_or_gt_of_ne (show x ≠ 1 from hx1) with h | h
    · rw [Pi.add_apply, indicator_of_notMem (notMem_Ioi.2 h.le), indicator_of_mem (mem_Ioo.2 ⟨hx0, h⟩),
        indicator_of_mem (mem_Ioc.2 ⟨hx0, h.le⟩), indicator_of_notMem (notMem_Ioi.2 h.le),
        Complex.ofReal_cpow hx0.le]
      push_cast
      simp only [smul_eq_mul]
      ring
    · rw [Pi.add_apply, indicator_of_mem (mem_Ioi.2 h), indicator_of_notMem (fun h' => absurd h'.2 (not_lt.2 h.le)),
        indicator_of_notMem (fun h' => absurd h'.2 (not_le.2 h)), indicator_of_mem (mem_Ioi.2 h)]
      simp only [smul_eq_mul]
      ring
  rw [hcongr, h3.2, h2.2, ha.2, hb.2, (hasMellin_one_Ioc h0).2, (hasMellin_cpow_Ioi h1).2]
  unfold WeakFEPair.Λ WeakFEPair.Λ₀
  simp only [smul_eq_mul]
  ring

/-- The continuum torus with its small-area divergence `√(π/t)/2` subtracted. -/
def ymRenorm (t : ℝ) : ℝ := heatTrace t - √(π / t) / 2

/-- **In the strip `0 < Re s < 1/2` the area transform of the renormalised torus is `Γ(s) ζ(2s)`.** -/
theorem mellin_ymRenorm {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    mellin (fun t => (ymRenorm t : ℂ)) s = Complex.Gamma s * riemannZeta (2 * s) := by
  have h := mellin_strip (hurwitzEvenFEPair 0) h0 h1
  have e : mellin (fun x => (hurwitzEvenFEPair 0).f x - (hurwitzEvenFEPair 0).f₀ -
      (hurwitzEvenFEPair 0).ε * (hurwitzEvenFEPair 0).g₀ * (x : ℂ) ^ (-((hurwitzEvenFEPair 0).k : ℂ))) s =
      mellin (fun x => (2 : ℂ) • ((ymRenorm (π * x) : ℝ) : ℂ)) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    have hs : √(π / (π * x)) = x ^ (-(1 / 2 : ℝ)) := by
      rw [show π / (π * x) = x⁻¹ by field_simp, Real.sqrt_eq_rpow, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le]
    have hc : (x : ℂ) ^ (-(((1 / 2 : ℝ)) : ℂ)) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hx0.le]; push_cast; rfl
    show (x : ℂ) ^ (s - 1) • (((evenKernel 0 x : ℝ) : ℂ) - (if (0 : UnitAddCircle) = 0 then 1 else 0) -
      1 * 1 * (x : ℂ) ^ (-(((1 / 2 : ℝ)) : ℂ))) = _
    rw [hc, evenKernel_eq hx0, if_pos rfl]
    unfold ymRenorm
    dsimp only
    rw [hs]
    push_cast
    simp only [smul_eq_mul]
    ring
  rw [e, mellin_const_smul, mellin_comp_mul_left (fun t => ((ymRenorm t : ℝ) : ℂ)) s pi_pos] at h
  have hs0 : s ≠ 0 := fun h' => by rw [h'] at h0; simp at h0
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h0
  have hpi : (π : ℂ) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero (neg_ne_zero.2 hs0)]
    exact Complex.ofReal_ne_zero.2 pi_ne_zero
  have hz : riemannZeta (2 * s) = (hurwitzEvenFEPair 0).Λ s / 2 / ((π : ℂ) ^ (-s) * Complex.Gamma s) := by
    rw [riemannZeta_def_of_ne_zero (mul_ne_zero two_ne_zero hs0), Complex.Gammaℝ_def, completedRiemannZeta,
      completedHurwitzZetaEven, show 2 * s / 2 = s by ring, show -(2 * s) / 2 = -s by ring]
  rw [hz, ← h]
  simp only [smul_eq_mul]
  field_simp

/-- **RH, stated on the gauge theory.** `RiemannHypothesis` holds exactly when the area transform of the renormalised
continuum SU(2) Yang–Mills torus vanishes in the strip `0 < Re s < 1/2` only on the line `Re s = 1/4`. -/
theorem riemannHypothesis_iff_ymTorus : RiemannHypothesis ↔
    ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → mellin (fun t => (ymRenorm t : ℂ)) s = 0 → s.re = 1 / 4 := by
  constructor
  · intro hRH s h0 h1 hz
    rw [mellin_ymRenorm h0 h1] at hz
    have h2 := (mul_eq_zero.1 hz).resolve_left (Complex.Gamma_ne_zero_of_re_pos h0)
    have h := hRH (2 * s) h2 ?_ ?_
    · simp at h; linarith
    · rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro h'
      have := congrArg Complex.re h'
      simp at this
      linarith
  · intro H
    refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hz => ?_
    rcases le_or_gt 1 s.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1 hz
    · have hr : (s / 2).re = s.re / 2 := by simp
      have h := H (s / 2) (by rw [hr]; linarith) (by rw [hr]; linarith) (by
        rw [mellin_ymRenorm (by rw [hr]; linarith) (by rw [hr]; linarith), show 2 * (s / 2) = s by ring, hz, mul_zero])
      rw [hr] at h
      linarith

end RH.YangMillsTheta
