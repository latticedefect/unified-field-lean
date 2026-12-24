import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-!
# A partial-sum bound continues an `L`-series, and a logarithmic derivative that continues forbids zeros

* `exists_continuation`: if `∑_{k ≤ n} f(k) = O(n^r)` with `r ≥ 0`, then `∑ f(n) n^{−u}` agrees, wherever it converges with
  `Re u > r`, with a function holomorphic on `Re u > r` (Abel summation, `LSeries_eq_mul_integral`, and the Mellin transform).
* `ne_zero_of_logDeriv`: if `L` and `D` are holomorphic on `Re u > a`, `L′ = −D L` on `Re u > σ₀ ≥ a` and `L` is not zero
  somewhere there, then `L` has no zero on `Re u > a`: at a zero of order `m ≥ 1`, `L′ + D L = 0` forces `m g(u₀) = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WavePrimeDoor

open Filter Topology

/-- **Abel summation continues an `L`-series.** If `∑_{k=1}^{n} f(k) = O(n^r)` with `r ≥ 0`, there is `D` holomorphic on
`Re u > r` with `LSeries f u = D u` wherever `Re u > r` and the series converges absolutely. -/
theorem exists_continuation {f : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n : ℕ => (n : ℝ) ^ r) :
    ∃ D : ℂ → ℂ, DifferentiableOn ℂ D {u : ℂ | r < u.re} ∧
      ∀ u : ℂ, r < u.re → LSeriesSummable f u → LSeries f u = D u := by
  set F : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k with hF
  have hF0 : ∀ t : ℝ, t < 1 → F t = 0 := fun t ht => by
    have : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.2 ht
    simp [hF, this]
  refine ⟨fun u => u * mellin F (-u), ?_, ?_⟩
  · intro u hu
    have hu' : r < u.re := hu
    have hM : DifferentiableAt ℂ (mellin F) (-u) := by
      refine mellin_differentiableAt_of_isBigO_rpow (a := -r) (b := -u.re - 1) ?_ ?_ ?_ ?_ ?_
      · have h := locallyIntegrableOn_mul_sum_Icc (c := f) (m := 1) (le_refl (0 : ℝ))
          (g := fun _ => (1 : ℂ)) (MeasureTheory.locallyIntegrableOn_const 1)
        have h' : MeasureTheory.LocallyIntegrableOn F (Set.Ici 0) := by simpa [hF] using h
        exact h'.mono_set Set.Ioi_subset_Ici_self
      · have h1 : (fun t : ℝ => F t) =O[atTop] fun t : ℝ => ((⌊t⌋₊ : ℕ) : ℝ) ^ r :=
          hO.comp_tendsto tendsto_nat_floor_atTop
        refine h1.trans ?_
        refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) hr
      · simp only [Complex.neg_re]
        linarith
      · refine (Asymptotics.isBigO_zero _ _).congr' ?_ (EventuallyEq.refl _ _)
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
        exact (hF0 t ht.2).symm
      · simp only [Complex.neg_re]
        linarith
    exact (differentiableAt_id.mul (hM.comp u differentiableAt_id.neg)).differentiableWithinAt
  · intro u hu hS
    refine (LSeries_eq_mul_integral f hr hu hS hO).trans ?_
    show u * _ = u * mellin F (-u)
    congr 1
    have e1 : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-u - 1) • F t =
        ∫ t in Set.Ici (1 : ℝ), (t : ℂ) ^ (-u - 1) • F t :=
      MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Set.Ici_subset_Ioi.2 zero_lt_one) (fun t ht => by
          rw [hF0 t (not_le.1 ht.2), smul_zero])
    have e2 : ∫ t in Set.Ici (1 : ℝ), (t : ℂ) ^ (-u - 1) • F t =
        ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-u - 1) • F t := MeasureTheory.integral_Ici_eq_integral_Ioi
    rw [show mellin F (-u) = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-u - 1) • F t from rfl, e1, e2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    rw [mul_comm, neg_add']

/-- **A logarithmic derivative that continues forbids zeros.** If `L`, `D` are holomorphic on `Re u > a`, `L′ = −D L` on
`Re u > σ₀` with `a ≤ σ₀`, and `L u₁ ≠ 0` for some `Re u₁ > σ₀`, then `L u ≠ 0` for every `u` with `Re u > a`. -/
theorem ne_zero_of_logDeriv {L D : ℂ → ℂ} {a σ₀ : ℝ} (ha : a ≤ σ₀)
    (hL : DifferentiableOn ℂ L {u : ℂ | a < u.re}) (hD : DifferentiableOn ℂ D {u : ℂ | a < u.re})
    (hrel : ∀ u : ℂ, σ₀ < u.re → deriv L u = -(D u * L u))
    (hne : ∃ u : ℂ, σ₀ < u.re ∧ L u ≠ 0) :
    ∀ u : ℂ, a < u.re → L u ≠ 0 := by
  set U : Set ℂ := {u : ℂ | a < u.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt a).isPreconnected
  have hLa : AnalyticOnNhd ℂ L U := hL.analyticOnNhd hUo
  have hFa : AnalyticOnNhd ℂ (fun u => deriv L u + D u * L u) U :=
    ((hL.deriv hUo).add (hD.mul hL)).analyticOnNhd hUo
  obtain ⟨u₁, hu₁, hLu₁⟩ := hne
  have hu₁U : u₁ ∈ U := show a < u₁.re from lt_of_le_of_lt ha hu₁
  have hV : IsOpen {u : ℂ | σ₀ < u.re} := isOpen_lt continuous_const Complex.continuous_re
  -- `L′ + D L` vanishes on `Re u > σ₀`, hence on `U`
  have hF0 : Set.EqOn (fun u => deriv L u + D u * L u) 0 U := by
    refine hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hu₁U ?_
    filter_upwards [hV.mem_nhds hu₁] with u hu
    simp [hrel u hu]
  intro u₀ hu₀ hz
  have hu₀U : u₀ ∈ U := hu₀
  -- `L` is not identically zero near `u₀`
  have hnot : ¬∀ᶠ z in 𝓝 u₀, L z = 0 := fun hev =>
    hLu₁ (hLa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hu₀U hev hu₁U)
  obtain ⟨m, g, hg, hg0, hfg⟩ := (hLa u₀ hu₀U).exists_eventuallyEq_pow_smul_nonzero_iff.2 hnot
  have hm : m ≠ 0 := by
    rintro rfl
    have h1 : L u₀ = g u₀ := by simpa using hfg.self_of_nhds
    exact hg0 (h1 ▸ hz)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hgev : ∀ᶠ z in 𝓝 u₀, AnalyticAt ℂ g z := hg.eventually_analyticAt
  have hDc : ContinuousAt D u₀ := (hD.differentiableAt (hUo.mem_nhds hu₀U)).continuousAt
  -- near `u₀`, `L′ = (k+1)(z − u₀)^k g + (z − u₀)^(k+1) g′`
  have hLeq : L =ᶠ[𝓝 u₀] fun z => (z - u₀) ^ (k + 1) * g z := by
    filter_upwards [hfg] with z hz
    simpa [smul_eq_mul] using hz
  have hderiv : ∀ᶠ z in 𝓝 u₀,
      deriv L z = ((k + 1 : ℕ) : ℂ) * (z - u₀) ^ k * g z + (z - u₀) ^ (k + 1) * deriv g z := by
    filter_upwards [hLeq.deriv, hgev] with z hz hgz
    rw [hz]
    have hd1 : HasDerivAt (fun x => (x - u₀) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (z - u₀) ^ k) z := by
      simpa using ((hasDerivAt_id z).sub_const u₀).fun_pow (k + 1)
    exact (hd1.mul hgz.differentiableAt.hasDerivAt).deriv
  have hFev : ∀ᶠ z in 𝓝 u₀, deriv L z + D z * L z = 0 :=
    Filter.eventually_of_mem (hUo.mem_nhds hu₀U) fun z hz => by simpa using hF0 hz
  -- divide by `(z − u₀)^k` and let `z → u₀`
  set H : ℂ → ℂ := fun z => ((k + 1 : ℕ) : ℂ) * g z + (z - u₀) * (deriv g z + D z * g z) with hH
  have hHev : ∀ᶠ z in 𝓝[≠] u₀, H z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hderiv.and (hFev.and hLeq)), self_mem_nhdsWithin]
      with z ⟨hdz, hFz, hLz⟩ hzne
    have hzu : z - u₀ ≠ 0 := sub_ne_zero.2 hzne
    rw [hdz, hLz] at hFz
    have hprod : (z - u₀) ^ k * H z = 0 := by
      rw [← hFz, hH]
      ring
    exact (mul_eq_zero.1 hprod).resolve_left (pow_ne_zero _ hzu)
  have hHc : ContinuousAt H u₀ :=
    (continuousAt_const.mul hg.continuousAt).add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.add (hDc.mul hg.continuousAt)))
  have hH0 : H u₀ = 0 :=
    tendsto_nhds_unique (hHc.tendsto.mono_left nhdsWithin_le_nhds)
      ((tendsto_const_nhds (x := (0 : ℂ))).congr' (hHev.mono fun z hz => hz.symm))
  have hHu : H u₀ = ((k + 1 : ℕ) : ℂ) * g u₀ := by simp [hH]
  rw [hHu] at hH0
  exact hg0 ((mul_eq_zero.1 hH0).resolve_left (by exact_mod_cast Nat.succ_ne_zero k))

end RH.WavePrimeDoor
