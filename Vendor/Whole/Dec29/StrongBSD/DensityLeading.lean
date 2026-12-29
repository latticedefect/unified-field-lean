import Vendor.Whole.Dec29.StrongBSD.Statement
import Vendor.Whole.Dec28.DensityFabric.AllPrimes

/-!
# Strong BSD on the product of the densities

Tom, 2026-12-29: "wire the strong BSD statement to the density product".

The product over all primes of the densities at the angle `0`, `∏_p P_{p^{−σ}}(θ_p)`, continues to `densityL (curveL E) G` at
`u = σ + ½`. That function is `L(E, u)/(G(u) ζ(2u − 1))`, of order `rank + 1` at the centre (`RH.DensityFabric.curve_density_product`).
Under OpenAI's strong BSD statement (`RH.StrongBSD.StrongBSD`, `Statement.lean`) the coefficient of `(u − 1)^{rank+1}` is fixed:

* **`curveL_continues`**: the tree's `curveL E` is an entire continuation of `L(E, s)` in OpenAI's sense, so it is the one their
  statement speaks of.
* **`tendsto_div_pow_of_order`**: an analytic `f` of order `r` at `1` has `f(s)/(s − 1)^r → f^{(r)}(1)/r!` (Taylor, from Mathlib's
  `AnalyticAt.exists_eventuallyEq_sum_add_pow_mul`).
* **`leading_curveL`**, **`curveL_div_pow_tendsto`**: under `StrongBSD E`, `L(E, s)/(s − 1)^r → Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`.
* **`zetaShift_residue`**: `(u − 1) ζ(2u − 1) → ½`, from Mathlib's residue of `ζ` at `1`.
* **`density_leading`**: for every elliptic curve over ℚ there are tempered `c` and `G`, with `G` analytic and nonzero at the centre.
  The product of the densities converges to `densityL (curveL E) G` for `σ > 1`. Under `StrongBSD E`,
  `densityL (curveL E) G (u)/(u − 1)^{r+1} → 2 · Ω R |Ш| ∏ c_p / (|E(ℚ)_tors|² G(1))`.

**What it teaches.** The density product at the centre has order `rank + 1`: the curve gives the rank and the photon gives the `+1`.
Its leading coefficient factors the same way. The curve contributes the BSD quotient `Ω R |Ш| ∏ c_p / |T|²`, and the photon `1/ζ(2u − 1)`
contributes `2`, the inverse of its residue `½`. `G(1)` is the bounded part of the Euler product where the densities' coefficients
differ from `a_p/√p`.

**What is not trivial and what is.** `leading_curveL` is the hypothesis read on `curveL`: the content is that `curveL` is the
continuation the statement quantifies over. `density_leading` adds the Taylor expansion and the residue of `ζ`. `StrongBSD E` is a
named hypothesis here; in OpenAI's Lean it is the theorem `OAI.NumberTheory.EllipticCurve.BSD.strong_bsd`, whose proof cone is not
built on our pin.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

open Filter Topology
open RH.DensityFabric
open RH.Hammer.WeilCohnElkies (poissonK)

/-! ## 1. `curveL` is the continuation of the statement -/

/-- **The tree's `curveL E` is an entire continuation of `L(E, s)` from `Re s > 3/2`.** -/
theorem curveL_continues (E : WeierstrassCurve ℚ) [E.IsElliptic] : Continues E (RH.DensityFunctional.curveL E) :=
  ⟨(RH.DensityFunctional.isLFunction_curveL E).1, fun _ hs => RH.DensityFunctional.curveL_eq_lSeries E hs⟩

/-! ## 2. Leading coefficients -/

/-- **Taylor at a zero of order `r`**: `f(s)/(s − 1)^r → f^{(r)}(1)/r!`. -/
theorem tendsto_div_pow_of_order {f : ℂ → ℂ} {r : ℕ} (hf : AnalyticAt ℂ f 1) (hr : analyticOrderAt f 1 = r) :
    Tendsto (fun s => f s / (s - 1) ^ r) (𝓝[≠] 1) (𝓝 (iteratedDeriv r f 1 / r.factorial)) := by
  set g : ℂ → ℂ := fun z => f (z + 1) with hg
  have hga : AnalyticAt ℂ g 0 := by
    have h1 : AnalyticAt ℂ (fun z : ℂ => z + 1) 0 := by fun_prop
    exact hf.comp_of_eq h1 (by norm_num)
  have hD : ∀ i, iteratedDeriv i g 0 = iteratedDeriv i f 1 := fun i => by
    rw [hg, iteratedDeriv_comp_add_const]
    simp
  have hz : ∀ i < r, iteratedDeriv i f 1 = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).1 hr.ge
  obtain ⟨F, hFa, hF⟩ := hga.exists_eventuallyEq_sum_add_pow_mul (r + 1)
  have hfac : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have key : ∀ᶠ z in 𝓝[≠] (0 : ℂ), iteratedDeriv r f 1 / r.factorial + z * F z = g z / z ^ r := by
    filter_upwards [nhdsWithin_le_nhds hF, self_mem_nhdsWithin] with z hz1 hz0
    have hz0' : z ≠ 0 := hz0
    rw [hz1, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [hD i, hz i (Finset.mem_range.1 hi), smul_zero], zero_add, hD r]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hlim0 : Tendsto (fun z : ℂ => iteratedDeriv r f 1 / r.factorial + z * F z) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv r f 1 / r.factorial)) := by
    have hc : ContinuousAt (fun z : ℂ => iteratedDeriv r f 1 / r.factorial + z * F z) 0 :=
      continuousAt_const.add (continuousAt_id.mul hFa.continuousAt)
    have h := hc.tendsto
    simp only [zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h0 := hlim0.congr' key
  have hmap : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 0) :=
        (by fun_prop : Continuous fun s : ℂ => s - 1).tendsto' 1 0 (by norm_num)
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.2 (sub_ne_zero.2 (Set.mem_compl_singleton_iff.1 hs))
  refine (h0.comp hmap).congr fun s => ?_
  simp [hg]

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- **Under strong BSD the leading coefficient of `curveL` at `1` is the BSD quotient**, for every minimal model, Tamagawa numbers,
pairing and basis. -/
theorem leading_curveL (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {c : Nat.Primes → ℕ} (hc : HasTamagawaNumbers E c) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial = (bsdQuotient E C c b e : ℂ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hL⟩ := hS
  exact (hL _ (curveL_continues E)).2 C hC c hc b hb e

/-- **Under strong BSD, `L(E, s)/(s − 1)^rank → Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`.** -/
theorem curveL_div_pow_tendsto (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {c : Nat.Primes → ℕ} (hc : HasTamagawaNumbers E c) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    Tendsto (fun s => RH.DensityFunctional.curveL E s / (s - 1) ^ Module.finrank ℤ E.toAffine.Point) (𝓝[≠] 1)
      (𝓝 (bsdQuotient E C c b e : ℂ)) := by
  have han : AnalyticAt ℂ (RH.DensityFunctional.curveL E) 1 :=
    (RH.DensityFunctional.isLFunction_curveL E).1.analyticAt 1
  have hfin := RH.DensityFunctional.analyticOrderAt_curveL_ne_top E
  have hord : analyticOrderAt (RH.DensityFunctional.curveL E) 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
    rw [← RH.DensityFunctional.order_curveL_eq_finrank E]
    exact (Nat.cast_analyticOrderNatAt hfin).symm
  rw [← leading_curveL hS hC hc hb e]
  exact tendsto_div_pow_of_order han hord

/-! ## 3. The photon's residue -/

/-- **`(u − 1) ζ(2u − 1) → ½`** at the centre. -/
theorem zetaShift_residue : Tendsto (fun u : ℂ => (u - 1) * zetaShift u) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
  have hmap : Tendsto (fun u : ℂ => 2 * u - 1) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun u : ℂ => 2 * u - 1) (𝓝 1) (𝓝 1) :=
        (by fun_prop : Continuous fun u : ℂ => 2 * u - 1).tendsto' 1 1 (by norm_num)
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : u ≠ 1 := Set.mem_compl_singleton_iff.1 hu
      refine Set.mem_compl_singleton_iff.2 fun h' => hu' ?_
      linear_combination h' / 2
  have h := (riemannZeta_residue_one.comp hmap).const_mul (1 / 2 : ℂ)
  rw [mul_one] at h
  refine h.congr fun u => ?_
  simp only [Function.comp_apply, zetaShift]
  ring

/-! ## 4. The product of the densities -/

/-- **Strong BSD fixes the leading coefficient of the product of the densities at the centre.** For every elliptic curve over ℚ there
are tempered coefficients `c` (`√p c_p = a_p` at all but finitely many primes) and a factor `G`, analytic and nonzero at the centre,
such that the product of the densities converges to `densityL (curveL E) G` for `σ > 1`. Under `StrongBSD E`,
`densityL (curveL E) G (u)/(u − 1)^{rank+1} → 2 · Ω R |Ш| ∏ c_p / (|E(ℚ)_tors|² G(1))` for every minimal model, Tamagawa numbers,
pairing and basis. -/
theorem density_leading (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (c : Nat.Primes → ℝ) (G : ℂ → ℂ), (∀ p, |c p| ≤ 2) ∧
      (∀ᶠ p : Nat.Primes in Filter.cofinite, ∃ a : ℤ, √((p : ℕ) : ℝ) * c p = a ∧
        ∀ s : ℂ, OAI.NumberTheory.RankCircuits.HW.den E p s =
          1 - (a : ℂ) * OAI.NumberTheory.RankCircuits.HW.basePow p s +
            ((p : ℕ) : ℂ) * OAI.NumberTheory.RankCircuits.HW.basePow p s ^ 2) ∧
      (∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes => ((poissonK (((p : ℕ) : ℝ) ^ (-σ)) (Real.arccos (c p / 2)) : ℝ) : ℂ))
        (densityL (RH.DensityFunctional.curveL E) G ((σ + 1 / 2 : ℝ) : ℂ))) ∧
      AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧
      ∀ _ : StrongBSD E, ∀ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E) →
        ∀ t : Nat.Primes → ℕ, HasTamagawaNumbers E t → ∀ b : LatticeBilinearForm E, IsNeronTatePairing E b →
        ∀ e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E),
          Tendsto (fun u => densityL (RH.DensityFunctional.curveL E) G u / (u - 1) ^ (Module.finrank ℤ E.toAffine.Point + 1))
            (𝓝[≠] 1) (𝓝 (2 * (bsdQuotient E C t b e : ℂ) / G 1)) := by
  obtain ⟨c, G, hP, hfrob⟩ := RH.DensityFunctional.exists_presentation E (RH.DensityFunctional.isLFunction_curveL E)
  refine ⟨c, G, hP.tempered, hfrob, fun σ hσ => densityL_hasProd hP hσ, hP.centre, hP.centre_ne,
    fun hS C hC t ht b hb e => ?_⟩
  have hL := curveL_div_pow_tendsto hS hC ht hb e
  have hG : Tendsto G (𝓝[≠] 1) (𝓝 (G 1)) := hP.centre.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun u : ℂ => G u * ((u - 1) * zetaShift u)) (𝓝[≠] 1) (𝓝 (G 1 * (1 / 2))) :=
    hG.mul zetaShift_residue
  have hne : G 1 * (1 / 2) ≠ 0 := mul_ne_zero hP.centre_ne (by norm_num)
  have hq := hL.div hden hne
  have hval : (bsdQuotient E C t b e : ℂ) / (G 1 * (1 / 2)) = 2 * (bsdQuotient E C t b e : ℂ) / G 1 := by
    rw [mul_one_div, div_div_eq_mul_div, mul_comm]
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - 1 ≠ 0 := sub_ne_zero.2 (Set.mem_compl_singleton_iff.1 hu)
  simp only [densityL, Pi.div_apply, Pi.mul_apply]
  generalize u - 1 = w at hu' ⊢
  rw [pow_succ]
  ring

end RH.StrongBSD
