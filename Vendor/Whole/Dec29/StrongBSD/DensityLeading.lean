import Vendor.Whole.Dec29.StrongBSD.Statement
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Strong BSD on the product of the densities (light layer)

Tom, 2026-12-29: "wire the strong BSD statement to the density product", "make the joins light, statements in Mathlib-only files".

This file imports only Mathlib and `Statement.lean`. It speaks of any entire continuation `L` of `L(E, s)` (`Continues E L`), the one
strong BSD quantifies over. The tree's `curveL`, the presentation of the densities and the weakBSD cone enter only in `Curve.lean`,
which specializes everything here to `L = curveL E`.

* **`zetaShift`**, **`densityL`**: the photon's `ζ(2u − 1)` and the continuation `L/(G ζ(2u − 1))` of the product of the densities.
  They are the definitions of `RH.DensityFabric.zetaShift`, `densityL`, restated here so that this layer stays light.
* **`tendsto_div_pow_of_order`**: an analytic `f` of order `r` at `1` has `f(s)/(s − 1)^r → f^{(r)}(1)/r!` (Taylor).
* **`exists_continues`**, **`order_of_continues`**, **`leading_of_continues`**: strong BSD gives a continuation, its order at `1` is the
  rank, and its leading coefficient is `Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`.
* **`div_pow_tendsto_of_continues`**: `L(s)/(s − 1)^rank → Ω R |Ш| ∏ c_p / |T|²`.
* **`zetaShift_residue`**: `(u − 1) ζ(2u − 1) → ½`.
* **`densityL_leading`**: for `G` analytic and nonzero at `1`, `densityL L G (u)/(u − 1)^{rank+1} → 2 · Ω R |Ш| ∏ c_p / (|T|² G(1))`.

**What it teaches.** The order `rank + 1` at the centre splits as curve plus photon, and so does the leading coefficient: the curve gives
the BSD quotient, the photon `1/ζ(2u − 1)` gives `2`, the inverse of its residue.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

open Filter Topology

/-- **The photon's factor** `ζ(2u − 1)`; the definition of `RH.DensityFabric.zetaShift`. -/
def zetaShift (u : ℂ) : ℂ := riemannZeta (2 * u - 1)

/-- **The continuation of the product of the densities**, `L/(G ζ(2u − 1))`; the definition of `RH.DensityFabric.densityL`. -/
def densityL (L G : ℂ → ℂ) : ℂ → ℂ := L / (G * zetaShift)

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

/-- **Strong BSD gives an entire continuation of `L(E, s)`.** -/
theorem exists_continues (hS : StrongBSD E) : ∃ L, Continues E L := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨L, hL, -⟩, -⟩ := hS
  exact ⟨L, hL⟩

/-- **Its order at `1` is the rank.** -/
theorem order_of_continues (hS : StrongBSD E) {L : ℂ → ℂ} (hL : Continues E L) :
    analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := hS
  exact (h L hL).1

/-- **Its leading coefficient at `1` is the BSD quotient**, for every minimal model, Tamagawa numbers, pairing and basis. -/
theorem leading_of_continues (hS : StrongBSD E) {L : ℂ → ℂ} (hL : Continues E L) {C : WeierstrassCurve.VariableChange ℚ}
    (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E}
    (hb : IsNeronTatePairing E b) (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 / (Module.finrank ℤ E.toAffine.Point).factorial =
      (bsdQuotient E C t b e : ℂ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := hS
  exact (h L hL).2 C hC t ht b hb e

/-- **`L(s)/(s − 1)^rank → Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`.** -/
theorem div_pow_tendsto_of_continues (hS : StrongBSD E) {L : ℂ → ℂ} (hL : Continues E L)
    {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t)
    {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    Tendsto (fun s => L s / (s - 1) ^ Module.finrank ℤ E.toAffine.Point) (𝓝[≠] 1) (𝓝 (bsdQuotient E C t b e : ℂ)) := by
  rw [← leading_of_continues hS hL hC ht hb e]
  exact tendsto_div_pow_of_order (hL.1.analyticAt 1) (order_of_continues hS hL)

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

/-- **The leading coefficient of the product of the densities at the centre**: for a continuation `L` and `G` analytic and nonzero
at `1`, `densityL L G (u)/(u − 1)^{rank+1} → 2 · Ω R |Ш| ∏ c_p / (|T|² G(1))`. -/
theorem densityL_leading (hS : StrongBSD E) {L G : ℂ → ℂ} (hL : Continues E L) (hG : AnalyticAt ℂ G 1) (hG0 : G 1 ≠ 0)
    {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t)
    {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    Tendsto (fun u => densityL L G u / (u - 1) ^ (Module.finrank ℤ E.toAffine.Point + 1))
      (𝓝[≠] 1) (𝓝 (2 * (bsdQuotient E C t b e : ℂ) / G 1)) := by
  have hL' := div_pow_tendsto_of_continues hS hL hC ht hb e
  have hGt : Tendsto G (𝓝[≠] 1) (𝓝 (G 1)) := hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun u : ℂ => G u * ((u - 1) * zetaShift u)) (𝓝[≠] 1) (𝓝 (G 1 * (1 / 2))) :=
    hGt.mul zetaShift_residue
  have hne : G 1 * (1 / 2) ≠ 0 := mul_ne_zero hG0 (by norm_num)
  have hq := hL'.div hden hne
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
