import Vendor.Whole.Dec31.PrimonGas.ChiSum

/-!
# Charged: the charged primon gas needs no counterterm

Give the species `p` of the primon gas a charge, the value `χ(p)` of a Dirichlet character `χ ≠ 1`. Its partition function at
the primes up to `x` is `∏_{p ≤ x} (1 − χ(p) p^{−s})^{−1}`, which tends to `L(s, χ)` for `Re s > 1`.

* **`charged_gas`**: for every `χ ≠ 1` the products converge to `L(s, χ)` at every `s` with `Re s > ½`, with no counterterm.
  The prime series converges by itself (`primeSeriesRight`); the Euler factors then follow it as in the record's door
  (`RH.DRHDoors.lFunction_ne_zero_of_primeSeriesRight`): with `H = exp(−F − Σ corr)`, `H · L = 1` on `Re s > 1`, hence on
  `Re s > ½` by the identity theorem, and the products tend to `H⁻¹ = L`.

**What it teaches.** The neutral gas (`χ = 1`, the primon gas itself) has a Hagedorn divergence and needs the density of species
subtracted (`boson_gas`). A charged gas does not: the charges `χ(p)` are equidistributed over the residue classes, the densities
of the classes cancel, and the products converge by themselves to `L(s, χ)` everywhere right of the critical line.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology

namespace RH.PrimonGas

/-- **The charged primon gas converges right of the line, with no counterterm**, to `L(s, χ)`. -/
theorem charged_gas (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s))⁻¹) atTop
      (𝓝 (DirichletCharacter.LFunction χ s)) := by
  obtain ⟨F, hF⟩ := primeSeriesRight N χ hχ
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hUdef
  have hU : IsOpen U := RH.DRHDoors.isOpen_re_gt_half
  have hPd : ∀ x : ℕ, DifferentiableOn ℂ (fun s => ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      χ (p : ZMod N) * (p : ℂ) ^ (-s)) U := by
    intro x
    refine DifferentiableOn.fun_sum (fun p hp => ?_)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    exact ((differentiable_neg.const_cpow (Or.inl hp0)).const_mul _).differentiableOn
  have hFd : DifferentiableOn ℂ F U := hF.differentiableOn (Eventually.of_forall hPd) hU
  have hC := RH.DRHDoors.corr_tendstoLocallyUniformlyOn χ
  have hCd : DifferentiableOn ℂ (fun s => ∑' n, RH.DRHDoors.corr χ n s) U :=
    hC.differentiableOn (Eventually.of_forall fun x =>
      DifferentiableOn.fun_sum (fun n _ => RH.DRHDoors.corr_differentiableOn χ n)) hU
  set H : ℂ → ℂ := fun s => Complex.exp (-(F s) - ∑' n, RH.DRHDoors.corr χ n s) with hH
  have hHd : DifferentiableOn ℂ H U := (hFd.neg.sub hCd).cexp
  -- the products of the Euler factors follow `H` at every point of `U`
  have hprod : ∀ z : ℂ, z ∈ U → Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-z))) atTop (𝓝 (H z)) := by
    intro z hz
    have hz' : 1 / 2 < z.re := hz
    have hG : ∀ x : ℕ, ∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-z)) =
        Complex.exp (-(∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), χ (p : ZMod N) * (p : ℂ) ^ (-z))
          - ∑ n ∈ Finset.range (x + 1), RH.DRHDoors.corr χ n z) := by
      intro x
      have hcs : ∑ n ∈ Finset.range (x + 1), RH.DRHDoors.corr χ n z = ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
          (-Complex.log (1 - χ (p : ZMod N) * (p : ℂ) ^ (-z)) - χ (p : ZMod N) * (p : ℂ) ^ (-z)) := by
        rw [Finset.sum_filter]; rfl
      rw [hcs, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Complex.exp_sum]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      rw [show -(χ (p : ZMod N) * (p : ℂ) ^ (-z)) -
          (-Complex.log (1 - χ (p : ZMod N) * (p : ℂ) ^ (-z)) - χ (p : ZMod N) * (p : ℂ) ^ (-z)) =
          Complex.log (1 - χ (p : ZMod N) * (p : ℂ) ^ (-z)) by ring]
      exact (Complex.exp_log (Complex.slitPlane_ne_zero
        (RH.DRHDoors.one_sub_char_mul_cpow_mem_slitPlane χ hp'.two_le hz'.le))).symm
    simp_rw [hG]
    exact (Complex.continuous_exp.tendsto _).comp ((hF.tendsto_at hz).neg.sub (hC.tendsto_at hz))
  -- `H · L = 1` on `Re s > 1` (Euler), hence on `U`
  have key : ∀ z : ℂ, 1 < z.re → H z * DirichletCharacter.LFunction χ z = 1 := by
    intro z hz
    have hzU : z ∈ U := by show 1 / 2 < z.re; linarith
    have h2 : Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-z))⁻¹)
        atTop (𝓝 (DirichletCharacter.LFunction χ z)) := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
      exact (DirichletCharacter.LSeries_eulerProduct χ hz).comp (tendsto_add_atTop_nat 1)
    have h3 := (hprod z hzU).mul h2
    have h4 : ∀ x : ℕ, (∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-z))) *
        (∏ p ∈ Nat.primesBelow (x + 1), (1 - χ (p : ZMod N) * (p : ℂ) ^ (-z))⁻¹) = 1 := by
      intro x
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun p hp => mul_inv_cancel₀ ?_)
      exact Complex.slitPlane_ne_zero
        (RH.DRHDoors.one_sub_char_mul_cpow_mem_slitPlane χ (Nat.prime_of_mem_primesBelow hp).two_le (by linarith))
    simp_rw [h4] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds
  have hA : AnalyticOnNhd ℂ (fun z => H z * DirichletCharacter.LFunction χ z) U :=
    (hHd.mul (DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
  have h2U : (2 : ℂ) ∈ U := by show 1 / 2 < (2 : ℂ).re; norm_num
  have hev : (fun z => H z * DirichletCharacter.LFunction χ z) =ᶠ[𝓝 2] (fun _ => (1 : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using key z hz
  have heq := hA.eqOn_of_preconnected_of_eventuallyEq hB (convex_halfSpace_re_gt (1 / 2)).isPreconnected h2U hev
  have hsU : s ∈ U := hs
  have hHL : H s * DirichletCharacter.LFunction χ s = 1 := heq hsU
  have hH0 : H s ≠ 0 := Complex.exp_ne_zero _
  have hL : DirichletCharacter.LFunction χ s = (H s)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hHL
  rw [hL]
  refine ((hprod s hsU).inv₀ hH0).congr fun x => ?_
  rw [Finset.prod_inv_distrib]

end RH.PrimonGas
