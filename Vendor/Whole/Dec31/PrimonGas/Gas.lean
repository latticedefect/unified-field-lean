import Vendor.Whole.Dec31.PrimonGas.Deep

/-!
# Gas: the primon gases have a thermodynamic limit right of the critical line, once the Hagedorn term is subtracted

Julia's primon gas: one species of particle for each prime `p`, a particle of the species `p` with energy `log p`. At inverse
temperature `s` the bosonic gas of the primes below `N` has partition function `Z_N(s) = ∏_{p<N} (1 − p^{−s})^{−1}`, which
tends to `ζ(s)` for `Re s > 1` (Euler; Mathlib's `riemannZeta_eulerProduct`). At `s = 1` the gas has its Hagedorn point, and
for `Re s < 1` the products diverge: the number of species grows too fast. The divergence is one term, the integral of the
density of species `∫ t^{−s} dt / log t`.

* `deep_limit`: subtracting it, `∏_{p<N}(1 − p^{−s}) · e^{E_N(s)}` converges locally uniformly on `Re s > ½` to a function
  that never vanishes (`RH.PrimonGas.deepRHZeta`, from the tree's RH).
* **`boson_gas`**: the bosonic gas, renormalised by its Hagedorn term, `Z_N(s) e^{−E_N(s)}`, has a nonzero limit at every
  `s` with `Re s > ½`.
* **`fermion_gas`**: the fermionic gas `∏_{p<N}(1 + p^{−s})`, renormalised the same way, tends to the bosonic limit over
  `ζ(2s)`: the relation `Z_F(s) = Z_B(s)/Z_B(2s)` survives the renormalisation, because the pairs `p^{−2s}` need none for
  `Re s > ½`.

**What it teaches.** Right of the line `Re s = ½` the primon gas has a thermodynamic limit once one counterterm, the density
of species, is removed. The line is where this must stop (a reading, not proved here): the record's door
(`riemannHypothesis_of_deepRHZeta`) turns a nonvanishing limit on an open set into a zero-free `ζ` there, and `ζ` has zeros
on the line (Hardy, `RH.Hardy.hardy_zeta`). The critical line is the phase boundary of the renormalised primon gas.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology

namespace RH.PrimonGas

/-- **The renormalised Euler products converge right of the line, to a function with no zero.** -/
theorem deep_limit : ∃ G : ℂ → ℂ, (∀ s, G s ≠ 0) ∧
    TendstoLocallyUniformlyOn (fun N s => (∏ p ∈ N.primesBelow, (1 - ((p : ℕ) : ℂ) ^ (-s))) * Complex.exp (RH.DeepRH.EN N s))
      G atTop {s : ℂ | 1 / 2 < s.re} := by
  obtain ⟨D, hD⟩ := primeSum_sub_EN_tendsto
  exact ⟨_, fun s => Complex.exp_ne_zero _, RH.DeepRH.stages_tendsto_of_primeSum RH.DeepRH.EN EN_continuousOn D hD _
    RH.DeepRH.tail_tendstoLocallyUniformlyOn⟩

/-- **The bosonic primon gas has a thermodynamic limit right of the line**, renormalised by its Hagedorn term. -/
theorem boson_gas {s : ℂ} (hs : 1 / 2 < s.re) : ∃ Z : ℂ, Z ≠ 0 ∧
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))⁻¹) * Complex.exp (-RH.DeepRH.EN N s)) atTop (𝓝 Z) := by
  obtain ⟨G, hG0, hG⟩ := deep_limit
  refine ⟨(G s)⁻¹, inv_ne_zero (hG0 s), ?_⟩
  refine ((hG.tendsto_at hs).inv₀ (hG0 s)).congr fun N => ?_
  rw [mul_inv, ← Complex.exp_neg, Finset.prod_inv_distrib]

/-- Each Euler factor is nonzero right of the imaginary axis. -/
theorem one_sub_cpow_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have hlt : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  rw [h1, norm_one] at hn
  linarith

/-- **The fermionic primon gas has the bosonic limit over `ζ(2s)`**, right of the line. -/
theorem fermion_gas {s : ℂ} (hs : 1 / 2 < s.re) : ∃ Z : ℂ, Z ≠ 0 ∧
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))⁻¹) * Complex.exp (-RH.DeepRH.EN N s)) atTop (𝓝 Z) ∧
    Tendsto (fun N : ℕ => (∏ p ∈ N.primesBelow, (1 + (p : ℂ) ^ (-s))) * Complex.exp (-RH.DeepRH.EN N s)) atTop
      (𝓝 (Z / riemannZeta (2 * s))) := by
  obtain ⟨Z, hZ0, hZ⟩ := boson_gas hs
  refine ⟨Z, hZ0, hZ, ?_⟩
  have h2 : 1 < (2 * s).re := by
    have : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
    rw [this]; linarith
  have hζ : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2
  -- the pairs: `∏ (1 − p^{−2s}) → ζ(2s)⁻¹`
  have hpair : Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-(2 * s)))) atTop (𝓝 (riemannZeta (2 * s))⁻¹) := by
    refine ((riemannZeta_eulerProduct h2).inv₀ hζ).congr fun N => ?_
    simp only [Finset.prod_inv_distrib, inv_inv]
  have hmul := hZ.mul hpair
  rw [← div_eq_mul_inv] at hmul
  refine hmul.congr fun N => ?_
  rw [mul_right_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hne := one_sub_cpow_ne_zero hpr (show 0 < s.re by linarith)
  have hsq : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
    rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
  rw [hsq]
  field_simp
  ring

end RH.PrimonGas
