import Vendor.Whole.Dec31.PrimonGas.Gas
import Vendor.Whole.Dec31.WeilGap.ZeroSide
import Vendor.Whole.Nov01.Doors.Door2.Door2
import Vendor.Nov08.Lvl3TowerLimitClosed

/-!
# UVIR: the Weil gap and the primon gas are one cutoff seen from two sides

Tom, 2026-12-31: "how is that related to chemical potentials or the i, j and the divergence UV/IR", "so link it".

The primon gas's states up to energy `log x` are the prime powers `n ≤ x`, and its mean energy with that cutoff, at inverse
temperature `s`, is `U_x(s) = Σ_{n ≤ x} Λ(n) n^{−s}` (`energy`): each state `n = p^k` carries the energy `log n` counted by `Λ`.

* **`primeSym_eq_re_energy`**: the prime kernel of the Weil form is that energy on the critical line,
  `P_x(τ) = Σ_{n ≤ x} Λ(n) n^{−½} cos(τ log n) = Re U_x(½ + iτ)`.
* **`weilForm_eq_energy`**: so the Weil form at level `x` is the pole's square plus the archimedean energy minus twice the gas's
  cutoff mean energy on the line, averaged against the window's spectrum `ĝ(τ)²`
  (`RH.Door2.weilForm_fourier` read through `primeSym_eq_re_energy`).
* **`box_sets_cutoff`**: a window of the box `[−L, L]`, `L = log x / 2`, sees the gas's energy only up to `log x = 2L`: the averaged
  energy is the same for every cutoff `y ≥ x` (`primeComb_eq_of_le`, the window's support). The infrared size of the box is
  the ultraviolet cutoff of the gas.
* **`renormalised_energy_limit`**: right of the line the same gas has an ultraviolet limit: the derivative in `s` of its
  renormalised free energy (`Σ_{p<N} p^{−s} − E_N(s)`, `primeSum_sub_EN_tendsto`) converges locally uniformly on `Re s > ½`
  (Weierstrass: locally uniform limits of holomorphic functions have locally uniformly convergent derivatives).

**What it teaches.** One family of functions, the cutoff energies of the primon gas, is read at both ends. Right of the line its
ultraviolet limit exists once the Hagedorn counterterm is removed (`PrimonGas`). On the line it does not converge, and what is
controlled instead is its average against a window's spectrum: that average is the Weil form, whose box size is the cutoff, and
which with RH is positive in every box and massless in infinite volume (`WeilGap`). The infrared limit of the box and the
ultraviolet limit of the gas are the same limit `x → ∞`. As statements these are identities and a derivative; the content is in
the two ends they join.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology MeasureTheory RH.Thesis
open scoped ArithmeticFunction

namespace RH.PrimonGas

/-- The primon gas's mean energy with the energy cutoff `log x`: `U_x(s) = Σ_{n ≤ x} Λ(n) n^{−s}`. -/
def energy (x : ℝ) (s : ℂ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * (n : ℂ) ^ (-s)

/-- **The Weil form's prime kernel is the gas's cutoff energy on the critical line**: `P_x(τ) = Re U_x(½ + iτ)`. -/
theorem primeSym_eq_re_energy (x τ : ℝ) : RH.Door2.primeSym x τ = (energy x (1 / 2 + (τ : ℂ) * I)).re := by
  unfold RH.Door2.primeSym energy
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hcpow : (n : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)) =
      ((Real.sqrt n)⁻¹ : ℝ) * (Real.cos (τ * Real.log n) - Real.sin (τ * Real.log n) * I) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'), ← Complex.ofReal_natCast, ← Complex.ofReal_log hn0.le]
    have e : ((Real.log n : ℝ) : ℂ) * -(1 / 2 + (τ : ℂ) * I) = ((-(Real.log n / 2) : ℝ) : ℂ) + ((-(τ * Real.log n)) : ℝ) * I := by
      push_cast; ring
    rw [e, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    have hs : Real.exp (-(Real.log n / 2)) = (Real.sqrt n)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le, Real.rpow_def_of_pos hn0]
      congr 1; ring
    rw [hs]; push_cast; ring
  rw [hcpow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  rw [div_eq_mul_inv]
  ring

/-- **The Weil form is the window-averaged cutoff energy of the primon gas on the line**: for a window `g` of level `x`
with zero pole moment, `W_x(g) = (1/π) ∫₀^∞ ĝ(τ)² (k(τ) − 2 Re U_x(½ + iτ)) dτ`. -/
theorem weilForm_eq_energy {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0) :
    weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
      cosTransform g τ ^ 2 * (archKernel τ - 2 * (energy x (1 / 2 + (τ : ℂ) * I)).re) := by
  rw [RH.Door2.weilForm_fourier hg hpole]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only [RH.Door2.weilKernel, primeSym_eq_re_energy]

/-- **The box sets the cutoff**: for a window of level `x` the window-averaged energy of the gas is the same at every cutoff
`y ≥ x`: the window of the box `[−log x/2, log x/2]` does not see the states above energy `log x`. -/
theorem box_sets_cutoff {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (energy y (1 / 2 + (τ : ℂ) * I)).re =
      (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (energy x (1 / 2 + (τ : ℂ) * I)).re := by
  have hy : IsWindow y g := ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hxy; linarith)⟩
  have h := RiemannHypothesis.TowerLimitClosed.primeComb_eq_of_le hx hxy (RH.WeilGap.layoutWindow hg)
  have hfy := RH.Door2.primeComb_fourier (x := y) hg
  have hfx := RH.Door2.primeComb_fourier (x := x) hg
  simp only [primeSym_eq_re_energy] at hfy hfx
  rw [← hfy, ← hfx]
  exact h

/-- **The renormalised energy of the gas has an ultraviolet limit right of the line**: the `s`-derivatives of the
renormalised free energies `Σ_{p<N} p^{−s} − E_N(s)` converge locally uniformly on `Re s > ½`. -/
theorem renormalised_energy_limit : ∃ U : ℂ → ℂ,
    TendstoLocallyUniformlyOn (fun N s => deriv (fun z => RH.DeepRH.primeSum N z - RH.DeepRH.EN N z) s) U atTop
      {s : ℂ | 1 / 2 < s.re} := by
  obtain ⟨D, hD⟩ := primeSum_sub_EN_tendsto
  refine ⟨deriv D, hD.deriv (Eventually.of_forall fun N => ?_) RH.DRHDoors.isOpen_re_gt_half⟩
  refine DifferentiableOn.sub ?_ (ZetaPoleDoor.corr_differentiable N).differentiableOn
  unfold RH.DeepRH.primeSum
  refine DifferentiableOn.fun_sum fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesBelow hp).ne_zero
  exact (differentiable_neg.const_cpow (Or.inl hp0)).differentiableOn

end RH.PrimonGas
