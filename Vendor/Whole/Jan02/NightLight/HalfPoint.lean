import Vendor.Whole.Dec30.OpenEnd.Winding

/-!
# At `σ = ½` the chain loses its mass: the one point that the winding and the edge state leave out

Tom's derivation chain, §17.3 (`docs/DERIVATION_CHAIN_CLEAN.md`): the chain with the hops `σ` and `1 − σ`, whose loop is `h(k) = σ + (1 − σ)e^{−ik}`, and "zeros as edge states at `σ = ½`".

**What the tree had**, used by name. The winding of the loop, `1` for `σ < ½` and `0` for `σ > ½` (`RH.OpenEnd.Winding.ssh_winding`), the state at the edge and where it is held (`edge`, `edge_root`, `edge_summable_iff`, `bulk_edge`). All of them leave out `σ = ½`.
Near it: `RH.ThesisDirac.BondMass`, the mass of a chain of four as the difference of its bonds.

* **`energy_momentum`**: `|h(k)|² = (1 − 2σ)² + 4σ(1 − σ)cos²(k/2)`: energy squared is mass squared and momentum squared, with the mass `|1 − 2σ|`, the difference of the two hops. **`chain_is_dirac`**: the chain's energy at `k` is a matrix whose square is that number: Dirac's equation on the chain.
* **`massless_iff`**: the chain has a wave without energy exactly for `σ = ½`, and there it is at `k = π`. **`three_ways`**: that is where the root of the loop has size one, so where the edge state stops to fall off.
* **`half_loop`**: at `σ = ½`, `h(k) = cos(k/2) e^{−ik/2}`. `golden_loop`: at a fifth of a round it is `(φ/2) e^{−iπ/5}`.
* **`mirror_spectrum`**: if something that can be undone turns `H` into `−H`, the energies of `H` come in pairs `±`. `chain_mirror`: the chain has this, by the sign of its second kind of place.

**What it teaches.** The chain's two phases, with an edge state and without, are separated by the one chain with no mass. The winding cannot change while there is a mass: `½` is the point where the two hops are alike.

**Triviality check.** The energy is a law of cosines; all of it is in the books on this chain (Su, Schrieffer and Heeger; Jackiw and Rebbi).

**What it is not.** A statement on the zeros of `ζ`. `σ` is a hop here, and no map takes `ζ` to this chain, as `Winding.lean` says.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.HalfPoint

open Complex RH.OpenEnd.Winding Matrix

/-- The loop of the chain with the hops `σ` and `1 − σ`. -/
def loop (σ k : ℝ) : ℂ := σ + (1 - σ) * exp (((-k : ℝ) : ℂ) * I)

theorem loop_re (σ k : ℝ) : (loop σ k).re = σ + (1 - σ) * Real.cos k := by
  have h : ((1 : ℂ) - σ) = ((1 - σ : ℝ) : ℂ) := by push_cast; rfl
  rw [loop, h, add_re, re_ofReal_mul, exp_ofReal_mul_I_re, ofReal_re, Real.cos_neg]

theorem loop_im (σ k : ℝ) : (loop σ k).im = -((1 - σ) * Real.sin k) := by
  have h : ((1 : ℂ) - σ) = ((1 - σ : ℝ) : ℂ) := by push_cast; rfl
  rw [loop, h, add_im, im_ofReal_mul, exp_ofReal_mul_I_im, ofReal_im, Real.sin_neg]; ring

/-- **Energy squared is mass squared and momentum squared**: the mass is the difference of the two hops. -/
theorem energy_momentum (σ k : ℝ) : normSq (loop σ k) = (1 - 2 * σ) ^ 2 + 4 * σ * (1 - σ) * Real.cos (k / 2) ^ 2 := by
  have hc : Real.cos k = 2 * Real.cos (k / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  rw [normSq_apply, loop_re, loop_im]
  linear_combination (1 - σ) ^ 2 * Real.sin_sq_add_cos_sq k + 2 * σ * (1 - σ) * hc

/-- The energy of the chain at the wave number `k`. -/
def chainH (σ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, loop σ k; (starRingEnd ℂ) (loop σ k), 0]

/-- **The chain obeys Dirac's equation**: the square of its energy is the mass squared and the momentum squared. -/
theorem chain_is_dirac (σ k : ℝ) : chainH σ k ^ 2 = (((1 - 2 * σ) ^ 2 + 4 * σ * (1 - σ) * Real.cos (k / 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : loop σ k * (starRingEnd ℂ) (loop σ k) = ((normSq (loop σ k) : ℝ) : ℂ) := mul_conj _
  have h2 : (starRingEnd ℂ) (loop σ k) * loop σ k = ((normSq (loop σ k) : ℝ) : ℂ) := by rw [mul_comm]; exact mul_conj _
  rw [← energy_momentum, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chainH, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

/-- **The chain has a wave without energy exactly for `σ = ½`.** -/
theorem massless_iff {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : (∃ k, loop σ k = 0) ↔ σ = 1 / 2 := by
  constructor
  · rintro ⟨k, hk⟩
    have h := energy_momentum σ k
    rw [hk, map_zero] at h
    have h2 : 0 ≤ 4 * σ * (1 - σ) * Real.cos (k / 2) ^ 2 := by have := sub_nonneg.2 h1; positivity
    have h3 : (1 - 2 * σ) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have := pow_eq_zero_iff two_ne_zero |>.1 h3
    linarith
  · rintro rfl
    refine ⟨Real.pi, normSq_eq_zero.1 ?_⟩
    rw [energy_momentum, Real.cos_pi_div_two]; norm_num

/-- **Three ways to say it**: no mass, equal hops, and a root of size one, where the edge state stops to fall off. -/
theorem three_ways {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) : ((∃ k, loop σ k = 0) ↔ σ = 1 / 2) ∧ (‖sshRoot σ‖ = 1 ↔ σ = 1 / 2) ∧ ∀ n, |edge (1 / 2) n| = 1 := by
  have hpos : 0 < 1 - σ := sub_pos.2 h1
  refine ⟨massless_iff h0 h1.le, ?_, fun n => ?_⟩
  · rw [sshRoot, norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (div_nonneg h0 hpos.le), div_eq_one_iff_eq hpos.ne']
    constructor <;> intro h <;> linarith
  · rw [edge, abs_pow]; norm_num

/-- **At `σ = ½`** the loop is `cos(k/2) e^{−ik/2}`. -/
theorem half_loop (k : ℝ) : loop (1 / 2) k = (Real.cos (k / 2) : ℂ) * exp (((-(k / 2) : ℝ) : ℂ) * I) := by
  have hc : Real.cos k = 2 * Real.cos (k / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have hs : Real.sin k = 2 * Real.sin (k / 2) * Real.cos (k / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  apply Complex.ext
  · rw [loop_re, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg, hc]; ring
  · rw [loop_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg, hs]; ring

/-- At a fifth of a round it is `(φ/2) e^{−iπ/5}`. -/
theorem golden_loop : loop (1 / 2) (2 * Real.pi / 5) = ((Real.goldenRatio / 2 : ℝ) : ℂ) * exp (((-(Real.pi / 5) : ℝ) : ℂ) * I) := by
  have e : 2 * Real.pi / 5 / 2 = Real.pi / 5 := by ring
  rw [half_loop, e, Real.cos_pi_div_five, Real.goldenRatio]
  congr 2; ring

/-- **What is turned into its negative has its energies in pairs**: if `Γ` can be undone and `ΓH = −HΓ`, the spectrum of `H` is the same with the sign changed. -/
theorem mirror_spectrum {A : Type*} [Ring A] [Algebra ℂ A] {H : A} (Γ : Aˣ) (h : (Γ : A) * H = -(H * Γ)) : spectrum ℂ H = -spectrum ℂ H := by
  have e : (Γ : A) * H * (Γ⁻¹ : Aˣ) = -H := by rw [h, neg_mul, mul_assoc, Units.mul_inv, mul_one]
  conv_lhs => rw [← spectrum.units_conjugate (u := Γ), e]
  exact (spectrum.neg_eq H).symm

/-- The sign of the second kind of place. -/
def sign : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- **The chain's energies come in pairs**, for all hops and all wave numbers. -/
theorem chain_mirror (σ k : ℝ) : spectrum ℂ (chainH σ k) = -spectrum ℂ (chainH σ k) := by
  refine mirror_spectrum sign ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sign, chainH]

end RH.NightLight.HalfPoint

#print axioms RH.NightLight.HalfPoint.energy_momentum
#print axioms RH.NightLight.HalfPoint.chain_is_dirac
#print axioms RH.NightLight.HalfPoint.massless_iff
#print axioms RH.NightLight.HalfPoint.three_ways
#print axioms RH.NightLight.HalfPoint.half_loop
#print axioms RH.NightLight.HalfPoint.golden_loop
#print axioms RH.NightLight.HalfPoint.mirror_spectrum
#print axioms RH.NightLight.HalfPoint.chain_mirror
