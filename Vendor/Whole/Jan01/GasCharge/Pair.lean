import Vendor.Whole.Dec31.PrimonGas.Charged
import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas

/-!
# The charged pair over all the primes

Two charged gases are in the tree and no theorem joined them. `RH.FabricEntropy.gas` (14 December, the gas of
`RH.ChemicalPotential`) is at one prime: two kinds of quanta with opposite charges. `RH.PrimonGas.charged_gas` (31 December)
is over all the primes, with one kind, whose charge is `χ(p)`. Here the first is taken over all the primes.

* `pair_factor`: at one prime the pair with the charges `χ(p)`, `ψ(p)` sums to the product of the two Euler factors.
* **`pair_gas`**: over all the primes the pairs tend to `L(s, χ) L(s, ψ)` at every `Re s > ½`, with nothing taken off.
* **`character_pair_shifted`**: in Hartnoll and Yang's units, where the two quanta are `√p χ(p)` and `√p χ̄(p)`, the gas over all the primes
  tends to `L(s − ½, χ) L(s − ½, χ̄)` at every `Re s > 1`.
* **`potential_imaginary`**: at a prime that does not divide the level, `√p (χ(p) + χ̄(p)) = 2√p cosh(iθ)`: the charge is an
  imaginary chemical potential, the form that Ramanujan's bound takes in `RH.ChemicalPotential.ramanujan_iff_imaginary`.

**Triviality.** `pair_gas` is two uses of `charged_gas` and the geometric series. New is that one gas is the other, prime by prime.

For a cusp form, whose charges at the primes are not the values of a Dirichlet character, the same is `Wave.lean`: Hartnoll and
Yang's waves of the billiard, with the Satake charges `e^{±iθ_p}` (`wave_gas`, `every_wave_gas`).
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology
open RH.FabricEntropy (gas gas_hasSum hecke_factor_split)

namespace RH.GasCharge

variable {N : ℕ}

/-- Right of the imaginary axis each charged quantum has weight below `1`. -/
theorem norm_char_lt (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖χ (p : ZMod N) * (p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have h1 := χ.norm_le_one (p : ZMod N)
  have h2 : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have h3 : 0 ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg p.cast_nonneg _
  calc ‖χ (p : ZMod N)‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right h1 h3
    _ < 1 := by rwa [one_mul]

/-- **One prime**: the pair with the charges `χ(p)`, `ψ(p)` is the product of the two Euler factors. -/
theorem pair_factor (χ ψ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ∑' n : ℕ × ℕ, gas (χ (p : ZMod N)) (ψ (p : ZMod N)) ((p : ℂ) ^ (-s)) n =
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-s))⁻¹ * (1 - ψ (p : ZMod N) * (p : ℂ) ^ (-s))⁻¹ := by
  rw [(gas_hasSum (norm_char_lt χ hp hs) (norm_char_lt ψ hp hs)).tsum_eq, hecke_factor_split, one_div, mul_inv]

/-- **The charged pair over all the primes** tends to `L(s, χ) L(s, ψ)` at every `Re s > ½`. -/
theorem pair_gas [NeZero N] (χ ψ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hψ : ψ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      ∑' n : ℕ × ℕ, gas (χ (p : ZMod N)) (ψ (p : ZMod N)) ((p : ℂ) ^ (-s)) n) atTop
      (𝓝 (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction ψ s)) := by
  refine ((RH.PrimonGas.charged_gas N χ hχ hs).mul (RH.PrimonGas.charged_gas N ψ hψ hs)).congr fun x => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => (pair_factor χ ψ (Nat.prime_of_mem_primesBelow hp) (by linarith)).symm

/-- The `½` of Hartnoll and Yang's units is the potential `½ log p` of each quantum, taken into the energy. -/
theorem gas_shift (a b s : ℂ) {p : ℕ} (hp : p.Prime) :
    gas ((p : ℂ) ^ (1 / 2 : ℂ) * a) ((p : ℂ) ^ (1 / 2 : ℂ) * b) ((p : ℂ) ^ (-s)) = gas a b ((p : ℂ) ^ (-(s - 1 / 2))) := by
  have e : (p : ℂ) ^ (-(s - 1 / 2)) = (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (-s) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hp.ne_zero)]
    congr 1
    ring
  funext n
  simp only [gas, e, mul_pow, pow_add]
  ring

/-- **In Hartnoll and Yang's units**: with the quanta `√p χ(p)` and `√p χ̄(p)` the gas over all the primes tends to
`L(s − ½, χ) L(s − ½, χ̄)` at every `Re s > 1`. -/
theorem character_pair_shifted [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      ∑' n : ℕ × ℕ, gas ((p : ℂ) ^ (1 / 2 : ℂ) * χ (p : ZMod N)) ((p : ℂ) ^ (1 / 2 : ℂ) * χ⁻¹ (p : ZMod N)) ((p : ℂ) ^ (-s)) n)
      atTop (𝓝 (DirichletCharacter.LFunction χ (s - 1 / 2) * DirichletCharacter.LFunction χ⁻¹ (s - 1 / 2))) := by
  have hre : 1 / 2 < (s - 1 / 2).re := by
    have : (s - 1 / 2).re = s.re - 1 / 2 := by norm_num
    rw [this]; linarith
  refine (pair_gas χ χ⁻¹ hχ (inv_ne_one.2 hχ) hre).congr fun x => ?_
  exact Finset.prod_congr rfl fun p hp => by rw [gas_shift _ _ _ (Nat.prime_of_mem_primesBelow hp)]

/-- **The charge of a prime is an imaginary potential**: `√p (χ(p) + χ̄(p)) = 2√p cosh(iθ)` for a real `θ`, with
`χ(p) = e^{iθ}`, at every prime that does not divide the level. -/
theorem potential_imaginary [NeZero N] (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : IsUnit (p : ZMod N)) :
    ∃ θ : ℝ, χ (p : ZMod N) = Complex.exp (θ * I) ∧ χ⁻¹ (p : ZMod N) = Complex.exp (-(θ * I)) ∧
      (√p : ℂ) * (χ (p : ZMod N) + χ⁻¹ (p : ZMod N)) = 2 * √p * Complex.cosh (θ * I) := by
  obtain ⟨u, hu⟩ := hp
  have hn : ‖χ (p : ZMod N)‖ = 1 := by rw [← hu]; exact χ.unit_norm_eq_one u
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Complex.exp (θ * I) = χ (p : ZMod N) := (Complex.norm_eq_one_iff _).1 hn
  have hi : χ⁻¹ (p : ZMod N) = Complex.exp (-(θ * I)) := by
    rw [MulChar.inv_apply_eq_inv', ← hθ, Complex.exp_neg]
  refine ⟨θ, hθ.symm, hi, ?_⟩
  rw [hi, ← hθ, Complex.cosh]
  ring

end RH.GasCharge
