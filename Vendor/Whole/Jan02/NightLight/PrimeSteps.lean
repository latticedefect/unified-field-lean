import Vendor.Whole.Jan02.NightLight.BosonWalks
import Vendor.Whole.Dec31.ThesisCh10.Action

/-!
# The walkers' mean number of steps, summed over the prime walks

Tom's chapters 6 and 10: walkers go on the network at 167 and each step has the cost `log β`; the equation of chapter 6 is a bare value plus their mean number of steps.

**What the tree had**, used by name. The walkers' sum `RH.DressedLight.gas β = 1/det(1 − B/β)` and their mean number of steps `RH.DressedLight.steps β = ∑ λ/(β − λ)`; chapter 10's action, whose slope is zero exactly when `z = 137 + steps z` (`saddle_iff` in `Dec31/ThesisCh10/Action.lean`); the full equation with the digits `δ`, and its expansion in the closed walks `tr Bⁿ/βⁿ`
(`RH.AlphaDigits.alphaFull`, `alphaFull_expand`). The prime walks and their product: `RH.NightLight.PrimeWalkCount`.

This is an identity about those terms and nothing more: the same term, summed over the prime walks in place of all closed walks.

* **`walks_over_primes`**: for every network of whole numbers and `0 ≤ x < 1` where the sum of `tr Bⁿ xⁿ` converges, it is `∑_d d π_d x^d/(1 − x^d)`, with `π_d` the number of prime walks of length `d`.
* **`steps_over_primes`**: for `β > 3`, `steps β = ∑_d d π_d/(β^d − 1)`. **`gas_over_primes`**: and `gas β = ∏_d (1 − β^{−d})^{−π_d}`.
* **`action_over_primes`**: for `z > 3` the slope of chapter 10's action is zero exactly when `z = 137 + ∑_d d π_d/(z^d − 1)`. **`full_over_primes`**: for `β > 3` the full equation's right side is `137 + δ + ∑_d d π_d/(β^d − 1)`.

**The range.** All of it needs `β > 3`, the number of ways out of a place. The roots of both equations are there: `saddle_exists_unique` of the same file and `RH.AlphaDigits.alpha_fixed_point` give the windows, and the first is used in **`one_root`**.

**What it teaches.** Each prime walk of length `d` is a place for quanta, with the energy `d log β`. Bose's law puts `1/(β^d − 1)` of them there, and each has made `d` steps. So the mean number of steps is counted by the prime walks, each once, and how often a walk is repeated is Bose's law.

**Triviality check.** A closed walk of `n` steps is a prime one of `d ∣ n` steps gone round `n/d` times, from one of `d` starts; the rest is a geometric series.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.PrimeSteps

open Finset Matrix RH.NightLight.PrimeWalks RH.NightLight.PrimeWalkCount RH.ThesisCh5.FlipOrbits
open RH.Thesis.Framework.Brandt (B167)
open RH.GapSurvival RH.DressedLight

/-- A number given to each `d`, summed over the divisors of each length, is a sum of geometric series. -/
theorem sum_over_divisors {a : ℕ → ℝ} (ha : ∀ d, 0 ≤ a d) {x s : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (h : HasSum (fun n : ℕ+ => (∑ d ∈ (n : ℕ).divisors, a d) * x ^ (n : ℕ)) s) :
    HasSum (fun d : ℕ+ => a d * (x ^ (d : ℕ) / (1 - x ^ (d : ℕ)))) s := by
  let F : ℕ+ × ℕ+ → ℝ := fun c => a c.1 * x ^ ((c.1 : ℕ) * (c.2 : ℕ))
  have fib : ∀ n : ℕ+, HasSum (fun y : Nat.divisorsAntidiagonal n => F (sigmaAntidiagonalEquivProd ⟨n, y⟩)) ((∑ d ∈ (n : ℕ).divisors, a d) * x ^ (n : ℕ)) := fun n => by
    have e : ∑ y : Nat.divisorsAntidiagonal n, F (sigmaAntidiagonalEquivProd ⟨n, y⟩) = (∑ d ∈ (n : ℕ).divisors, a d) * x ^ (n : ℕ) := by
      have e1 : ∀ y : Nat.divisorsAntidiagonal n, F (sigmaAntidiagonalEquivProd ⟨n, y⟩) = (fun y : ℕ × ℕ => a y.1 * x ^ (n : ℕ)) y.1 := by
        rintro ⟨⟨b, c⟩, hy⟩
        have hbc : b * c = n := (Nat.mem_divisorsAntidiagonal.1 hy).1
        show a b * x ^ (b * c) = _
        rw [hbc]
      rw [sum_congr rfl fun y _ => e1 y, sum_coe_sort (Nat.divisorsAntidiagonal n) fun y : ℕ × ℕ => a y.1 * x ^ (n : ℕ), Nat.sum_divisorsAntidiagonal (fun b _ => a b * x ^ (n : ℕ)), ← sum_mul]
    rw [← e]; exact hasSum_fintype _
  have hsum : Summable fun c => F (sigmaAntidiagonalEquivProd c) := by
    refine (summable_sigma_of_nonneg fun c => mul_nonneg (ha _) (pow_nonneg h0 _)).2 ⟨fun n => (fib n).summable, ?_⟩
    exact h.summable.congr fun n => ((fib n).tsum_eq).symm
  have hF : HasSum F s := (sigmaAntidiagonalEquivProd.hasSum_iff (f := F)).1 (HasSum.sigma_of_hasSum h fib hsum)
  refine hF.prod_fiberwise fun d => ?_
  have hd : x ^ (d : ℕ) < 1 := pow_lt_one₀ h0 h1 d.pos.ne'
  have g := (hasSum_geometric_of_lt_one (pow_nonneg h0 (d : ℕ)) hd).mul_left (a d * x ^ (d : ℕ))
  rw [show a d * x ^ (d : ℕ) * (1 - x ^ (d : ℕ))⁻¹ = a d * (x ^ (d : ℕ) / (1 - x ^ (d : ℕ))) by rw [div_eq_mul_inv, mul_assoc]] at g
  refine ((Equiv.pnatEquivNat.hasSum_iff (f := fun n : ℕ => a d * x ^ (d : ℕ) * (x ^ (d : ℕ)) ^ n)).2 g).congr_fun fun m => ?_
  show a d * x ^ ((d : ℕ) * (m : ℕ)) = a d * x ^ (d : ℕ) * (x ^ (d : ℕ)) ^ m.natPred
  rw [mul_assoc, ← pow_succ', PNat.natPred_add_one, ← pow_mul]

variable {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ}

/-- **The closed walks summed over the prime walks.** -/
theorem walks_over_primes (hB : ∀ i j, 0 ≤ B i j) {x s : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (h : HasSum (fun n : ℕ+ => ((walks B n : ℤ) : ℝ) * x ^ (n : ℕ)) s) :
    HasSum (fun d : ℕ+ => ((d : ℕ) : ℝ) * ((primes (ways B) d).ncard : ℝ) * (x ^ (d : ℕ) / (1 - x ^ (d : ℕ)))) s := by
  refine sum_over_divisors (a := fun d => (d : ℝ) * ((primes (ways B) d).ncard : ℝ)) (fun d => by positivity) h0 h1 (h.congr_fun fun n => ?_)
  congr 1
  rw [← walks_are_orbit_sums B n n.pos]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  rw [weight_counts hB d (Nat.pos_of_mem_divisors hd)]
  push_cast; rfl

/-- A product of complex numbers that are real is a real product. -/
theorem real_prod {ι : Type*} {f : ι → ℝ} {a : ℝ} (h : HasProd (fun i => ((f i : ℝ) : ℂ)) (a : ℂ)) : HasProd f a := by
  refine Complex.isometry_ofReal.isEmbedding.isInducing.tendsto_nhds_iff.2 (Filter.Tendsto.congr (fun s => ?_) h)
  rw [Function.comp_apply, Complex.ofReal_prod]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- The product over the prime walks, in real numbers. -/
theorem real_product (hB : ∀ i j, 0 ≤ B i j) {z : ℝ} (hz : |z| * ‖cx B‖ < 1) :
    HasProd (fun d : ℕ+ => (1 - z ^ (d : ℕ)) ^ (primes (ways B) d).ncard) (1 - z • B.map (Int.cast : ℤ → ℝ)).det := by
  refine real_prod ?_
  rw [← RH.NightLight.BosonWalks.cx_det]
  refine (prime_product hB (z := (z : ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])).congr_fun fun d => ?_
  push_cast; rfl

/-! ## The network at 167 -/

theorem nonneg167 : ∀ i j : Fin 15, 0 ≤ B167 i j := by
  letI : ∀ i j : Fin 15, Decidable (0 ≤ B167 i j) := fun _ _ => Int.decLe _ _
  decide

/-- The closed walks are the power sums of the fifteen values (`RH.AlphaDigits.sum_pow_spec167`). -/
theorem walks_spec (n : ℕ) : ((walks B167 n : ℤ) : ℝ) = ∑ i, spec167 i ^ n := (RH.AlphaDigits.sum_pow_spec167 n).symm

/-- The mean number of steps as a sum over all closed walks. -/
theorem steps_over_walks {β : ℝ} (hβ : 3 < β) : HasSum (fun n : ℕ+ => ((walks B167 n : ℤ) : ℝ) * (1 / β) ^ (n : ℕ)) (steps β) := by
  have hb : 0 < β := by linarith
  have h : ∀ i, HasSum (fun n : ℕ+ => spec167 i ^ (n : ℕ) * (1 / β) ^ (n : ℕ)) (spec167 i / (β - spec167 i)) := fun i => by
    have a := abs_spec167_le i
    have hr : ‖spec167 i / β‖ < 1 := by rw [Real.norm_eq_abs, abs_div, abs_of_pos hb, div_lt_one hb]; linarith
    have hne : β - spec167 i ≠ 0 := by have := spec167_le i; intro h; linarith
    have g := (hasSum_geometric_of_norm_lt_one hr).mul_left (spec167 i / β)
    have hne2 : 1 - spec167 i / β ≠ 0 := by rw [sub_ne_zero]; intro h; rw [eq_div_iff hb.ne'] at h; exact hne (by linarith)
    rw [show spec167 i / β * (1 - spec167 i / β)⁻¹ = spec167 i / (β - spec167 i) by field_simp] at g
    refine ((Equiv.pnatEquivNat.hasSum_iff (f := fun n : ℕ => spec167 i / β * (spec167 i / β) ^ n)).2 g).congr_fun fun m => ?_
    show _ = spec167 i / β * (spec167 i / β) ^ m.natPred
    rw [← pow_succ', PNat.natPred_add_one, ← mul_pow, mul_one_div]
  refine (hasSum_sum fun i _ => h i).congr_fun fun n => ?_
  rw [walks_spec, sum_mul]

/-- **The mean number of steps is Bose's law on the prime walks.** -/
theorem steps_over_primes {β : ℝ} (hβ : 3 < β) : HasSum (fun d : ℕ+ => ((d : ℕ) : ℝ) * ((primes (ways B167) d).ncard : ℝ) / (β ^ (d : ℕ) - 1)) (steps β) := by
  have hb : 0 < β := by linarith
  refine (walks_over_primes nonneg167 (by positivity) (by rw [div_lt_one hb]; linarith) (steps_over_walks hβ)).congr_fun fun d => ?_
  have h1 : 1 < β ^ (d : ℕ) := one_lt_pow₀ (by linarith) d.pos.ne'
  have h2 : β ^ (d : ℕ) - 1 ≠ 0 := by linarith
  have h3 : β ^ (d : ℕ) ≠ 0 := by positivity
  have h4 : 1 - 1 / β ^ (d : ℕ) ≠ 0 := by rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq h3]; intro h; linarith
  rw [_root_.one_div_pow]
  field_simp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- **The walkers' sum is the product over the prime walks.** -/
theorem gas_over_primes {β : ℝ} (hβ : 3 < β) : HasProd (fun d : ℕ+ => ((1 - (1 / β) ^ (d : ℕ)) ^ (primes (ways B167) d).ncard)⁻¹) (gas β) := by
  have hb : 0 < β := by linarith
  have h3 : ‖cx B167‖ ≤ ((3 : ℕ) : ℝ) := norm_le_rows B167 (by decide +kernel)
  push_cast at h3
  have h := real_product nonneg167 (z := 1 / β) (by
    rw [abs_of_pos (by positivity), one_div, inv_mul_lt_iff₀ hb]; linarith)
  exact h.inv₀ fun h0 => (gas_pos hβ).ne' (by rw [gas]; exact inv_eq_zero.2 h0)

/-- **Chapter 10's action is at rest exactly where `z` is 137 and the steps over the prime walks.** -/
theorem action_over_primes {z : ℝ} (hz : 3 < z) :
    RH.ThesisCh10.Action.gammaD z = 0 ↔ z = 137 + ∑' d : ℕ+, ((d : ℕ) : ℝ) * ((primes (ways B167) d).ncard : ℝ) / (z ^ (d : ℕ) - 1) := by
  rw [(steps_over_primes hz).tsum_eq]; exact RH.ThesisCh10.Action.saddle_iff hz

/-- **The full equation's right side over the prime walks.** -/
theorem full_over_primes {β : ℝ} (hβ : 3 < β) :
    RH.AlphaDigits.alphaFull β = 137 + (RH.AlphaDigits.delta : ℝ) + ∑' d : ℕ+, ((d : ℕ) : ℝ) * ((primes (ways B167) d).ncard : ℝ) / (β ^ (d : ℕ) - 1) := by
  rw [(steps_over_primes hβ).tsum_eq]; rfl

/-- **The equation over the prime walks has one root above 3.** -/
theorem one_root : ∃! z : ℝ, 3 < z ∧ z = 137 + ∑' d : ℕ+, ((d : ℕ) : ℝ) * ((primes (ways B167) d).ncard : ℝ) / (z ^ (d : ℕ) - 1) := by
  obtain ⟨z, ⟨h3, h0, -⟩, -⟩ := RH.ThesisCh10.Action.saddle_exists_unique
  exact ⟨z, ⟨h3, (action_over_primes h3).1 h0⟩, fun y hy => RH.ThesisCh10.Action.saddle_unique hy.1 h3 ((action_over_primes hy.1).2 hy.2) h0⟩

end RH.NightLight.PrimeSteps

#print axioms RH.NightLight.PrimeSteps.walks_over_primes
#print axioms RH.NightLight.PrimeSteps.steps_over_primes
#print axioms RH.NightLight.PrimeSteps.gas_over_primes
#print axioms RH.NightLight.PrimeSteps.action_over_primes
#print axioms RH.NightLight.PrimeSteps.full_over_primes
#print axioms RH.NightLight.PrimeSteps.one_root
