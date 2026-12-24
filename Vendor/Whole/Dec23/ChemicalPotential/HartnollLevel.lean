import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas
import Vendor.Whole.Dec22.HartnollAdelic.HYLevel

/-!
# The chemical potential in Hartnoll–Yang's model at every level

The local factor of an `α`-state in Hartnoll–Yang's model (arXiv:2612.30019; `RH.BilliardBound.hyFactor`) at the eigenvalue
`λ = 2√q cosh m` is the partition function of the charged pair of energy `(s − ½) log q` at the potential `m`.

* `hyFactor_potential`: for a real `m` below the energy it is `exp (grand 1 ((s − ½) log q) m)`.
* `hyFactor_charge`: for a state under Ramanujan's bound, `λ = 2√q cos θ`, it is the sum over the charge `Q` of
  `e^{iθQ} r^{|Q|}/(1 − r²)`, `r = q^{½ − s}`: the angle of the state is an imaginary potential for the charge.
* `hyL_photon_pressure`: the photon's `L`-function over a finite set of primes is `exp` of the pressure of its pairs, each at the
  potential `½ log p`.
* `level_pressure`: at every level the free energy density of the `ℓ = 0` sector tends to that pressure, the photon's share tends
  to one, and the mean charge of each of its pairs is positive.

Why it is here: it names the potential and the charge in the thermodynamic limit of `RH.BilliardBound.hy_level_photon`: the state with a
real potential wins over every state with an imaginary one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChemicalPotential

open RH.BilliardBound RH.BoostRotation Filter Topology

/-- **The local factor at `λ = 2√q cosh m` is the charged pair at the potential `m`.** -/
theorem hyFactor_potential {q : ℕ} (hq : 0 < q) {m s : ℝ} (h : |m| < (s - 1 / 2) * Real.log q) :
    hyFactor q (2 * √q * Real.cosh m) ((q : ℝ) ^ (-s)) = Real.exp (grand 1 ((s - 1 / 2) * Real.log q) m) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have H := pair_hasSum one_pos h
  rw [← gas_prime hq0] at H
  have h1 := (prime_summable_iff hq0 m s).2 h
  have hx : ∀ w : ℝ, |w| < (s - 1 / 2) * Real.log q → ‖√(q : ℝ) * Real.exp w * (q : ℝ) ^ (-s)‖ < 1 := fun w hw => by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0,
      ← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith [le_abs_self w]
  have H2 := RH.FabricEntropy.gas_frobenius (α := √(q : ℝ) * Real.exp m) (β := √(q : ℝ) * Real.exp (-m)) (ρ := (q : ℝ) ^ (-s))
    (lam := 2 * √q * Real.cosh m) (q := (q : ℝ)) (by rw [Real.cosh_eq]; ring)
    (by rw [show √(q : ℝ) * Real.exp m * (√q * Real.exp (-m)) = √q * √q * (Real.exp m * Real.exp (-m)) by ring,
      Real.mul_self_sqrt hq0.le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    (hx m h) (hx (-m) (by rwa [abs_neg]))
  exact H2.unique H

/-- **The angle of a state is an imaginary potential for the charge**: `Σ_Q e^{iθQ} r^{|Q|}/(1 − r²)`, `r = √q q^{−s}`, is the local factor. -/
theorem hyFactor_charge {q : ℕ} (hq : 1 < q) {s : ℝ} (hs : 1 / 2 < s) (θ : ℝ) :
    HasSum (fun Q : ℤ => (((√q * (q : ℝ) ^ (-s)) ^ Q.natAbs / (1 - (√q * (q : ℝ) ^ (-s)) ^ 2) : ℝ) : ℂ) *
        Complex.exp (θ * Complex.I) ^ Q) ((hyFactor q (2 * √q * Real.cos θ) ((q : ℝ) ^ (-s)) : ℝ) : ℂ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hr0 : 0 ≤ √q * (q : ℝ) ^ (-s) := by positivity
  have hr1 : √q * (q : ℝ) ^ (-s) < 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq0]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) (by linarith)
  have hn : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have H := charge_expansion hr0 hr1 (Complex.exp_ne_zero (θ * Complex.I)) (by rw [hn, one_mul]; exact hr1)
    (by rw [hn, inv_one, one_mul]; exact hr1)
  have hc : Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [← Complex.exp_neg, ← neg_mul, ← Complex.two_cos]; push_cast; ring
  have hv : ((hyFactor q (2 * √q * Real.cos θ) ((q : ℝ) ^ (-s)) : ℝ) : ℂ) =
      1 / (1 - (Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹) * ((√q * (q : ℝ) ^ (-s) : ℝ) : ℂ) +
        ((√q * (q : ℝ) ^ (-s) : ℝ) : ℂ) ^ 2) := by
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      ← Complex.ofReal_div]
    congr 1
    unfold hyFactor
    rw [mul_pow, Real.sq_sqrt hq0.le]
    congr 1
    ring
  rw [hv]
  exact H

/-- The photon's potential `½ log p` is below the energy `(s − ½) log p` for `s > 1`. -/
theorem photon_below {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) : |rapidity (p : ℝ)| < (s - 1 / 2) * Real.log p := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [abs_of_pos (by unfold rapidity; linarith)]
  unfold rapidity
  nlinarith

/-- **The photon's `L`-function is the pressure of its charged pairs**, each at the potential `½ log p`. -/
theorem hyL_photon_pressure {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {s : ℝ} (hs : 1 < s) :
    hyL S (fun p => (p : ℝ) + 1) s = Real.exp (∑ p ∈ S, grand 1 ((s - 1 / 2) * Real.log p) (rapidity p)) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hS p hp).pos
  rw [← hyFactor_potential (hS p hp).pos (photon_below (hS p hp) hs)]
  congr 1
  exact vacuum_eq hp0

/-- **At every level the photon's real potential wins**: for `α`-states with the photon `a₀` and every other state under Ramanujan's
bound, at every `s > 1` the free energy density tends to `Σ_p grand 1 ((s − ½) log p) (½ log p)` and the photon's share to `1`; the mean
charge of each of the photon's pairs is positive. -/
theorem level_pressure {A : Type*} [Fintype A] [DecidableEq A] {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hne : S.Nonempty) (lam : A → ℕ → ℝ) (a0 : A) (hph : ∀ p ∈ S, lam a0 p = p + 1)
    (hcusp : ∀ a ≠ a0, ∀ p ∈ S, |lam a p| ≤ 2 * Real.sqrt p) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun M : ℕ => Real.log (∑ a, hyL S (lam a) s ^ M) / M) atTop
        (𝓝 (∑ p ∈ S, grand 1 ((s - 1 / 2) * Real.log p) (rapidity p))) ∧
      Tendsto (fun M : ℕ => (∑ a, hyL S (lam a) s ^ M) / hyL S (fun p => (p : ℝ) + 1) s ^ M) atTop (𝓝 1) ∧
      ∀ p ∈ S, 0 < meanCharge 1 ((s - 1 / 2) * Real.log p) (rapidity p) := by
  obtain ⟨h1, h2⟩ := hy_level_photon hS hne lam a0 hph hcusp hs
  rw [hyL_photon_pressure hS hs, Real.log_exp] at h1
  refine ⟨h1, h2, fun p hp => ?_⟩
  have hb := photon_below (hS p hp) hs
  have hr : 0 < rapidity (p : ℝ) := by
    have : 0 < Real.log p := Real.log_pos (by exact_mod_cast (hS p hp).one_lt)
    unfold rapidity; linarith
  rw [abs_of_pos hr] at hb
  unfold meanCharge OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.tail
  simp only [div_one]
  refine sub_pos.2 (one_div_lt_one_div_of_lt (sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))) ?_)
  exact sub_lt_sub_right (Real.exp_lt_exp.2 (by linarith)) 1

end RH.ChemicalPotential
