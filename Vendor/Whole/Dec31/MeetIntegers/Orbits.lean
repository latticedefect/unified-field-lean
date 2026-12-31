import Vendor.Whole.Dec31.GLnRoots.ZeroFlow

/-!
# The integers as a flow: its closed orbits are the primes, its eigenvalues are the tones of the modular surface

Tom, 2026-12-31: "yeah I need meet the intergers badly", "in GLN that repo with the landlang they have meeti the intergerss".

constantterm/gln build the integers as a geometric object: `GaussianModel/Foundations/Integers`, theorem `fieldOfIntegers` (`Statement/FieldOfIntegers.lean`, commit `9924a353b78b`). It is a curve `A(t)`, `t ∈ ℝ`, in a continuous geometry, which hardly moves at the prime `p` when `t` is shifted by `log p` (`Integers.Theta`). What they prove of its flow:
* `Curve.Zeros.prime`: every closed orbit has length `log p`, `p` a prime. `Curve.Zeros.orbit`: two of the same length are one orbit; `Curve.Zeros.meet`: two points of the same period meet.
* `ClosedOrbits.unique`: every prime from some `p₀` on is one closed orbit.
* `FieldOfIntegersLaws`: the only symmetries of the integers are the translations `t ↦ t + s`.

`fieldOfIntegers` is in their repository but is not one of the 29 statements that the comparator checked; it is a step towards them. The eigenvalues of the same flow, on the points of `y² = x³ − x`, are the zeros of `ζ`, and that is one of the 29 (`points_are_zeros_definition`; `RH.GLnRoots.PointsFlow`).

`OrbitSystem` keeps what is used of the first two items: a hypothesis wherever it is used, read from their theorem and not copied, since a copy needs their whole geometry.

* **`orbit_product`**: the product over the closed orbits `∏ (1 − e^{−s ℓ})⁻¹` is `ζ(s)` without finitely many Euler factors, for `Re s > 1`: Selberg's shape, one factor for each closed orbit, with no repetition.
* `orbit_exp`: `e^{ℓ}` is the prime. In the tree `log p` is the rapidity of the step to a `p`-neighbour (`RH.D16Rung.map_nbrIso`): one turn round the orbit is one such step.
* **`orbits_and_tones`**: one flow, read twice: its closed orbits give the product of `ζ`; and `μ` is a tone of the modular surface exactly when `2μ + 1` is one of its eigenvalues, exactly when `μ = −¼ + it/2` for an eigenvalue `t` of the tree's self-adjoint operator.

**Triviality check.** The set of primes with lengths `log p` is an `OrbitSystem`; what is theirs is that the closed orbits of a flow, defined with no mention of primes, are one. Nothing here derives the zeros from the orbits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers

open Complex

/-- **The closed orbits of the flow of the integers**: each has length `log p` for a prime `p`, and each prime from `p₀` on is the length of exactly one. -/
structure OrbitSystem where
  Orbit : Type
  len : Orbit → ℝ
  p₀ : ℕ
  prime (v : Orbit) : ∃ p : ℕ, p.Prime ∧ len v = Real.log p
  orbit (v v' : Orbit) : len v = len v' → v = v'
  exists_orbit (p : ℕ) : p.Prime → p₀ ≤ p → ∃ v, len v = Real.log p

namespace OrbitSystem

variable (O : OrbitSystem)

/-- The prime of an orbit. -/
def pr (v : O.Orbit) : Nat.Primes := ⟨(O.prime v).choose, (O.prime v).choose_spec.1⟩

theorem len_eq (v : O.Orbit) : O.len v = Real.log (O.pr v : ℕ) := (O.prime v).choose_spec.2

/-- `e^ℓ` is the prime. -/
theorem orbit_exp (v : O.Orbit) : Real.exp (O.len v) = (O.pr v : ℕ) := by
  rw [O.len_eq, Real.exp_log (by exact_mod_cast (O.pr v).2.pos)]

theorem pr_injective : Function.Injective O.pr := fun v v' h => O.orbit v v' (by rw [O.len_eq, O.len_eq, h])

/-- The primes that are not closed orbits are finitely many. -/
theorem finite_missing : (Set.range O.pr)ᶜ.Finite := by
  have h : {p : Nat.Primes | (p : ℕ) < O.p₀}.Finite := (Set.finite_lt_nat O.p₀).preimage (f := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective.injOn
  refine h.subset fun p hp => ?_
  by_contra hlt
  obtain ⟨v, hv⟩ := O.exists_orbit p p.2 (not_lt.1 hlt)
  refine hp ⟨v, Subtype.ext ?_⟩
  have h1 := O.orbit_exp v
  rw [hv, Real.exp_log (by exact_mod_cast p.2.pos)] at h1
  exact_mod_cast h1.symm

theorem factor_eq (v : O.Orbit) (s : ℂ) : (1 - exp (-(s * O.len v)))⁻¹ = (1 - ((O.pr v : ℕ) : ℂ) ^ (-s))⁻¹ := by
  have h0 : ((O.pr v : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (O.pr v).2.ne_zero
  rw [cpow_def_of_ne_zero h0, O.len_eq, ← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg _)]
  congr 3; ring

/-- **The product over the closed orbits is `ζ` without finitely many Euler factors.** -/
theorem orbit_product {s : ℂ} (hs : 1 < s.re) : HasProd (fun v : O.Orbit => (1 - exp (-(s * O.len v)))⁻¹) (riemannZeta s * ∏ p ∈ O.finite_missing.toFinset, (1 - ((p : ℕ) : ℂ) ^ (-s))) := by
  classical
  have h1 := riemannZeta_eulerProduct_hasProd hs
  set T := O.finite_missing.toFinset with hT
  have h2 : HasProd (fun p : Nat.Primes => if p ∈ T then (1 - ((p : ℕ) : ℂ) ^ (-s)) else 1) (∏ p ∈ T, (1 - ((p : ℕ) : ℂ) ^ (-s))) := by
    have : HasProd (fun p : Nat.Primes => if p ∈ T then (1 - ((p : ℕ) : ℂ) ^ (-s)) else 1) (∏ p ∈ T, if p ∈ T then (1 - ((p : ℕ) : ℂ) ^ (-s)) else 1) := hasProd_prod_of_ne_finset_one fun p hp => if_neg hp
    rwa [Finset.prod_congr rfl fun p hp => if_pos hp] at this
  have h3 := h1.mul h2
  have h4 : (fun v : O.Orbit => (1 - exp (-(s * O.len v)))⁻¹) = (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ * if p ∈ T then (1 - ((p : ℕ) : ℂ) ^ (-s)) else 1) ∘ O.pr := by
    funext v
    have hv : O.pr v ∉ T := fun h => (O.finite_missing.mem_toFinset.1 h) ⟨v, rfl⟩
    simp only [Function.comp_apply, if_neg hv, mul_one]
    exact O.factor_eq v s
  rw [h4]
  refine (O.pr_injective.hasProd_iff fun p hp => ?_).2 h3
  have hp' : p ∈ T := O.finite_missing.mem_toFinset.2 hp
  have hne : (1 : ℂ) - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := fun h => by
    have h5 : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_natCast_cpow_of_pos p.2.pos, neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    rw [← sub_eq_zero.1 h, norm_one] at h5
    exact lt_irrefl _ h5
  rw [if_pos hp', inv_mul_cancel₀ hne]

end OrbitSystem

/-- The primes themselves, with lengths `log p`. -/
def primes : OrbitSystem where
  Orbit := Nat.Primes
  len p := Real.log (p : ℕ)
  p₀ := 0
  prime p := ⟨p, p.2, rfl⟩
  orbit p q h := Subtype.ext (by exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast p.2.pos)) (Set.mem_Ioi.2 (by exact_mod_cast q.2.pos)) h)
  exists_orbit p hp _ := ⟨⟨p, hp⟩, rfl⟩

/-- **One flow, read twice**: its closed orbits give the Euler product of `ζ`, one factor each; its eigenvalues are the tones of the modular surface, and the spectrum of the tree's self-adjoint operator. -/
theorem orbits_and_tones (O : OrbitSystem) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : RH.GLnRoots.PointsFlow H) :
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : O.Orbit => (1 - exp (-(s * O.len v)))⁻¹) (riemannZeta s * ∏ p ∈ O.finite_missing.toFinset, (1 - ((p : ℕ) : ℂ) ^ (-s)))) ∧
    (∀ μ : ℂ, RH.WaveSystem.TrackG2.surface.IsEigen μ ↔ ∃ v, v ≠ 0 ∧ F.Eig (2 * μ + 1) v) ∧
    ∀ μ : ℂ, RH.WaveSystem.TrackG2.surface.IsEigen μ ↔ ∃ t : ℝ, RH.SyntheticRR.IsEigenvalue t ∧ μ = -1 / 4 + t / 2 * I :=
  ⟨fun _ hs => O.orbit_product hs, RH.GLnRoots.surface_isEigen_iff_flow F, RH.GLnRoots.surface_isEigen_iff_operator⟩

end RH.MeetIntegers

end

#print axioms RH.MeetIntegers.OrbitSystem.orbit_product
#print axioms RH.MeetIntegers.orbits_and_tones
