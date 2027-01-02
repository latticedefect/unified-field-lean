import Vendor.Whole.Jan01.PrimeSpeeds.Speeds
import Vendor.Whole.Nov08.GoldenResidue
import Vendor.Whole.Dec13.PhaseIndependence.GoldenWick

/-!
# `φ` and the primes are one system of boosts

`Speeds.lean` has the rational speeds: the boosts of the primes, each speed in one way. The derivation chain has the ladder of `φ`. Here they are two parts of one list, in the field `ℚ(√5)` of `RH.GoldenResidue`.

* **`golden_speed`**: every speed below that of light in `ℚ(√5)` is the speed of `φⁿ ∏ π^{f π}` for exactly one whole `n` and one choice of whole exponents at the primes `π` of `ℤ[φ]`. **`boosts_add`**: the exponents add when the speeds compose.
* `num_surj`, `num_inj`: the same for the positive numbers of the field.
* `phi_speeds`: the speed of `φ` is `φ⁻³`, and that of `φ²` is `1/√5`, the tree's `tanh (log φ)` (`RH.PhaseIndependence.tanh_log_goldenRatio`).

**Used by name.** `RH.GoldenResidue.classNumber_K` (every ideal of `ℤ[φ]` has one generator) and `unit_eq` (every unit is `±φᵏ`); `PrimeSystem.exists_factor`, `exponents_unique`, the lemma that gives the rational case too.

**What it teaches.** Over `ℚ` a boost is a list of primes. Over `ℚ(√5)` there is one more generator, `φ`, and it is no prime: it is the unit, the boost that divides every number. The ladder is the part of a number that no prime sees.

**Triviality check.** Unique factorisation in `ℤ[φ]` and Dirichlet's units for `ℚ(√5)`, both classical and both in the tree before. New is the join of the two as one list of boosts.

**What it is not.** Positive is meant at one of the two real places of the field, the one with `φ > 0`; the sign at the other is not asked, and the choice of a prime in its class is fixed only up to a power of `φ`, so the exponent `n` depends on that choice. The theorem does not say that a mass is in this field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeSpeeds.Golden

open NumberField RH.GoldenResidue RH.PrimeSpeeds

instance : IsPrincipalIdealRing (𝓞 K) := (NumberField.classNumber_eq_one_iff (K := K)).1 classNumber_K

/-- The real value of an element of `ℤ[φ]`. -/
def re (z : 𝓞 K) : ℝ := σp (z : K)

theorem re_neg (z : 𝓞 K) : re (-z) = -re z := by
  show σp (algebraMap (𝓞 K) K (-z)) = -σp (algebraMap (𝓞 K) K z)
  rw [map_neg, map_neg]

theorem re_ne {z : 𝓞 K} (h : z ≠ 0) : re z ≠ 0 := by
  show σp (algebraMap (𝓞 K) K z) ≠ 0
  rw [Ne, map_eq_zero, IsFractionRing.to_map_eq_zero_iff]; exact h

/-- The classes of primes of `ℤ[φ]`. -/
abbrev Pg := {a : Associates (𝓞 K) // Prime a}

/-- From every class a prime with a positive real value. -/
theorem exists_pos (a : Pg) : ∃ z : 𝓞 K, Associates.mk z = a.1 ∧ 0 < re z := by
  obtain ⟨z, hz⟩ := Associates.mk_surjective a.1
  have h0 : z ≠ 0 := by rintro rfl; exact a.2.ne_zero (by rw [← hz, Associates.mk_zero])
  rcases lt_or_gt_of_ne (re_ne h0) with h | h
  · exact ⟨-z, by rw [← hz, Associates.mk_eq_mk_iff_associated]; exact (Associated.refl z).neg_left, by rw [re_neg]; linarith⟩
  · exact ⟨z, hz, h⟩

/-- The chosen prime of a class. -/
def gp (a : Pg) : 𝓞 K := (exists_pos a).choose

theorem gp_mk (a : Pg) : Associates.mk (gp a) = a.1 := (exists_pos a).choose_spec.1
theorem gp_pos (a : Pg) : 0 < re (gp a) := (exists_pos a).choose_spec.2
theorem gp_prime (a : Pg) : Prime (gp a) := Associates.prime_mk.1 (gp_mk a ▸ a.2)

/-- The primes of `ℤ[φ]`, one from each class, with positive real value. -/
def goldPrimes : PrimeSystem (𝓞 K) Pg where
  g := gp
  prime := gp_prime
  apart a b h := Subtype.ext (by rw [← gp_mk a, ← gp_mk b, Associates.mk_eq_mk_iff_associated]; exact (gp_prime a).associated_of_dvd (gp_prime b) h)
  all π h := ⟨⟨Associates.mk π, Associates.prime_mk.2 h⟩, Associates.mk_eq_mk_iff_associated.1 (gp_mk ⟨Associates.mk π, Associates.prime_mk.2 h⟩).symm⟩

/-- `φ` in the field. -/
def phi : K := ((φu : 𝓞 K) : K)

theorem σp_phi : σp phi = Real.goldenRatio := σp_φu

theorem phi_ne : phi ≠ 0 := fun h => by have := σp_phi; rw [h, map_zero] at this; exact Real.goldenRatio_pos.ne this

/-- The positive number with the exponent `n` at `φ` and the exponents `f` at the primes of `ℤ[φ]`. -/
def num (x : ℤ × (Pg →₀ ℤ)) : K := phi ^ x.1 * goldPrimes.val K x.2

theorem val_pos (f : Pg →₀ ℤ) : 0 < σp (goldPrimes.val K f) := by
  rw [PrimeSystem.val, Finsupp.prod, map_prod]
  refine Finset.prod_pos fun p _ => ?_
  have h : 0 < σp (algebraMap (𝓞 K) K (goldPrimes.g p)) := gp_pos p
  rw [map_zpow₀]; exact zpow_pos h _

theorem num_pos (x : ℤ × (Pg →₀ ℤ)) : 0 < σp (num x) := by
  rw [num, map_mul, map_zpow₀, σp_phi]; exact mul_pos (zpow_pos Real.goldenRatio_pos _) (val_pos _)

theorem coe_zpow (k : ℤ) : algebraMap (𝓞 K) K ((φu ^ k : (𝓞 K)ˣ) : 𝓞 K) = phi ^ k := by
  have h := congrArg (fun u : Kˣ => (u : K)) (map_zpow (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)) φu k)
  exact h.trans (Units.val_zpow_eq_zpow_val _ _)

/-- **Every positive number of `ℚ(√5)` is a power of `φ` times primes of `ℤ[φ]`.** -/
theorem num_surj {x : K} (hx : 0 < σp x) : ∃ y, num y = x := by
  have h0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact hx.false
  obtain ⟨u, f, h⟩ := goldPrimes.exists_factor K x h0
  obtain ⟨k, hk | hk⟩ := unit_eq u
  · exact ⟨(k, f), by rw [h, hk, coe_zpow, num]⟩
  · exfalso
    have e : x = -num (k, f) := by rw [h, hk, Units.val_neg, map_neg, coe_zpow, num, neg_mul]
    have := num_pos (k, f)
    rw [e, map_neg] at hx
    linarith

/-- **In one way only.** -/
theorem num_inj {x y : ℤ × (Pg →₀ ℤ)} (h : num x = num y) : x = y := by
  have h2 : x.2 = y.2 := goldPrimes.exponents_unique K (u := φu ^ x.1) (w := φu ^ y.1) (by rw [coe_zpow, coe_zpow]; exact h)
  refine Prod.ext ?_ h2
  rw [num, num, h2] at h
  have h3 := congrArg σp (mul_right_cancel₀ (goldPrimes.val_ne K _) h)
  rw [map_zpow₀, map_zpow₀, σp_phi] at h3
  exact zpow_right_injective₀ Real.goldenRatio_pos Real.one_lt_goldenRatio.ne' h3

theorem σp_spd (x : K) : σp (spd x) = spd (σp x) := by rw [spd, spd, map_div₀, map_sub, map_add, map_one]

/-- **`φ` and the primes are one system of boosts.** Every speed below that of light in `ℚ(√5)` is that of `φⁿ ∏ π^{f π}` for exactly one whole `n` and one choice of whole exponents at the primes `π` of `ℤ[φ]`. -/
theorem golden_speed {v : K} (h : |σp v| < 1) : ∃! x : ℤ × (Pg →₀ ℤ), v = spd (phi ^ x.1 * goldPrimes.val K x.2) := by
  obtain ⟨h0, h1⟩ := spd_surj h
  have e : σp ((1 + v) / (1 - v)) = (1 + σp v) / (1 - σp v) := by rw [map_div₀, map_add, map_sub, map_one]
  obtain ⟨x, hx⟩ := num_surj (x := (1 + v) / (1 - v)) (by rw [e]; exact h0)
  have inj : Function.Injective σp := σp.toRingHom.injective
  have hv : v = spd (num x) := inj (by rw [σp_spd, hx, e, h1])
  refine ⟨x, hv, fun y hy => num_inj (inj (spd_inj (num_pos y) (num_pos x) ?_))⟩
  rw [← σp_spd, ← σp_spd, ← hv]
  exact congrArg σp hy.symm

/-- The boosts of `φ` and of the primes add, by Einstein's rule. -/
theorem boosts_add (x y : ℤ × (Pg →₀ ℤ)) :
    σp (spd (num (x + y))) = (σp (spd (num x)) + σp (spd (num y))) / (1 + σp (spd (num x)) * σp (spd (num y))) := by
  rw [σp_spd, σp_spd, σp_spd, ← spd_mul (num_pos x) (num_pos y), ← map_mul]
  congr 2
  rw [num, num, num, Prod.fst_add, Prod.snd_add, PrimeSystem.val_add, zpow_add₀ phi_ne]
  ring

/-- **The speed of `φ` is `φ⁻³`**, and that of `φ²` is `1/√5`, the tree's `tanh (log φ)`. -/
theorem phi_speeds : spd Real.goldenRatio = (Real.goldenRatio ^ 3)⁻¹ ∧ spd (Real.goldenRatio ^ 2) = 1 / √5 := by
  have h := Real.goldenRatio_sq
  have h0 := Real.goldenRatio_pos
  constructor
  · rw [spd, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Real.goldenRatio ^ 2 + 1) * h
  · rw [spd_eq_tanh (pow_pos h0 2), rapidity_sq Real.goldenRatio, RH.PhaseIndependence.tanh_log_goldenRatio]

end RH.PrimeSpeeds.Golden
