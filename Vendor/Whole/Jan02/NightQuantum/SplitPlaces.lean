import Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicFE
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob

/-!
# The charge of a field at a prime is all or nothing, and the characters add up to it

In the gas of the primes of a number field `K` the charge at the prime `p` is the number of places of degree one over `p`, less one (`RH.GasCharge.d1`, `chargeK`; not imported, their file rests on 21,304 others). Here `ones K p` is that number.

* **`all_or_none`**: if `K` is Galois over `ℚ`, either no place over `p` has degree one, or all have, and then their number times their common ramification is `[K:ℚ]`. **`ones_galois`**: so at a prime that does not ramify it is `[K:ℚ]` if `p` splits completely and 0 if not.
* **`ones_characters`**: for `ℚ(ζ_N)` and `p ∤ N` it is `Σ_χ χ(p)` over the characters modulo `N`. **`charge_characters`**: less one, it is the sum over the characters that are not trivial: one charge for each.
* **`splits_iff`**: `p ∤ N` splits completely in `ℚ(ζ_N)` exactly if `p ≡ 1` modulo `N`. One direction was there (`RH.CyclotomicStitch.Primes.splits_cyclotomic_of_modEq_one`).
* **`local_quotient`**: the factor of `ζ_K` at `p ∤ N`, divided by that of `ζ`, is the product of the factors of `L(χ, s)` over `χ ≠ 1`.

**Used by name.** `RH.CyclotomicStitch.absNorm_eq_and_deg_eq`, `card_pPlaces_mul_orderOf`, `prod_pPlaces_omitLocal`, whose proof has the characters at a prime in `card_filter_apply_eq_mul_orderOf`; `RH.OpenAIERH.Join.sum_deg_pPlaces`. The sum over all characters is Mathlib's `DirichletCharacter.sum_characters_eq`.

**What it teaches.** A field whose places can be exchanged shows a prime all of itself or nothing. Each character sees only a phase, and the phases add up to the whole or cancel.

**Open, and not done here.** The count of the primes that split completely with the error of a square root, `Σ_{p ≤ x, p splits} log p = θ(x)/[K:ℚ] + O(√x log² x)`, and a split prime in every window `[x, x + C √x log² x]`. Both would follow from `ones_galois` and the tree's `RH.GasCharge.degree_one_primes`, whose file is too large to import under tonight's cap of memory.
For the field's quotient over all primes, `∏_{χ ≠ 1} L(χ, s)` right of `½`, the tree has `RH.GasCharge.cyclotomic_gases`, under the same limit.

**Triviality check.** The Galois group moves the places over a prime into each other. The rest is a count.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.SplitPlaces

open NumberField OAI.NumberTheory.Transcendence.Arith RH.CyclotomicStitch
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes (Splits)

local notation "𝔓" => OAI.NumberTheory.Transcendence.Arith.FinPlace

/-- The number of places of degree one over `p`. -/
def ones (K : Type) [Field K] [NumberField K] (p : ℕ) : ℕ := ((pPlaces K p).filter fun v => v.f = 1).card

section Galois

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- All places over one prime have the same degree and the same ramification. -/
theorem places_alike {p : Nat.Primes} {v w : 𝔓 K} (hv : v ∈ pPlaces K p) (hw : w ∈ pPlaces K p) : v.f = w.f ∧ v.e = w.e := by
  have := liesOver_of_resPrime p v (Subtype.ext (mem_pPlaces.1 hv))
  have := liesOver_of_resPrime p w (Subtype.ext (mem_pPlaces.1 hw))
  have := v.isPrime
  have := w.isPrime
  exact ⟨Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {((p : ℕ) : ℤ)}) v.asIdeal w.asIdeal Gal(K/ℚ),
    Ideal.ramificationIdx_eq_of_isGaloisGroup (Ideal.span {((p : ℕ) : ℤ)}) v.asIdeal w.asIdeal Gal(K/ℚ)⟩

/-- **All or none**: in a Galois field the places over a prime have degree one together or not at all. -/
theorem all_or_none (p : Nat.Primes) :
    ones K p = 0 ∨ ∃ e, 0 < e ∧ (∀ v ∈ pPlaces K p, v.f = 1 ∧ v.e = e) ∧ ones K p * e = Module.finrank ℚ K := by
  by_cases h : ∃ v ∈ pPlaces K p, v.f = 1
  · obtain ⟨v, hv, h1⟩ := h
    have a : ∀ w ∈ pPlaces K p, w.f = 1 ∧ w.e = v.e := fun w hw => ⟨(places_alike hw hv).1.trans h1, (places_alike hw hv).2⟩
    refine Or.inr ⟨v.e, v.e_pos, a, ?_⟩
    rw [ones, Finset.filter_true_of_mem fun w hw => (a w hw).1, ← RH.OpenAIERH.Join.sum_deg_pPlaces p,
      Finset.sum_congr rfl fun w hw => show w.deg = v.e by rw [FinPlace.deg, (a w hw).1, (a w hw).2, mul_one], Finset.sum_const, smul_eq_mul]
  · left
    rw [ones, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v hv h1 => h ⟨v, hv, h1⟩

open Classical in
/-- **At a prime that does not ramify the number is the degree of the field or nothing.** -/
theorem ones_galois (p : Nat.Primes) (he : ∀ v ∈ pPlaces K p, v.e = 1) : ones K p = if Splits K p then Module.finrank ℚ K else 0 := by
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  rcases all_or_none (K := K) p with h | ⟨e, -, a, h⟩
  · rw [h, if_neg]
    intro s
    obtain ⟨v, hv⟩ := pPlaces_nonempty K (p : ℕ)
    have d := s v (Subtype.ext (mem_pPlaces.1 hv))
    rw [FinPlace.deg, he v hv, one_mul] at d
    rw [ones, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    exact h hv d
  · obtain ⟨v, hv⟩ := pPlaces_nonempty K (p : ℕ)
    have e1 : e = 1 := (a v hv).2.symm.trans (he v hv)
    rw [e1, mul_one] at h
    rw [h, if_pos]
    intro w hw
    have hw' : w ∈ pPlaces K p := mem_pPlaces.2 (by rw [hw])
    rw [FinPlace.deg, he w hw', (a w hw').1]

end Galois

section Cyclotomic

variable {N : ℕ} [NeZero N]

theorem degree_cyclotomic {p : Nat.Primes} (hp : ¬(p : ℕ) ∣ N) {v : 𝔓 (CyclotomicField N ℚ)} (hv : v ∈ pPlaces (CyclotomicField N ℚ) p) :
    v.f = orderOf ((p : ℕ) : ZMod N) := by
  have hv' : v.resPrime = p := Subtype.ext (mem_pPlaces.1 hv)
  have h := (absNorm_eq_and_deg_eq p hp v hv').1
  rw [v.absNorm_eq, hv'] at h
  exact Nat.pow_right_injective p.prop.two_le h

/-- The number of places of degree one over `p ∤ N` in `ℚ(ζ_N)`. -/
theorem ones_cyclotomic {p : Nat.Primes} (hp : ¬(p : ℕ) ∣ N) : ones (CyclotomicField N ℚ) p = if ((p : ℕ) : ZMod N) = 1 then N.totient else 0 := by
  split_ifs with h
  · have o : orderOf ((p : ℕ) : ZMod N) = 1 := orderOf_eq_one_iff.2 h
    have c := card_pPlaces_mul_orderOf p hp
    rw [o, mul_one] at c
    rw [ones, Finset.filter_true_of_mem fun v hv => (degree_cyclotomic hp hv).trans o, c]
  · rw [ones, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v hv k => h (orderOf_eq_one_iff.1 ((degree_cyclotomic hp hv).symm.trans k))

/-- **The number of places of degree one is the sum of all characters at the prime.** -/
theorem ones_characters {p : Nat.Primes} (hp : ¬(p : ℕ) ∣ N) : (ones (CyclotomicField N ℚ) p : ℂ) = ∑ χ : DirichletCharacter ℂ N, χ ((p : ℕ) : ZMod N) := by
  rw [DirichletCharacter.sum_characters_eq ℂ, ones_cyclotomic hp]; split_ifs <;> simp

/-- **The charge is the sum of the characters that are not trivial.** -/
theorem charge_characters {p : Nat.Primes} (hp : ¬(p : ℕ) ∣ N) :
    (ones (CyclotomicField N ℚ) p : ℂ) - 1 = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N), χ ((p : ℕ) : ZMod N) := by
  have u : IsUnit ((p : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime _ _).2 ((Nat.Prime.coprime_iff_not_dvd p.prop).2 hp)
  rw [ones_characters hp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ N)), MulChar.one_apply u, add_sub_cancel_left]

/-- **A prime `p ∤ N` splits completely in `ℚ(ζ_N)` exactly if it is 1 modulo `N`.** -/
theorem splits_iff {p : Nat.Primes} (hp : ¬(p : ℕ) ∣ N) : Splits (CyclotomicField N ℚ) p ↔ ((p : ℕ) : ZMod N) = 1 := by
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  rw [← orderOf_eq_one_iff]
  constructor
  · intro s
    obtain ⟨v, hv⟩ := pPlaces_nonempty (CyclotomicField N ℚ) (p : ℕ)
    have hv' : v.resPrime = p := Subtype.ext (mem_pPlaces.1 hv)
    exact (absNorm_eq_and_deg_eq p hp v hv').2.symm.trans (s v hv')
  · intro o v hv
    exact (absNorm_eq_and_deg_eq p hp v hv).2.trans o

/-- **The field's factor at a prime, over that of `ζ`, is the product of the factors of the other characters.** -/
theorem local_quotient {p : Nat.Primes} (hp : ¬(p : ℕ) ∣ N) {s : ℂ} (hs : 0 < s.re) :
    (∏ v ∈ pPlaces (CyclotomicField N ℚ) p, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) * (1 - ((p : ℕ) : ℂ) ^ (-s)) =
      ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N), (1 - χ ((p : ℕ) : ZMod N) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
  have c : (p : ℕ).Coprime N := (Nat.Prime.coprime_iff_not_dvd p.prop).2 hp
  have u : IsUnit ((p : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime _ _).2 c
  have n0 : 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
    have : Fact (p : ℕ).Prime := ⟨p.prop⟩
    exact FE.one_sub_prime_cpow_ne_zero (p : ℕ) hs
  have a : ∏ v ∈ pPlaces (CyclotomicField N ℚ) p, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ =
      ∏ v ∈ pPlaces (CyclotomicField N ℚ) p, omitLocal (CyclotomicField N ℚ) N s v := Finset.prod_congr rfl fun v hv => by
    have hc : (Ideal.absNorm (v.asIdeal.under ℤ)).Coprime N := by
      show (v.resPrime : ℕ).Coprime N
      rw [mem_pPlaces.1 hv]; exact c
    rw [omitLocal, if_pos hc]
  rw [a, prod_pPlaces_omitLocal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ N)), MulChar.one_apply u, one_mul, mul_right_comm, inv_mul_cancel₀ n0, one_mul]

end Cyclotomic

end RH.NightQuantum.SplitPlaces

#print axioms RH.NightQuantum.SplitPlaces.all_or_none
#print axioms RH.NightQuantum.SplitPlaces.ones_galois
#print axioms RH.NightQuantum.SplitPlaces.ones_characters
#print axioms RH.NightQuantum.SplitPlaces.charge_characters
#print axioms RH.NightQuantum.SplitPlaces.splits_iff
#print axioms RH.NightQuantum.SplitPlaces.local_quotient
