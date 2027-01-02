import Vendor.Whole.Jan01.PowerFreeValues.Uses

/-!
# Erdős problem 978, parts (ii) and (iii), on OpenAI's power-free values

Tom, 2027-01-01: "you sure seems like we solved something". Formal Conjectures (`google-deepmind/formal-conjectures`, `main`),
`FormalConjectures/ErdosProblems/978.lean`, statements copied word for word with their `Powerfree`
(`FormalConjecturesForMathlib/Algebra/Powerfree.lean`, Apache-2.0); the file credits both parts to OpenAI's model, September 2026.

* **`erdos_978_parts_ii`**: for every irreducible `f ∈ ℤ[X]` of degree `k > 3`, `k` not a power of `2`, with positive leading coefficient
  and no fixed `(k − 2)`-th power divisor, `f(n)` is `(k − 2)`-power-free for infinitely many `n`.
* **`erdos_978_parts_iii`**: `n⁴ + 2` is squarefree for infinitely many `n`.

Both from OpenAI's `AllDegrees` (`Statement.lean`, their `allDegrees`, which gives positive density); the joins record listed 978 as
needing abc for polynomial values (join 271's "What is left"). The steps here: an irreducible integer polynomial of positive degree is
primitive, so irreducible over `ℚ` (Gauss); no fixed divisor gives `ρ_f(p^m) < p^m`, since `f(n) ≡ f(n mod q) mod q`; OpenAI's `PowerFree`
(no prime power) is FC's `Powerfree` (no non-unit power); `X⁴ + 2` is Eisenstein at `2`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PowerFreeValues.Erdos978

open Polynomial OAI.QuarticPowerFree

/-- Formal Conjectures' `Powerfree`, word for word. -/
def Powerfree {M : Type*} [Monoid M] (k : ℕ) (m : M) : Prop :=
  ∀ ⦃x : M⦄, x ^ k ∣ m → IsUnit x

theorem powerfree_of {k : ℕ} (hk : 0 < k) {a : ℤ} (h : PowerFree k a) : Powerfree k a := by
  intro x hx
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra h1
  obtain ⟨p, hp, hpx⟩ := Int.exists_prime_and_dvd h1
  have hpn : p.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hp
  apply h p.natAbs hpn
  have : (p.natAbs : ℤ) ∣ x := Int.natAbs_dvd.2 hpx
  exact dvd_trans (pow_dvd_pow_of_dvd this k) hx

theorem rho_lt {f : ℤ[X]} {q : ℕ} (hq : 0 < q) (h : ∃ n : ℕ, ¬ (q : ℤ) ∣ f.eval (n : ℤ)) : rho f q < q := by
  classical
  obtain ⟨n, hn⟩ := h
  have hle : rho f q ≤ q := by
    unfold rho; exact (Finset.card_filter_le _ _).trans (by simp)
  refine lt_of_le_of_ne hle fun heq => hn ?_
  have hall : ∀ a ∈ Finset.range q, (q : ℤ) ∣ f.eval (a : ℤ) := by
    have := Finset.filter_card_eq (p := fun a : ℕ => (q : ℤ) ∣ f.eval (a : ℤ)) (s := Finset.range q)
      (by unfold rho at heq; simpa using heq)
    exact this
  have ha := hall (n % q) (Finset.mem_range.2 (Nat.mod_lt n hq))
  have hd : (q : ℤ) ∣ (n : ℤ) - ((n % q : ℕ) : ℤ) := by
    have : (q : ℤ) ∣ (n : ℤ) - ((n : ℤ) % (q : ℤ)) := Int.dvd_self_sub_emod
    simpa [Int.natCast_mod] using this
  have hs := dvd_trans hd (sub_dvd_eval_sub (n : ℤ) ((n % q : ℕ) : ℤ) f)
  have := dvd_add hs ha
  simpa using this

theorem irreducible_rat {f : ℤ[X]} (hi : Irreducible f) (hd : f.natDegree ≠ 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have := (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) (hi.isPrimitive hd)).1 hi
  simpa using this

/-- **Erdős 978 (ii)**, word for word (Formal Conjectures' `erdos_978.parts.ii`), on OpenAI's `AllDegrees`. -/
theorem erdos_978_parts_ii (H : AllDegrees) :
      ∀ {f : ℤ[X]}, Irreducible f → f.natDegree > 3 →
      (¬ ∃ l : ℕ, f.natDegree = 2 ^ l) → 0 < f.leadingCoeff →
      (∀ (p : ℕ), p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ^ (f.natDegree - 2) ∣ f.eval (n : ℤ)) →
      {n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Infinite := by
  intro f hi hd _ _ hp
  have hloc : LocallyAdmissible f (f.natDegree - 2) := fun p hpp =>
    rho_lt (pow_pos hpp.pos _) (by simpa using hp p hpp)
  refine (infinite_of_density (H f (irreducible_rat hi (by omega)) (by omega) hloc)).mono fun n hn => ?_
  exact powerfree_of (by omega) hn

/-- **Erdős 978 (iii)**, word for word (Formal Conjectures' `erdos_978.parts.iii`), on OpenAI's `AllDegrees`. -/
theorem erdos_978_parts_iii (H : AllDegrees) : {n : ℕ | Squarefree (n ^ 4 + 2)}.Infinite := by
  set f : ℤ[X] := X ^ 4 + C 2
  have hdeg : f.natDegree = 4 := by simp only [f]; compute_degree!
  have hmon : f.Monic := by simp only [f]; monicity!
  have hE : f.IsEisensteinAt (Ideal.span {2}) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]; decide
    · intro n hn
      rw [hdeg] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [f, coeff_X_pow]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simp [f, coeff_X_pow]
  have hi : Irreducible f :=
    hE.irreducible ((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two) hmon.isPrimitive (by rw [hdeg]; norm_num)
  have hloc : LocallyAdmissible f 2 := fun p hpp => by
    refine rho_lt (pow_pos hpp.pos _) ⟨0, fun h => ?_⟩
    have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ 2 := by simpa [f] using h
    have := Int.le_of_dvd (by norm_num) h2
    have : 4 ≤ p ^ 2 := by nlinarith [hpp.two_le]
    omega
  have hden := quartic_squarefree H f (irreducible_rat hi (by omega)) hdeg hloc
  refine (infinite_of_density hden).mono fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  apply hn p hp
  have : ((p * p : ℕ) : ℤ) ∣ ((n ^ 4 + 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hpp
  simpa [f, sq] using this

end RH.PowerFreeValues.Erdos978

#print axioms RH.PowerFreeValues.Erdos978.erdos_978_parts_ii
#print axioms RH.PowerFreeValues.Erdos978.erdos_978_parts_iii
