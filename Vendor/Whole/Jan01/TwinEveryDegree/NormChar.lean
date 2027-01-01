import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.Fibres

/-!
# Prop. 2 (c): `η_P = η_q ∘ N`, and the local factor on a fibre

Lichtman, p. 5: "Reversing `Res(f, D)` gives the stated factors by the norm formula, since `f ≡ A(s + c_P)^p mod P` for `P ∤ A`
and `f ≡ a mod P` otherwise", and p. 6: "`η_P = η_q ∘ N_{k_P/F_q}`".

* **`quadraticChar_norm`**: for a finite extension `K/F` of odd characteristic, `χ_F(N_{K/F}(y)) = χ_K(y)` (Euler's criterion in
  both fields and `N(y) = y^{(|K|−1)/(|F|−1)}`, Mathlib's `FiniteField.algebraMap_norm_eq_pow`).
* **`quadChar_eq_resultant`**: for `P` monic irreducible, `η_P(x) = χ_q(Res(P, x))` (the norm is the resultant:
  `AdjoinRoot.norm_mk_eq_resultant`, from Stoll's Mordell–Weil port).
* **`exists_pth_root_mod`**: for `P ∤ A` there is `c` with `A c^p ≡ g (mod P)` (Frobenius is onto `F[X]/(P)`).
* **`quadChar_fib`**, **`dvd_fib_iff`**: then `η_P(g + A s^p) = η_P(A) η_P(s + c)` and `P ∣ g + A s^p ⟺ P ∣ s + c`, since
  `g + A s^p ≡ A (s + c)^p (mod P)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

theorem int_eq_of_cast_eq {K : Type*} [Field K] (hK : ringChar K ≠ 2) {a b : ℤ}
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) (h : (a : K) = b) : a = b := by
  have h1 : (-1 : K) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hK
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] at h <;>
    first
      | rfl
      | exact absurd h (by simp)
      | exact absurd h h1
      | exact absurd h h1.symm

theorem quadraticChar_trich {K : Type*} [Field K] [Fintype K] [DecidableEq K] (y : K) :
    quadraticChar K y = 0 ∨ quadraticChar K y = 1 ∨ quadraticChar K y = -1 := by
  by_cases hy : y = 0
  · left; rw [hy, quadraticChar_zero]
  · right; exact quadraticChar_dichotomy hy

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **`χ_F ∘ N_{K/F} = χ_K`** for a finite extension of odd characteristic. -/
theorem quadraticChar_norm (hF : ringChar F ≠ 2) {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra F K] (y : K) : quadraticChar F (Algebra.norm F y) = quadraticChar K y := by
  have hinj : Function.Injective (algebraMap F K) := (algebraMap F K).injective
  haveI := charP_of_injective_algebraMap hinj (ringChar F)
  have hK : ringChar K ≠ 2 := by rw [ringChar.eq K (ringChar F)]; exact hF
  refine int_eq_of_cast_eq hK (quadraticChar_trich _) (quadraticChar_trich _) ?_
  have e1 : ((quadraticChar F (Algebra.norm F y) : ℤ) : K) =
      algebraMap F K (Algebra.norm F y ^ (Fintype.card F / 2)) := by
    rw [← quadraticChar_eq_pow_of_char_ne_two' hF, map_intCast]
  rw [e1, quadraticChar_eq_pow_of_char_ne_two' hK, map_pow, FiniteField.algebraMap_norm_eq_pow, ← pow_mul,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := K)]
  congr 1
  have hq2 : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hq1 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨c, hc⟩ : Fintype.card F - 1 ∣ Fintype.card F ^ Module.finrank F K - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (Fintype.card F) 1 (Module.finrank F K)
  obtain ⟨e, he⟩ : ∃ e, Fintype.card F = 2 * e + 1 := ⟨Fintype.card F / 2, by omega⟩
  have h2 : Fintype.card F - 1 = 2 * e := by omega
  rw [h2] at hc
  have hQ1 : 1 ≤ Fintype.card F ^ Module.finrank F K := Nat.one_le_pow _ _ (by omega)
  have hQ : Fintype.card F ^ Module.finrank F K = 2 * e * c + 1 := Nat.eq_add_of_sub_eq hQ1 hc
  rw [hQ, h2, Nat.add_sub_cancel, Nat.mul_div_cancel_left c (by omega : 0 < 2 * e),
    show Fintype.card F / 2 = e by omega]
  obtain ⟨m, hm⟩ : ∃ m, m = e * c := ⟨_, rfl⟩
  rw [mul_assoc, ← hm, mul_comm, ← hm]
  omega

/-- **`η_P(x) = χ_q(Res(P, x))`** for `P` monic irreducible. -/
theorem quadChar_eq_resultant (hF : ringChar F ≠ 2) {P : F[X]} (hPm : P.Monic) (hP : Irreducible P)
    (x : F[X]) : quadChar P x = (quadraticChar F (P.resultant x P.natDegree x.natDegree) : ℝ) := by
  classical
  haveI := Fact.mk hP
  letI := resFintype hPm
  rw [quadChar_eq_quadraticChar, ← AdjoinRoot.norm_mk_eq_resultant hPm x, quadraticChar_norm hF]

/-- `p`-th powers are onto a finite field of characteristic `p`. -/
theorem pow_ringChar_surjective {K : Type*} [Field K] [Finite K] :
    Function.Surjective (fun z : K => z ^ ringChar K) := by
  haveI : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  rw [← Finite.injective_iff_surjective]
  intro z w h
  have h0 : (z - w) ^ ringChar K = 0 := by
    rw [sub_pow_char]; exact sub_eq_zero.2 h
  exact sub_eq_zero.1 ((pow_eq_zero_iff (CharP.prime_ringChar K).ne_zero).1 h0)

/-- **`p`-th roots modulo `P`**: for `P ∤ A` there is `c` with `P ∣ A c^p − g`. -/
theorem exists_pth_root_mod {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) {A : F[X]} (hA : ¬ P ∣ A)
    (g : F[X]) : ∃ c : F[X], P ∣ A * c ^ ringChar F - g := by
  classical
  haveI := Fact.mk hP
  letI := resFintype hPm
  have hinj : Function.Injective (algebraMap F (AdjoinRoot P)) := (algebraMap F (AdjoinRoot P)).injective
  haveI := charP_of_injective_algebraMap hinj (ringChar F)
  have hch : ringChar (AdjoinRoot P) = ringChar F := ringChar.eq (AdjoinRoot P) (ringChar F)
  have hA0 : AdjoinRoot.mk P A ≠ 0 := fun h => hA (AdjoinRoot.mk_eq_zero.1 h)
  obtain ⟨z, hz⟩ := pow_ringChar_surjective (K := AdjoinRoot P)
    (AdjoinRoot.mk P g * (AdjoinRoot.mk P A)⁻¹)
  obtain ⟨c, rfl⟩ := AdjoinRoot.mk_surjective z
  refine ⟨c, AdjoinRoot.mk_eq_zero.1 ?_⟩
  simp only at hz
  rw [hch] at hz
  rw [map_sub, map_mul, map_pow, hz, mul_comm (AdjoinRoot.mk P g), ← mul_assoc, mul_inv_cancel₀ hA0, one_mul,
    sub_self]

theorem quadChar_one {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) : quadChar P 1 = 1 := by
  unfold quadChar
  rw [if_neg (fun h => hP.not_isUnit (isUnit_of_dvd_one h)), if_pos ⟨1, by simp⟩]

theorem quadChar_pow {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) (y : F[X]) (n : ℕ) :
    quadChar P (y ^ n) = quadChar P y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, quadChar_one hPm hP]
  | succ n ih => rw [pow_succ, quadChar_mul hPm hP, ih, pow_succ]

theorem quadChar_trich (P x : F[X]) : quadChar P x = 0 ∨ quadChar P x = 1 ∨ quadChar P x = -1 := by
  unfold quadChar
  split_ifs <;> simp

/-- For `p` odd, `η_P(y^p) = η_P(y)`. -/
theorem quadChar_pow_ringChar (hF : ringChar F ≠ 2) {P : F[X]} (hPm : P.Monic) (hP : Irreducible P)
    (y : F[X]) : quadChar P (y ^ ringChar F) = quadChar P y := by
  rw [quadChar_pow hPm hP]
  have hodd : Odd (ringChar F) := (CharP.prime_ringChar F).odd_of_ne_two hF
  rcases quadChar_trich P y with h | h | h <;> rw [h]
  · exact zero_pow (CharP.prime_ringChar F).ne_zero
  · exact one_pow _
  · exact hodd.neg_one_pow

theorem fib_congr {P A g c s : F[X]} (hc : P ∣ A * c ^ ringChar F - g) :
    P ∣ (g + A * s ^ ringChar F) - A * (s + c) ^ ringChar F := by
  haveI : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  rw [add_pow_char]
  have : (g + A * s ^ ringChar F) - A * (s ^ ringChar F + c ^ ringChar F) = -(A * c ^ ringChar F - g) := by ring
  rw [this]; exact (dvd_neg).2 hc

/-- **The local factor on a fibre**: `η_P(g + A s^p) = η_P(A) η_P(s + c)` when `A c^p ≡ g (mod P)`. -/
theorem quadChar_fib (hF : ringChar F ≠ 2) {P : F[X]} (hPm : P.Monic) (hP : Irreducible P) {A g c : F[X]}
    (hc : P ∣ A * c ^ ringChar F - g) (s : F[X]) :
    quadChar P (g + A * s ^ ringChar F) = quadChar P A * quadChar P (s + c) := by
  rw [quadChar_congr hPm hP (fib_congr hc), quadChar_mul hPm hP, quadChar_pow_ringChar hF hPm hP]

/-- **The puncture on a fibre**: `P ∣ g + A s^p ⟺ P ∣ s + c`, for `P ∤ A`, `A c^p ≡ g (mod P)`. -/
theorem dvd_fib_iff {P : F[X]} (hP : Irreducible P) {A g c : F[X]} (hA : ¬ P ∣ A)
    (hc : P ∣ A * c ^ ringChar F - g) (s : F[X]) :
    P ∣ g + A * s ^ ringChar F ↔ P ∣ s + c := by
  have hpr : Prime P := hP.prime
  have hcong := fib_congr (s := s) hc
  constructor
  · intro h
    have h1 : P ∣ A * (s + c) ^ ringChar F := by
      have := dvd_sub h hcong
      simpa using this
    rcases hpr.dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 hA
    · exact hpr.dvd_of_dvd_pow h2
  · intro h
    have h1 : P ∣ A * (s + c) ^ ringChar F :=
      dvd_mul_of_dvd_right (dvd_pow h (CharP.prime_ringChar F).ne_zero) _
    have := dvd_add hcong h1
    simpa using this

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.quadraticChar_norm
#print axioms RH.TwinEveryDegree.quadChar_eq_resultant
#print axioms RH.TwinEveryDegree.exists_pth_root_mod
#print axioms RH.TwinEveryDegree.quadChar_fib
#print axioms RH.TwinEveryDegree.dvd_fib_iff
