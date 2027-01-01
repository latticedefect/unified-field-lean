import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.LocalAvg

/-!
# Prop. 2 (c): the fibres over the derivative

Lichtman, p. 5: "Choose one monic representative `r` for each derivative `W′`. Since the kernel of differentiation consists of
`p`th powers, `W = r + s^p`, `deg s < t = ⌈d/p⌉`, gives `q^{d−t}` fibers of size `q^t`."

Here the representative of a fibre is `r_ρ = X^d + Σ_{i < d, p ∤ i} ρᵢ Xⁱ` (`repPoly`), and `s` runs over the polynomials of degree
`< t = ⌈d/p⌉` (`fibT`), written `lowPoly t σ`.

* **`sum_fibres`**: `Σ_{W ∈ M_d} G(W) = Σ_ρ Σ_{deg s < t} G(r_ρ + s^p)`.
* **`fib_monic`**: `r_ρ + s^p` is monic of degree `d`; **`coeff_fib`**: its coefficient at `i`, `p ∤ i`, is `ρᵢ`.
* **`derivative_fib`**: `(r_ρ + s^p)′ = r_ρ′` (the derivative is constant on a fibre); **`derivative_repPoly_injective`**:
  `ρ ↦ r_ρ′` is injective (one fibre for each derivative).
* **`card_NPIdx`**: there are `d − t` indices `i < d` prime to `p`, so `q^{d−t}` fibres.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `t = ⌈d/p⌉`, the number of `i < d` divisible by `p = char F`. -/
def fibT (F : Type) [Field F] (d : ℕ) : ℕ := (d + ringChar F - 1) / ringChar F

/-- The indices `i < d` prime to `p`: the coefficients the derivative sees. -/
abbrev NPIdx (F : Type) [Field F] (d : ℕ) := {i : Fin d // ¬ ringChar F ∣ (i : ℕ)}

/-- `ρ` extended by `0` at the indices divisible by `p`. -/
def extNP {d : ℕ} (ρ : NPIdx F d → F) : Fin d → F :=
  fun i => if h : ringChar F ∣ (i : ℕ) then 0 else ρ ⟨i, h⟩

/-- **The representative of a fibre**: `r_ρ = X^d + Σ_{i < d, p ∤ i} ρᵢ Xⁱ`. -/
def repPoly (d : ℕ) (ρ : NPIdx F d → F) : F[X] := monicOf d (extNP ρ)

theorem ringChar_prime : (ringChar F).Prime := CharP.prime_ringChar F

theorem fibT_eq {d : ℕ} (hd : 1 ≤ d) : fibT F d = (d - 1) / ringChar F + 1 := by
  unfold fibT
  rw [show d + ringChar F - 1 = (d - 1) + ringChar F by have := (ringChar_prime (F := F)).pos; omega,
    Nat.add_div_right _ (ringChar_prime (F := F)).pos]

theorem fibT_le {d : ℕ} (hd : 1 ≤ d) : fibT F d ≤ d := by
  rw [fibT_eq hd]
  have : (d - 1) / ringChar F ≤ d - 1 := Nat.div_le_self _ _
  omega

/-- `(Σ σⱼ Xʲ)^p = Σ σⱼ^p X^{jp}`. -/
theorem pow_lowPoly {t : ℕ} (σ : Fin t → F) :
    lowPoly t σ ^ ringChar F = ∑ j : Fin t, C (σ j ^ ringChar F) * X ^ ((j : ℕ) * ringChar F) := by
  haveI : Fact (ringChar F).Prime := ⟨ringChar_prime⟩
  unfold lowPoly
  rw [sum_pow_char (ringChar F)]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← C_pow, ← pow_mul]

theorem coeff_pow_lowPoly {t : ℕ} (σ : Fin t → F) {k : ℕ} (hk : ¬ ringChar F ∣ k) :
    (lowPoly t σ ^ ringChar F).coeff k = 0 := by
  rw [pow_lowPoly, finsetSum_coeff]
  refine sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow, if_neg]
  intro hkj
  exact hk (hkj ▸ dvd_mul_left _ _)

theorem degree_pow_lowPoly_lt {d : ℕ} (hd : 1 ≤ d) (σ : Fin (fibT F d) → F) :
    (lowPoly (fibT F d) σ ^ ringChar F).degree < d := by
  have hp := ringChar_prime (F := F)
  by_cases h0 : σ = 0
  · subst h0
    rw [show lowPoly (fibT F d) (0 : Fin (fibT F d) → F) = 0 from (lowPoly_eq_zero_iff _).2 rfl,
      zero_pow hp.ne_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  · have hlt := natDegree_lowPoly_lt σ h0
    obtain ⟨m, hm⟩ : ∃ m, m = (d - 1) / ringChar F := ⟨_, rfl⟩
    have ht : fibT F d = m + 1 := by rw [fibT_eq hd, hm]
    have hlt' := hlt.trans_eq ht
    have hmul : m * ringChar F ≤ d - 1 := by rw [hm]; exact Nat.div_mul_le_self _ _
    have hle : (lowPoly (fibT F d) σ).natDegree ≤ m := by omega
    have hfin : ringChar F * (lowPoly (fibT F d) σ).natDegree < d :=
      calc ringChar F * (lowPoly (fibT F d) σ).natDegree ≤ ringChar F * m := Nat.mul_le_mul_left _ hle
        _ = m * ringChar F := mul_comm _ _
        _ < d := by omega
    calc (lowPoly (fibT F d) σ ^ ringChar F).degree
        ≤ ((lowPoly (fibT F d) σ ^ ringChar F).natDegree : WithBot ℕ) := degree_le_natDegree
      _ < d := by rw [natDegree_pow]; exact_mod_cast hfin

/-- The points of a fibre are monic of degree `d`. -/
theorem fib_monic {d : ℕ} (hd : 1 ≤ d) (ρ : NPIdx F d → F) (σ : Fin (fibT F d) → F) :
    (repPoly d ρ + lowPoly (fibT F d) σ ^ ringChar F).Monic ∧
      (repPoly d ρ + lowPoly (fibT F d) σ ^ ringChar F).natDegree = d := by
  obtain ⟨hm, hdeg⟩ := monicOf_monic_natDegree d (extNP ρ)
  have hlt : (lowPoly (fibT F d) σ ^ ringChar F).degree < (repPoly d ρ).degree := by
    rw [repPoly, degree_eq_natDegree hm.ne_zero, hdeg]; exact degree_pow_lowPoly_lt hd σ
  exact ⟨hm.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, repPoly, hdeg]⟩

theorem coeff_fib {d : ℕ} (ρ : NPIdx F d → F) (σ : Fin (fibT F d) → F) (i : NPIdx F d) :
    (repPoly d ρ + lowPoly (fibT F d) σ ^ ringChar F).coeff (i.1 : ℕ) = ρ i := by
  rw [coeff_add, coeff_pow_lowPoly σ i.2, add_zero, repPoly, monicOf_coeff_fin]
  unfold extNP
  rw [dif_neg i.2]

/-- There are `d − t` indices `i < d` prime to `p`. -/
theorem card_NPIdx {d : ℕ} (hd : 1 ≤ d) : Fintype.card (NPIdx F d) = d - fibT F d := by
  have hp := ringChar_prime (F := F)
  have hp0 := hp.pos
  have ht := fibT_eq (F := F) hd
  obtain ⟨m, hm⟩ : ∃ m, m = (d - 1) / ringChar F := ⟨_, rfl⟩
  have hmul : m * ringChar F ≤ d - 1 := by rw [hm]; exact Nat.div_mul_le_self _ _
  rw [← hm] at ht
  have e : {i : Fin d // ringChar F ∣ (i : ℕ)} ≃ Fin (fibT F d) :=
    { toFun := fun i => ⟨(i.1 : ℕ) / ringChar F, by
        rw [ht]
        have h1 : (i.1 : ℕ) / ringChar F ≤ (d - 1) / ringChar F := Nat.div_le_div_right (by omega)
        rw [← hm] at h1
        omega⟩
      invFun := fun j => ⟨⟨(j : ℕ) * ringChar F, by
        have hj : (j : ℕ) ≤ m := by have := j.2; omega
        have : (j : ℕ) * ringChar F ≤ m * ringChar F := Nat.mul_le_mul_right _ hj
        omega⟩, dvd_mul_left _ _⟩
      left_inv := fun i => by
        apply Subtype.ext; apply Fin.ext
        exact Nat.div_mul_cancel i.2
      right_inv := fun j => by
        apply Fin.ext
        exact Nat.mul_div_cancel _ hp0 }
  rw [Fintype.card_subtype_compl, Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin]

/-- **The fibres**: `Σ_{W ∈ M_d} G(W) = Σ_ρ Σ_{deg s < t} G(r_ρ + s^p)`. -/
theorem sum_fibres {d : ℕ} (hd : 1 ≤ d) (G : F[X] → ℝ) :
    ∑ w : Fin d → F, G (monicOf d w) =
      ∑ ρ : NPIdx F d → F, ∑ σ : Fin (fibT F d) → F,
        G (repPoly d ρ + lowPoly (fibT F d) σ ^ ringChar F) := by
  classical
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_bijective (fun x : (NPIdx F d → F) × (Fin (fibT F d) → F) =>
    fun i : Fin d => (repPoly d x.1 + lowPoly (fibT F d) x.2 ^ ringChar F).coeff i) ?_ _ _ ?_
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨ρ, σ⟩ ⟨ρ', σ'⟩ h
      have hΦ : repPoly d ρ + lowPoly (fibT F d) σ ^ ringChar F =
          repPoly d ρ' + lowPoly (fibT F d) σ' ^ ringChar F := by
        have := congrArg (monicOf d) h
        simp only at this
        rwa [monicOf_of_coeff (fib_monic hd ρ σ).1 (fib_monic hd ρ σ).2,
          monicOf_of_coeff (fib_monic hd ρ' σ').1 (fib_monic hd ρ' σ').2] at this
      have hρ : ρ = ρ' := funext fun i => by rw [← coeff_fib ρ σ i, hΦ, coeff_fib]
      subst hρ
      have hpow : lowPoly (fibT F d) σ ^ ringChar F = lowPoly (fibT F d) σ' ^ ringChar F :=
        add_left_cancel hΦ
      have hσ : lowPoly (fibT F d) σ = lowPoly (fibT F d) σ' := by
        haveI : Fact (ringChar F).Prime := ⟨ringChar_prime⟩
        have h0 : (lowPoly (fibT F d) σ - lowPoly (fibT F d) σ') ^ ringChar F = 0 := by
          rw [sub_pow_char, hpow, sub_self]
        exact sub_eq_zero.1 ((pow_eq_zero_iff (ringChar_prime (F := F)).ne_zero).1 h0)
      rw [lowPoly_injective _ hσ]
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
      rw [card_NPIdx hd]
      congr 1
      have := fibT_le (F := F) hd
      omega
  · rintro ⟨ρ, σ⟩
    simp only
    rw [monicOf_of_coeff (fib_monic hd ρ σ).1 (fib_monic hd ρ σ).2]

/-- **The derivative is constant on a fibre**: `(r_ρ + s^p)′ = r_ρ′`. -/
theorem derivative_fib {d t : ℕ} (ρ : NPIdx F d → F) (σ : Fin t → F) :
    derivative (repPoly d ρ + lowPoly t σ ^ ringChar F) = derivative (repPoly d ρ) := by
  rw [derivative_add, derivative_pow, ringChar.Nat.cast_ringChar, C_0, zero_mul, zero_mul, add_zero]

/-- **One fibre for each derivative**: `ρ ↦ r_ρ′` is injective. -/
theorem derivative_repPoly_injective {d : ℕ} :
    Function.Injective (fun ρ : NPIdx F d → F => derivative (repPoly d ρ)) := by
  intro ρ ρ' h
  funext i
  have hi0 : (i.1 : ℕ) ≠ 0 := fun h0 => i.2 (h0 ▸ dvd_zero _)
  obtain ⟨m, hm⟩ : ∃ m, (i.1 : ℕ) = m + 1 := ⟨(i.1 : ℕ) - 1, by omega⟩
  have hc := congrArg (fun f : F[X] => f.coeff m) h
  simp only [coeff_derivative] at hc
  rw [← hm, repPoly, repPoly, monicOf_coeff_fin, monicOf_coeff_fin] at hc
  unfold extNP at hc
  rw [dif_neg i.2, dif_neg i.2] at hc
  have hne : ((m : F) + 1) ≠ 0 := by
    have : ((m + 1 : ℕ) : F) ≠ 0 := by
      rw [← hm]; intro h0; exact i.2 ((ringChar.spec F _).1 h0)
    exact_mod_cast this
  exact mul_right_cancel₀ hne hc

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.sum_fibres
#print axioms RH.TwinEveryDegree.fib_monic
#print axioms RH.TwinEveryDegree.derivative_fib
#print axioms RH.TwinEveryDegree.derivative_repPoly_injective
#print axioms RH.TwinEveryDegree.card_NPIdx
