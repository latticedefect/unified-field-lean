import Vendor.Whole.Dec29.DimensionVelocity.Classes12

/-!
# The degree-16 shell sums of `E₈`, by monomial class

`Classes12.lean` one rung up: twenty-seven classes of exponent vectors of degree 16, twenty-two even (the partitions of 8, doubled) and five odd
(`(9,1⁷)`, `(7,3,1⁶)`, `(5,5,1⁶)`, `(5,3,3,1⁵)`, `(3⁴,1⁴)`), and `27` for mixed parity (`msum_eq_classVal16`). The classifier reads the multiset of
exponents off one number, `∑ₖ 9^{αₖ}` (`keyv`), and the class coefficients of a polynomial are computed in one pass (`coefsL`, `coefsL_getD`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace RH.DimensionVelocity

open Finset RH.GluedGenus RH.E8Anisotropy RH.LisiTriality

/-- `∑ₖ 9^{αₖ}`: its base-9 digits count the exponents of each value, so it fixes the multiset of exponents. -/
def keyv (α : Fin 8 → ℕ) : ℕ := 9 ^ α 0 + 9 ^ α 1 + 9 ^ α 2 + 9 ^ α 3 + 9 ^ α 4 + 9 ^ α 5 + 9 ^ α 6 + 9 ^ α 7

theorem keyv_eq (α : Fin 8 → ℕ) : keyv α = ∑ k, 9 ^ α k := by simp only [keyv, Fin.sum_univ_eight]

theorem keyv_perm (α : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) : keyv (α ∘ σ) = keyv α := by
  rw [keyv_eq, keyv_eq]
  exact Equiv.sum_comp σ (fun k => 9 ^ α k)

/-- The class of an exponent vector of degree 16; `27` for mixed parity. -/
def cls16 (α : Fin 8 → ℕ) : Fin 28 :=
  if cnt8 (fun v => v % 2 == 1) α = 0 ∨ cnt8 (fun v => v % 2 == 0) α = 0 then
    if keyv α = 1853020188851848 then 0
    else if keyv α = 22876792455048 then 1
    else if keyv α = 282429543048 then 2
    else if keyv α = 282429536648 then 3
    else if keyv α = 3487315848 then 4
    else if keyv α = 3486791048 then 5
    else if keyv α = 3486784648 then 6
    else if keyv α = 86093448 then 7
    else if keyv α = 43578248 then 8
    else if keyv α = 43059848 then 9
    else if keyv α = 43053448 then 10
    else if keyv α = 43047048 then 11
    else if keyv α = 1069448 then 12
    else if keyv α = 1063048 then 13
    else if keyv α = 544648 then 14
    else if keyv α = 538248 then 15
    else if keyv α = 531848 then 16
    else if keyv α = 26248 then 17
    else if keyv α = 19848 then 18
    else if keyv α = 13448 then 19
    else if keyv α = 7048 then 20
    else if keyv α = 648 then 21
    else if keyv α = 387420552 then 22
    else if keyv α = 4783752 then 23
    else if keyv α = 118152 then 24
    else if keyv α = 60552 then 25
    else if keyv α = 2952 then 26
    else 27
  else 27

theorem cls16_perm (α : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) : cls16 (α ∘ σ) = cls16 α := by
  simp only [cls16, cnt8_eq, cntP_perm, keyv_perm]

/-- The representatives. -/
def rep16 : Fin 28 → Fin 8 → ℕ :=
  ![![16, 0, 0, 0, 0, 0, 0, 0],
    ![14, 2, 0, 0, 0, 0, 0, 0],
    ![12, 4, 0, 0, 0, 0, 0, 0],
    ![12, 2, 2, 0, 0, 0, 0, 0],
    ![10, 6, 0, 0, 0, 0, 0, 0],
    ![10, 4, 2, 0, 0, 0, 0, 0],
    ![10, 2, 2, 2, 0, 0, 0, 0],
    ![8, 8, 0, 0, 0, 0, 0, 0],
    ![8, 6, 2, 0, 0, 0, 0, 0],
    ![8, 4, 4, 0, 0, 0, 0, 0],
    ![8, 4, 2, 2, 0, 0, 0, 0],
    ![8, 2, 2, 2, 2, 0, 0, 0],
    ![6, 6, 4, 0, 0, 0, 0, 0],
    ![6, 6, 2, 2, 0, 0, 0, 0],
    ![6, 4, 4, 2, 0, 0, 0, 0],
    ![6, 4, 2, 2, 2, 0, 0, 0],
    ![6, 2, 2, 2, 2, 2, 0, 0],
    ![4, 4, 4, 4, 0, 0, 0, 0],
    ![4, 4, 4, 2, 2, 0, 0, 0],
    ![4, 4, 2, 2, 2, 2, 0, 0],
    ![4, 2, 2, 2, 2, 2, 2, 0],
    ![2, 2, 2, 2, 2, 2, 2, 2],
    ![9, 1, 1, 1, 1, 1, 1, 1],
    ![7, 3, 1, 1, 1, 1, 1, 1],
    ![5, 5, 1, 1, 1, 1, 1, 1],
    ![5, 3, 3, 1, 1, 1, 1, 1],
    ![3, 3, 3, 3, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- The class values. -/
def classVal16 (n : ℕ) (c : Fin 28) : ℤ := if c = 27 then 0 else msum n (rep16 c)

theorem classVal16_of_ne (n : ℕ) {c : Fin 28} (hc : c ≠ 27) : classVal16 n c = msum n (rep16 c) := by
  simp [classVal16, hc]

theorem classVal16_mixed (n : ℕ) : classVal16 n 27 = 0 := by simp [classVal16]

/-- A monotone even exponent vector of degree 16 is one of the twenty-two ascending representatives. -/
theorem sorted_even16 (b : Fin 8 → ℕ) (hm : Monotone b) (hp : ∀ k, b k % 2 = 0) (hs : ∑ k, b k = 16) :
    ∃ c : Fin 28, c.val < 22 ∧ b = rep16 c ∘ Fin.revPerm := by
  have m01 := hm (show (0 : Fin 8) ≤ 1 by decide)
  have m12 := hm (show (1 : Fin 8) ≤ 2 by decide)
  have m23 := hm (show (2 : Fin 8) ≤ 3 by decide)
  have m34 := hm (show (3 : Fin 8) ≤ 4 by decide)
  have m45 := hm (show (4 : Fin 8) ≤ 5 by decide)
  have m56 := hm (show (5 : Fin 8) ≤ 6 by decide)
  have m67 := hm (show (6 : Fin 8) ≤ 7 by decide)
  have e0 := hp 0
  have e1 := hp 1
  have e2 := hp 2
  have e3 := hp 3
  have e4 := hp 4
  have e5 := hp 5
  have e6 := hp 6
  have e7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  rcases (by omega : b 0 = 0 ∨ b 0 = 2) with h0 | h0
  · rcases (by omega : b 1 = 0 ∨ b 1 = 2) with h1 | h1
    · rcases (by omega : b 2 = 0 ∨ b 2 = 2) with h2 | h2
      · rcases (by omega : b 3 = 0 ∨ b 3 = 2) with h3 | h3
        · rcases (by omega : b 4 = 0 ∨ b 4 = 2 ∨ b 4 = 4) with h4 | h4 | h4
          · rcases (by omega : b 5 = 0 ∨ b 5 = 2 ∨ b 5 = 4) with h5 | h5 | h5
            · rcases (by omega : b 6 = 0 ∨ b 6 = 2 ∨ b 6 = 4 ∨ b 6 = 6 ∨ b 6 = 8) with h6 | h6 | h6 | h6 | h6
              · have h7 : b 7 = 16 := by omega
                exact ⟨0, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
              · have h7 : b 7 = 14 := by omega
                exact ⟨1, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
              · have h7 : b 7 = 12 := by omega
                exact ⟨2, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
              · have h7 : b 7 = 10 := by omega
                exact ⟨4, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
              · have h7 : b 7 = 8 := by omega
                exact ⟨7, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
            · rcases (by omega : b 6 = 2 ∨ b 6 = 4 ∨ b 6 = 6) with h6 | h6 | h6
              · have h7 : b 7 = 12 := by omega
                exact ⟨3, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
              · have h7 : b 7 = 10 := by omega
                exact ⟨5, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
              · have h7 : b 7 = 8 := by omega
                exact ⟨8, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
            · rcases (by omega : b 6 = 4 ∨ b 6 = 6) with h6 | h6
              · have h7 : b 7 = 8 := by omega
                exact ⟨9, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
              · have h7 : b 7 = 6 := by omega
                exact ⟨12, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
          · rcases (by omega : b 5 = 2 ∨ b 5 = 4) with h5 | h5
            · rcases (by omega : b 6 = 2 ∨ b 6 = 4 ∨ b 6 = 6) with h6 | h6 | h6
              · have h7 : b 7 = 10 := by omega
                exact ⟨6, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
              · have h7 : b 7 = 8 := by omega
                exact ⟨10, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
              · have h7 : b 7 = 6 := by omega
                exact ⟨13, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
            · have h6 : b 6 = 4 := by omega
              have h7 : b 7 = 6 := by omega
              exact ⟨14, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
          · have h5 : b 5 = 4 := by omega
            have h6 : b 6 = 4 := by omega
            have h7 : b 7 = 4 := by omega
            exact ⟨17, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
        · have h4 : b 4 = 2 := by omega
          rcases (by omega : b 5 = 2 ∨ b 5 = 4) with h5 | h5
          · rcases (by omega : b 6 = 2 ∨ b 6 = 4) with h6 | h6
            · have h7 : b 7 = 8 := by omega
              exact ⟨11, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
            · have h7 : b 7 = 6 := by omega
              exact ⟨15, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
          · have h6 : b 6 = 4 := by omega
            have h7 : b 7 = 4 := by omega
            exact ⟨18, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
      · have h3 : b 3 = 2 := by omega
        have h4 : b 4 = 2 := by omega
        have h5 : b 5 = 2 := by omega
        rcases (by omega : b 6 = 2 ∨ b 6 = 4) with h6 | h6
        · have h7 : b 7 = 6 := by omega
          exact ⟨16, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
        · have h7 : b 7 = 4 := by omega
          exact ⟨19, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
    · have h2 : b 2 = 2 := by omega
      have h3 : b 3 = 2 := by omega
      have h4 : b 4 = 2 := by omega
      have h5 : b 5 = 2 := by omega
      have h6 : b 6 = 2 := by omega
      have h7 : b 7 = 4 := by omega
      exact ⟨20, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
  · have h1 : b 1 = 2 := by omega
    have h2 : b 2 = 2 := by omega
    have h3 : b 3 = 2 := by omega
    have h4 : b 4 = 2 := by omega
    have h5 : b 5 = 2 := by omega
    have h6 : b 6 = 2 := by omega
    have h7 : b 7 = 2 := by omega
    exact ⟨21, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩

/-- A monotone odd exponent vector of degree 16 is one of the five ascending odd representatives. -/
theorem sorted_odd16 (b : Fin 8 → ℕ) (hm : Monotone b) (hp : ∀ k, b k % 2 = 1) (hs : ∑ k, b k = 16) :
    ∃ c : Fin 28, 22 ≤ c.val ∧ c.val < 27 ∧ b = rep16 c ∘ Fin.revPerm := by
  have m01 := hm (show (0 : Fin 8) ≤ 1 by decide)
  have m12 := hm (show (1 : Fin 8) ≤ 2 by decide)
  have m23 := hm (show (2 : Fin 8) ≤ 3 by decide)
  have m34 := hm (show (3 : Fin 8) ≤ 4 by decide)
  have m45 := hm (show (4 : Fin 8) ≤ 5 by decide)
  have m56 := hm (show (5 : Fin 8) ≤ 6 by decide)
  have m67 := hm (show (6 : Fin 8) ≤ 7 by decide)
  have o0 := hp 0
  have o1 := hp 1
  have o2 := hp 2
  have o3 := hp 3
  have o4 := hp 4
  have o5 := hp 5
  have o6 := hp 6
  have o7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  have h0 : b 0 = 1 := by omega
  have h1 : b 1 = 1 := by omega
  have h2 : b 2 = 1 := by omega
  have h3 : b 3 = 1 := by omega
  rcases (by omega : b 4 = 1 ∨ b 4 = 3) with h4 | h4
  · rcases (by omega : b 5 = 1 ∨ b 5 = 3) with h5 | h5
    · rcases (by omega : b 6 = 1 ∨ b 6 = 3 ∨ b 6 = 5) with h6 | h6 | h6
      · have h7 : b 7 = 9 := by omega
        exact ⟨22, by decide, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
      · have h7 : b 7 = 7 := by omega
        exact ⟨23, by decide, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
      · have h7 : b 7 = 5 := by omega
        exact ⟨24, by decide, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
    · have h6 : b 6 = 3 := by omega
      have h7 : b 7 = 5 := by omega
      exact ⟨25, by decide, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
  · have h5 : b 5 = 3 := by omega
    have h6 : b 6 = 3 := by omega
    have h7 : b 7 = 3 := by omega
    exact ⟨26, by decide, by decide, by funext k; fin_cases k <;> simp [rep16, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩

theorem msum_rev16 (n : ℕ) (c : Fin 28) : msum n (rep16 c ∘ Fin.revPerm) = msum n (rep16 c) := msum_perm n _ _

theorem cls16_rep (c : Fin 28) (hc : c.val < 27) : cls16 (rep16 c ∘ Fin.revPerm) = c := by
  fin_cases c <;> simp at hc <;> decide

/-- **Every degree-16 monomial's shell sum is its class value.** -/
theorem msum_eq_classVal16 (n : ℕ) (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 16) : msum n α = classVal16 n (cls16 α) := by
  set β := α ∘ Tuple.sort α with hβ
  have hm : Monotone β := Tuple.monotone_sort α
  have hbs : ∑ k, β k = 16 := by
    rw [hβ]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sort α) α]
    exact hdeg
  have hM : msum n α = msum n β := (msum_perm n α (Tuple.sort α)).symm
  have hc : cls16 α = cls16 β := (cls16_perm α (Tuple.sort α)).symm
  by_cases he : ∀ k, α k % 2 = 0
  · obtain ⟨c, hc22, h⟩ := sorted_even16 β hm (fun k => he _) hbs
    have hc27 : c.val < 27 := by omega
    have hne : c ≠ 27 := fun h' => by rw [h'] at hc22; simp at hc22
    rw [hM, hc, h, msum_rev16, cls16_rep c hc27, classVal16_of_ne n hne]
  · by_cases ho : ∀ k, α k % 2 = 1
    · obtain ⟨c, -, hc27, h⟩ := sorted_odd16 β hm (fun k => ho _) hbs
      have hne : c ≠ 27 := fun h' => by rw [h'] at hc27; simp at hc27
      rw [hM, hc, h, msum_rev16, cls16_rep c hc27, classVal16_of_ne n hne]
    · simp only [not_forall] at he ho
      obtain ⟨i, hi⟩ := he
      obtain ⟨j, hj⟩ := ho
      have hi' : α i % 2 = 1 := by omega
      have hj' : α j % 2 = 0 := by omega
      rw [msum_mixed n hi' hj']
      have h1 : cntP (fun v => v % 2 == 1) α ≠ 0 := by
        rw [Ne, cntP_eq_zero_iff]
        intro h
        have := h i
        simp [hi'] at this
      have h2 : cntP (fun v => v % 2 == 0) α ≠ 0 := by
        rw [Ne, cntP_eq_zero_iff]
        intro h
        have := h j
        simp [hj'] at this
      have hc27 : cls16 α = 27 := by simp only [cls16, cnt8_eq, h1, h2, or_self, if_false]
      rw [hc27, classVal16_mixed]

/-- The class coefficients of a polynomial of degree 16. -/
def coefs16 (P : Poly8) (c : Fin 28) : ℤ := (P.map fun t => if cls16 t.2 = c then t.1 else 0).sum

/-- **The shell sum of a polynomial of degree 16.** -/
theorem sum_peval16 (n : ℕ) (P : Poly8) (hdeg : ∀ t ∈ P, ∑ k, t.2 k = 16) :
    ∑ y ∈ e8ShellDbl n, peval P y = ∑ c, coefs16 P c * classVal16 n c := by
  induction P with
  | nil => simp [peval, coefs16]
  | cons t P ih =>
    have ih' := ih (fun s hs => hdeg s (List.mem_cons_of_mem _ hs))
    have ht := msum_eq_classVal16 n t.2 (hdeg t (List.mem_cons_self))
    simp only [peval, coefs16, List.map_cons, List.sum_cons] at ih' ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih']
    rw [show ∑ y ∈ e8ShellDbl n, mono t.2 y = msum n t.2 from rfl, ht]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The class coefficients in one pass. -/
def coefsL (P : Poly8) : List ℤ := P.foldr (fun t acc => acc.modify (cls16 t.2).val (· + t.1)) (List.replicate 28 0)

theorem coefsL_length (P : Poly8) : (coefsL P).length = 28 := by
  induction P with
  | nil => simp [coefsL]
  | cons t P ih => simp only [coefsL, List.foldr_cons] at ih ⊢; rw [List.length_modify, ih]

theorem coefsL_getD (P : Poly8) (c : Fin 28) : (coefsL P).getD c.val 0 = coefs16 P c := by
  induction P with
  | nil =>
    simp only [coefsL, coefs16, List.foldr_nil, List.map_nil, List.sum_nil]
    rw [List.getD_replicate]
    exact c.isLt
  | cons t P ih =>
    simp only [coefs16, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    simp only [coefsL, List.foldr_cons, List.getD_eq_getElem?_getD, List.getElem?_modify]
    have hl : c.val < (List.foldr (fun t acc => acc.modify (cls16 t.2).val (· + t.1)) (List.replicate 28 0) P).length := by
      have := coefsL_length P; simp only [coefsL] at this; rw [this]; exact c.isLt
    rw [List.getElem?_eq_getElem hl]
    by_cases h : cls16 t.2 = c
    · subst h; simp; ring
    · have h' : (cls16 t.2).val ≠ c.val := fun e => h (Fin.ext e)
      simp [h', h]

theorem sum_twentyeight {M : Type*} [AddCommMonoid M] (f : Fin 28 → M) :
    ∑ c, f c = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 +
      f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

end RH.DimensionVelocity
