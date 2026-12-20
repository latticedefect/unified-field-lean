import Vendor.Whole.Dec20.LisiTriality.Triality

/-!
# Degree-8 shell sums of `E8` by monomial class

On every shell `S_n = e8ShellDbl n` of the doubled `E8` lattice, sums are invariant under permutations of the
coordinates (`sum_comp_perm`) and under negating two coordinates (`sum_flip2`). So the shell sum `msum n α` of a
monomial `∏ yₖ^{αₖ}` of degree 8 depends only on the class of its exponents: it is `0` when the exponents have mixed
parity (`msum_mixed`), and otherwise one of six values `classVal n c`, taken at `y₀⁸`, `y₀⁶y₁²`, `y₀⁴y₁⁴`,
`y₀⁴y₁²y₂²`, `y₀²y₁²y₂²y₃²`, `y₀⋯y₇` (`msum_eq_classVal`). For a polynomial given as a list of monomials, the shell
sum is `∑_c coefs P c · classVal n c` (`sum_peval`), with `coefs` computable.

Why it is here: the degree-8 defect `D(n) = −(3/2) τ(n)` of `RH.E8Anisotropy` at every `n` is a linear relation among
these six values, forced by Lisi's triality (`RH.LisiTriality.sum_e8ShellDbl_tri`), `|y|⁸ = (8n)⁴` on the shell and
the harmonic theta series of `RH.E8Harmonic`.
-/

set_option autoImplicit false

namespace RH.LisiTriality

open Finset RH.GluedGenus RH.E8Anisotropy

/-! ## Permutations of coordinates -/

theorem inE8Dbl_comp_perm {y : Fin 8 → ℤ} (hy : InE8Dbl y) (σ : Equiv.Perm (Fin 8)) : InE8Dbl (y ∘ σ) := by
  obtain ⟨hp, hs⟩ := hy
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [hp (σ i), hp (σ 0)]
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ y]
    exact hs

theorem comp_perm_mem {n : ℕ} {y : Fin 8 → ℤ} (hy : y ∈ e8ShellDbl n) (σ : Equiv.Perm (Fin 8)) :
    y ∘ σ ∈ e8ShellDbl n := by
  rw [mem_e8ShellDbl] at hy ⊢
  refine ⟨inE8Dbl_comp_perm hy.1 σ, ?_⟩
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => y i ^ 2)]
  exact hy.2

/-- Shell sums are invariant under permutations of the coordinates. -/
theorem sum_comp_perm {M : Type*} [AddCommMonoid M] (n : ℕ) (σ : Equiv.Perm (Fin 8)) (f : (Fin 8 → ℤ) → M) :
    ∑ y ∈ e8ShellDbl n, f (y ∘ σ) = ∑ y ∈ e8ShellDbl n, f y := by
  refine Finset.sum_nbij' (fun y => y ∘ σ) (fun y => y ∘ σ.symm) (fun y hy => comp_perm_mem hy σ)
    (fun y hy => comp_perm_mem hy σ.symm) (fun y _ => ?_) (fun y _ => ?_) (fun y _ => rfl)
  · funext i
    simp
  · funext i
    simp

/-! ## Negating two coordinates -/

/-- Negate the coordinates `i` and `j`. -/
def flip2 (i j : Fin 8) (y : Fin 8 → ℤ) : Fin 8 → ℤ := fun k => if k = i ∨ k = j then -y k else y k

theorem flip2_emod_two (i j : Fin 8) (y : Fin 8 → ℤ) (k : Fin 8) : flip2 i j y k % 2 = y k % 2 := by
  unfold flip2
  split_ifs
  · rw [Int.neg_emod_two]
  · rfl

theorem flip2_sq (i j : Fin 8) (y : Fin 8 → ℤ) (k : Fin 8) : flip2 i j y k ^ 2 = y k ^ 2 := by
  unfold flip2
  split_ifs
  · ring
  · rfl

theorem sum_flip2_coord {i j : Fin 8} (hij : i ≠ j) (y : Fin 8 → ℤ) :
    ∑ k, flip2 i j y k = ∑ k, y k - 2 * (y i + y j) := by
  have h : ∀ k, flip2 i j y k = y k - 2 * ((if k = i then y i else 0) + (if k = j then y j else 0)) := by
    intro k
    unfold flip2
    by_cases hi : k = i
    · subst hi
      simp [hij]
      ring
    · by_cases hj : k = j
      · subst hj
        simp [hi]
        ring
      · simp [hi, hj]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem flip2_inE8 {i j : Fin 8} (hij : i ≠ j) {y : Fin 8 → ℤ} (hy : InE8Dbl y) : InE8Dbl (flip2 i j y) := by
  obtain ⟨hp, hs⟩ := hy
  refine ⟨fun k => ?_, ?_⟩
  · rw [flip2_emod_two, flip2_emod_two, hp k]
  · rw [sum_flip2_coord hij]
    have hi := hp i
    have hj := hp j
    omega

theorem flip2_mem {n : ℕ} {i j : Fin 8} (hij : i ≠ j) {y : Fin 8 → ℤ} (hy : y ∈ e8ShellDbl n) :
    flip2 i j y ∈ e8ShellDbl n := by
  rw [mem_e8ShellDbl] at hy ⊢
  refine ⟨flip2_inE8 hij hy.1, ?_⟩
  simp only [flip2_sq]
  exact hy.2

theorem flip2_flip2 (i j : Fin 8) (y : Fin 8 → ℤ) : flip2 i j (flip2 i j y) = y := by
  funext k
  unfold flip2
  split_ifs <;> simp

/-- Shell sums are invariant under negating two coordinates. -/
theorem sum_flip2 {M : Type*} [AddCommMonoid M] (n : ℕ) {i j : Fin 8} (hij : i ≠ j) (f : (Fin 8 → ℤ) → M) :
    ∑ y ∈ e8ShellDbl n, f (flip2 i j y) = ∑ y ∈ e8ShellDbl n, f y :=
  Finset.sum_nbij' (flip2 i j) (flip2 i j) (fun _ hy => flip2_mem hij hy) (fun _ hy => flip2_mem hij hy)
    (fun y _ => flip2_flip2 i j y) (fun y _ => flip2_flip2 i j y) (fun _ _ => rfl)

/-! ## Monomials and their shell sums -/

/-- The monomial `∏ yₖ^{αₖ}`. -/
def mono (α : Fin 8 → ℕ) (y : Fin 8 → ℤ) : ℤ := ∏ k, y k ^ α k

/-- The shell sum of a monomial. -/
def msum (n : ℕ) (α : Fin 8 → ℕ) : ℤ := ∑ y ∈ e8ShellDbl n, mono α y

theorem mono_comp_perm (α : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) (y : Fin 8 → ℤ) :
    mono α (y ∘ σ) = mono (α ∘ σ.symm) y := by
  unfold mono
  rw [← Equiv.prod_comp σ (fun k => y k ^ (α ∘ σ.symm) k)]
  simp

/-- The shell sum of a monomial depends only on its exponents up to permutation. -/
theorem msum_perm (n : ℕ) (α : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) : msum n (α ∘ σ) = msum n α := by
  unfold msum
  rw [← sum_comp_perm n σ.symm (mono α)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mono_comp_perm]
  simp

theorem mono_flip2 {i j : Fin 8} (hij : i ≠ j) (α : Fin 8 → ℕ) (y : Fin 8 → ℤ) :
    mono α (flip2 i j y) = (-1) ^ α i * (-1) ^ α j * mono α y := by
  unfold mono flip2
  have h : ∀ k, (if k = i ∨ k = j then -y k else y k) ^ α k =
      (if k = i ∨ k = j then (-1 : ℤ) ^ α k else 1) * y k ^ α k := by
    intro k
    split_ifs
    · rw [neg_pow]
    · rw [one_mul]
  simp only [h, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hf : Finset.univ.filter (fun k : Fin 8 => k = i ∨ k = j) = {i, j} := by
    ext k
    simp
  rw [hf, Finset.prod_pair hij]

/-- A monomial whose exponents have mixed parity has shell sum `0`. -/
theorem msum_mixed (n : ℕ) {α : Fin 8 → ℕ} {i j : Fin 8} (hi : α i % 2 = 1) (hj : α j % 2 = 0) :
    msum n α = 0 := by
  have hij : i ≠ j := by
    rintro rfl
    omega
  have h := sum_flip2 n hij (mono α)
  simp only [mono_flip2 hij] at h
  have hoi : (-1 : ℤ) ^ α i = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hi)
  have hej : (-1 : ℤ) ^ α j = 1 := Even.neg_one_pow (Nat.even_iff.mpr hj)
  rw [hoi, hej, ← Finset.mul_sum] at h
  unfold msum
  linarith

/-! ## The six classes -/

/-- The number of exponents with property `p`. -/
def cntP (p : ℕ → Bool) (α : Fin 8 → ℕ) : ℕ := ∑ k, if p (α k) then 1 else 0

theorem cntP_perm (p : ℕ → Bool) (α : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) : cntP p (α ∘ σ) = cntP p α :=
  Equiv.sum_comp σ (fun k => if p (α k) then 1 else 0)

/-- The class of an exponent vector of degree 8: `0` for `(8)`, `1` for `(6,2)`, `2` for `(4,4)`, `3` for `(4,2,2)`,
`4` for `(2,2,2,2)`, `5` for `(1,…,1)`, `6` for mixed parity. -/
def cls (α : Fin 8 → ℕ) : Fin 7 :=
  if cntP (fun v => v % 2 == 1) α = 0 then
    if cntP (· == 8) α ≠ 0 then 0
    else if cntP (· == 6) α ≠ 0 then 1
    else if cntP (· == 4) α = 2 then 2
    else if cntP (· == 4) α ≠ 0 then 3
    else 4
  else if cntP (fun v => v % 2 == 0) α = 0 then 5 else 6

theorem cls_perm (α : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) : cls (α ∘ σ) = cls α := by
  simp only [cls, cntP_perm]

/-- The representatives `y₀⁸, y₀⁶y₁², y₀⁴y₁⁴, y₀⁴y₁²y₂², y₀²y₁²y₂²y₃², y₀⋯y₇`. -/
def rep : Fin 7 → Fin 8 → ℕ :=
  ![![8, 0, 0, 0, 0, 0, 0, 0], ![6, 2, 0, 0, 0, 0, 0, 0], ![4, 4, 0, 0, 0, 0, 0, 0], ![4, 2, 2, 0, 0, 0, 0, 0],
    ![2, 2, 2, 2, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- The class values: the shell sums of the representatives, and `0` for mixed parity. -/
def classVal (n : ℕ) (c : Fin 7) : ℤ := if c = 6 then 0 else msum n (rep c)

/-- A monotone even exponent vector of degree 8 is one of the five ascending representatives. -/
theorem sorted_even (b : Fin 8 → ℕ) (hm : Monotone b) (he : ∀ k, b k % 2 = 0) (hs : ∑ k, b k = 8) :
    b = rep 0 ∘ Fin.revPerm ∨ b = rep 1 ∘ Fin.revPerm ∨ b = rep 2 ∘ Fin.revPerm ∨ b = rep 3 ∘ Fin.revPerm ∨
      b = rep 4 ∘ Fin.revPerm := by
  have m01 := hm (show (0 : Fin 8) ≤ 1 by decide)
  have m12 := hm (show (1 : Fin 8) ≤ 2 by decide)
  have m23 := hm (show (2 : Fin 8) ≤ 3 by decide)
  have m34 := hm (show (3 : Fin 8) ≤ 4 by decide)
  have m45 := hm (show (4 : Fin 8) ≤ 5 by decide)
  have m56 := hm (show (5 : Fin 8) ≤ 6 by decide)
  have m67 := hm (show (6 : Fin 8) ≤ 7 by decide)
  have e0 := he 0
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have e4 := he 4
  have e5 := he 5
  have e6 := he 6
  have e7 := he 7
  simp only [Fin.sum_univ_eight] at hs
  have z0 : b 0 = 0 := by omega
  have z1 : b 1 = 0 := by omega
  have z2 : b 2 = 0 := by omega
  have z3 : b 3 = 0 := by omega
  have key : (b 4 = 0 ∧ b 5 = 0 ∧ b 6 = 0 ∧ b 7 = 8) ∨ (b 4 = 0 ∧ b 5 = 0 ∧ b 6 = 2 ∧ b 7 = 6) ∨
      (b 4 = 0 ∧ b 5 = 0 ∧ b 6 = 4 ∧ b 7 = 4) ∨ (b 4 = 0 ∧ b 5 = 2 ∧ b 6 = 2 ∧ b 7 = 4) ∨
      (b 4 = 2 ∧ b 5 = 2 ∧ b 6 = 2 ∧ b 7 = 2) := by
    rcases (by omega : b 4 = 0 ∨ b 4 = 2) with h4 | h4
    · rcases (by omega : b 5 = 0 ∨ b 5 = 2) with h5 | h5
      · rcases (by omega : b 6 = 0 ∨ b 6 = 2 ∨ b 6 = 4) with h6 | h6 | h6
        · left; omega
        · right; left; omega
        · right; right; left; omega
      · right; right; right; left; omega
    · right; right; right; right; omega
  rcases key with ⟨h4, h5, h6, h7⟩ | ⟨h4, h5, h6, h7⟩ | ⟨h4, h5, h6, h7⟩ | ⟨h4, h5, h6, h7⟩ | ⟨h4, h5, h6, h7⟩
  · left; funext k; fin_cases k <;> simp [rep, Fin.revPerm, Fin.rev, *]
  · right; left; funext k; fin_cases k <;> simp [rep, Fin.revPerm, Fin.rev, *]
  · right; right; left; funext k; fin_cases k <;> simp [rep, Fin.revPerm, Fin.rev, *]
  · right; right; right; left; funext k; fin_cases k <;> simp [rep, Fin.revPerm, Fin.rev, *]
  · right; right; right; right; funext k; fin_cases k <;> simp [rep, Fin.revPerm, Fin.rev, *]

theorem msum_rev (n : ℕ) (c : Fin 7) : msum n (rep c ∘ Fin.revPerm) = msum n (rep c) := msum_perm n _ _

theorem classVal_of_ne (n : ℕ) {c : Fin 7} (hc : c ≠ 6) : classVal n c = msum n (rep c) := by
  simp [classVal, hc]

theorem cntP_eq_zero_iff (p : ℕ → Bool) (α : Fin 8 → ℕ) : cntP p α = 0 ↔ ∀ k, p (α k) = false := by
  simp [cntP]

/-- **Every degree-8 monomial's shell sum is its class value.** -/
theorem msum_eq_classVal (n : ℕ) (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 8) : msum n α = classVal n (cls α) := by
  by_cases he : ∀ k, α k % 2 = 0
  · set β := α ∘ Tuple.sort α with hβ
    have hm : Monotone β := Tuple.monotone_sort α
    have hbe : ∀ k, β k % 2 = 0 := fun k => he _
    have hbs : ∑ k, β k = 8 := by
      rw [hβ]
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp (Tuple.sort α) α]
      exact hdeg
    have hM : msum n α = msum n β := (msum_perm n α (Tuple.sort α)).symm
    have hc : cls α = cls β := (cls_perm α (Tuple.sort α)).symm
    rw [hM, hc]
    rcases sorted_even β hm hbe hbs with h | h | h | h | h
    · rw [h, msum_rev, show cls (rep 0 ∘ Fin.revPerm) = 0 by decide, classVal_of_ne n (by decide)]
    · rw [h, msum_rev, show cls (rep 1 ∘ Fin.revPerm) = 1 by decide, classVal_of_ne n (by decide)]
    · rw [h, msum_rev, show cls (rep 2 ∘ Fin.revPerm) = 2 by decide, classVal_of_ne n (by decide)]
    · rw [h, msum_rev, show cls (rep 3 ∘ Fin.revPerm) = 3 by decide, classVal_of_ne n (by decide)]
    · rw [h, msum_rev, show cls (rep 4 ∘ Fin.revPerm) = 4 by decide, classVal_of_ne n (by decide)]
  · by_cases ho : ∀ k, α k % 2 = 1
    · have h1 : α = rep 5 := by
        have o0 := ho 0
        have o1 := ho 1
        have o2 := ho 2
        have o3 := ho 3
        have o4 := ho 4
        have o5 := ho 5
        have o6 := ho 6
        have o7 := ho 7
        simp only [Fin.sum_univ_eight] at hdeg
        funext k
        fin_cases k <;> simp [rep] <;> omega
      rw [h1, show cls (rep 5) = 5 by decide, classVal_of_ne n (by decide)]
    · simp only [not_forall] at he ho
      obtain ⟨i, hi⟩ := he
      obtain ⟨j, hj⟩ := ho
      have hi' : α i % 2 = 1 := by omega
      have hj' : α j % 2 = 0 := by omega
      rw [msum_mixed n hi' hj']
      have hc : cls α = 6 := by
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
        simp only [cls, h1, h2, if_false]
      rw [hc]
      simp [classVal]

/-! ## Polynomials as lists of monomials -/

/-- A polynomial as a list of (coefficient, exponents). -/
abbrev Poly8 := List (ℤ × (Fin 8 → ℕ))

/-- Evaluation. -/
def peval (P : Poly8) (y : Fin 8 → ℤ) : ℤ := (P.map fun t => t.1 * mono t.2 y).sum

/-- The class coefficients of a polynomial. -/
def coefs (P : Poly8) (c : Fin 7) : ℤ := (P.map fun t => if cls t.2 = c then t.1 else 0).sum

/-- **The shell sum of a polynomial of degree 8 is `∑_c coefs P c · classVal n c`.** -/
theorem sum_peval (n : ℕ) (P : Poly8) (hdeg : ∀ t ∈ P, ∑ k, t.2 k = 8) :
    ∑ y ∈ e8ShellDbl n, peval P y = ∑ c, coefs P c * classVal n c := by
  induction P with
  | nil => simp [peval, coefs]
  | cons t P ih =>
    have ih' := ih (fun s hs => hdeg s (List.mem_cons_of_mem _ hs))
    have ht := msum_eq_classVal n t.2 (hdeg t (List.mem_cons_self))
    simp only [peval, coefs, List.map_cons, List.sum_cons] at ih' ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih']
    rw [show ∑ y ∈ e8ShellDbl n, mono t.2 y = msum n t.2 from rfl, ht]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end RH.LisiTriality
