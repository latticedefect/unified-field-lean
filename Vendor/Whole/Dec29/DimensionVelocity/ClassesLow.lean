import Vendor.Whole.Dec29.DimensionVelocity.Classes16
import Vendor.Whole.Dec29.DimensionVelocity.Sixth

/-!
# The shell sums of `E₈` in degrees 2, 4, 6, by monomial class

The machinery of `Classes12.lean` and `Classes16.lean` in degrees 2, 4, 6: the classes (`clsK`, read off `keyv`), the sorting that puts an exponent
vector of one parity onto a representative (`sort_classifyK`), `msum_eq_classValK`, and the relations that fix every class value: the norm,
`|y|^{K−4} Re(y₀ + iy₁)⁴` (zero, `sum_RE4`), in degree 10 `|y|² Re(y₀ + iy₁)⁸` (`relH`, Ramanujan's `τ`), and triality (`sum_e8ShellDbl_tri`).
`Re(y₀ + iy₁)^{4m+2}` has no class part, so degrees 6 and 10 need no harmonic theta series of their own.

**`classValK_closed`**: every class value is `κ_K · Π(αᵢ − 1)!! · |S_n| · n^{K/2}`, the round sphere's moments, plus in degree 10 a multiple of
`n τ(n)`. **`prodg_eqK`**: the product `Π(αᵢ − 1)!!` depends only on the class.

Used by name: `cnt8`, `cnt8_eq`, `pmulL`, `pscale`, `peval_pmulL`, `peval_append`, `peval_pscale`, `deg_pmulL`, `deg_append`, `deg_pscale`, `SA0` … `SA5`,
`SB0` … `SB5`, `RE4`, `RE4_deg`, `shell_norm` (`Classes12.lean`); `keyv`, `keyv_perm` (`Classes16.lean`); `sum_RE4` (`Sixth.lean`); `tauQ`, `tauQ_eq`
(`Ramanujan.lean`); `msum`, `mono`, `msum_perm`, `msum_mixed`, `cntP_perm`, `cntP_eq_zero_iff`, `PRe`, `PRe_deg`, `relH`, `sum_e8ShellDbl_tri`,
`two_mul_tri_explicit` (`RH.LisiTriality`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace RH.DimensionVelocity

open Finset RH.GluedGenus RH.E8Anisotropy RH.LisiTriality

/-! ## The sphere's moments in one variable -/

/-- `(j − 1)!!` for even `j ≤ 10`, `0` for odd `j`: the one-variable moments of the round sphere, up to scale. -/
def gq (j : ℕ) : ℚ := [1, 0, 1, 0, 3, 0, 15, 0, 105, 0, 945, 0].getD j 0

theorem gq_odd {j : ℕ} (h : j % 2 = 1) : gq j = 0 := by
  rcases Nat.lt_or_ge j 12 with hj | hj
  · interval_cases j <;> simp_all [gq]
  · exact List.getD_eq_default _ _ (by simp; omega)

/-! ## Degree 2 -/

/-- The class of an exponent vector of degree 2; `1` for mixed parity. -/
def cls2 (α : Fin 8 → ℕ) : Fin 2 :=
  if cnt8 (fun v => v % 2 == 1) α = 0 ∨ cnt8 (fun v => v % 2 == 0) α = 0 then
    if keyv α = 88 then 0
    else 1
  else 1

theorem cls2_perm (α : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) : cls2 (α ∘ σ) = cls2 α := by
  simp only [cls2, cnt8_eq, cntP_perm, keyv_perm]

/-- The representatives. -/
def rep2 : Fin 2 → Fin 8 → ℕ :=
  ![![2, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- The class values. -/
def classVal2 (n : ℕ) (c : Fin 2) : ℤ := if c = 1 then 0 else msum n (rep2 c)

theorem classVal2_of_ne (n : ℕ) {c : Fin 2} (hc : c ≠ 1) : classVal2 n c = msum n (rep2 c) := by
  simp [classVal2, hc]

theorem classVal2_mixed (n : ℕ) : classVal2 n 1 = 0 := by simp [classVal2]

theorem sorted_even2 (b : Fin 8 → ℕ) (hm : Monotone b) (hp : ∀ k, b k % 2 = 0) (hs : ∑ k, b k = 2) :
    ∃ c : Fin 2, c.val < 1 ∧ b = rep2 c ∘ Fin.revPerm := by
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
  have h0 : b 0 = 0 := by omega
  have h1 : b 1 = 0 := by omega
  have h2 : b 2 = 0 := by omega
  have h3 : b 3 = 0 := by omega
  have h4 : b 4 = 0 := by omega
  have h5 : b 5 = 0 := by omega
  have h6 : b 6 = 0 := by omega
  have h7 : b 7 = 2 := by omega
  exact ⟨0, by decide, by funext k; fin_cases k <;> simp [rep2, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩

theorem not_all_odd2 (b : Fin 8 → ℕ) (hp : ∀ k, b k % 2 = 1) (hs : ∑ k, b k = 2) : False := by
  have o0 := hp 0
  have o1 := hp 1
  have o2 := hp 2
  have o3 := hp 3
  have o4 := hp 4
  have o5 := hp 5
  have o6 := hp 6
  have o7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  omega

theorem cls2_rep (c : Fin 2) (hc : c.val < 1) : cls2 (rep2 c ∘ Fin.revPerm) = c := by
  fin_cases c <;> simp at hc <;> decide

theorem lt_of_ne2 {c : Fin 2} (h : c ≠ 1) : c.val < 1 := by
  revert h; fin_cases c <;> decide

/-- **Sorting an exponent vector of degree 2**: all of one parity, it is a permutation of a representative. -/
theorem sort_classify2 (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 2) (hpar : (∀ k, α k % 2 = 0) ∨ ∀ k, α k % 2 = 1) :
    ∃ c : Fin 2, c ≠ 1 ∧ α ∘ Tuple.sort α = rep2 c ∘ Fin.revPerm := by
  set β := α ∘ Tuple.sort α with hβ
  have hm : Monotone β := Tuple.monotone_sort α
  have hbs : ∑ k, β k = 2 := by
    rw [hβ]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sort α) α]
    exact hdeg
  rcases hpar with he | ho
  · obtain ⟨c, hc, h⟩ := sorted_even2 β hm (fun k => he _) hbs
    have hne : c ≠ 1 := fun h' => by rw [h'] at hc; simp at hc
    exact ⟨c, hne, h⟩
  · exact (not_all_odd2 β (fun k => ho _) hbs).elim

theorem cls2_mixed {α : Fin 8 → ℕ} {i j : Fin 8} (hi : α i % 2 = 1) (hj : α j % 2 = 0) : cls2 α = 1 := by
  have h1 : cntP (fun v => v % 2 == 1) α ≠ 0 := by
    rw [Ne, cntP_eq_zero_iff]
    intro h
    have := h i
    simp [hi] at this
  have h2 : cntP (fun v => v % 2 == 0) α ≠ 0 := by
    rw [Ne, cntP_eq_zero_iff]
    intro h
    have := h j
    simp [hj] at this
  simp only [cls2, cnt8_eq, h1, h2, or_self, if_false]

theorem parity_cases2 (α : Fin 8 → ℕ) :
    ((∀ k, α k % 2 = 0) ∨ ∀ k, α k % 2 = 1) ∨ ∃ i j, α i % 2 = 1 ∧ α j % 2 = 0 := by
  by_cases he : ∀ k, α k % 2 = 0
  · exact Or.inl (Or.inl he)
  by_cases ho : ∀ k, α k % 2 = 1
  · exact Or.inl (Or.inr ho)
  push_neg at he ho
  obtain ⟨i, hi⟩ := he
  obtain ⟨j, hj⟩ := ho
  exact Or.inr ⟨i, j, by omega, by omega⟩

/-- **Every degree-2 monomial's shell sum is its class value.** -/
theorem msum_eq_classVal2 (n : ℕ) (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 2) : msum n α = classVal2 n (cls2 α) := by
  rcases parity_cases2 α with hpar | ⟨i, j, hi, hj⟩
  · obtain ⟨c, hne, h⟩ := sort_classify2 α hdeg hpar
    have hM : msum n α = msum n (α ∘ Tuple.sort α) := (msum_perm n α (Tuple.sort α)).symm
    have hc : cls2 α = cls2 (α ∘ Tuple.sort α) := (cls2_perm α (Tuple.sort α)).symm
    rw [hM, hc, h, msum_perm, cls2_rep c (lt_of_ne2 hne), classVal2_of_ne n hne]
  · rw [msum_mixed n hi hj, cls2_mixed hi hj, classVal2_mixed]

/-- `Π_i (α_i − 1)!!` on the representatives (`0` with an odd exponent). -/
def gtab2 : Fin 2 → ℚ := ![1, 0]

/-- **The product `Π_i (α_i − 1)!!` depends only on the class.** -/
theorem prodg_eq2 (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 2) : ∏ i, gq (α i) = gtab2 (cls2 α) := by
  rcases parity_cases2 α with hpar | ⟨i, j, hi, hj⟩
  · obtain ⟨c, hne, h⟩ := sort_classify2 α hdeg hpar
    have hP : ∏ i, gq (α i) = ∏ i, gq ((α ∘ Tuple.sort α) i) := (Equiv.prod_comp (Tuple.sort α) (fun i => gq (α i))).symm
    have hc : cls2 α = cls2 (α ∘ Tuple.sort α) := (cls2_perm α (Tuple.sort α)).symm
    rw [hP, hc, h, cls2_rep c (lt_of_ne2 hne)]
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp Fin.revPerm (fun i => gq (rep2 c i))]
    fin_cases c <;> simp [rep2, gtab2, gq, Fin.prod_univ_eight] at hne ⊢ <;> norm_num
  · rw [cls2_mixed hi hj]
    simp only [gtab2]
    have h0 : gq (α i) = 0 := gq_odd hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0

/-- The class coefficients of a polynomial of degree 2. -/
def coefs2 (P : Poly8) (c : Fin 2) : ℤ := (P.map fun t => if cls2 t.2 = c then t.1 else 0).sum

theorem sum_peval2 (n : ℕ) (P : Poly8) (hdeg : ∀ t ∈ P, ∑ k, t.2 k = 2) :
    ∑ y ∈ e8ShellDbl n, peval P y = ∑ c, coefs2 P c * classVal2 n c := by
  induction P with
  | nil => simp [peval, coefs2]
  | cons t P ih =>
    have ih' := ih (fun s hs => hdeg s (List.mem_cons_of_mem _ hs))
    have ht := msum_eq_classVal2 n t.2 (hdeg t (List.mem_cons_self))
    simp only [peval, coefs2, List.map_cons, List.sum_cons] at ih' ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih']
    rw [show ∑ y ∈ e8ShellDbl n, mono t.2 y = msum n t.2 from rfl, ht]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ### The relations -/

/-- `|y|^2`, block by block. -/
def NL2 : Poly8 := pscale 1 (pmulL SA0 SB1) ++ pscale 1 (pmulL SA1 SB0)

theorem NL2_eval (y : Fin 8 → ℤ) : peval NL2 y = (∑ i, y i ^ 2) ^ 1 := by
  simp only [NL2, peval_append, peval_pscale, peval_pmulL, SA0_eval, SB0_eval, SA1_eval, SB1_eval, Fin.sum_univ_eight]
  ring

theorem NL2_deg : ∀ t ∈ NL2, ∑ k, t.2 k = 2 := by
  unfold NL2
  repeat' first
    | refine deg_append ?_ ?_
    | exact deg_pscale _ (deg_pmulL SA0_deg SB1_deg)
    | exact deg_pscale _ (deg_pmulL SA1_deg SB0_deg)

theorem coefs2_N : coefs2 (NL2) = ![8, 0] := by decide +kernel

theorem rel2_N (n : ℕ) : ∑ y ∈ e8ShellDbl n, peval (NL2) y = (e8ShellDbl n).card * (8 * n) ^ 1 := by
  rw [Finset.sum_congr rfl fun y hy => by rw [NL2_eval, shell_norm hy], Finset.sum_const, nsmul_eq_mul]

/-- `κ` for degree 2: the round part of every class is `κ · Π(αᵢ − 1)!! · |S_n| · n^1`. -/
def κ2 : ℚ := 1

/-- **Every degree-2 class value on every shell** is round. -/
theorem classVal2_closed (n : ℕ) (c : Fin 2) : (classVal2 n c : ℚ) = (κ2 * gtab2 c) * (e8ShellDbl n).card * n ^ 1 := by
  have eN : (8) * classVal2 n 0 + (0) * classVal2 n 1 = (e8ShellDbl n).card * (8 * n) ^ 1 := by
    have h := sum_peval2 n _ (NL2_deg)
    rw [rel2_N, coefs2_N, Fin.sum_univ_two] at h
    exact h.symm
  rw [classVal2_mixed] at eN
  have qN := congrArg (Int.cast : ℤ → ℚ) eN
  push_cast at qN
  fin_cases c
  · simp only [κ2, gtab2]
    push_cast
    linear_combination ((1 / 8) : ℚ) * qN
  · simp [κ2, gtab2, classVal2_mixed]

/-! ## Degree 4 -/

/-- The class of an exponent vector of degree 4; `2` for mixed parity. -/
def cls4 (α : Fin 8 → ℕ) : Fin 3 :=
  if cnt8 (fun v => v % 2 == 1) α = 0 ∨ cnt8 (fun v => v % 2 == 0) α = 0 then
    if keyv α = 6568 then 0
    else if keyv α = 168 then 1
    else 2
  else 2

theorem cls4_perm (α : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) : cls4 (α ∘ σ) = cls4 α := by
  simp only [cls4, cnt8_eq, cntP_perm, keyv_perm]

/-- The representatives. -/
def rep4 : Fin 3 → Fin 8 → ℕ :=
  ![![4, 0, 0, 0, 0, 0, 0, 0],
    ![2, 2, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- The class values. -/
def classVal4 (n : ℕ) (c : Fin 3) : ℤ := if c = 2 then 0 else msum n (rep4 c)

theorem classVal4_of_ne (n : ℕ) {c : Fin 3} (hc : c ≠ 2) : classVal4 n c = msum n (rep4 c) := by
  simp [classVal4, hc]

theorem classVal4_mixed (n : ℕ) : classVal4 n 2 = 0 := by simp [classVal4]

theorem sorted_even4 (b : Fin 8 → ℕ) (hm : Monotone b) (hp : ∀ k, b k % 2 = 0) (hs : ∑ k, b k = 4) :
    ∃ c : Fin 3, c.val < 2 ∧ b = rep4 c ∘ Fin.revPerm := by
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
  have h0 : b 0 = 0 := by omega
  have h1 : b 1 = 0 := by omega
  have h2 : b 2 = 0 := by omega
  have h3 : b 3 = 0 := by omega
  have h4 : b 4 = 0 := by omega
  have h5 : b 5 = 0 := by omega
  rcases (by omega : b 6 = 0 ∨ b 6 = 2) with h6 | h6
  · have h7 : b 7 = 4 := by omega
    exact ⟨0, by decide, by funext k; fin_cases k <;> simp [rep4, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
  · have h7 : b 7 = 2 := by omega
    exact ⟨1, by decide, by funext k; fin_cases k <;> simp [rep4, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩

theorem not_all_odd4 (b : Fin 8 → ℕ) (hp : ∀ k, b k % 2 = 1) (hs : ∑ k, b k = 4) : False := by
  have o0 := hp 0
  have o1 := hp 1
  have o2 := hp 2
  have o3 := hp 3
  have o4 := hp 4
  have o5 := hp 5
  have o6 := hp 6
  have o7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  omega

theorem cls4_rep (c : Fin 3) (hc : c.val < 2) : cls4 (rep4 c ∘ Fin.revPerm) = c := by
  fin_cases c <;> simp at hc <;> decide

theorem lt_of_ne4 {c : Fin 3} (h : c ≠ 2) : c.val < 2 := by
  revert h; fin_cases c <;> decide

/-- **Sorting an exponent vector of degree 4**: all of one parity, it is a permutation of a representative. -/
theorem sort_classify4 (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 4) (hpar : (∀ k, α k % 2 = 0) ∨ ∀ k, α k % 2 = 1) :
    ∃ c : Fin 3, c ≠ 2 ∧ α ∘ Tuple.sort α = rep4 c ∘ Fin.revPerm := by
  set β := α ∘ Tuple.sort α with hβ
  have hm : Monotone β := Tuple.monotone_sort α
  have hbs : ∑ k, β k = 4 := by
    rw [hβ]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sort α) α]
    exact hdeg
  rcases hpar with he | ho
  · obtain ⟨c, hc, h⟩ := sorted_even4 β hm (fun k => he _) hbs
    have hne : c ≠ 2 := fun h' => by rw [h'] at hc; simp at hc
    exact ⟨c, hne, h⟩
  · exact (not_all_odd4 β (fun k => ho _) hbs).elim

theorem cls4_mixed {α : Fin 8 → ℕ} {i j : Fin 8} (hi : α i % 2 = 1) (hj : α j % 2 = 0) : cls4 α = 2 := by
  have h1 : cntP (fun v => v % 2 == 1) α ≠ 0 := by
    rw [Ne, cntP_eq_zero_iff]
    intro h
    have := h i
    simp [hi] at this
  have h2 : cntP (fun v => v % 2 == 0) α ≠ 0 := by
    rw [Ne, cntP_eq_zero_iff]
    intro h
    have := h j
    simp [hj] at this
  simp only [cls4, cnt8_eq, h1, h2, or_self, if_false]

theorem parity_cases4 (α : Fin 8 → ℕ) :
    ((∀ k, α k % 2 = 0) ∨ ∀ k, α k % 2 = 1) ∨ ∃ i j, α i % 2 = 1 ∧ α j % 2 = 0 := by
  by_cases he : ∀ k, α k % 2 = 0
  · exact Or.inl (Or.inl he)
  by_cases ho : ∀ k, α k % 2 = 1
  · exact Or.inl (Or.inr ho)
  push_neg at he ho
  obtain ⟨i, hi⟩ := he
  obtain ⟨j, hj⟩ := ho
  exact Or.inr ⟨i, j, by omega, by omega⟩

/-- **Every degree-4 monomial's shell sum is its class value.** -/
theorem msum_eq_classVal4 (n : ℕ) (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 4) : msum n α = classVal4 n (cls4 α) := by
  rcases parity_cases4 α with hpar | ⟨i, j, hi, hj⟩
  · obtain ⟨c, hne, h⟩ := sort_classify4 α hdeg hpar
    have hM : msum n α = msum n (α ∘ Tuple.sort α) := (msum_perm n α (Tuple.sort α)).symm
    have hc : cls4 α = cls4 (α ∘ Tuple.sort α) := (cls4_perm α (Tuple.sort α)).symm
    rw [hM, hc, h, msum_perm, cls4_rep c (lt_of_ne4 hne), classVal4_of_ne n hne]
  · rw [msum_mixed n hi hj, cls4_mixed hi hj, classVal4_mixed]

/-- `Π_i (α_i − 1)!!` on the representatives (`0` with an odd exponent). -/
def gtab4 : Fin 3 → ℚ := ![3, 1, 0]

/-- **The product `Π_i (α_i − 1)!!` depends only on the class.** -/
theorem prodg_eq4 (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 4) : ∏ i, gq (α i) = gtab4 (cls4 α) := by
  rcases parity_cases4 α with hpar | ⟨i, j, hi, hj⟩
  · obtain ⟨c, hne, h⟩ := sort_classify4 α hdeg hpar
    have hP : ∏ i, gq (α i) = ∏ i, gq ((α ∘ Tuple.sort α) i) := (Equiv.prod_comp (Tuple.sort α) (fun i => gq (α i))).symm
    have hc : cls4 α = cls4 (α ∘ Tuple.sort α) := (cls4_perm α (Tuple.sort α)).symm
    rw [hP, hc, h, cls4_rep c (lt_of_ne4 hne)]
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp Fin.revPerm (fun i => gq (rep4 c i))]
    fin_cases c <;> simp [rep4, gtab4, gq, Fin.prod_univ_eight] at hne ⊢ <;> norm_num
  · rw [cls4_mixed hi hj]
    simp only [gtab4]
    have h0 : gq (α i) = 0 := gq_odd hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0

/-- The class coefficients of a polynomial of degree 4. -/
def coefs4 (P : Poly8) (c : Fin 3) : ℤ := (P.map fun t => if cls4 t.2 = c then t.1 else 0).sum

theorem sum_peval4 (n : ℕ) (P : Poly8) (hdeg : ∀ t ∈ P, ∑ k, t.2 k = 4) :
    ∑ y ∈ e8ShellDbl n, peval P y = ∑ c, coefs4 P c * classVal4 n c := by
  induction P with
  | nil => simp [peval, coefs4]
  | cons t P ih =>
    have ih' := ih (fun s hs => hdeg s (List.mem_cons_of_mem _ hs))
    have ht := msum_eq_classVal4 n t.2 (hdeg t (List.mem_cons_self))
    simp only [peval, coefs4, List.map_cons, List.sum_cons] at ih' ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih']
    rw [show ∑ y ∈ e8ShellDbl n, mono t.2 y = msum n t.2 from rfl, ht]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ### The relations -/

/-- `|y|^4`, block by block. -/
def NL4 : Poly8 := pscale 1 (pmulL SA0 SB2) ++ pscale 2 (pmulL SA1 SB1) ++ pscale 1 (pmulL SA2 SB0)

theorem NL4_eval (y : Fin 8 → ℤ) : peval NL4 y = (∑ i, y i ^ 2) ^ 2 := by
  simp only [NL4, peval_append, peval_pscale, peval_pmulL, SA0_eval, SB0_eval, SA1_eval, SB1_eval, SA2_eval, SB2_eval, Fin.sum_univ_eight]
  ring

theorem NL4_deg : ∀ t ∈ NL4, ∑ k, t.2 k = 4 := by
  unfold NL4
  repeat' first
    | refine deg_append ?_ ?_
    | exact deg_pscale _ (deg_pmulL SA0_deg SB2_deg)
    | exact deg_pscale _ (deg_pmulL SA1_deg SB1_deg)
    | exact deg_pscale _ (deg_pmulL SA2_deg SB0_deg)

theorem coefs4_N : coefs4 (NL4) = ![8, 56, 0] := by decide +kernel

theorem rel4_N (n : ℕ) : ∑ y ∈ e8ShellDbl n, peval (NL4) y = (e8ShellDbl n).card * (8 * n) ^ 2 := by
  rw [Finset.sum_congr rfl fun y hy => by rw [NL4_eval, shell_norm hy], Finset.sum_const, nsmul_eq_mul]

theorem coefs4_H4 : coefs4 (RE4) = ![2, -6, 0] := by decide +kernel

theorem rel4_H4 (n : ℕ) : ∑ y ∈ e8ShellDbl n, peval (RE4) y = 0 := by
  exact sum_RE4 n

/-- `κ` for degree 4: the round part of every class is `κ · Π(αᵢ − 1)!! · |S_n| · n^2`. -/
def κ4 : ℚ := (4 / 5)

/-- **Every degree-4 class value on every shell** is round. -/
theorem classVal4_closed (n : ℕ) (c : Fin 3) : (classVal4 n c : ℚ) = (κ4 * gtab4 c) * (e8ShellDbl n).card * n ^ 2 := by
  have eN : (8) * classVal4 n 0 + (56) * classVal4 n 1 + (0) * classVal4 n 2 = (e8ShellDbl n).card * (8 * n) ^ 2 := by
    have h := sum_peval4 n _ (NL4_deg)
    rw [rel4_N, coefs4_N, Fin.sum_univ_three] at h
    exact h.symm
  have eH4 : (2) * classVal4 n 0 + (-6) * classVal4 n 1 + (0) * classVal4 n 2 = 0 := by
    have h := sum_peval4 n _ (RE4_deg)
    rw [rel4_H4, coefs4_H4, Fin.sum_univ_three] at h
    exact h.symm
  rw [classVal4_mixed] at eN
  have qN := congrArg (Int.cast : ℤ → ℚ) eN
  push_cast at qN
  rw [classVal4_mixed] at eH4
  have qH4 := congrArg (Int.cast : ℤ → ℚ) eH4
  push_cast at qH4
  fin_cases c
  · simp only [κ4, gtab4]
    push_cast
    linear_combination ((3 / 80) : ℚ) * qN + ((7 / 20) : ℚ) * qH4
  · simp only [κ4, gtab4]
    push_cast
    linear_combination ((1 / 80) : ℚ) * qN + ((-1 / 20) : ℚ) * qH4
  · simp [κ4, gtab4, classVal4_mixed]

/-! ## Degree 6 -/

/-- The class of an exponent vector of degree 6; `3` for mixed parity. -/
def cls6 (α : Fin 8 → ℕ) : Fin 4 :=
  if cnt8 (fun v => v % 2 == 1) α = 0 ∨ cnt8 (fun v => v % 2 == 0) α = 0 then
    if keyv α = 531448 then 0
    else if keyv α = 6648 then 1
    else if keyv α = 248 then 2
    else 3
  else 3

theorem cls6_perm (α : Fin 8 → ℕ) (σ : Equiv.Perm (Fin 8)) : cls6 (α ∘ σ) = cls6 α := by
  simp only [cls6, cnt8_eq, cntP_perm, keyv_perm]

/-- The representatives. -/
def rep6 : Fin 4 → Fin 8 → ℕ :=
  ![![6, 0, 0, 0, 0, 0, 0, 0],
    ![4, 2, 0, 0, 0, 0, 0, 0],
    ![2, 2, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- The class values. -/
def classVal6 (n : ℕ) (c : Fin 4) : ℤ := if c = 3 then 0 else msum n (rep6 c)

theorem classVal6_of_ne (n : ℕ) {c : Fin 4} (hc : c ≠ 3) : classVal6 n c = msum n (rep6 c) := by
  simp [classVal6, hc]

theorem classVal6_mixed (n : ℕ) : classVal6 n 3 = 0 := by simp [classVal6]

theorem sorted_even6 (b : Fin 8 → ℕ) (hm : Monotone b) (hp : ∀ k, b k % 2 = 0) (hs : ∑ k, b k = 6) :
    ∃ c : Fin 4, c.val < 3 ∧ b = rep6 c ∘ Fin.revPerm := by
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
  have h0 : b 0 = 0 := by omega
  have h1 : b 1 = 0 := by omega
  have h2 : b 2 = 0 := by omega
  have h3 : b 3 = 0 := by omega
  have h4 : b 4 = 0 := by omega
  rcases (by omega : b 5 = 0 ∨ b 5 = 2) with h5 | h5
  · rcases (by omega : b 6 = 0 ∨ b 6 = 2) with h6 | h6
    · have h7 : b 7 = 6 := by omega
      exact ⟨0, by decide, by funext k; fin_cases k <;> simp [rep6, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
    · have h7 : b 7 = 4 := by omega
      exact ⟨1, by decide, by funext k; fin_cases k <;> simp [rep6, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩
  · have h6 : b 6 = 2 := by omega
    have h7 : b 7 = 2 := by omega
    exact ⟨2, by decide, by funext k; fin_cases k <;> simp [rep6, Fin.revPerm, Fin.rev, h0, h1, h2, h3, h4, h5, h6, h7]⟩

theorem not_all_odd6 (b : Fin 8 → ℕ) (hp : ∀ k, b k % 2 = 1) (hs : ∑ k, b k = 6) : False := by
  have o0 := hp 0
  have o1 := hp 1
  have o2 := hp 2
  have o3 := hp 3
  have o4 := hp 4
  have o5 := hp 5
  have o6 := hp 6
  have o7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  omega

theorem cls6_rep (c : Fin 4) (hc : c.val < 3) : cls6 (rep6 c ∘ Fin.revPerm) = c := by
  fin_cases c <;> simp at hc <;> decide

theorem lt_of_ne6 {c : Fin 4} (h : c ≠ 3) : c.val < 3 := by
  revert h; fin_cases c <;> decide

/-- **Sorting an exponent vector of degree 6**: all of one parity, it is a permutation of a representative. -/
theorem sort_classify6 (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 6) (hpar : (∀ k, α k % 2 = 0) ∨ ∀ k, α k % 2 = 1) :
    ∃ c : Fin 4, c ≠ 3 ∧ α ∘ Tuple.sort α = rep6 c ∘ Fin.revPerm := by
  set β := α ∘ Tuple.sort α with hβ
  have hm : Monotone β := Tuple.monotone_sort α
  have hbs : ∑ k, β k = 6 := by
    rw [hβ]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sort α) α]
    exact hdeg
  rcases hpar with he | ho
  · obtain ⟨c, hc, h⟩ := sorted_even6 β hm (fun k => he _) hbs
    have hne : c ≠ 3 := fun h' => by rw [h'] at hc; simp at hc
    exact ⟨c, hne, h⟩
  · exact (not_all_odd6 β (fun k => ho _) hbs).elim

theorem cls6_mixed {α : Fin 8 → ℕ} {i j : Fin 8} (hi : α i % 2 = 1) (hj : α j % 2 = 0) : cls6 α = 3 := by
  have h1 : cntP (fun v => v % 2 == 1) α ≠ 0 := by
    rw [Ne, cntP_eq_zero_iff]
    intro h
    have := h i
    simp [hi] at this
  have h2 : cntP (fun v => v % 2 == 0) α ≠ 0 := by
    rw [Ne, cntP_eq_zero_iff]
    intro h
    have := h j
    simp [hj] at this
  simp only [cls6, cnt8_eq, h1, h2, or_self, if_false]

theorem parity_cases6 (α : Fin 8 → ℕ) :
    ((∀ k, α k % 2 = 0) ∨ ∀ k, α k % 2 = 1) ∨ ∃ i j, α i % 2 = 1 ∧ α j % 2 = 0 := by
  by_cases he : ∀ k, α k % 2 = 0
  · exact Or.inl (Or.inl he)
  by_cases ho : ∀ k, α k % 2 = 1
  · exact Or.inl (Or.inr ho)
  push_neg at he ho
  obtain ⟨i, hi⟩ := he
  obtain ⟨j, hj⟩ := ho
  exact Or.inr ⟨i, j, by omega, by omega⟩

/-- **Every degree-6 monomial's shell sum is its class value.** -/
theorem msum_eq_classVal6 (n : ℕ) (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 6) : msum n α = classVal6 n (cls6 α) := by
  rcases parity_cases6 α with hpar | ⟨i, j, hi, hj⟩
  · obtain ⟨c, hne, h⟩ := sort_classify6 α hdeg hpar
    have hM : msum n α = msum n (α ∘ Tuple.sort α) := (msum_perm n α (Tuple.sort α)).symm
    have hc : cls6 α = cls6 (α ∘ Tuple.sort α) := (cls6_perm α (Tuple.sort α)).symm
    rw [hM, hc, h, msum_perm, cls6_rep c (lt_of_ne6 hne), classVal6_of_ne n hne]
  · rw [msum_mixed n hi hj, cls6_mixed hi hj, classVal6_mixed]

/-- `Π_i (α_i − 1)!!` on the representatives (`0` with an odd exponent). -/
def gtab6 : Fin 4 → ℚ := ![15, 3, 1, 0]

/-- **The product `Π_i (α_i − 1)!!` depends only on the class.** -/
theorem prodg_eq6 (α : Fin 8 → ℕ) (hdeg : ∑ k, α k = 6) : ∏ i, gq (α i) = gtab6 (cls6 α) := by
  rcases parity_cases6 α with hpar | ⟨i, j, hi, hj⟩
  · obtain ⟨c, hne, h⟩ := sort_classify6 α hdeg hpar
    have hP : ∏ i, gq (α i) = ∏ i, gq ((α ∘ Tuple.sort α) i) := (Equiv.prod_comp (Tuple.sort α) (fun i => gq (α i))).symm
    have hc : cls6 α = cls6 (α ∘ Tuple.sort α) := (cls6_perm α (Tuple.sort α)).symm
    rw [hP, hc, h, cls6_rep c (lt_of_ne6 hne)]
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp Fin.revPerm (fun i => gq (rep6 c i))]
    fin_cases c <;> simp [rep6, gtab6, gq, Fin.prod_univ_eight] at hne ⊢ <;> norm_num
  · rw [cls6_mixed hi hj]
    simp only [gtab6]
    have h0 : gq (α i) = 0 := gq_odd hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0

/-- The class coefficients of a polynomial of degree 6. -/
def coefs6 (P : Poly8) (c : Fin 4) : ℤ := (P.map fun t => if cls6 t.2 = c then t.1 else 0).sum

theorem sum_peval6 (n : ℕ) (P : Poly8) (hdeg : ∀ t ∈ P, ∑ k, t.2 k = 6) :
    ∑ y ∈ e8ShellDbl n, peval P y = ∑ c, coefs6 P c * classVal6 n c := by
  induction P with
  | nil => simp [peval, coefs6]
  | cons t P ih =>
    have ih' := ih (fun s hs => hdeg s (List.mem_cons_of_mem _ hs))
    have ht := msum_eq_classVal6 n t.2 (hdeg t (List.mem_cons_self))
    simp only [peval, coefs6, List.map_cons, List.sum_cons] at ih' ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih']
    rw [show ∑ y ∈ e8ShellDbl n, mono t.2 y = msum n t.2 from rfl, ht]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ### The relations -/

/-- `|y|^6`, block by block. -/
def NL6 : Poly8 := pscale 1 (pmulL SA0 SB3) ++ pscale 3 (pmulL SA1 SB2) ++ pscale 3 (pmulL SA2 SB1) ++ pscale 1 (pmulL SA3 SB0)

theorem NL6_eval (y : Fin 8 → ℤ) : peval NL6 y = (∑ i, y i ^ 2) ^ 3 := by
  simp only [NL6, peval_append, peval_pscale, peval_pmulL, SA0_eval, SB0_eval, SA1_eval, SB1_eval, SA2_eval, SB2_eval, SA3_eval, SB3_eval, Fin.sum_univ_eight]
  ring

theorem NL6_deg : ∀ t ∈ NL6, ∑ k, t.2 k = 6 := by
  unfold NL6
  repeat' first
    | refine deg_append ?_ ?_
    | exact deg_pscale _ (deg_pmulL SA0_deg SB3_deg)
    | exact deg_pscale _ (deg_pmulL SA1_deg SB2_deg)
    | exact deg_pscale _ (deg_pmulL SA2_deg SB1_deg)
    | exact deg_pscale _ (deg_pmulL SA3_deg SB0_deg)

/-- `|y|^2`. -/
def NM6 : Poly8 := pscale 1 (pmulL SA0 SB1) ++ pscale 1 (pmulL SA1 SB0)

theorem NM6_eval (y : Fin 8 → ℤ) : peval NM6 y = (∑ i, y i ^ 2) ^ 1 := by
  simp only [NM6, peval_append, peval_pscale, peval_pmulL, SA0_eval, SB0_eval, SA1_eval, SB1_eval, Fin.sum_univ_eight]
  ring

theorem NM6_deg : ∀ t ∈ NM6, ∑ k, t.2 k = 2 := by
  unfold NM6
  repeat' first
    | refine deg_append ?_ ?_
    | exact deg_pscale _ (deg_pmulL SA0_deg SB1_deg)
    | exact deg_pscale _ (deg_pmulL SA1_deg SB0_deg)

/-- `1` -/
def W6_1a : Poly8 := [(1, ![0, 0, 0, 0, 0, 0, 0, 0])]

/-- `(-y 4 - y 5 - y 6 + y 7) ^ 6` -/
def W6_1b : Poly8 := [(1, ![0, 0, 0, 0, 6, 0, 0, 0]),
  (6, ![0, 0, 0, 0, 5, 1, 0, 0]),
  (6, ![0, 0, 0, 0, 5, 0, 1, 0]),
  (-6, ![0, 0, 0, 0, 5, 0, 0, 1]),
  (15, ![0, 0, 0, 0, 4, 2, 0, 0]),
  (30, ![0, 0, 0, 0, 4, 1, 1, 0]),
  (-30, ![0, 0, 0, 0, 4, 1, 0, 1]),
  (15, ![0, 0, 0, 0, 4, 0, 2, 0]),
  (-30, ![0, 0, 0, 0, 4, 0, 1, 1]),
  (15, ![0, 0, 0, 0, 4, 0, 0, 2]),
  (20, ![0, 0, 0, 0, 3, 3, 0, 0]),
  (60, ![0, 0, 0, 0, 3, 2, 1, 0]),
  (-60, ![0, 0, 0, 0, 3, 2, 0, 1]),
  (60, ![0, 0, 0, 0, 3, 1, 2, 0]),
  (-120, ![0, 0, 0, 0, 3, 1, 1, 1]),
  (60, ![0, 0, 0, 0, 3, 1, 0, 2]),
  (20, ![0, 0, 0, 0, 3, 0, 3, 0]),
  (-60, ![0, 0, 0, 0, 3, 0, 2, 1]),
  (60, ![0, 0, 0, 0, 3, 0, 1, 2]),
  (-20, ![0, 0, 0, 0, 3, 0, 0, 3]),
  (15, ![0, 0, 0, 0, 2, 4, 0, 0]),
  (60, ![0, 0, 0, 0, 2, 3, 1, 0]),
  (-60, ![0, 0, 0, 0, 2, 3, 0, 1]),
  (90, ![0, 0, 0, 0, 2, 2, 2, 0]),
  (-180, ![0, 0, 0, 0, 2, 2, 1, 1]),
  (90, ![0, 0, 0, 0, 2, 2, 0, 2]),
  (60, ![0, 0, 0, 0, 2, 1, 3, 0]),
  (-180, ![0, 0, 0, 0, 2, 1, 2, 1]),
  (180, ![0, 0, 0, 0, 2, 1, 1, 2]),
  (-60, ![0, 0, 0, 0, 2, 1, 0, 3]),
  (15, ![0, 0, 0, 0, 2, 0, 4, 0]),
  (-60, ![0, 0, 0, 0, 2, 0, 3, 1]),
  (90, ![0, 0, 0, 0, 2, 0, 2, 2]),
  (-60, ![0, 0, 0, 0, 2, 0, 1, 3]),
  (15, ![0, 0, 0, 0, 2, 0, 0, 4]),
  (6, ![0, 0, 0, 0, 1, 5, 0, 0]),
  (30, ![0, 0, 0, 0, 1, 4, 1, 0]),
  (-30, ![0, 0, 0, 0, 1, 4, 0, 1]),
  (60, ![0, 0, 0, 0, 1, 3, 2, 0]),
  (-120, ![0, 0, 0, 0, 1, 3, 1, 1]),
  (60, ![0, 0, 0, 0, 1, 3, 0, 2]),
  (60, ![0, 0, 0, 0, 1, 2, 3, 0]),
  (-180, ![0, 0, 0, 0, 1, 2, 2, 1]),
  (180, ![0, 0, 0, 0, 1, 2, 1, 2]),
  (-60, ![0, 0, 0, 0, 1, 2, 0, 3]),
  (30, ![0, 0, 0, 0, 1, 1, 4, 0]),
  (-120, ![0, 0, 0, 0, 1, 1, 3, 1]),
  (180, ![0, 0, 0, 0, 1, 1, 2, 2]),
  (-120, ![0, 0, 0, 0, 1, 1, 1, 3]),
  (30, ![0, 0, 0, 0, 1, 1, 0, 4]),
  (6, ![0, 0, 0, 0, 1, 0, 5, 0]),
  (-30, ![0, 0, 0, 0, 1, 0, 4, 1]),
  (60, ![0, 0, 0, 0, 1, 0, 3, 2]),
  (-60, ![0, 0, 0, 0, 1, 0, 2, 3]),
  (30, ![0, 0, 0, 0, 1, 0, 1, 4]),
  (-6, ![0, 0, 0, 0, 1, 0, 0, 5]),
  (1, ![0, 0, 0, 0, 0, 6, 0, 0]),
  (6, ![0, 0, 0, 0, 0, 5, 1, 0]),
  (-6, ![0, 0, 0, 0, 0, 5, 0, 1]),
  (15, ![0, 0, 0, 0, 0, 4, 2, 0]),
  (-30, ![0, 0, 0, 0, 0, 4, 1, 1]),
  (15, ![0, 0, 0, 0, 0, 4, 0, 2]),
  (20, ![0, 0, 0, 0, 0, 3, 3, 0]),
  (-60, ![0, 0, 0, 0, 0, 3, 2, 1]),
  (60, ![0, 0, 0, 0, 0, 3, 1, 2]),
  (-20, ![0, 0, 0, 0, 0, 3, 0, 3]),
  (15, ![0, 0, 0, 0, 0, 2, 4, 0]),
  (-60, ![0, 0, 0, 0, 0, 2, 3, 1]),
  (90, ![0, 0, 0, 0, 0, 2, 2, 2]),
  (-60, ![0, 0, 0, 0, 0, 2, 1, 3]),
  (15, ![0, 0, 0, 0, 0, 2, 0, 4]),
  (6, ![0, 0, 0, 0, 0, 1, 5, 0]),
  (-30, ![0, 0, 0, 0, 0, 1, 4, 1]),
  (60, ![0, 0, 0, 0, 0, 1, 3, 2]),
  (-60, ![0, 0, 0, 0, 0, 1, 2, 3]),
  (30, ![0, 0, 0, 0, 0, 1, 1, 4]),
  (-6, ![0, 0, 0, 0, 0, 1, 0, 5]),
  (1, ![0, 0, 0, 0, 0, 0, 6, 0]),
  (-6, ![0, 0, 0, 0, 0, 0, 5, 1]),
  (15, ![0, 0, 0, 0, 0, 0, 4, 2]),
  (-20, ![0, 0, 0, 0, 0, 0, 3, 3]),
  (15, ![0, 0, 0, 0, 0, 0, 2, 4]),
  (-6, ![0, 0, 0, 0, 0, 0, 1, 5]),
  (1, ![0, 0, 0, 0, 0, 0, 0, 6])]

set_option maxRecDepth 100000 in
theorem W6_1a_eval (y : Fin 8 → ℤ) : peval W6_1a y = 1 := by
  simp [peval, W6_1a, mono, Fin.prod_univ_eight] <;> ring

set_option maxRecDepth 100000 in
theorem W6_1b_eval (y : Fin 8 → ℤ) : peval W6_1b y = (-y 4 - y 5 - y 6 + y 7) ^ 6 := by
  simp [peval, W6_1b, mono, Fin.prod_univ_eight] <;> ring

theorem W6_1a_deg : ∀ t ∈ W6_1a, ∑ k, t.2 k = 0 := by decide +kernel
theorem W6_1b_deg : ∀ t ∈ W6_1b, ∑ k, t.2 k = 6 := by decide +kernel

theorem coefs6_N : coefs6 (NL6) = ![8, 168, 336, 0] := by decide +kernel

theorem rel6_N (n : ℕ) : ∑ y ∈ e8ShellDbl n, peval (NL6) y = (e8ShellDbl n).card * (8 * n) ^ 3 := by
  rw [Finset.sum_congr rfl fun y hy => by rw [NL6_eval, shell_norm hy], Finset.sum_const, nsmul_eq_mul]

theorem coefs6_H4 : coefs6 (pmulL NM6 RE4) = ![2, 2, -36, 0] := by decide +kernel

theorem rel6_H4 (n : ℕ) : ∑ y ∈ e8ShellDbl n, peval (pmulL NM6 RE4) y = 0 := by
  rw [show (0 : ℤ) = ∑ y ∈ e8ShellDbl n, (8 * (n : ℤ)) ^ 1 * peval RE4 y by rw [← Finset.mul_sum, sum_RE4, mul_zero]]
  exact Finset.sum_congr rfl fun y hy => by rw [peval_pmulL, NM6_eval, shell_norm hy]

theorem coefs6_T1 : coefs6 (pmulL W6_1a W6_1b) = ![4, 180, 360, -480] := by decide +kernel

theorem rel6_T1 (n : ℕ) : ∑ y ∈ e8ShellDbl n, peval (pmulL W6_1a W6_1b) y = 64 * classVal6 n 0 := by
  have hc := msum_eq_classVal6 n ![0, 0, 0, 0, 0, 0, 0, 6] (by decide)
  rw [show cls6 ![0, 0, 0, 0, 0, 0, 0, 6] = 0 by decide] at hc
  rw [← hc, msum, ← sum_e8ShellDbl_tri n (mono ![0, 0, 0, 0, 0, 0, 0, 6]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨-, -, -, -, -, -, -, h7⟩ := two_mul_tri_explicit ((mem_e8ShellDbl n y).1 hy).1
  rw [peval_pmulL, W6_1a_eval, W6_1b_eval, ← h7]
  simp [mono, Fin.prod_univ_eight]
  ring

/-- `κ` for degree 6: the round part of every class is `κ · Π(αᵢ − 1)!! · |S_n| · n^3`. -/
def κ6 : ℚ := (8 / 15)

/-- **Every degree-6 class value on every shell** is round. -/
theorem classVal6_closed (n : ℕ) (c : Fin 4) : (classVal6 n c : ℚ) = (κ6 * gtab6 c) * (e8ShellDbl n).card * n ^ 3 := by
  have eN : (8) * classVal6 n 0 + (168) * classVal6 n 1 + (336) * classVal6 n 2 + (0) * classVal6 n 3 = (e8ShellDbl n).card * (8 * n) ^ 3 := by
    have h := sum_peval6 n _ (NL6_deg)
    rw [rel6_N, coefs6_N, Fin.sum_univ_four] at h
    exact h.symm
  have eH4 : (2) * classVal6 n 0 + (2) * classVal6 n 1 + (-36) * classVal6 n 2 + (0) * classVal6 n 3 = 0 := by
    have h := sum_peval6 n _ (deg_pmulL NM6_deg RE4_deg)
    rw [rel6_H4, coefs6_H4, Fin.sum_univ_four] at h
    exact h.symm
  have eT1 : (4) * classVal6 n 0 + (180) * classVal6 n 1 + (360) * classVal6 n 2 + (-480) * classVal6 n 3 = 64 * classVal6 n 0 := by
    have h := sum_peval6 n _ (deg_pmulL W6_1a_deg W6_1b_deg)
    rw [rel6_T1, coefs6_T1, Fin.sum_univ_four] at h
    exact h.symm
  rw [classVal6_mixed] at eN
  have qN := congrArg (Int.cast : ℤ → ℚ) eN
  push_cast at qN
  rw [classVal6_mixed] at eH4
  have qH4 := congrArg (Int.cast : ℤ → ℚ) eH4
  push_cast at qH4
  rw [classVal6_mixed] at eT1
  have qT1 := congrArg (Int.cast : ℤ → ℚ) eT1
  push_cast at qT1
  fin_cases c
  · simp only [κ6, gtab6]
    push_cast
    linear_combination ((1 / 64) : ℚ) * qN + ((-7 / 480) : ℚ) * qT1
  · simp only [κ6, gtab6]
    push_cast
    linear_combination ((1 / 320) : ℚ) * qN + ((1 / 20) : ℚ) * qH4 + ((1 / 480) : ℚ) * qT1
  · simp only [κ6, gtab6]
    push_cast
    linear_combination ((1 / 960) : ℚ) * qN + ((-1 / 40) : ℚ) * qH4 + ((-1 / 1440) : ℚ) * qT1
  · simp [κ6, gtab6, classVal6_mixed]

end RH.DimensionVelocity
