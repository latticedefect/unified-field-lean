import Vendor.Whole.Dec31.DedekindGalois.Frobenius

/-!
# From Dedekind's theorem to cycle types, and the permutation group it generates

* `aeval_derivative_toPolyZ`, `sep_of_inv`: the derivative as a list, and the hypothesis of `dedekind_frobenius`
  (no repeated root mod `p`) from an inverse of `f′` modulo `f` and `p` that the kernel checks.
* `fixed_of_chain`: `y^{p^n} = y` at a root of the modulus, from a kernel-checked Frobenius chain ending at `X`.
* `rho_pow_smul`: `ρ(σⁿ r) = (ρ r)^{pⁿ}`.
* `card_le_of_roots`: at most `deg A` of the roots reduce to roots of a monic list `A`.
* `eq_top_of_cycle_of_swap`: a transitive permutation group containing a cycle that fixes exactly one point and a
  transposition is the whole symmetric group (the cycle makes it primitive; Mathlib's
  `Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem`, Jordan's theorem for a swap, does the rest).
-/

set_option autoImplicit false

namespace RH.DedekindGalois

open Polynomial
open scoped Pointwise

/-- The derivative of a coefficient list: `(c + X q)′ = q + X q′`. -/
def derivL : List ℤ → List ℤ
  | [] => []
  | _ :: a => addL a (0 :: derivL a)

theorem toPolyZ_addL (a b : List ℤ) : toPolyZ (addL a b) = toPolyZ a + toPolyZ b := by
  induction a generalizing b with
  | nil => simp [addL, toPolyZ]
  | cons c a ih =>
    cases b with
    | nil => simp [addL, toPolyZ]
    | cons d b => simp only [addL, toPolyZ, ih, C_add]; ring

theorem derivative_toPolyZ (a : List ℤ) : derivative (toPolyZ a) = toPolyZ (derivL a) := by
  induction a with
  | nil => simp [toPolyZ, derivL]
  | cons c a ih =>
    simp only [toPolyZ, derivL, toPolyZ_addL, derivative_add, derivative_C, derivative_mul, derivative_X, ih]
    simp [toPolyZ]

theorem aeval_derivative_toPolyZ {R : Type*} [CommRing R] (a : List ℤ) (y : R) :
    aeval y (derivative (toPolyZ a)) = ev (derivL a) y := by
  rw [derivative_toPolyZ, aeval_toPolyZ]

/-- No repeated root mod `p`: `f′` is invertible modulo `f` and `p`. -/
theorem sep_of_inv (p : ℕ) (lower t v : List ℤ) (hlen : lower.length = t.length)
    (ht : eqz (modL p (addL lower t)) [] = true)
    (hv : eqz (mulRed p t v (modL p (derivL (lower ++ [1])))) [1] = true)
    (K : Type) [Field K] [CharP K p] (y : K) (hy : aeval y (toPolyZ (lower ++ [1])) = 0) :
    aeval y (derivative (toPolyZ (lower ++ [1]))) ≠ 0 := by
  rw [aeval_toPolyZ] at hy
  have hr := root_red p lower t ht y hy
  rw [hlen] at hr
  rw [aeval_derivative_toPolyZ]
  intro h0
  have := ev_eq_of_eqz _ _ hv y
  rw [ev_mulRed p t y hr, ev_modL, h0] at this
  simp at this

/-- `y^{p^{i+1}} = y` when the `i`-th link of a Frobenius chain is `X` modulo the modulus. -/
theorem fixed_of_chain {R : Type*} [CommRing R] (p : ℕ) [CharP R p] (t : List ℤ) (y : R)
    (hy : y ^ t.length = ev t y) (hp : p < 2 ^ 64) (hs : List (List ℤ)) (hc : chainOK p t [0, 1] hs = true)
    (i : ℕ) (hi : i < hs.length) (hX : eqz hs[i] (red p t 2 [0, 1]) = true) : y ^ p ^ (i + 1) = y := by
  have h := chain_ev p t y hy hp hs [0, 1] 0 hc (by simp) i hi
  rw [ev_eq_of_eqz _ _ hX, ev_red p t y hy, zero_add] at h
  simpa using h.symm

/-- The `i`-th link of a Frobenius chain represents `y^{p^{i+1}}`. -/
theorem link_ev {R : Type*} [CommRing R] (p : ℕ) [CharP R p] (t : List ℤ) (y : R)
    (hy : y ^ t.length = ev t y) (hp : p < 2 ^ 64) (hs : List (List ℤ)) (hc : chainOK p t [0, 1] hs = true)
    (i : ℕ) (hi : i < hs.length) : ev hs[i] y = y ^ p ^ (i + 1) := by
  have h := chain_ev p t y hy hp hs [0, 1] 0 hc (by simp) i hi
  rwa [zero_add] at h

section Perm

variable {G Ω k : Type*} [Group G] [MulAction G Ω] [Monoid k]

theorem rho_pow_smul (p : ℕ) (σ : G) (ρ : Ω → k) (hρ : ∀ r, ρ (σ • r) = ρ r ^ p) (n : ℕ) (r : Ω) :
    ρ ((σ ^ n) • r) = ρ r ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, hρ, ih, ← pow_mul, pow_succ]

theorem pow_smul_eq_of_rho (p : ℕ) (σ : G) (ρ : Ω → k) (hinj : Function.Injective ρ)
    (hρ : ∀ r, ρ (σ • r) = ρ r ^ p) (n : ℕ) (r : Ω) (h : ρ r ^ p ^ n = ρ r) : (σ ^ n) • r = r :=
  hinj (by rw [rho_pow_smul p σ ρ hρ, h])

theorem smul_ne_of_rho (p : ℕ) (σ : G) (ρ : Ω → k) (hρ : ∀ r, ρ (σ • r) = ρ r ^ p) (r : Ω)
    (h : ρ r ^ p ^ 1 ≠ ρ r) : σ • r ≠ r := by
  intro he
  apply h
  rw [pow_one, ← hρ, he]

end Perm

/-- At most `deg A` roots reduce to roots of a monic list `A = lower ++ [1]`. -/
theorem card_le_of_roots {Ω k : Type*} [Fintype Ω] [DecidableEq k] [Field k] (ρ : Ω → k)
    (hinj : Function.Injective ρ) (lower : List ℤ) (S : Finset Ω)
    (hS : ∀ r ∈ S, ev (lower ++ [1]) (ρ r) = 0) : S.card ≤ lower.length := by
  classical
  set A := (toPolyZ (lower ++ [1])).map (Int.castRingHom k)
  have hA0 : A ≠ 0 := map_toPolyZ_ne_zero lower
  have hsub : (S.image ρ).val ⊆ A.roots := by
    intro y hy
    rw [Finset.mem_val, Finset.mem_image] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    rw [mem_roots hA0, IsRoot, eval_map_toPolyZ]
    exact hS r hr
  have h1 := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ hinj] at h1
  refine h1.trans ((natDegree_map_toPolyZ_le _).trans ?_)
  simp

/-- **A transitive group with a cycle fixing one point and a transposition is everything.** -/
theorem eq_top_of_cycle_of_swap {α : Type*} [Fintype α] [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    (htr : ∀ x y : α, ∃ g ∈ G, g x = y) (c : Equiv.Perm α) (hc : c.IsCycle) (hcG : c ∈ G) (a : α)
    (ha : ∀ x, c x = x ↔ x = a) (τ : Equiv.Perm α) (hτ : τ.IsSwap) (hτG : τ ∈ G) : G = ⊤ := by
  have : MulAction.IsPretransitive G α := ⟨fun x y => by
    obtain ⟨g, hg, hgy⟩ := htr x y
    exact ⟨⟨g, hg⟩, hgy⟩⟩
  have hprim : MulAction.IsPreprimitive G α := by
    refine MulAction.IsPreprimitive.of_isTrivialBlock_base a fun {B} haB hB => ?_
    by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    right
    obtain ⟨b, hbB, hba⟩ : ∃ b ∈ B, b ≠ a := by
      by_contra hno
      push Not at hno
      exact hsub fun x hx y hy => (hno x hx).trans (hno y hy).symm
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hxa : x = a
    · exact hxa ▸ haB
    have hcb : c b ≠ b := fun h => hba ((ha b).1 h)
    have hcx : c x ≠ x := fun h => hxa ((ha x).1 h)
    obtain ⟨i, hi⟩ := hc.exists_pow_eq hcb hcx
    let g : G := ⟨c ^ i, G.pow_mem hcG i⟩
    have hga : g • a = a := by
      show (c ^ i) a = a
      have hca : c a = a := (ha a).2 rfl
      exact (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hca i)
    have hgB : g • B = B := (MulAction.isBlock_iff_smul_eq_of_mem.1 hB) haB (hga.symm ▸ haB)
    have : g • b ∈ g • B := Set.smul_mem_smul_set hbB
    rw [hgB] at this
    have hgb : g • b = x := hi
    rwa [hgb] at this
  exact Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim τ hτ hτG

end RH.DedekindGalois
