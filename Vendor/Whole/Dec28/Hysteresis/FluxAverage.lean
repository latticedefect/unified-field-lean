import Mathlib

/-!
# The flux average: a network averaged over every `ℤ₂` flux is its matching polynomial

Tom, 2026-12-28: "Prove both and join". The centre flips of the Yang–Mills box (`RH.Condensation.noFlux3Z_eq_avg`) act on a
network as `ℤ₂` fluxes through its cycles: a sign `±1` on every edge. Averaging over every flux is strong coupling. This file
proves what the average is; `HeilmannLieb.lean` proves where its roots lie and joins them to the band of `DoubleWell.lean`.

* `mu a L x`: the matching polynomial of the weights `a` on the vertex set `L`, at `x`, written as the part of the Leibniz
  expansion of `det(x − a)` that comes from involutions: `Σ_σ sign σ Π_{i∈L} (x if σ i = i, −a(σ i, i) otherwise)` over the
  involutions `σ` that fix everything outside `L`. The 2-cycles of `σ` are a matching; its fixed points are the monomers.
* `mu_empty`, **`mu_erase`**: `μ(∅) = 1`, and at every vertex `v ∈ L` the deletion recursion of Heilmann and Lieb,
  `μ(L) = x μ(L − v) − Σ_{u ∈ L − v} a(u, v) a(v, u) μ(L − v − u)`.
* `mu_neg`: `μ(L, −x) = (−1)^{|L|} μ(L, x)`. `map_mu`: a ring hom carries `μ` to `μ` of the mapped weights and point.
* `signed a t`: the weights with the sign `flip t e = ±1` of the flux `t : Sym2 V → Bool` on every edge.
* **`flux_average`** (Godsil and Gutman): with zero diagonal, `Σ_t det(x − signed a t) = #{fluxes} · μ(V, x)`, over any
  commutative ring. A permutation that is not an involution uses some edge exactly once, and the flux through that edge
  cancels its terms in pairs (`sum_noninvolution`); an involution uses each of its edges twice, so the flux squares away
  (`prod_flip_involution`).

**Triviality check.** `flux_average` is the expectation of a determinant over independent signs, and `mu_erase` is a bijection of
involutions. What is not put in: that the average over the fluxes, the strong-coupling limit, is exactly the monomer–dimer
polynomial, whose roots Heilmann and Lieb control.

Sources: O. J. Heilmann and E. H. Lieb, *Theory of monomer–dimer systems* (1972), the recursion; C. D. Godsil and I. Gutman,
*On the matching polynomial of a graph* (1981), the average over signings. Tom's receipts `intake/raw/thesis_rh/sage/316`, `317`
(2026-09-11) put Heilmann–Lieb on the Brandt networks and write `det(x − A)` as the matching polynomial plus Godsil's cycle terms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluxAverage

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

section Ring

variable {R : Type*} [CommRing R]

/-- The factor at `i` of the Leibniz term of `x − a` for `σ`: `x` at a fixed point, `−a (σ i) i` at a moved one. -/
def fac (a : V → V → R) (x : R) (σ : Perm V) (i : V) : R := if σ i = i then x else -a (σ i) i

/-- The term of `σ` on the vertex set `L`. -/
def term (a : V → V → R) (L : Finset V) (x : R) (σ : Perm V) : R :=
  ((Perm.sign σ : ℤ) : R) * ∏ i ∈ L, fac a x σ i

/-- The involutions of `V` that fix every point outside `L`. -/
def invol (L : Finset V) : Finset (Perm V) :=
  univ.filter fun σ => σ * σ = 1 ∧ ∀ i, i ∉ L → σ i = i

/-- **The matching polynomial** of the weights `a` on the vertex set `L`, at `x`. -/
def mu (a : V → V → R) (L : Finset V) (x : R) : R := ∑ σ ∈ invol L, term a L x σ

theorem invol_empty : invol (∅ : Finset V) = {1} := by
  ext σ
  simp only [invol, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    ext i
    rw [Perm.one_apply]
    exact h i (by simp)
  · rintro rfl
    simp

theorem mu_empty (a : V → V → R) (x : R) : mu a ∅ x = 1 := by
  simp [mu, invol_empty, term]

omit [Fintype V] [DecidableEq V] in
theorem mul_self_apply {σ : Perm V} (h : σ * σ = 1) (i : V) : σ (σ i) = i := by
  rw [← Perm.mul_apply, h, Perm.one_apply]

/-- The involutions of `L` that fix `v` are the involutions of `L − v`. -/
theorem filter_fixed (L : Finset V) (v : V) : (invol L).filter (fun σ => σ v = v) = invol (L.erase v) := by
  ext σ
  simp only [invol, mem_filter, mem_univ, true_and, mem_erase, not_and_or, not_not, ne_eq]
  constructor
  · rintro ⟨⟨hs, h⟩, hv⟩
    refine ⟨hs, fun i hi => ?_⟩
    rcases hi with hi | hi
    · rw [hi]; exact hv
    · exact h i hi
  · rintro ⟨hs, h⟩
    exact ⟨⟨hs, fun i hi => h i (Or.inr hi)⟩, h v (Or.inl rfl)⟩

theorem term_fixed (a : V → V → R) {L : Finset V} {v : V} (hv : v ∈ L) (x : R) {σ : Perm V} (h : σ v = v) :
    term a L x σ = x * term a (L.erase v) x σ := by
  unfold term
  rw [← mul_prod_erase L _ hv]
  simp only [fac, h, if_true]
  ring

/-- Pairing `v` with `u` takes an involution of `L − v − u` to one of `L` that sends `v` to `u`. -/
theorem swap_mul_mem {L : Finset V} {v u : V} (hv : v ∈ L) (hu : u ∈ L.erase v) {τ : Perm V}
    (hτ : τ ∈ invol ((L.erase v).erase u)) : swap v u * τ ∈ invol L ∧ (swap v u * τ) v = u := by
  have huv : u ≠ v := (mem_erase.1 hu).1
  have huL : u ∈ L := (mem_erase.1 hu).2
  simp only [invol, mem_filter, mem_univ, true_and] at hτ ⊢
  obtain ⟨hs, hout⟩ := hτ
  have tv : τ v = v := hout v (by simp)
  have tu : τ u = u := hout u (by simp)
  have comm : τ * swap v u = swap v u * τ := by rw [Equiv.mul_swap_eq_swap_mul, tv, tu]
  refine ⟨⟨?_, fun i hi => ?_⟩, ?_⟩
  · rw [mul_assoc, ← mul_assoc τ, comm, mul_assoc, hs, mul_one, swap_mul_self]
  · have hiv : i ≠ v := fun e => hi (e ▸ hv)
    have hiu : i ≠ u := fun e => hi (e ▸ huL)
    rw [Perm.mul_apply, hout i (by simp [hi]), swap_apply_of_ne_of_ne hiv hiu]
  · rw [Perm.mul_apply, tv, swap_apply_left]

/-- Unpairing: an involution of `L` sending `v` to `u` gives one of `L − v − u`. -/
theorem swap_mul_mem' {L : Finset V} {v u : V} (hv : v ∈ L) (hu : u ∈ L.erase v) {σ : Perm V} (hσ : σ ∈ invol L)
    (hσv : σ v = u) : swap v u * σ ∈ invol ((L.erase v).erase u) := by
  have huv : u ≠ v := (mem_erase.1 hu).1
  have huL : u ∈ L := (mem_erase.1 hu).2
  simp only [invol, mem_filter, mem_univ, true_and] at hσ ⊢
  obtain ⟨hs, hout⟩ := hσ
  have su : σ u = v := by rw [← hσv]; exact mul_self_apply hs v
  have comm : σ * swap v u = swap v u * σ := by rw [Equiv.mul_swap_eq_swap_mul, hσv, su, swap_comm]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [mul_assoc, ← mul_assoc σ, comm, mul_assoc, hs, mul_one, swap_mul_self]
  · simp only [mem_erase, not_and_or, not_not, ne_eq] at hi
    rcases hi with hi | hi | hi
    · rw [hi, Perm.mul_apply, su, swap_apply_left]
    · rw [hi, Perm.mul_apply, hσv, swap_apply_right]
    · have hiv : i ≠ v := fun e => hi (e ▸ hv)
      have hiu : i ≠ u := fun e => hi (e ▸ huL)
      rw [Perm.mul_apply, hout i hi, swap_apply_of_ne_of_ne hiv hiu]

theorem term_swap_mul (a : V → V → R) {L : Finset V} {v u : V} (hv : v ∈ L) (hu : u ∈ L.erase v) (x : R) {τ : Perm V}
    (hτ : τ ∈ invol ((L.erase v).erase u)) :
    term a L x (swap v u * τ) = -(a u v * a v u) * term a ((L.erase v).erase u) x τ := by
  have huv : u ≠ v := (mem_erase.1 hu).1
  have hτ' := hτ
  simp only [invol, mem_filter, mem_univ, true_and] at hτ'
  obtain ⟨-, hout⟩ := hτ'
  have tv : τ v = v := hout v (by simp)
  have tu : τ u = u := hout u (by simp)
  have agree : ∀ i ∈ (L.erase v).erase u, fac a x (swap v u * τ) i = fac a x τ i := by
    intro i hi
    have hiu : i ≠ u := (mem_erase.1 hi).1
    have hiv : i ≠ v := (mem_erase.1 (mem_erase.1 hi).2).1
    have h1 : τ i ≠ v := fun e => hiv (τ.injective (e.trans tv.symm))
    have h2 : τ i ≠ u := fun e => hiu (τ.injective (e.trans tu.symm))
    simp only [fac, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have fv : fac a x (swap v u * τ) v = -a u v := by
    simp only [fac, Perm.mul_apply, tv, swap_apply_left, if_neg huv]
  have fu : fac a x (swap v u * τ) u = -a v u := by
    simp only [fac, Perm.mul_apply, tu, swap_apply_right, if_neg huv.symm]
  unfold term
  rw [← mul_prod_erase L _ hv, ← mul_prod_erase (L.erase v) _ hu, prod_congr rfl agree, fv, fu, Perm.sign_mul,
    Perm.sign_swap huv.symm]
  push_cast
  ring

/-- **The deletion recursion** at any vertex `v ∈ L`. -/
theorem mu_erase (a : V → V → R) {L : Finset V} {v : V} (hv : v ∈ L) (x : R) :
    mu a L x = x * mu a (L.erase v) x - ∑ u ∈ L.erase v, a u v * a v u * mu a ((L.erase v).erase u) x := by
  unfold mu
  rw [← sum_filter_add_sum_filter_not (invol L) (fun σ => σ v = v), filter_fixed, sub_eq_add_neg]
  congr 1
  · rw [mul_sum]
    refine sum_congr ?_ fun σ hσ => ?_
    · rfl
    · have h := (mem_filter.1 (by rwa [← filter_fixed] at hσ)).2
      exact term_fixed a hv x h
  · have maps : ∀ σ ∈ (invol L).filter (fun σ => ¬σ v = v), σ v ∈ L.erase v := by
      intro σ hσ
      obtain ⟨hσL, hne⟩ := mem_filter.1 hσ
      have hs := (mem_filter.1 hσL).2
      refine mem_erase.2 ⟨hne, ?_⟩
      by_contra hn
      have := hs.2 (σ v) hn
      rw [mul_self_apply hs.1] at this
      exact hne this.symm
    rw [← sum_fiberwise_of_maps_to maps, ← sum_neg_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_nbij' (fun σ => swap v u * σ) (fun τ => swap v u * τ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hσ1, hσu⟩ := mem_filter.1 hσ
      exact swap_mul_mem' hv hu (mem_filter.1 hσ1).1 hσu
    · intro τ hτ
      obtain ⟨h1, h2⟩ := swap_mul_mem hv hu hτ
      have huv : u ≠ v := (mem_erase.1 hu).1
      exact mem_filter.2 ⟨mem_filter.2 ⟨h1, by rw [h2]; exact huv⟩, h2⟩
    · intro σ _
      exact swap_mul_self_mul v u σ
    · intro τ _
      exact swap_mul_self_mul v u τ
    · intro σ hσ
      obtain ⟨hσ1, hσu⟩ := mem_filter.1 hσ
      have hτ := swap_mul_mem' hv hu (mem_filter.1 hσ1).1 hσu
      have := term_swap_mul a hv hu x hτ
      rw [swap_mul_self_mul] at this
      rw [this]
      ring

/-- `μ(L, −x) = (−1)^{|L|} μ(L, x)`. -/
theorem mu_neg (a : V → V → R) (L : Finset V) (x : R) : mu a L (-x) = (-1) ^ L.card * mu a L x := by
  induction L using Finset.strongInduction with
  | H L ih =>
    rcases L.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp [mu_empty]
    · have hc : (L.erase v).card + 1 = L.card := card_erase_add_one hv
      have h1 := ih (L.erase v) (erase_ssubset hv)
      have h2 : ∀ u ∈ L.erase v, mu a ((L.erase v).erase u) (-x) = (-1) ^ L.card * mu a ((L.erase v).erase u) x := by
        intro u hu
        have hc' : ((L.erase v).erase u).card + 1 = (L.erase v).card := card_erase_add_one hu
        rw [ih _ ((erase_ssubset hu).trans (erase_ssubset hv)), ← hc, ← hc', pow_add, pow_add]
        ring
      rw [mu_erase a hv, mu_erase a hv, h1, sum_congr rfl fun u hu => by rw [h2 u hu], ← hc, pow_add, mul_sub, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun u _ => ?_
        ring

/-- A ring hom carries the matching polynomial to that of the mapped weights. -/
theorem map_mu {S : Type*} [CommRing S] (φ : R →+* S) (a : V → V → R) (L : Finset V) (x : R) :
    φ (mu a L x) = mu (fun i j => φ (a i j)) L (φ x) := by
  simp only [mu, term, fac, map_sum, map_mul, map_intCast, map_prod]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-! ## The average over the fluxes -/

/-- The sign `±1` of the flux `t` on the edge `e`. -/
def flip (t : Sym2 V → Bool) (e : Sym2 V) : R := if t e then 1 else -1

omit [Fintype V] [DecidableEq V] in
theorem flip_mul_self (t : Sym2 V → Bool) (e : Sym2 V) : (flip t e : R) * flip t e = 1 := by
  unfold flip
  split_ifs <;> simp

/-- The weights with the flux `t` on every edge. -/
def signed (a : V → V → R) (t : Sym2 V → Bool) : Matrix V V R := Matrix.of fun i j => flip t s(i, j) * a i j

omit [Fintype V] in
/-- The entries of `x − signed a t` along `σ`: the sign of the flux times the unsigned factor. -/
theorem entry_eq (a : V → V → R) (ha : ∀ i, a i i = 0) (t : Sym2 V → Bool) (x : R) (σ : Perm V) (i : V) :
    (x • (1 : Matrix V V R) - signed a t) (σ i) i = (if σ i = i then 1 else flip t s(σ i, i)) * fac a x σ i := by
  by_cases h : σ i = i
  · simp [signed, fac, h, ha]
  · simp only [signed, fac, h, if_false, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, Matrix.of_apply,
      smul_zero]
    ring

/-- **On an involution the flux squares away.** -/
theorem prod_flip_involution (t : Sym2 V → Bool) {σ : Perm V} (hσ : σ * σ = 1) :
    ∏ i, (if σ i = i then (1 : R) else flip t s(σ i, i)) = 1 := by
  refine prod_ninvolution σ (fun i => ?_) (fun i h => ?_) (fun i => mem_univ _) (fun i => mul_self_apply hσ i)
  · by_cases h : σ i = i
    · simp [h]
    · have hii := mul_self_apply hσ i
      have h' : ¬σ (σ i) = σ i := by rw [hii]; exact fun e => h e.symm
      rw [if_neg h, if_neg h', hii, Sym2.eq_swap]
      exact flip_mul_self t _
  · intro e
    apply h
    simp [e]

/-- **Off the involutions the flux cancels**: a permutation that is not an involution moves some `i₀` along an edge it uses once,
and reversing the flux on that edge negates its term. -/
theorem sum_noninvolution (a : V → V → R) (ha : ∀ i, a i i = 0) (x : R) {σ : Perm V} (hσ : σ * σ ≠ 1) :
    ∑ t : Sym2 V → Bool, ∏ i, (x • (1 : Matrix V V R) - signed a t) (σ i) i = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, σ (σ i) ≠ i := by
    by_contra h
    push Not at h
    exact hσ (Perm.ext fun i => by rw [Perm.mul_apply, h, Perm.one_apply])
  have hm : σ i₀ ≠ i₀ := fun e => hi₀ (by rw [e, e])
  have uniq : ∀ i, s(σ i, i) = s(σ i₀, i₀) → i = i₀ := by
    intro i hi
    rcases Sym2.eq_iff.1 hi with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact absurd (by rw [← h2, h1]) hi₀
  simp_rw [entry_eq a ha]
  refine sum_ninvolution (fun t => Function.update t s(σ i₀, i₀) (!t s(σ i₀, i₀))) (fun t => ?_) (fun t _ => ?_)
    (fun t => mem_univ _) (fun t => ?_)
  · rw [← mul_prod_erase univ _ (mem_univ i₀), ← mul_prod_erase univ _ (mem_univ i₀)]
    have rest : ∏ i ∈ univ.erase i₀, (if σ i = i then (1 : R) else
          flip (Function.update t s(σ i₀, i₀) (!t s(σ i₀, i₀))) s(σ i, i)) * fac a x σ i =
        ∏ i ∈ univ.erase i₀, (if σ i = i then (1 : R) else flip t s(σ i, i)) * fac a x σ i := by
      refine prod_congr rfl fun i hi => ?_
      by_cases h : σ i = i
      · simp [h]
      · have hne : s(σ i, i) ≠ s(σ i₀, i₀) := fun e => (mem_erase.1 hi).1 (uniq i e)
        simp only [h, if_false, flip, Function.update_of_ne hne]
    rw [rest, if_neg hm, if_neg hm]
    simp only [flip, Function.update_self]
    cases t s(σ i₀, i₀) <;> simp
  · intro e
    have := congrFun e s(σ i₀, i₀)
    simp at this
  · ext e
    by_cases he : e = s(σ i₀, i₀)
    · subst he; simp
    · simp [Function.update_of_ne he]

/-- **The flux average** (Godsil–Gutman): averaged over every `ℤ₂` flux, `det(x − a)` is the matching polynomial. -/
theorem flux_average (a : V → V → R) (ha : ∀ i, a i i = 0) (x : R) :
    ∑ t : Sym2 V → Bool, (x • (1 : Matrix V V R) - signed a t).det =
      (Fintype.card (Sym2 V → Bool) : R) * mu a univ x := by
  simp_rw [Matrix.det_apply']
  rw [sum_comm]
  simp_rw [← mul_sum]
  unfold mu invol
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ * σ = 1
  · rw [if_pos ⟨hσ, fun i hi => absurd (mem_univ i) hi⟩]
    simp_rw [entry_eq a ha, prod_mul_distrib, prod_flip_involution _ hσ, one_mul, sum_const, card_univ, nsmul_eq_mul]
    unfold term
    ring
  · rw [sum_noninvolution a ha x hσ, mul_zero, if_neg (fun h => hσ h.1), mul_zero]

end Ring

end RH.FluxAverage
