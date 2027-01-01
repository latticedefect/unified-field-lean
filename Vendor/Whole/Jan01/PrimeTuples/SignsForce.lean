import Mathlib

/-!
# The signs force the whole product `S_nᵐ` (Part 1 of `PRODUCT.md`)

`eq_top_of_signs`: a subgroup `G ≤ S_nᵐ` that maps onto every factor, and on which every sign character
`g ↦ ∏_{i∈T} sign (gᵢ)` (`T` nonempty) is nontrivial, is all of `S_nᵐ`.

The route: induction on `m`, splitting off the coordinate `0`.
* `normal_le_alternating`: a proper normal subgroup of `S_n` lies in `A_n`, for every `n` (`n ≥ 5` from Mathlib's
  `alternatingGroup_le_of_normal`; `n ≤ 4` by hand: an odd element either has a cycle of length `≥ 3`, and then a
  commutator with a swap is a 3-cycle, or it is a swap).
* `hom_eq_signProd`: every hom `S_nᵐ → ℤˣ` is a sign character `∏_{i∈T} sign`.
* The step: the tail projection `G'` of `G` is `S_nᵐ` by induction; `N = {x | (x, 1, …, 1) ∈ G}` is normal in `S_n`.
  If `N = S_n` then `G = ⊤`. Otherwise `N ≤ A_n`, so `sign (g 0)` depends only on the tail of `g`, hence is
  `∏_{i∈T'} sign (g i.succ)` for some `T'`, and the character of `insert 0 (T'.map succ)` is trivial on `G`.
-/

set_option autoImplicit false

namespace RH.PrimeTuples

open Equiv Equiv.Perm Finset

section Normal

variable {n : ℕ}

/-- A normal subgroup of `S_n` containing a transposition is everything. -/
theorem normal_eq_top_of_swap (N : Subgroup (Perm (Fin n))) [hN : N.Normal] {a b : Fin n}
    (hab : a ≠ b) (h : swap a b ∈ N) : N = ⊤ := by
  rw [eq_top_iff, ← closure_isSwap, Subgroup.closure_le]
  rintro τ ⟨x, y, hxy, rfl⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_swap hab hxy)
  rw [← hc]
  exact hN.conj_mem _ h c

/-- A normal subgroup of `S_n` containing a 3-cycle contains `A_n`. -/
theorem alternating_le_of_threeCycle (N : Subgroup (Perm (Fin n))) [hN : N.Normal]
    {c : Perm (Fin n)} (hc : c.IsThreeCycle) (h : c ∈ N) : alternatingGroup (Fin n) ≤ N := by
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro τ hτ
  have hτ' : τ.IsThreeCycle := hτ
  obtain ⟨d, hd⟩ := isConj_iff.1 (isConj_iff_cycleType_eq.2 (hc.trans hτ'.symm))
  rw [← hd]
  exact hN.conj_mem _ h d

/-- A subgroup of `S_n` containing `A_n` and an odd permutation is everything. -/
theorem eq_top_of_alternating_le_of_odd (N : Subgroup (Perm (Fin n)))
    (hA : alternatingGroup (Fin n) ≤ N) {σ : Perm (Fin n)} (hσ : σ ∈ N) (hodd : sign σ ≠ 1) :
    N = ⊤ := by
  rw [eq_top_iff]
  intro τ _
  have hs : sign σ = -1 := (Int.units_eq_one_or _).resolve_left hodd
  rcases Int.units_eq_one_or (sign τ) with h | h
  · exact hA (mem_alternatingGroup.2 h)
  · have : τ * σ⁻¹ ∈ N := hA (mem_alternatingGroup.2 (by simp [h, hs]))
    simpa using N.mul_mem this hσ

/-- **Every proper normal subgroup of `S_n` lies in `A_n`**, for every `n`. -/
theorem normal_le_alternating (N : Subgroup (Perm (Fin n))) [hN : N.Normal] (hne : N ≠ ⊤) :
    N ≤ alternatingGroup (Fin n) := by
  intro σ hσ
  rw [mem_alternatingGroup]
  by_contra hodd
  apply hne
  have hs : sign σ = -1 := (Int.units_eq_one_or _).resolve_left hodd
  have hσ1 : σ ≠ 1 := by rintro rfl; exact hodd (by simp)
  by_cases h5 : 5 ≤ n
  · refine eq_top_of_alternating_le_of_odd N ?_ hσ hodd
    have hnt : Nontrivial N := ⟨⟨⟨σ, hσ⟩, 1, fun h => hσ1 (congrArg Subtype.val h)⟩⟩
    exact alternatingGroup_le_of_normal (by simpa using h5) hnt
  · have h5 : n ≤ 4 := by omega
    obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
      by_contra! h
      exact hσ1 (Equiv.ext h)
    by_cases h2 : σ (σ a) = a
    · -- `σ` is the swap of `a` and `σ a`: the rest of it is an even permutation of at most two points
      have hsw : σ = swap a (σ a) := by
        by_contra hne'
        have h1 : σ * swap a (σ a) ≠ 1 := by
          intro h
          apply hne'
          rw [mul_eq_one_iff_eq_inv, swap_inv] at h
          exact h
        have hsub : (σ * swap a (σ a)).support ⊆ (univ.erase a).erase (σ a) := by
          intro x hx
          rw [mem_support] at hx
          simp only [mem_erase, mem_univ, and_true]
          refine ⟨?_, ?_⟩
          · rintro rfl
            apply hx
            simp [swap_apply_right]
          · rintro rfl
            apply hx
            simp [swap_apply_left, h2]
        have hcard : #(σ * swap a (σ a)).support ≤ 2 := by
          calc #(σ * swap a (σ a)).support ≤ #((univ.erase a).erase (σ a)) := card_le_card hsub
            _ = n - 1 - 1 := by
              rw [card_erase_of_mem (by simpa using ha), card_erase_of_mem (mem_univ a), card_univ,
                Fintype.card_fin]
            _ ≤ 2 := by omega
        have hswap : (σ * swap a (σ a)).IsSwap :=
          card_support_eq_two.1 (le_antisymm hcard (two_le_card_support_of_ne_one h1))
        have hsgn := hswap.sign_eq
        rw [Perm.sign_mul, sign_swap (Ne.symm ha), hs] at hsgn
        exact absurd hsgn (by decide)
      rw [hsw] at hσ
      exact normal_eq_top_of_swap N (Ne.symm ha) hσ
    · -- `a, σ a, σ (σ a)` are distinct: a commutator of `σ` with a swap is a 3-cycle
      refine eq_top_of_alternating_le_of_odd N ?_ hσ hodd
      have hc : (swap (σ a) (σ (σ a)) * swap (σ a) a).IsThreeCycle :=
        isThreeCycle_swap_mul_swap_same (fun h => ha (σ.injective h).symm) ha h2
      refine alternating_le_of_threeCycle N hc ?_
      rw [swap_apply_apply σ a (σ a), swap_comm (σ a) a]
      have h3 : swap a (σ a) * σ⁻¹ * (swap a (σ a))⁻¹ ∈ N := hN.conj_mem _ (N.inv_mem hσ) _
      rw [swap_inv] at h3
      have h4 := N.mul_mem hσ h3
      simpa only [mul_assoc] using h4

end Normal

section Characters

variable {n : ℕ}

/-- The sign character of a set `T` of coordinates: `p ↦ ∏_{i∈T} sign (p i)`. -/
def signProd (n : ℕ) {m : ℕ} (T : Finset (Fin m)) : (Fin m → Perm (Fin n)) →* ℤˣ where
  toFun p := ∏ i ∈ T, sign (p i)
  map_one' := by simp
  map_mul' p q := by simp [Finset.prod_mul_distrib]

theorem signProd_apply {m : ℕ} (T : Finset (Fin m)) (p : Fin m → Perm (Fin n)) :
    signProd n T p = ∏ i ∈ T, sign (p i) := rfl

/-- **Every hom `S_nᵐ → ℤˣ` is a sign character.** Each coordinate `S_n → ℤˣ` is trivial or the sign. -/
theorem hom_eq_signProd {m : ℕ} (f : (Fin m → Perm (Fin n)) →* ℤˣ) :
    ∃ T : Finset (Fin m), f = signProd n T := by
  classical
  let P : Fin m → Prop := fun i =>
    Function.Surjective (f.comp (MonoidHom.mulSingle (fun _ : Fin m => Perm (Fin n)) i))
  refine ⟨univ.filter P, MonoidHom.pi_ext fun i x => ?_⟩
  rw [signProd_apply]
  by_cases hi : P i
  · have hsi : f (Pi.mulSingle i x) = sign x := DFunLike.congr_fun (eq_sign_of_surjective_hom hi) x
    rw [hsi, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.mulSingle_eq_of_ne hj]
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ _, hi⟩) h
  · have h1 : f (Pi.mulSingle i x) = 1 := by
      rcases Int.units_eq_one_or (f (Pi.mulSingle i x)) with h | h
      · exact h
      · exfalso
        apply hi
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, by simp⟩
        · exact ⟨x, h⟩
    rw [h1, Finset.prod_eq_one]
    intro j hj
    have hji : j ≠ i := by
      rintro rfl
      exact hi (mem_filter.1 hj).2
    simp [Pi.mulSingle_eq_of_ne hji]

end Characters

/-- Forget the coordinate `0`. -/
def tailHom (m n : ℕ) : (Fin (m + 1) → Perm (Fin n)) →* (Fin m → Perm (Fin n)) where
  toFun g i := g i.succ
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem tailHom_apply {m n : ℕ} (g : Fin (m + 1) → Perm (Fin n)) (i : Fin m) :
    tailHom m n g i = g i.succ := rfl

/-- **The signs force the whole product.** A subgroup of `S_nᵐ` onto every factor, with every sign
character `∏_{i∈T} sign` (`T` nonempty) nontrivial on it, is all of `S_nᵐ`. -/
theorem eq_top_of_signs {n m : ℕ} (G : Subgroup (Fin m → Equiv.Perm (Fin n)))
    (hsurj : ∀ i, Function.Surjective (fun g : G => (g : Fin m → Equiv.Perm (Fin n)) i))
    (hsign : ∀ T : Finset (Fin m), T.Nonempty → ∃ g ∈ G, ∏ i ∈ T, Equiv.Perm.sign (g i) ≠ 1) :
    G = ⊤ := by
  induction m with
  | zero =>
    rw [eq_top_iff]
    intro x _
    have hx : x = 1 := funext fun i => i.elim0
    rw [hx]
    exact G.one_mem
  | succ m ih =>
    classical
    -- the projection to the last `m` coordinates is everything, by induction
    have hG' : G.map (tailHom m n) = ⊤ := by
      refine ih _ ?_ ?_
      · intro i y
        obtain ⟨⟨g, hg⟩, hgy⟩ := hsurj i.succ y
        exact ⟨⟨tailHom m n g, Subgroup.mem_map_of_mem _ hg⟩, hgy⟩
      · intro T hT
        obtain ⟨g, hg, hne⟩ := hsign (T.map (Fin.succEmb m)) (hT.map)
        refine ⟨tailHom m n g, Subgroup.mem_map_of_mem _ hg, ?_⟩
        simpa [Finset.prod_map, Fin.coe_succEmb] using hne
    have hmem' : ∀ y, y ∈ G.map (tailHom m n) := fun y => by rw [hG']; exact Subgroup.mem_top _
    -- the kernel of the projection, read in the coordinate `0`
    let N : Subgroup (Perm (Fin n)) :=
      G.comap (MonoidHom.mulSingle (fun _ : Fin (m + 1) => Perm (Fin n)) 0)
    have hNmem : ∀ x, x ∈ N ↔ Pi.mulSingle 0 x ∈ G := fun x => Iff.rfl
    have hN : N.Normal := by
      constructor
      intro x hx y
      obtain ⟨⟨g, hg⟩, hgy⟩ := hsurj 0 y
      have hgy' : g 0 = y := hgy
      have hconj : g * Pi.mulSingle 0 x * g⁻¹ = Pi.mulSingle 0 (y * x * y⁻¹) := by
        funext i
        by_cases hi : i = 0
        · subst hi
          simp [hgy']
        · simp [Pi.mulSingle_eq_of_ne hi]
      rw [hNmem, ← hconj]
      exact G.mul_mem (G.mul_mem hg ((hNmem x).1 hx)) (G.inv_mem hg)
    by_cases hNtop : N = ⊤
    · -- `N = S_n`: `G` is everything
      rw [eq_top_iff]
      intro p _
      obtain ⟨g, hg, hgp⟩ := Subgroup.mem_map.1 (hmem' (tailHom m n p))
      have h0 : Pi.mulSingle 0 ((g 0)⁻¹ * p 0) ∈ G := by
        rw [← hNmem, hNtop]
        exact Subgroup.mem_top _
      have hp : p = g * Pi.mulSingle 0 ((g 0)⁻¹ * p 0) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · have hj : g j.succ = p j.succ := congrFun hgp j
          simp [hj]
      rw [hp]
      exact G.mul_mem hg h0
    · -- `N ≤ A_n`: the sign at `0` factors through the projection, so a sign character is trivial on `G`
      exfalso
      have hNA := normal_le_alternating N hNtop
      let ρ : G →* (Fin m → Perm (Fin n)) := (tailHom m n).comp G.subtype
      let ψ : G →* ℤˣ := sign.comp ((Pi.evalMonoidHom (fun _ : Fin (m + 1) => Perm (Fin n)) 0).comp G.subtype)
      have hρ : Function.Surjective ρ := by
        intro y
        obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 (hmem' y)
        exact ⟨⟨g, hg⟩, rfl⟩
      have hker : ρ.ker ≤ ψ.ker := by
        rintro ⟨g, hg⟩ h
        rw [MonoidHom.mem_ker] at h ⊢
        have hg0 : g = Pi.mulSingle 0 (g 0) := by
          funext i
          refine Fin.cases (by simp) (fun j => ?_) i
          rw [Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero j)]
          exact congrFun h j
        have h0 : g 0 ∈ N := by
          rw [hNmem, ← hg0]
          exact hg
        exact mem_alternatingGroup.1 (hNA h0)
      let f := ρ.liftOfSurjective hρ ⟨ψ, hker⟩
      have hf : ∀ g : G, f (ρ g) = ψ g := fun g =>
        ρ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hρ) ⟨ψ, hker⟩ g
      obtain ⟨T', hT'⟩ := hom_eq_signProd f
      obtain ⟨g, hg, hne⟩ := hsign (insert 0 (T'.map (Fin.succEmb m))) (insert_nonempty _ _)
      apply hne
      have h1 := hf ⟨g, hg⟩
      rw [hT'] at h1
      change ∏ i ∈ T', sign (g i.succ) = sign (g 0) at h1
      rw [Finset.prod_insert (by simp [Fin.coe_succEmb, Fin.succ_ne_zero]), Finset.prod_map]
      simp only [Fin.coe_succEmb]
      rw [h1, Int.units_mul_self]

end RH.PrimeTuples

#print axioms RH.PrimeTuples.eq_top_of_signs
