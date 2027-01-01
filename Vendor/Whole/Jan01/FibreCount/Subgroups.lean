import Mathlib

/-!
# Cyclic subgroups of order `N ℓ`, for `ℓ` prime to `N`

In an abelian group a cyclic subgroup of order `N ℓ`, with `ℓ` prime and `ℓ ∤ N`, is a cyclic subgroup of order `N` and a
subgroup of order `ℓ`, joined: `joinEquiv`. It carries homomorphisms with it (`join_map`). On the modular curve it is the
statement that a point of level `N ℓ` is a point of level `N` with a neighbour at `ℓ`.
-/

set_option autoImplicit false

namespace RH.FibreCount

/-- The cyclic subgroups of order `n`. -/
abbrev Cyc (A : Type*) [AddCommGroup A] (n : ℕ) : Type _ := {C : AddSubgroup A // IsAddCyclic C ∧ Nat.card C = n}

/-- The subgroups of order `ℓ`. -/
abbrev Ord (A : Type*) [AddCommGroup A] (ℓ : ℕ) : Type _ := {D : AddSubgroup A // Nat.card D = ℓ}

variable {A : Type*} [AddCommGroup A] {N ℓ : ℕ}

theorem exists_gen (C : AddSubgroup A) (hC : IsAddCyclic C) {n : ℕ} (hn : Nat.card C = n) :
    ∃ Q : A, AddSubgroup.zmultiples Q = C ∧ addOrderOf Q = n := by
  obtain ⟨Q, hQ⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top C).mp hC
  exact ⟨Q, hQ, by rw [← Nat.card_zmultiples, hQ, hn]⟩

theorem nsmul_eq_zero_of_mem {C : AddSubgroup A} {n : ℕ} (hn : Nat.card C = n) {P : A} (hP : P ∈ C) : n • P = 0 := by
  have h : Nat.card C • (⟨P, hP⟩ : C) = 0 := card_nsmul_eq_zero'
  have h2 := congrArg Subtype.val h
  rw [hn] at h2
  simpa using h2

/-- A multiple by a number prime to the order generates the same subgroup. -/
theorem zmultiples_nsmul_coprime {Q : A} {k : ℕ} (hk : k.Coprime (addOrderOf Q)) :
    AddSubgroup.zmultiples (k • Q) = AddSubgroup.zmultiples Q := by
  refine le_antisymm (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.nsmul_mem_zmultiples Q k)) ?_
  refine AddSubgroup.zmultiples_le_of_mem ?_
  obtain ⟨m, hm⟩ := exists_nsmul_eq_self_of_coprime hk
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by rw [natCast_zsmul]; exact hm⟩

theorem join_gen (hc : N.Coprime ℓ) {P Q : A} (hP : addOrderOf P = N) (hQ : addOrderOf Q = ℓ) :
    AddSubgroup.zmultiples (P + Q) = AddSubgroup.zmultiples P ⊔ AddSubgroup.zmultiples Q ∧
      addOrderOf (P + Q) = N * ℓ := by
  have h1 : addOrderOf (P + Q) = N * ℓ := by
    rw [(AddCommute.all P Q).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by rw [hP, hQ]; exact hc), hP, hQ]
  refine ⟨le_antisymm ?_ (sup_le ?_ ?_), h1⟩
  · exact AddSubgroup.zmultiples_le_of_mem (AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples P)
      (AddSubgroup.mem_zmultiples Q))
  · have h2 : ℓ • (P + Q) = ℓ • P := by rw [nsmul_add, ← hQ, addOrderOf_nsmul_eq_zero, add_zero]
    rw [← zmultiples_nsmul_coprime (Q := P) (k := ℓ) (by rw [hP]; exact hc.symm), ← h2]
    exact AddSubgroup.zmultiples_le_of_mem (AddSubgroup.nsmul_mem_zmultiples _ _)
  · have h2 : N • (P + Q) = N • Q := by rw [nsmul_add, ← hP, addOrderOf_nsmul_eq_zero, zero_add]
    rw [← zmultiples_nsmul_coprime (Q := Q) (k := N) (by rw [hQ]; exact hc), ← h2]
    exact AddSubgroup.zmultiples_le_of_mem (AddSubgroup.nsmul_mem_zmultiples _ _)

/-- The join of a cyclic subgroup of order `N` and one of order `ℓ` is cyclic of order `N ℓ`. -/
theorem join_cyc (hℓ : ℓ.Prime) (hc : N.Coprime ℓ) (C : Cyc A N) (D : Ord A ℓ) :
    IsAddCyclic ↥(C.1 ⊔ D.1) ∧ Nat.card ↥(C.1 ⊔ D.1) = N * ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨P, hP, hPo⟩ := exists_gen C.1 C.2.1 C.2.2
  obtain ⟨Q, hQ, hQo⟩ := exists_gen D.1 (isAddCyclic_of_prime_card D.2) D.2
  obtain ⟨h1, h2⟩ := join_gen hc hPo hQo
  rw [← hP, ← hQ, ← h1]
  exact ⟨inferInstance, by rw [Nat.card_zmultiples, h2]⟩

/-- The join. -/
def join (hℓ : ℓ.Prime) (hc : N.Coprime ℓ) (p : Cyc A N × Ord A ℓ) : Cyc A (N * ℓ) :=
  ⟨p.1.1 ⊔ p.2.1, join_cyc hℓ hc p.1 p.2⟩

/-- `ℓ` times a point of the join lies in the part of order `N`. -/
theorem nsmul_mem_of_mem_join {C : AddSubgroup A} {D : AddSubgroup A} (hD : Nat.card D = ℓ) {T : A} (hT : T ∈ C ⊔ D) :
    ℓ • T ∈ C := by
  obtain ⟨c, hc, d, hd, rfl⟩ := AddSubgroup.mem_sup.mp hT
  rw [nsmul_add, nsmul_eq_zero_of_mem hD hd, add_zero]
  exact C.nsmul_mem hc ℓ

/-- The part of order `N` is what `N` kills. -/
theorem mem_left_iff (hc : N.Coprime ℓ) {C D : AddSubgroup A} (hC : Nat.card C = N) (hD : Nat.card D = ℓ) (T : A) :
    T ∈ C ↔ T ∈ C ⊔ D ∧ N • T = 0 := by
  refine ⟨fun h => ⟨AddSubgroup.mem_sup_left h, nsmul_eq_zero_of_mem hC h⟩, fun ⟨h, h0⟩ => ?_⟩
  obtain ⟨c, hcc, d, hd, rfl⟩ := AddSubgroup.mem_sup.mp h
  rw [nsmul_add, nsmul_eq_zero_of_mem hC hcc, zero_add] at h0
  have h1 : addOrderOf d ∣ Nat.gcd N ℓ :=
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (nsmul_eq_zero_of_mem hD hd))
  rw [hc.gcd_eq_one, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h1
  rw [h1, add_zero]
  exact hcc

theorem join_bijective (hℓ : ℓ.Prime) (hN : N ≠ 0) (hc : N.Coprime ℓ) :
    Function.Bijective (join (A := A) hℓ hc) := by
  constructor
  · rintro ⟨C, D⟩ ⟨C', D'⟩ h
    have h1 : C.1 ⊔ D.1 = C'.1 ⊔ D'.1 := congrArg Subtype.val h
    have e1 : C.1 = C'.1 := by
      ext T
      rw [mem_left_iff hc C.2.2 D.2, mem_left_iff hc C'.2.2 D'.2, h1]
    have e2 : D.1 = D'.1 := by
      ext T
      rw [mem_left_iff hc.symm D.2 C.2.2, mem_left_iff hc.symm D'.2 C'.2.2, sup_comm, h1, sup_comm]
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
  · intro H
    obtain ⟨R, hR, hRo⟩ := exists_gen H.1 H.2.1 H.2.2
    have o1 : addOrderOf (ℓ • R) = N := by
      rw [addOrderOf_nsmul_of_dvd hℓ.ne_zero (hRo ▸ Dvd.intro_left N rfl), hRo, Nat.mul_div_cancel _ hℓ.pos]
    have o2 : addOrderOf (N • R) = ℓ := by
      rw [addOrderOf_nsmul_of_dvd hN (hRo ▸ Dvd.intro ℓ rfl), hRo, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hN)]
    refine ⟨(⟨AddSubgroup.zmultiples (ℓ • R), inferInstance, by rw [Nat.card_zmultiples, o1]⟩,
      ⟨AddSubgroup.zmultiples (N • R), by rw [Nat.card_zmultiples, o2]⟩), Subtype.ext ?_⟩
    show AddSubgroup.zmultiples (ℓ • R) ⊔ AddSubgroup.zmultiples (N • R) = H.1
    rw [← (join_gen hc o1 o2).1, ← add_nsmul, ← hR]
    refine zmultiples_nsmul_coprime ?_
    rw [hRo]
    exact Nat.Coprime.mul_right (by simpa using hc.symm) (by simpa using hc)

/-- **A cyclic subgroup of order `N ℓ` is a cyclic subgroup of order `N` and a subgroup of order `ℓ`.** -/
noncomputable def joinEquiv (hℓ : ℓ.Prime) (hN : N ≠ 0) (hc : N.Coprime ℓ) : Cyc A N × Ord A ℓ ≃ Cyc A (N * ℓ) :=
  Equiv.ofBijective _ (join_bijective hℓ hN hc)

/-- An automorphism permutes the subgroups of order `ℓ`. -/
def ordMap (a : A ≃+ A) : Ord A ℓ ≃ Ord A ℓ where
  toFun D := ⟨D.1.map a.toAddMonoidHom,
    (Nat.card_congr (D.1.equivMapOfInjective a.toAddMonoidHom a.injective).toEquiv).symm.trans D.2⟩
  invFun D := ⟨D.1.map a.symm.toAddMonoidHom,
    (Nat.card_congr (D.1.equivMapOfInjective a.symm.toAddMonoidHom a.symm.injective).toEquiv).symm.trans D.2⟩
  left_inv D := Subtype.ext (by
    show (D.1.map a.toAddMonoidHom).map a.symm.toAddMonoidHom = D.1
    rw [AddSubgroup.map_map]
    convert AddSubgroup.map_id D.1
    ext; simp)
  right_inv D := Subtype.ext (by
    show (D.1.map a.symm.toAddMonoidHom).map a.toAddMonoidHom = D.1
    rw [AddSubgroup.map_map]
    convert AddSubgroup.map_id D.1
    ext; simp)

end RH.FibreCount
