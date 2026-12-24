import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProfile

set_option autoImplicit false

namespace R35.Cross

/-- Three different axes. -/
def IsTriangle (T : Finset V) : Prop := ∀ a : Axis, ∃! b : Bool, (a,b) ∈ T

theorem isTriangle_iff (T : Finset V) :
    IsTriangle T ↔ T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x.1 ≠ y.1 := by
  have hu : (Finset.univ : Finset Axis).card = 3 := by decide
  constructor
  · intro ht
    have hi : Set.InjOn Prod.fst (↑T : Set V) := by
      rintro ⟨a,b⟩ hb ⟨a',c⟩ hc he
      change a = a' at he
      subst a'
      exact Prod.ext rfl ((ht a).unique hb hc)
    have he : T.image Prod.fst = Finset.univ := by
      ext a
      obtain ⟨b,hb,_⟩ := ht a
      exact iff_of_true (Finset.mem_image.mpr ⟨(a,b),hb,rfl⟩) (Finset.mem_univ a)
    exact ⟨(Finset.card_image_iff.mpr hi).symm.trans (he ▸ hu),
      fun _ hx _ hy hn heq => hn (hi hx hy heq)⟩
  · rintro ⟨hc,ht⟩ a
    have hi : Set.InjOn Prod.fst (↑T : Set V) :=
      fun x hx y hy he => by_contra fun hn => ht x hx y hy hn he
    have he : T.image Prod.fst = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_image_iff.mpr hi, hu, hc])
    obtain ⟨⟨b,c⟩,hbc,h⟩ := Finset.mem_image.mp (he.symm ▸ Finset.mem_univ a :
      a ∈ T.image Prod.fst)
    change b = a at h
    subst b
    exact ⟨c,hbc,fun d hd => congrArg Prod.snd (hi hd hbc rfl)⟩

/-- The signed spatial action used by OH_GROUP. -/
def move (p : Equiv.Perm Axis) (flip : Axis → Bool) (v : V) : V :=
  (p v.1, v.2 != flip v.1)

theorem move_bijective (p : Equiv.Perm Axis) (flip : Axis → Bool) :
    Function.Bijective (move p flip) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h1 : p a = p c := congrArg Prod.fst h
  have := p.injective h1
  subst c
  have h2 : (b != flip a) = (d != flip a) := congrArg Prod.snd h
  cases hf : flip a <;> cases b <;> cases d <;> simp_all

theorem move_adjacency (p : Equiv.Perm Axis) (flip : Axis → Bool) (u v : V) :
    (move p flip u).1 ≠ (move p flip v).1 ↔ u.1 ≠ v.1 := by
  simp [move]

private theorem align_axes (A : Finset Axis) (m : Fin 4) (ha : A.card = m.val) :
    ∃ p : Equiv.Perm Axis, ∀ a, a ∈ A ↔ (p a).val < m.val := by
  let f : (↥A) ≃ (↥(extras m)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,ha,extras_size])
  refine ⟨f.extendSubtype, fun a => ?_⟩
  have h : a ∈ A ↔ f.extendSubtype a ∈ extras m :=
    ⟨fun h => f.extendSubtype_mem a h, fun h => by_contra fun hn => f.extendSubtype_not_mem a hn h⟩
  simpa [extras] using h

private theorem bits : ∀ b t s : Bool, (b != (t != s)) = s ↔ b = t := by decide

/-- Every triangle T and disjoint set U of m extra vertices can be put into
the canonical placement. In that gauge the occupied vertices and the side
vertices are exactly the tests used by Pattern.edges and Pattern.io. -/
theorem canonical_placement (T U : Finset V) (m : Fin 4)
    (ht : IsTriangle T) (hd : Disjoint T U) (hu : U.card = m.val) :
    ∃ (p : Equiv.Perm Axis) (flip : Axis → Bool), ∀ v : V,
      (v ∈ T ↔ move p flip v = tri m (p v.1)) ∧
      (v ∈ U ↔ side m (move p flip v)) ∧
      (v ∈ T ∪ U ↔ kept m (move p flip v)) := by
  choose t h using fun a => (ht a).exists
  have hm (a : Axis) (b : Bool) : (a,b) ∈ T ↔ b = t a :=
    ⟨fun hb => (ht a).unique hb (h a), fun he => he.symm ▸ h a⟩
  have hd' (a : Axis) (b : Bool) (hb : (a,b) ∈ U) : b ≠ t a :=
    fun he => Finset.disjoint_left.mp hd ((hm a b).mpr he) hb
  have same (a : Axis) (b c : Bool) (hb : b ≠ t a) (hc : c ≠ t a) : b = c := by
    cases he : t a <;> cases b <;> cases c <;> simp_all
  have hi : Set.InjOn Prod.fst (↑U : Set V) := by
    rintro ⟨a,b⟩ hb ⟨a',c⟩ hc he
    change a = a' at he
    subst a'
    exact Prod.ext rfl (same a b c (hd' _ _ hb) (hd' _ _ hc))
  obtain ⟨p,hp⟩ := align_axes (U.image Prod.fst) m ((Finset.card_image_iff.mpr hi).trans hu)
  have hm' (a : Axis) (b : Bool) : (a,b) ∈ U ↔ (p a).val < m.val ∧ b ≠ t a := by
    rw [← hp]
    constructor
    · exact fun hb => ⟨Finset.mem_image_of_mem _ hb, hd' _ _ hb⟩
    · rintro ⟨ha,hb⟩
      obtain ⟨⟨a',c⟩,hc,he⟩ := Finset.mem_image.mp ha
      change a' = a at he
      subst a'
      rwa [same a b c hb (hd' _ _ hc)]
  refine ⟨p, fun a => t a != decide ((p a).val < m.val), ?_⟩
  rintro ⟨a,b⟩
  simp only [Finset.mem_union, hm, hm', move, tri, side, kept, Prod.mk.injEq,
    true_and, bits, Bool.and_eq_true, Bool.or_eq_true]
  by_cases ha : (p a).val < m.val <;> cases he : t a <;> cases b <;> simp [ha]

end R35.Cross
