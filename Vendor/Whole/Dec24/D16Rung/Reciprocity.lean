import Mathlib
import Vendor.Whole.Dec24.D16Rung.TwoTableD

/-!
# Reciprocity of the rank-16 neighbour counts

Tom, 2026-12-24: "keep going, prove reciprocity at odd p".
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.D16Rung

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.GluedGenus RH.Rank16Holonomy RH.ShtukaFamily

/-! ## 1. Double counting under a group action -/

section DoubleCount

variable {G X : Type*} [Group G] (act : G → X → X)

/-- **Arrows from `M` into the neighbours of `L`**: the `g` with `g M` a neighbour of `L` are the neighbours of `L` of the
type of `M`, each `|Stab M|` times. -/
theorem card_arrows (hmul : ∀ g h x, act (g * h) x = act g (act h x)) (hone : ∀ x, act 1 x = x)
    (Nb : X → Set X) (L M : X) :
    Nat.card {g : G // act g M ∈ Nb L} =
      Nat.card {B : X // B ∈ Nb L ∧ ∃ g : G, act g M = B} * Nat.card {s : G // act s M = M} := by
  classical
  rw [← Nat.card_prod]
  let r : {B : X // B ∈ Nb L ∧ ∃ g : G, act g M = B} → G := fun B => Classical.choose B.2.2
  have hr : ∀ B, act (r B) M = B.1 := fun B => Classical.choose_spec B.2.2
  let fwd : {g : G // act g M ∈ Nb L} → {B : X // B ∈ Nb L ∧ ∃ g : G, act g M = B} :=
    fun g => ⟨act g.1 M, g.2, g.1, rfl⟩
  have hstab : ∀ g, act ((r (fwd g))⁻¹ * g.1) M = M := by
    intro g
    rw [hmul, show act g.1 M = act (r (fwd g)) M from (hr (fwd g)).symm, ← hmul, inv_mul_cancel, hone]
  have hback : ∀ q : {B : X // B ∈ Nb L ∧ ∃ g : G, act g M = B} × {s : G // act s M = M},
      act (r q.1 * q.2.1) M ∈ Nb L := by
    intro q
    rw [hmul, q.2.2, hr]
    exact q.1.2.1
  refine Nat.card_congr
    { toFun := fun g => (fwd g, ⟨(r (fwd g))⁻¹ * g.1, hstab g⟩)
      invFun := fun q => ⟨r q.1 * q.2.1, hback q⟩
      left_inv := fun g => Subtype.ext (mul_inv_cancel_left _ _)
      right_inv := fun q => ?_ }
  have h1 : fwd ⟨r q.1 * q.2.1, hback q⟩ = q.1 := Subtype.ext (by
    show act (r q.1 * q.2.1) M = q.1.1
    rw [hmul, q.2.2, hr])
  refine Prod.ext h1 (Subtype.ext ?_)
  show (r (fwd ⟨r q.1 * q.2.1, hback q⟩))⁻¹ * (r q.1 * q.2.1) = q.2.1
  rw [h1, inv_mul_cancel_left]

/-- **Double counting**: if neighbours are carried to neighbours and the neighbour relation is symmetric between the
types of `L` and `M`, then `N(L, M) |Stab M| = N(M, L) |Stab L|`. -/
theorem double_count (hmul : ∀ g h x, act (g * h) x = act g (act h x)) (hone : ∀ x, act 1 x = x)
    (Nb : X → Set X) (heq : ∀ g A B, B ∈ Nb A → act g B ∈ Nb (act g A)) (L M : X)
    (hLM : ∀ g : G, act g M ∈ Nb L → L ∈ Nb (act g M)) (hML : ∀ g : G, act g L ∈ Nb M → M ∈ Nb (act g L)) :
    Nat.card {B : X // B ∈ Nb L ∧ ∃ g : G, act g M = B} * Nat.card {s : G // act s M = M} =
      Nat.card {B : X // B ∈ Nb M ∧ ∃ g : G, act g L = B} * Nat.card {s : G // act s L = L} := by
  rw [← card_arrows act hmul hone Nb L M, ← card_arrows act hmul hone Nb M L]
  have back : ∀ g : G, ∀ A B : X, B ∈ Nb (act g A) → act g⁻¹ B ∈ Nb A := by
    intro g A B h
    have := heq g⁻¹ _ _ h
    rwa [← hmul, inv_mul_cancel, hone] at this
  exact Nat.card_congr
    { toFun := fun g => ⟨g.1⁻¹, back g.1 M L (hLM g.1 g.2)⟩
      invFun := fun h => ⟨h.1⁻¹, back h.1 L M (hML h.1 h.2)⟩
      left_inv := fun g => Subtype.ext (inv_inv _)
      right_inv := fun h => Subtype.ext (inv_inv _) }

end DoubleCount

/-! ## 2. The isometry group of `ℚ¹⁶` and its action on lattices -/

/-- `ℚ¹⁶`, with the dot product (the lattice form is `½ x · y`). -/
abbrev V16 := Fin 16 → ℚ

/-- The linear isometries of `ℚ¹⁶`. -/
def isoGroup : Subgroup (V16 ≃ₗ[ℚ] V16) where
  carrier := {g | ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y}
  mul_mem' {g h} hg hh x y := by
    show g (h x) ⬝ᵥ g (h y) = x ⬝ᵥ y
    rw [hg, hh]
  one_mem' _ _ := rfl
  inv_mem' {g} hg x y := by
    show g.symm x ⬝ᵥ g.symm y = x ⬝ᵥ y
    rw [← hg (g.symm x) (g.symm y), LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- An isometry acting on lattices. -/
def actL (g : isoGroup) (A : AddSubgroup V16) : AddSubgroup V16 :=
  A.map (g.1 : V16 →ₗ[ℚ] V16).toAddMonoidHom

theorem mem_actL {g : isoGroup} {A : AddSubgroup V16} {x : V16} : x ∈ actL g A ↔ ∃ y ∈ A, g.1 y = x :=
  AddSubgroup.mem_map

theorem actL_mul (g h : isoGroup) (A : AddSubgroup V16) : actL (g * h) A = actL g (actL h A) := by
  ext x
  simp only [mem_actL]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨h.1 y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem actL_one (A : AddSubgroup V16) : actL 1 A = A := by
  ext x
  rw [mem_actL]
  exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; exact hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem dot_injective {f : V16 →ₗ[ℚ] V16} (hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) : Function.Injective f := by
  intro x y hxy
  have : (x - y) ⬝ᵥ (x - y) = 0 := by rw [← hf, map_sub, hxy, sub_self, zero_dotProduct]
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)

/-- `IsIsom` is the action of the isometry group. -/
theorem isIsom_iff_act {A B : AddSubgroup V16} : IsIsom A B ↔ ∃ g : isoGroup, actL g A = B := by
  constructor
  · rintro ⟨f, hf, hAB⟩
    let e := LinearEquiv.ofInjectiveEndo f (dot_injective hf)
    have he : ∀ x, e x = f x := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo f _) x
    refine ⟨⟨e, fun x y => by rw [he, he, hf]⟩, ?_⟩
    rw [← hAB]
    ext x
    simp only [mem_actL, AddSubgroup.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ => ⟨y, hy, by rw [← hyx]; exact (he y).symm⟩,
      fun ⟨y, hy, hyx⟩ => ⟨y, hy, by rw [← hyx]; exact he y⟩⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(g.1 : V16 →ₗ[ℚ] V16), g.2, rfl⟩

theorem IsIsom.symm' {A B : AddSubgroup V16} (h : IsIsom A B) : IsIsom B A := by
  obtain ⟨g, rfl⟩ := isIsom_iff_act.1 h
  exact isIsom_iff_act.2 ⟨g⁻¹, by rw [← actL_mul, inv_mul_cancel, actL_one]⟩

/-! ## 3. Even unimodular lattices and their neighbours, intrinsically -/

/-- An even unimodular lattice for `½ x · y`: `x · y ∈ 2ℤ`, `x · x ∈ 4ℤ`, and its own dual. -/
structure GoodLat (A : AddSubgroup V16) : Prop where
  integral : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t
  even : ∀ x ∈ A, ∃ t : ℤ, x ⬝ᵥ x = 4 * t
  dual : ∀ x : V16, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A

theorem goodLat_actL (g : isoGroup) {A : AddSubgroup V16} (hA : GoodLat A) : GoodLat (actL g A) where
  integral := by
    rintro _ hx _ hy
    obtain ⟨x, hx', rfl⟩ := mem_actL.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_actL.1 hy
    rw [g.2]
    exact hA.integral x hx' y hy'
  even := by
    rintro _ hx
    obtain ⟨x, hx', rfl⟩ := mem_actL.1 hx
    rw [g.2]
    exact hA.even x hx'
  dual := by
    intro x hx
    refine mem_actL.2 ⟨g.1.symm x, hA.dual _ fun y hy => ?_, LinearEquiv.apply_symm_apply _ _⟩
    obtain ⟨t, ht⟩ := hx (g.1 y) (mem_actL.2 ⟨y, hy, rfl⟩)
    exact ⟨t, by rw [← g.2, LinearEquiv.apply_symm_apply, ht]⟩

/-- `A_v = {y ∈ A : y · v ∈ 2pℤ}`, that is `½ y · v ∈ pℤ`. -/
def subV (A : AddSubgroup V16) (p : ℕ) (v : V16) : AddSubgroup V16 where
  carrier := {y | y ∈ A ∧ ∃ t : ℤ, y ⬝ᵥ v = 2 * p * t}
  add_mem' := by
    rintro a b ⟨ha, s, hs⟩ ⟨hb, t, ht⟩
    exact ⟨add_mem ha hb, s + t, by rw [add_dotProduct, hs, ht]; push_cast; ring⟩
  zero_mem' := ⟨zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨ha, s, hs⟩
    exact ⟨neg_mem ha, -s, by rw [neg_dotProduct, hs]; push_cast; ring⟩

theorem mem_subV {A : AddSubgroup V16} {p : ℕ} {v y : V16} :
    y ∈ subV A p v ↔ y ∈ A ∧ ∃ t : ℤ, y ⬝ᵥ v = 2 * p * t := Iff.rfl

/-- **The `p`-neighbour of `A` along `v`**: `A_v + ℤ v/p`. -/
def nbV (A : AddSubgroup V16) (p : ℕ) (v : V16) : AddSubgroup V16 :=
  subV A p v ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • v)

theorem mem_nbV {A : AddSubgroup V16} {p : ℕ} {v z : V16} :
    z ∈ nbV A p v ↔ ∃ y ∈ subV A p v, ∃ k : ℤ, z = y + k • ((p : ℚ)⁻¹ • v) := by
  rw [nbV, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, w, hw, rfl⟩
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hw
    exact ⟨y, hy, k, rfl⟩
  · rintro ⟨y, hy, k, rfl⟩
    exact ⟨y, hy, _, AddSubgroup.mem_zmultiples_iff.2 ⟨k, rfl⟩, rfl⟩

/-- `v` is an admissible vector for a `p`-neighbour: `v ∈ A`, `v/p ∉ A`, `v · v ∈ 4p²ℤ`. -/
def AdmV (A : AddSubgroup V16) (p : ℕ) (v : V16) : Prop :=
  v ∈ A ∧ (p : ℚ)⁻¹ • v ∉ A ∧ ∃ t : ℤ, v ⬝ᵥ v = 4 * p ^ 2 * t

/-- **The `p`-neighbours of `A`.** -/
def NbV (p : ℕ) (A : AddSubgroup V16) : Set (AddSubgroup V16) := {B | ∃ v, AdmV A p v ∧ B = nbV A p v}

theorem actL_subV (g : isoGroup) (A : AddSubgroup V16) (p : ℕ) (v : V16) :
    actL g (subV A p v) = subV (actL g A) p (g.1 v) := by
  ext x
  simp only [mem_actL, mem_subV]
  constructor
  · rintro ⟨y, ⟨hy, t, ht⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, t, by rw [g.2 y v, ht]⟩
  · rintro ⟨⟨y, hy, rfl⟩, t, ht⟩
    exact ⟨y, ⟨hy, t, by rw [← g.2 y v, ht]⟩, rfl⟩

theorem actL_nbV (g : isoGroup) (A : AddSubgroup V16) (p : ℕ) (v : V16) :
    actL g (nbV A p v) = nbV (actL g A) p (g.1 v) := by
  ext x
  simp only [mem_actL, mem_nbV]
  constructor
  · rintro ⟨_, ⟨y, hy, k, rfl⟩, rfl⟩
    refine ⟨g.1 y, ?_, k, by rw [map_add, map_zsmul, map_smul]⟩
    rw [← actL_subV]
    exact mem_actL.2 ⟨y, hy, rfl⟩
  · rintro ⟨_, hy, k, rfl⟩
    rw [← actL_subV] at hy
    obtain ⟨y, hy', rfl⟩ := mem_actL.1 hy
    exact ⟨y + k • ((p : ℚ)⁻¹ • v), ⟨y, hy', k, rfl⟩, by rw [map_add, map_zsmul, map_smul]⟩

theorem actL_admV (g : isoGroup) {A : AddSubgroup V16} {p : ℕ} {v : V16} (h : AdmV A p v) :
    AdmV (actL g A) p (g.1 v) := by
  obtain ⟨hv, hvp, t, ht⟩ := h
  refine ⟨mem_actL.2 ⟨v, hv, rfl⟩, fun hm => hvp ?_, t, by rw [g.2, ht]⟩
  obtain ⟨y, hy, hyv⟩ := mem_actL.1 hm
  have : y = (p : ℚ)⁻¹ • v := g.1.injective (by rw [hyv, map_smul])
  rw [← this]
  exact hy

/-- **Isometries carry neighbours to neighbours.** -/
theorem actL_mem_NbV (g : isoGroup) {p : ℕ} {A B : AddSubgroup V16} (h : B ∈ NbV p A) :
    actL g B ∈ NbV p (actL g A) := by
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨g.1 v, actL_admV g hv, actL_nbV g A p v⟩

section Symm

variable {A : AddSubgroup V16} (hA : GoodLat A) {p : ℕ} (hp : p.Prime) {v : V16} (hv : AdmV A p v)
include hA hp hv

omit hA in
/-- Every vector of the neighbour has `z · v ∈ 2pℤ`. -/
theorem dot_of_mem_nbV {z : V16} (hz : z ∈ nbV A p v) : ∃ t : ℤ, z ⬝ᵥ v = 2 * p * t := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨y, ⟨-, s, hs⟩, k, rfl⟩ := mem_nbV.1 hz
  obtain ⟨-, -, tv, htv⟩ := hv
  refine ⟨s + 2 * k * tv, ?_⟩
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hs, htv, zsmul_eq_mul, smul_eq_mul,
    show (p : ℚ)⁻¹ * (4 * p ^ 2 * tv) = 4 * p * tv * ((p : ℚ)⁻¹ * p) by ring, inv_mul_cancel₀ hp0]
  push_cast
  ring

/-- A vector of `A` off `A_v`: `a · v = 2m` with `p ∤ m`. -/
theorem exists_off : ∃ a ∈ A, ∃ m : ℤ, a ⬝ᵥ v = 2 * m ∧ ¬ (p : ℤ) ∣ m := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_contra h
  push Not at h
  apply hv.2.1
  refine hA.dual _ fun y hy => ?_
  obtain ⟨m, hm⟩ := hA.integral y hy v hv.1
  obtain ⟨s, hs⟩ := h y hy m hm
  refine ⟨s, ?_⟩
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, hm, hs,
    show (p : ℚ)⁻¹ * (2 * ((p * s : ℤ) : ℚ)) = 2 * s * ((p : ℚ)⁻¹ * p) by push_cast; ring, inv_mul_cancel₀ hp0,
    mul_one]

omit hv in
/-- With `a · v = 2m`, `p ∤ m`, every vector of `A` is in `A_v + ℤ a`. -/
theorem exists_shift (hvA : v ∈ A) {a : V16} (ha : a ∈ A) {m : ℤ} (hm : a ⬝ᵥ v = 2 * m) (hpm : ¬ (p : ℤ) ∣ m)
    {y : V16} (hy : y ∈ A) : ∃ i : ℤ, y - i • a ∈ subV A p v := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := hA.integral y hy v hvA
  have hm0 : (m : ZMod p) ≠ 0 := fun h => hpm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 h)
  set i : ℤ := (((n : ZMod p) * (m : ZMod p)⁻¹).val : ℤ) with hi
  have hiv : (i : ZMod p) = (n : ZMod p) * (m : ZMod p)⁻¹ := by rw [hi]; simp
  have hd : (p : ℤ) ∣ n - i * m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hiv, mul_assoc, inv_mul_cancel₀ hm0, mul_one, sub_self]
  obtain ⟨s, hs⟩ := hd
  refine ⟨i, sub_mem hy (AddSubgroup.zsmul_mem _ ha i), s, ?_⟩
  rw [sub_dotProduct, smul_dotProduct, hn, hm, zsmul_eq_mul,
    show (2 : ℚ) * n - i * (2 * m) = 2 * ((n - i * m : ℤ) : ℚ) by push_cast; ring, hs]
  push_cast
  ring

/-- **The neighbour relation is symmetric**: `A` is a `p`-neighbour of its `p`-neighbour, along `p a` for any `a ∈ A`
off `A_v`. -/
theorem symm_nbV : A ∈ NbV p (nbV A p v) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  obtain ⟨a, ha, m, hm, hpm⟩ := exists_off hA hp hv
  have hdot := fun z (hz : z ∈ nbV A p v) => dot_of_mem_nbV hp hv hz
  obtain ⟨hvA, -, tv, htv⟩ := hv
  set u : V16 := (p : ℚ) • a with hu
  have hua : (p : ℚ)⁻¹ • u = a := inv_smul_smul₀ hp0 a
  have huA : u ∈ A := by rw [hu, Nat.cast_smul_eq_nsmul]; exact nsmul_mem ha p
  have hupv : u ∈ subV A p v := ⟨huA, m, by rw [hu, smul_dotProduct, hm, smul_eq_mul]; ring⟩
  refine ⟨u, ⟨AddSubgroup.mem_sup_left hupv, ?_, ?_⟩, ?_⟩
  · rw [hua]
    intro haB
    obtain ⟨t, ht⟩ := hdot a haB
    apply hpm
    refine ⟨t, ?_⟩
    have : (m : ℚ) = (p : ℚ) * t := by linear_combination (1 / 2 : ℚ) * (hm.symm.trans ht)
    exact_mod_cast this
  · obtain ⟨ta, hta⟩ := hA.even a ha
    exact ⟨ta, by rw [hu, smul_dotProduct, dotProduct_smul, hta, smul_eq_mul, smul_eq_mul]; ring⟩
  · apply le_antisymm
    · intro x hx
      rw [mem_nbV]
      obtain ⟨i, hi⟩ := exists_shift hA hp hvA ha hm hpm hx
      refine ⟨x - i • a, ⟨AddSubgroup.mem_sup_left hi, ?_⟩, i, by rw [hua, sub_add_cancel]⟩
      obtain ⟨r, hr⟩ := hA.integral _ hi.1 a ha
      exact ⟨r, by rw [hu, dotProduct_smul, hr, smul_eq_mul]; ring⟩
    · rw [nbV, sup_le_iff]
      refine ⟨fun z ⟨hz, q, hq⟩ => ?_, ?_⟩
      · obtain ⟨y, ⟨hyA, s, hs⟩, k, rfl⟩ := mem_nbV.1 hz
        obtain ⟨r, hr⟩ := hA.integral y hyA a ha
        have hkm : (p : ℤ) ∣ k * m := by
          refine ⟨q - r, ?_⟩
          have h1 : (y + k • ((p : ℚ)⁻¹ • v)) ⬝ᵥ u = 2 * p * r + 2 * k * m := by
            rw [hu, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_dotProduct, hr, dotProduct_comm, hm,
              zsmul_eq_mul, smul_eq_mul, smul_eq_mul]
            field_simp
          have : ((k * m : ℤ) : ℚ) = ((p * (q - r) : ℤ) : ℚ) := by push_cast; linarith
          exact_mod_cast this
        rcases hpr.dvd_or_dvd hkm with ⟨k', rfl⟩ | h
        · have : ((p : ℤ) * k') • ((p : ℚ)⁻¹ • v) = k' • v := by
            rw [mul_comm, mul_zsmul, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hp0]
          rw [this]
          exact add_mem hyA (AddSubgroup.zsmul_mem _ hvA k')
        · exact absurd h hpm
      · rw [AddSubgroup.zmultiples_le, hua]
        exact ha

/-- **The neighbour of an even unimodular lattice is even unimodular.** -/
theorem goodLat_nbV : GoodLat (nbV A p v) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨hvA, hvp, tv, htv⟩ := hv
  have hw : ((p : ℚ)⁻¹ • v) ⬝ᵥ ((p : ℚ)⁻¹ • v) = 4 * tv := by
    rw [smul_dotProduct, dotProduct_smul, htv, smul_eq_mul, smul_eq_mul,
      show (p : ℚ)⁻¹ * ((p : ℚ)⁻¹ * (4 * p ^ 2 * tv)) = (p : ℚ)⁻¹ * (p * ((p : ℚ)⁻¹ * (p * (4 * tv)))) by ring,
      inv_mul_cancel_left₀ hp0, inv_mul_cancel_left₀ hp0]
  have hyw : ∀ y ∈ subV A p v, ∃ s : ℤ, y ⬝ᵥ ((p : ℚ)⁻¹ • v) = 2 * s := by
    rintro y ⟨-, s, hs⟩
    exact ⟨s, by rw [dotProduct_smul, hs, smul_eq_mul, show (p : ℚ)⁻¹ * (2 * p * s) = (p : ℚ)⁻¹ * (p * (2 * s)) by
      ring, inv_mul_cancel_left₀ hp0]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨x', ⟨hx'A, b, hb⟩, k, rfl⟩ := mem_nbV.1 hx
    obtain ⟨y', ⟨hy'A, c, hc⟩, l, rfl⟩ := mem_nbV.1 hy
    obtain ⟨a, ha⟩ := hA.integral x' hx'A y' hy'A
    refine ⟨a + l * b + k * c + 2 * k * l * tv, ?_⟩
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul]
    rw [ha, hb, dotProduct_comm v y', hc, htv]
    simp only [zsmul_eq_mul, smul_eq_mul]
    field_simp
    push_cast
    ring
  · intro x hx
    obtain ⟨x', ⟨hx'A, b, hb⟩, k, rfl⟩ := mem_nbV.1 hx
    obtain ⟨a, ha⟩ := hA.even x' hx'A
    refine ⟨a + k * b + k ^ 2 * tv, ?_⟩
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul]
    rw [ha, hb, dotProduct_comm v x', hb, htv]
    simp only [zsmul_eq_mul, smul_eq_mul]
    field_simp
    push_cast
    ring
  · intro x hx
    obtain ⟨a, ha, m, hm, hpm⟩ := exists_off hA hp ⟨hvA, hvp, tv, htv⟩
    -- `p x ∈ A`
    have hpx : (p : ℚ) • x ∈ A := by
      refine hA.dual _ fun y hy => ?_
      obtain ⟨n, hn⟩ := hA.integral y hy v hvA
      have hpy : (p : ℚ) • y ∈ nbV A p v := by
        refine AddSubgroup.mem_sup_left ⟨?_, n, by rw [smul_dotProduct, hn, smul_eq_mul]; ring⟩
        rw [Nat.cast_smul_eq_nsmul]
        exact nsmul_mem hy p
      obtain ⟨t, ht⟩ := hx _ hpy
      exact ⟨t, by rw [smul_dotProduct, smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, ht]⟩
    obtain ⟨r, hr⟩ := hA.integral _ hpx a ha
    have : Fact p.Prime := ⟨hp⟩
    have hm0 : (m : ZMod p) ≠ 0 := fun h => hpm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 h)
    set j : ℤ := (((r : ZMod p) * (m : ZMod p)⁻¹).val : ℤ) with hj
    have hjv : (j : ZMod p) = (r : ZMod p) * (m : ZMod p)⁻¹ := by rw [hj]; simp
    obtain ⟨s, hs⟩ : (p : ℤ) ∣ r - j * m := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hjv, mul_assoc, inv_mul_cancel₀ hm0, mul_one, sub_self]
    set x' := x - j • ((p : ℚ)⁻¹ • v) with hx'
    have hwB : (p : ℚ)⁻¹ • v ∈ nbV A p v := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
    -- `x' · a ∈ 2ℤ`
    have hx'a : x' ⬝ᵥ a = 2 * s := by
      have h1 : x ⬝ᵥ a = (p : ℚ)⁻¹ * (2 * r) := by
        rw [← hr, smul_dotProduct, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
      rw [hx', sub_dotProduct, h1, smul_dotProduct, smul_dotProduct, dotProduct_comm v a, hm, zsmul_eq_mul,
        smul_eq_mul]
      have : ((r - j * m : ℤ) : ℚ) = ((p * s : ℤ) : ℚ) := by rw [hs]
      push_cast at this
      have e1 : (p : ℚ)⁻¹ * (2 * r) - j * ((p : ℚ)⁻¹ * (2 * m)) = (p : ℚ)⁻¹ * (p * (2 * s)) := by
        rw [show (p : ℚ) * (2 * s) = 2 * (p * s) by ring, ← this]
        ring
      rw [e1, inv_mul_cancel_left₀ hp0]
    -- `x' ∈ A`
    have hx'A : x' ∈ A := by
      refine hA.dual _ fun y hy => ?_
      obtain ⟨i, hi⟩ := exists_shift hA hp hvA ha hm hpm hy
      have hyi : y = (y - i • a) + i • a := by abel
      obtain ⟨t1, ht1⟩ := hx _ (AddSubgroup.mem_sup_left hi)
      obtain ⟨t2, ht2⟩ := hyw _ hi
      refine ⟨t1 - j * t2 + i * s, ?_⟩
      rw [hyi, dotProduct_add, dotProduct_smul, hx'a, hx', sub_dotProduct, ht1, smul_dotProduct,
        dotProduct_comm ((p : ℚ)⁻¹ • v), ht2]
      simp only [zsmul_eq_mul, smul_eq_mul]
      push_cast
      ring
    -- `x' · v ∈ 2pℤ`, so `x' ∈ A_v`
    have hx'v : x' ∈ subV A p v := by
      refine ⟨hx'A, ?_⟩
      obtain ⟨q, hq⟩ := hx _ hwB
      refine ⟨q - 2 * j * tv, ?_⟩
      have hxv : x ⬝ᵥ v = p * (2 * q) := by
        rw [← hq, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
      rw [hx', sub_dotProduct, hxv, smul_dotProduct, smul_dotProduct, htv, zsmul_eq_mul, smul_eq_mul]
      field_simp
      push_cast
      ring
    rw [show x = x' + j • ((p : ℚ)⁻¹ • v) by rw [hx', sub_add_cancel]]
    exact add_mem (AddSubgroup.mem_sup_left hx'v) (AddSubgroup.zsmul_mem _ hwB j)

end Symm

/-! ## 4. Construction A lattices: even unimodular, finite automorphism groups -/

theorem goodLat_latA {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)}
    (h1 : ∀ y ∈ constrA gen, ∀ y' ∈ constrA gen, (2 : ℤ) ∣ y ⬝ᵥ y') (h2 : ∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y)
    (h3 : ∀ v : Fin 16 → ℚ, (∀ y ∈ constrA gen, ∃ t : ℤ, v ⬝ᵥ (fun i => (y i : ℚ)) = 2 * t) →
      ∃ y ∈ constrA gen, v = fun i => (y i : ℚ)) : GoodLat (latA gen) where
  integral := by
    rintro _ hx _ hy
    obtain ⟨x, hx', rfl⟩ := mem_latA.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_latA.1 hy
    obtain ⟨t, ht⟩ := h1 x hx' y hy'
    exact ⟨t, by rw [toQ_dot, ht]; push_cast; ring⟩
  even := by
    rintro _ hx
    obtain ⟨x, hx', rfl⟩ := mem_latA.1 hx
    obtain ⟨t, ht⟩ := h2 x hx'
    exact ⟨t, by rw [toQ_dot, ht]; push_cast; ring⟩
  dual := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := h3 x fun y hy => hx _ (mem_latA.2 ⟨y, hy, rfl⟩)
    exact mem_latA.2 ⟨y, hy, rfl⟩

/-- **`E8 ⊕ E8` is even unimodular.** -/
theorem goodLat_E : GoodLat (latA H2) :=
  goodLat_latA (hamPow_even_unimodular 2).1 (hamPow_even_unimodular 2).2.1
    fun v hv => ((hamPow_even_unimodular 2).2.2.1 v).1 hv

/-- **`D16⁺` is even unimodular.** -/
theorem goodLat_D : GoodLat (latA d16Gen) :=
  goodLat_latA d16_even_unimodular.1 d16_even_unimodular.2.1 fun v hv => (d16_even_unimodular.2.2.1 v).1 hv

/-- `2eᵢ`. -/
def twoE16 (i : Fin 16) : V16 := Pi.single i 2

theorem twoE16_mem (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) (i : Fin 16) : twoE16 i ∈ latA gen := by
  refine mem_latA.2 ⟨(2 : ℤ) • Pi.single i 1, two_smul_mem gen _, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp [twoE16, toQ_apply]
  · simp [twoE16, toQ_apply, hj]

theorem twoE16_dot (i : Fin 16) : twoE16 i ⬝ᵥ twoE16 i = 4 := by
  rw [twoE16, single_dotProduct, Pi.single_eq_same]
  norm_num

/-- The vectors of `½ x · x = 2` in Construction A: finitely many. -/
theorem finite_norm4 (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) :
    {x : V16 | x ∈ latA gen ∧ x ⬝ᵥ x = 4}.Finite := by
  refine (Set.finite_range (fun f : Fin 16 → Fin 5 => fun i => ((f i : ℕ) : ℚ) - 2)).subset ?_
  rintro x ⟨hx, hxx⟩
  obtain ⟨y, -, rfl⟩ := mem_latA.1 hx
  have hyy : y ⬝ᵥ y = 4 := by rw [toQ_dot] at hxx; exact_mod_cast hxx
  have hb : ∀ i, -2 ≤ y i ∧ y i ≤ 2 := by
    intro i
    have h1 : y i * y i ≤ y ⬝ᵥ y :=
      Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
    constructor <;> nlinarith
  refine ⟨fun i => ⟨(y i + 2).toNat, by have := hb i; omega⟩, funext fun i => ?_⟩
  have h0 : (0 : ℤ) ≤ y i + 2 := by have := hb i; omega
  show (((y i + 2).toNat : ℕ) : ℚ) - 2 = (y i : ℚ)
  rw [show (((y i + 2).toNat : ℕ) : ℚ) = (((y i + 2).toNat : ℤ) : ℚ) from (Int.cast_natCast _).symm,
    Int.toNat_of_nonneg h0]
  push_cast
  ring

/-- **The automorphism group of a Construction A lattice is finite**: an automorphism permutes the finitely many vectors
of half-norm 2 and is fixed by its values on `2e₁, …, 2e₁₆`. -/
theorem finite_stab (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) :
    Finite {g : isoGroup // actL g (latA gen) = latA gen} := by
  have : Finite {x : V16 | x ∈ latA gen ∧ x ⬝ᵥ x = 4} := (finite_norm4 gen).to_subtype
  refine Finite.of_injective (β := Fin 16 → {x : V16 | x ∈ latA gen ∧ x ⬝ᵥ x = 4})
    (fun g i => ⟨g.1.1 (twoE16 i), ?_, ?_⟩) ?_
  · have h : g.1.1 (twoE16 i) ∈ actL g.1 (latA gen) := mem_actL.2 ⟨twoE16 i, twoE16_mem gen i, rfl⟩
    rwa [g.2] at h
  · rw [g.1.2, twoE16_dot]
  · intro g h hgh
    have hv : ∀ i, g.1.1 (twoE16 i) = h.1.1 (twoE16 i) := fun i => congrArg Subtype.val (congrFun hgh i)
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.pi_ext
    intro i c
    have hc : (Pi.single i c : V16) = (c / 2) • twoE16 i := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [twoE16]
      · simp [twoE16, hj]
    show g.1.1 (Pi.single i c) = h.1.1 (Pi.single i c)
    rw [hc, map_smul, map_smul, hv]

theorem card_stab_pos (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) :
    0 < Nat.card {g : isoGroup // actL g (latA gen) = latA gen} := by
  have := finite_stab gen
  have : Nonempty {g : isoGroup // actL g (latA gen) = latA gen} := ⟨⟨1, actL_one _⟩⟩
  exact Nat.card_pos

/-! ## 5. Counting lines against lattices -/

open Classical in
/-- If `φ` carries the finite set `F` onto `S` with every fibre of size `κ`, then `|F| = κ |S|`. -/
theorem card_eq_mul_of_fibres {Λ : Type*} [DecidableEq Λ] (F : Finset Λ) (φ : Λ → AddSubgroup V16)
    (S : Set (AddSubgroup V16)) (κ : ℕ) (himage : ∀ B, B ∈ S ↔ ∃ l ∈ F, φ l = B)
    (hfib : ∀ l ∈ F, (F.filter fun m => φ m = φ l).card = κ) : F.card = κ * Nat.card S := by
  classical
  have hS : S = ↑(F.image φ) := by
    ext B
    rw [himage, Finset.coe_image, Set.mem_image]
    simp
  rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := φ) (t := F.image φ) fun x hx => Finset.mem_image_of_mem φ hx]
  rw [Finset.sum_congr rfl fun B hB => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hB
  exact hfib l hl

/-- Two vectors with the same orthogonal hyperplane are proportional. -/
theorem prop_of_ker {K : Type*} [Field K] {n : ℕ} {u u' : Fin n → K} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : ∀ η, η ⬝ᵥ u = 0 ↔ η ⬝ᵥ u' = 0) : ∃ a : K, a ≠ 0 ∧ u' = a • u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hu (funext hc)
  have hall : ∀ j, u' j = (u' i / u i) * u j := by
    intro j
    have h1 := (h (u i • Pi.single j 1 - u j • Pi.single i 1)).1 (by
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, smul_eq_mul,
        smul_eq_mul]
      ring)
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, smul_eq_mul,
      smul_eq_mul] at h1
    field_simp
    linear_combination h1
  refine ⟨u' i / u i, fun h0 => hu' (funext fun j => by rw [hall j, h0, zero_mul]; rfl), funext fun j => ?_⟩
  rw [hall j]
  rfl

/-! ## 6. The lines of `L/pL`, `p` odd, are the `p`-neighbours -/

section OddLines

variable {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen)
include hp2 C

omit C in
theorem two_p_dvd {z : ℤ} (h2 : (2 : ℤ) ∣ z) (hpz : (p : ℤ) ∣ z) : ∃ t : ℤ, z = 2 * p * t := by
  obtain ⟨a, rfl⟩ := h2
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  rcases hpr.dvd_or_dvd hpz with h | ⟨t, rfl⟩
  · exfalso
    have h1 : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
    have h2 := (Fact.out : p.Prime).two_le
    omega
  · exact ⟨t, by ring⟩

theorem map_Lv_eq_subV {v : Fin 16 → ℤ} (hv : v ∈ constrA gen) :
    (Lv gen p v).map (toQ 16) = subV (latA gen) p (toQ 16 v) := by
  ext x
  rw [AddSubgroup.mem_map, mem_subV]
  constructor
  · rintro ⟨y, ⟨hy, hyv⟩, rfl⟩
    obtain ⟨t, ht⟩ := two_p_dvd hp2 (C.ev hy hv) hyv
    exact ⟨mem_latA.2 ⟨y, hy, rfl⟩, t, by rw [toQ_dot, ht]; push_cast; ring⟩
  · rintro ⟨hx, t, ht⟩
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    refine ⟨y, ⟨hy, 2 * t, ?_⟩, rfl⟩
    rw [toQ_dot] at ht
    have : y ⬝ᵥ v = 2 * p * t := by exact_mod_cast ht
    rw [this]
    ring

theorem nbrOf_eq_nbV {v : Fin 16 → ℤ} (hv : v ∈ constrA gen) : nbrOf gen p v = nbV (latA gen) p (toQ 16 v) := by
  rw [nbrOf, nbV, map_Lv_eq_subV hp2 C hv, map_zsmul_unit]

end OddLines

end RH.D16Rung
