import Mathlib
import Vendor.Whole.Dec24.D16Rung.TwoTableD

/-!
# Reciprocity of the rank-16 neighbour counts

Tom, 2026-12-24: "keep going, prove reciprocity at odd p".

Reciprocity is `N_p(E, D) |Aut D| = N_p(D, E) |Aut E|` (Kneser, Eichler), `N_p(L, X)` the number of `p`-neighbours of `L`
isometric to `X`. It is proved here by double counting under the isometry group of `ℚ¹⁶`, with no automorphism group order
computed: the ratio `|Aut E| : |Aut D|` comes out of the exact table at 2.

* **Double counting** (`card_arrows`, `double_count`): for any group acting on a set with a neighbour relation carried to
  itself, the `g` with `g M` a neighbour of `L` are the neighbours of `L` of the type of `M`, each `|Stab M|` times; if the
  relation is symmetric between the two types, `g ↦ g⁻¹` gives `N(L, M) |Stab M| = N(M, L) |Stab L|`.
* **Neighbours, intrinsically** (`GoodLat`, `subV`, `nbV`, `AdmV`, `NbV`): for an even unimodular `A ⊂ ℚ¹⁶` (form `½ x · y`)
  and `v ∈ A` with `v/p ∉ A`, `v · v ∈ 4p²ℤ`, the `p`-neighbour `A_v + ℤ v/p`, at every prime `p` including 2. Isometries
  carry neighbours to neighbours (`actL_mem_NbV`); **the relation is symmetric**, `A` being the neighbour of its neighbour
  along `p a` for any `a ∈ A` off `A_v` (`symm_nbV`); and **the neighbour is again even unimodular** (`goodLat_nbV`).
* **The two lattices** (`goodLat_E`, `goodLat_D`, `finite_stab`, `card_stab_pos`): both are even unimodular
  (`RH.CodeLadder.hamPow_even_unimodular`, `d16_even_unimodular`), and an automorphism of a Construction A lattice permutes
  its finitely many vectors of half-norm 2 and is fixed by its values on `2e₁, …, 2e₁₆`, so the groups are finite.
* **Lines are neighbours** (`card_lines_odd`, `card_lines_two`): at an odd prime the lines of `L/pL` (`lineVecs`) map onto
  the `p`-neighbours (`nbrOf_eq_nbV`, `lift_of_admV`) with fibres the `p − 1` nonzero multiples (`line_eq_of_nbV`, by
  `prop_of_ker`); at 2 the lines of `L/2L` in the certified basis (`lines2`) map bijectively onto the 2-neighbours
  (`nbr2_eq_nbV`, `lift2_of_admV`, `line_eq_of_nbV2`, through the Gram matrix mod 2 and its inverse).
* **The table at 2, as lattices** (`classTo_Tr`, `classTo_D_of_S8`, `nbCount_two_ED`, `nbCount_two_DE`): the `135²` lines of
  `(E8 ⊕ E8)/2` outside class `0` are one reflection orbit with the line of `nbr2_v2`, so all `18225` give `D16⁺` itself
  up to isometry; `12870` lines of `D16⁺/2` give `E8 ⊕ E8` (`RH.D16Rung.count2_certD`).
* **Reciprocity** (`recip_lattices`, `aut_ratio`, `nbCount_balanced`): at every prime `p`,
  `N_p(E8 ⊕ E8, D16⁺) |Aut D16⁺| = N_p(D16⁺, E8 ⊕ E8) |Aut E8 ⊕ E8|`; at `p = 2` this is
  `18225 |Aut D16⁺| = 12870 |Aut E8 ⊕ E8|`, so at every prime
  `N_p(E8 ⊕ E8, D16⁺) · 2¹⁵ 16! = N_p(D16⁺, E8 ⊕ E8) · 2 · 696729600²`, unconditionally.
* **The model's counts** (`genusNbr_one_zero`, `genusNbr_zero_one`, `balancedAt_lattices_odd`, `wardBalanced16_lattices`,
  `massGap_lattices_691`): `genusNbr p 1 0` is `N_p(D16⁺, E8 ⊕ E8)`; `genusNbr p 0 1` counts the neighbours of `E8 ⊕ E8`
  not isometric to it, which is `N_p(E8 ⊕ E8, D16⁺)` once every even unimodular lattice of `ℚ¹⁶` is `E8 ⊕ E8` or `D16⁺`
  (`WittRank16`, Witt 1941, cited and named as a hypothesis). With it, `BalancedAt (rank16 genusNbr) p` at every odd `p`,
  `WardBalanced16 genusNbr`, and the gap of the lattices' own walk is `691 t(p)` at every prime.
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
      simp only [zsmul_eq_mul]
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

omit [Fact p.Prime] in
theorem two_p_dvd (hp : p.Prime) (hp2 : p ≠ 2) {z : ℤ} (h2 : (2 : ℤ) ∣ z) (hpz : (p : ℤ) ∣ z) :
    ∃ t : ℤ, z = 2 * p * t := by
  obtain ⟨a, rfl⟩ := h2
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hpr.dvd_or_dvd hpz with h | ⟨t, rfl⟩
  · exfalso
    have h1 : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
    have h2 := hp.two_le
    omega
  · exact ⟨t, by ring⟩

include hp2 C in
theorem map_Lv_eq_subV {v : Fin 16 → ℤ} (hv : v ∈ constrA gen) :
    (Lv gen p v).map (toQ 16) = subV (latA gen) p (toQ 16 v) := by
  ext x
  rw [AddSubgroup.mem_map, mem_subV]
  constructor
  · rintro ⟨y, ⟨hy, hyv⟩, rfl⟩
    obtain ⟨t, ht⟩ := two_p_dvd Fact.out hp2 (C.ev hy hv) hyv
    exact ⟨mem_latA.2 ⟨y, hy, rfl⟩, t, by rw [toQ_dot, ht]; push_cast; ring⟩
  · rintro ⟨hx, t, ht⟩
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    refine ⟨y, ⟨hy, 2 * t, ?_⟩, rfl⟩
    rw [toQ_dot] at ht
    have : y ⬝ᵥ v = 2 * p * t := by exact_mod_cast ht
    rw [this]
    ring

include hp2 C in
/-- **The neighbour of a line is the intrinsic `p`-neighbour.** -/
theorem nbrOf_eq_nbV {v : Fin 16 → ℤ} (hv : v ∈ constrA gen) :
    nbrOf gen p v = nbV (latA gen) p (toQ 16 v) := by
  rw [nbrOf, nbV, map_Lv_eq_subV hp2 C hv]

include hp2 C in
theorem admV_of_lift {vb : Fin 16 → ZMod p} {v : Fin 16 → ℤ} (hvb : vb ≠ 0) (h : IsLift gen p vb v) :
    AdmV (latA gen) p (toQ 16 v) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨hv, ⟨a, ha, hav⟩, hvv⟩ := h
  refine ⟨mem_latA.2 ⟨v, hv, rfl⟩, fun hm => ?_, ?_⟩
  · obtain ⟨z, hz, hzv⟩ := mem_latA.1 hm
    have hvz : v = (p : ℤ) • z := toQ_injective (by
      rw [map_zsmul, hzv, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_inv_smul₀ hp0])
    have h0 : redModP 16 p v = 0 := by
      rw [hvz, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_self, zero_smul]
    rw [hav] at h0
    exact hvb ((smul_eq_zero.1 h0).resolve_left ha)
  · have hcop : IsCoprime ((2 : ℤ) ^ 2) ((p : ℤ) ^ 2) :=
      (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp2))).pow
    obtain ⟨t, ht⟩ := hcop.mul_dvd (by simpa using C.hdbl v hv) hvv
    exact ⟨t, by rw [toQ_dot, ht]; push_cast; ring⟩

include hp2 in
theorem lift_of_admV {w : V16} (hw : AdmV (latA gen) p w) :
    ∃ v : Fin 16 → ℤ, toQ 16 v = w ∧ redModP 16 p v ∈ lineVecs p ∧ IsLift gen p (redModP 16 p v) v := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨hwL, hwp, t, ht⟩ := hw
  obtain ⟨v, hv, rfl⟩ := mem_latA.1 hwL
  have hvv : v ⬝ᵥ v = 4 * p ^ 2 * t := by rw [toQ_dot] at ht; exact_mod_cast ht
  refine ⟨v, rfl, ?_, hv, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, ⟨4 * t, by rw [hvv]; ring⟩⟩
  simp only [lineVecs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h0 => hwp ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (redModP_eq_zero_iff hp2 gen hv).1 h0
    refine mem_latA.2 ⟨z, hz, ?_⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, inv_smul_smul₀ hp0]
  · rw [← redModP_dot, hvv]
    push_cast
    simp

include hp2 C in
theorem mem_subV_iff_Lv {v y : Fin 16 → ℤ} (hv : v ∈ constrA gen) :
    toQ 16 y ∈ subV (latA gen) p (toQ 16 v) ↔ y ∈ Lv gen p v := by
  rw [← map_Lv_eq_subV hp2 C hv, AddSubgroup.mem_map]
  exact ⟨fun ⟨y', hy', h⟩ => toQ_injective h ▸ hy', fun h => ⟨y, h, rfl⟩⟩

include hp2 C in
/-- **Distinct lines give distinct neighbours.** -/
theorem line_eq_of_nbV {vb vb' : Fin 16 → ZMod p} {v v' : Fin 16 → ℤ} (hvb : vb ≠ 0) (hvb' : vb' ≠ 0)
    (h : IsLift gen p vb v) (h' : IsLift gen p vb' v')
    (heq : nbV (latA gen) p (toQ 16 v) = nbV (latA gen) p (toQ 16 v')) : ∃ a : ZMod p, a ≠ 0 ∧ vb' = a • vb := by
  have hA := admV_of_lift hp2 C hvb h
  have hA' := admV_of_lift hp2 C hvb' h'
  have hsub : ∀ x ∈ latA gen, x ∈ subV (latA gen) p (toQ 16 v) ↔ x ∈ subV (latA gen) p (toQ 16 v') := by
    intro x hx
    constructor
    · intro hxs
      have : x ∈ nbV (latA gen) p (toQ 16 v') := heq ▸ AddSubgroup.mem_sup_left hxs
      exact ⟨hx, dot_of_mem_nbV Fact.out hA' this⟩
    · intro hxs
      have : x ∈ nbV (latA gen) p (toQ 16 v) := heq.symm ▸ AddSubgroup.mem_sup_left hxs
      exact ⟨hx, dot_of_mem_nbV Fact.out hA this⟩
  refine prop_of_ker hvb hvb' fun η => ?_
  obtain ⟨y, hy, rfl⟩ := redModP_surjective hp2 gen η
  have h1 := hsub (toQ 16 y) (mem_latA.2 ⟨y, hy, rfl⟩)
  rw [mem_subV_iff_Lv hp2 C h.1, mem_subV_iff_Lv hp2 C h'.1, mem_Lv_of_lift h, mem_Lv_of_lift h'] at h1
  exact ⟨fun h2 => (h1.1 ⟨hy, h2⟩).2, fun h2 => (h1.2 ⟨hy, h2⟩).2⟩

/-- The neighbour of the line of `v̄`, along a chosen admissible lift. -/
noncomputable def lineNbr (hp2 : p ≠ 2) (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) (vb : Fin 16 → ZMod p) :
    AddSubgroup V16 :=
  if h : vb ≠ 0 ∧ vb ⬝ᵥ vb = 0 then nbrOf gen p (Classical.choose (exists_lift (gen := gen) hp2 h.1 h.2)) else ⊥

theorem lineNbr_eq {vb : Fin 16 → ZMod p} {v : Fin 16 → ℤ} (hvb : vb ∈ lineVecs p) (h : IsLift gen p vb v) :
    lineNbr hp2 gen vb = nbrOf gen p v := by
  simp only [lineVecs, Finset.mem_filter, Finset.mem_univ, true_and] at hvb
  rw [lineNbr, dif_pos hvb]
  exact nbrOf_eq_of_lift hp2 (Classical.choose_spec (exists_lift (gen := gen) hp2 hvb.1 hvb.2)) h

/-- The `p`-neighbours of `L` isometric to `X`. -/
noncomputable def nbCount (p : ℕ) (L X : AddSubgroup V16) : ℕ :=
  Nat.card {B : AddSubgroup V16 // B ∈ NbV p L ∧ ∃ g : isoGroup, actL g X = B}

include hp2 C in
open Classical in
/-- **At an odd prime, the lines of `L/pL` with neighbour isometric to `X` are `p − 1` times the neighbours
isometric to `X`.** -/
theorem card_lines_odd (X : AddSubgroup V16) :
    ((lineVecs p).filter fun vb => ∃ v, IsLift gen p vb v ∧ IsIsom (nbrOf gen p v) X).card =
      (p - 1) * nbCount p (latA gen) X := by
  set F := (lineVecs p).filter fun vb => ∃ v, IsLift gen p vb v ∧ IsIsom (nbrOf gen p v) X with hF
  have hmemF : ∀ vb, vb ∈ F ↔ vb ∈ lineVecs p ∧ ∃ v, IsLift gen p vb v ∧ IsIsom (nbrOf gen p v) X := by
    intro vb
    rw [hF, Finset.mem_filter]
  have hlv : ∀ vb, vb ∈ lineVecs p ↔ vb ≠ 0 ∧ vb ⬝ᵥ vb = 0 := by
    intro vb
    simp [lineVecs]
  refine card_eq_mul_of_fibres F (lineNbr hp2 gen) _ (p - 1) (fun B => ?_) (fun l hl => ?_)
  · constructor
    · rintro ⟨⟨w, hw, rfl⟩, g, hg⟩
      obtain ⟨v, rfl, hvb, hlift⟩ := lift_of_admV hp2 hw
      refine ⟨redModP 16 p v, (hmemF _).2 ⟨hvb, v, hlift, ?_⟩, ?_⟩
      · rw [nbrOf_eq_nbV hp2 C hlift.1]
        exact (isIsom_iff_act.2 ⟨g, hg⟩).symm'
      · rw [lineNbr_eq hp2 hvb hlift, nbrOf_eq_nbV hp2 C hlift.1]
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨hlv', v, hlift, hiso⟩ := (hmemF l).1 hl
      rw [lineNbr_eq hp2 hlv' hlift]
      refine ⟨⟨toQ 16 v, admV_of_lift hp2 C ((hlv l).1 hlv').1 hlift, nbrOf_eq_nbV hp2 C hlift.1⟩, ?_⟩
      exact isIsom_iff_act.1 hiso.symm'
  · obtain ⟨hlv', v, hlift, hiso⟩ := (hmemF l).1 hl
    have hl0 := ((hlv l).1 hlv').1
    have hfib : F.filter (fun m => lineNbr hp2 gen m = lineNbr hp2 gen l) =
        ((univ : Finset (ZMod p)).filter (· ≠ 0)).image fun a => a • l := by
      ext m
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hm, hml⟩
        obtain ⟨hmv, v', hlift', -⟩ := (hmemF m).1 hm
        rw [lineNbr_eq hp2 hmv hlift', lineNbr_eq hp2 hlv' hlift, nbrOf_eq_nbV hp2 C hlift'.1,
          nbrOf_eq_nbV hp2 C hlift.1] at hml
        obtain ⟨a, ha, rfl⟩ := line_eq_of_nbV hp2 C hl0 ((hlv m).1 hmv).1 hlift hlift' hml.symm
        exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        have ha' := (Finset.mem_filter.1 ha).2
        have hl2 := (hlv l).1 hlv'
        have hml : a • l ∈ lineVecs p := (hlv _).2 ⟨smul_ne_zero ha' hl0, by
          rw [smul_dotProduct, dotProduct_smul, hl2.2, smul_zero, smul_zero]⟩
        have hlift' : IsLift gen p (a • l) v := (isLift_smul_iff ha').2 hlift
        refine ⟨(hmemF _).2 ⟨hml, v, hlift', hiso⟩, ?_⟩
        rw [lineNbr_eq hp2 hml hlift', lineNbr_eq hp2 hlv' hlift]
    rw [hfib, Finset.card_image_of_injective _ (smul_left_injective (ZMod p) hl0), Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

end OddLines

/-! ## 7. The lines of `L/2L` are the 2-neighbours -/

section TwoLines

variable {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen)

omit C in
theorem map_Lv2_eq_subV (v : Fin 16 → ℤ) : (Lv2 gen v).map (toQ 16) = subV (latA gen) 2 (toQ 16 v) := by
  ext x
  rw [AddSubgroup.mem_map, mem_subV]
  constructor
  · rintro ⟨y, ⟨hy, t, ht⟩, rfl⟩
    exact ⟨mem_latA.2 ⟨y, hy, rfl⟩, t, by rw [toQ_dot, ht]; push_cast; ring⟩
  · rintro ⟨hx, t, ht⟩
    obtain ⟨y, hy, rfl⟩ := mem_latA.1 hx
    refine ⟨y, ⟨hy, t, ?_⟩, rfl⟩
    rw [toQ_dot] at ht
    have : ((y ⬝ᵥ v : ℤ) : ℚ) = ((4 * t : ℤ) : ℚ) := by rw [ht]; push_cast; ring
    exact_mod_cast this

omit C in
/-- **The 2-neighbour of a line is the intrinsic 2-neighbour.** -/
theorem nbr2_eq_nbV (v : Fin 16 → ℤ) : nbr2 gen v = nbV (latA gen) 2 (toQ 16 v) := by
  rw [nbr2, nbV, map_Lv2_eq_subV]
  norm_num

theorem Cert.vecMul_inj {x : Fin 16 → ℤ} (h : x ᵥ* C.B = 0) : x = 0 := by
  have h1 : (2 : ℤ) • (x ᵥ* C.G) = (2 : ℤ) • 0 := by
    rw [smul_zero, ← vecMul_smul, ← C.hgram, ← vecMul_vecMul, h, zero_vecMul]
  have h2 := smul_right_injective (Fin 16 → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) h1
  have hGGi : C.G * C.Gi = 1 := mul_eq_one_comm.1 C.hinv
  calc x = x ᵥ* (C.G * C.Gi) := by rw [hGGi, vecMul_one]
    _ = (x ᵥ* C.G) ᵥ* C.Gi := by rw [vecMul_vecMul]
    _ = 0 := by rw [h2, zero_vecMul]

theorem Cert.Gm_inv : C.Gi.map (Int.cast : ℤ → ZMod 2) * C.G.map (Int.cast : ℤ → ZMod 2) = 1 := by
  have h := congrArg (fun M => M.map (Int.castRingHom (ZMod 2))) C.hinv
  simp only [Matrix.map_mul] at h
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h

theorem admV_of_lift2 {c : Fin 16 → ZMod 2} (hc : c ∈ lines2 C.G) {v : Fin 16 → ℤ} (h : IsLift2 C c v) :
    AdmV (latA gen) 2 (toQ 16 v) := by
  have hvm := h.mem
  obtain ⟨⟨z, hz, hvz⟩, ⟨t, ht⟩⟩ := h
  refine ⟨mem_latA.2 ⟨v, hvm, rfl⟩, fun hm => ?_, t, by rw [toQ_dot, ht]; push_cast; ring⟩
  obtain ⟨w, hw, hwv⟩ := mem_latA.1 hm
  have hv2 : v = (2 : ℤ) • w := toQ_injective (by
    rw [map_zsmul, hwv, ← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    rw [smul_inv_smul₀ (two_ne_zero : (2 : ℚ) ≠ 0)])
  obtain ⟨ζ, hζ⟩ := C.surj (sub_mem hw hz)
  have h0 : (liftZ c - (2 : ℤ) • ζ) ᵥ* C.B = 0 := by
    rw [sub_vecMul, smul_vecMul, hζ]
    have : liftZ c ᵥ* C.B = (2 : ℤ) • w - (2 : ℤ) • z := by rw [← hv2, hvz]; abel
    rw [this, smul_sub, sub_self]
  have h1 := C.vecMul_inj h0
  simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  apply hc.1
  funext i
  have h2 : liftZ c i = 2 * ζ i := by
    have := congrFun h1 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  calc c i = ((liftZ c i : ℤ) : ZMod 2) := (congrFun (liftZ_mod c) i).symm
    _ = ((2 * ζ i : ℤ) : ZMod 2) := by rw [h2]
    _ = 0 := by push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

theorem lift2_of_admV {w : V16} (hw : AdmV (latA gen) 2 w) :
    ∃ c ∈ lines2 C.G, ∃ v : Fin 16 → ℤ, toQ 16 v = w ∧ IsLift2 C c v := by
  obtain ⟨hwL, hwp, t, ht⟩ := hw
  obtain ⟨v, hv, rfl⟩ := mem_latA.1 hwL
  have hvv : v ⬝ᵥ v = 16 * t := by
    rw [toQ_dot] at ht
    have : ((v ⬝ᵥ v : ℤ) : ℚ) = ((16 * t : ℤ) : ℚ) := by rw [ht]; push_cast; ring
    exact_mod_cast this
  obtain ⟨ζ, hζ⟩ := C.surj hv
  obtain ⟨za, hza, hzaeq⟩ := C.lift_of_mod (α := ζ) (c := fun i => (ζ i : ZMod 2)) rfl
  have hlift : IsLift2 C (fun i => (ζ i : ZMod 2)) v := ⟨⟨za, hza, by rw [← hζ, hzaeq]⟩, ⟨t, hvv⟩⟩
  refine ⟨_, ?_, v, rfl, hlift⟩
  simp only [lines2, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h0 => hwp ?_, ?_⟩
  · have hl : liftZ (fun i => (ζ i : ZMod 2)) = 0 := by
      rw [h0]
      funext i
      simp [liftZ]
    refine mem_latA.2 ⟨za, hza, ?_⟩
    rw [← hζ, hzaeq, hl, zero_vecMul, zero_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    rw [inv_smul_smul₀ (two_ne_zero : (2 : ℚ) ≠ 0)]
  · rw [← C.qbar_cast]
    have h1 : v ⬝ᵥ v = 2 * (2 * (ζ ⬝ᵥ (upZ C.G *ᵥ ζ))) := by rw [← hζ, C.dot, C.form_two]
    have h2 : ζ ⬝ᵥ (upZ C.G *ᵥ ζ) = 2 * (2 * t) := by linarith
    rw [h2]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- The half pairing of a basis row with a lift is `(G c)ᵢ` mod 2. -/
theorem coord_two {c : Fin 16 → ZMod 2} {v : Fin 16 → ℤ} (h : IsLift2 C c v) (i : Fin 16) :
    (4 : ℤ) ∣ C.B i ⬝ᵥ v ↔ (C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ c) i = 0 := by
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := h
  obtain ⟨ζ, rfl⟩ := C.surj hz
  have hrow : C.B i = Pi.single i 1 ᵥ* C.B := by
    funext j
    simp [vecMul, dotProduct, Pi.single_apply]
  have hv : liftZ c ᵥ* C.B + (2 : ℤ) • (ζ ᵥ* C.B) = (liftZ c + (2 : ℤ) • ζ) ᵥ* C.B := by
    rw [add_vecMul, smul_vecMul]
  have hX : ((Pi.single i 1 ⬝ᵥ (C.G *ᵥ (liftZ c + (2 : ℤ) • ζ)) : ℤ) : ZMod 2) =
      (C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ c) i := by
    rw [cast_dot_G]
    have hc : (fun j => ((liftZ c + (2 : ℤ) • ζ) j : ZMod 2)) = c := by
      funext j
      simp [liftZ, show (2 : ZMod 2) = 0 from rfl]
    have hs : (fun j => (((Pi.single i (1 : ℤ) : Fin 16 → ℤ) j : ℤ) : ZMod 2)) = Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    rw [hc, hs, single_dotProduct, one_mul]
  rw [hv, hrow, C.dot]
  constructor
  · rintro ⟨t, ht⟩
    rw [← hX]
    have : Pi.single i 1 ⬝ᵥ (C.G *ᵥ (liftZ c + (2 : ℤ) • ζ)) = 2 * t := by linarith
    rw [this]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · intro h0
    rw [← hX, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨t, ht⟩ := h0
    exact ⟨t, by rw [ht]; push_cast; ring⟩

omit C in
theorem mem_subV_iff_Lv2 {v y : Fin 16 → ℤ} :
    toQ 16 y ∈ subV (latA gen) 2 (toQ 16 v) ↔ y ∈ constrA gen ∧ (4 : ℤ) ∣ y ⬝ᵥ v := by
  rw [← map_Lv2_eq_subV, AddSubgroup.mem_map]
  exact ⟨fun ⟨y', hy', h⟩ => toQ_injective h ▸ hy', fun h => ⟨y, h, rfl⟩⟩

/-- **Distinct lines of `L/2L` give distinct 2-neighbours.** -/
theorem line_eq_of_nbV2 {c c' : Fin 16 → ZMod 2} (hc : c ∈ lines2 C.G) (hc' : c' ∈ lines2 C.G)
    {v v' : Fin 16 → ℤ} (h : IsLift2 C c v) (h' : IsLift2 C c' v')
    (heq : nbV (latA gen) 2 (toQ 16 v) = nbV (latA gen) 2 (toQ 16 v')) : c = c' := by
  have hA := admV_of_lift2 C hc h
  have hA' := admV_of_lift2 C hc' h'
  have hsub : ∀ x ∈ latA gen, x ∈ subV (latA gen) 2 (toQ 16 v) ↔ x ∈ subV (latA gen) 2 (toQ 16 v') := by
    intro x hx
    constructor
    · intro hxs
      have : x ∈ nbV (latA gen) 2 (toQ 16 v') := heq ▸ AddSubgroup.mem_sup_left hxs
      exact ⟨hx, dot_of_mem_nbV Nat.prime_two hA' this⟩
    · intro hxs
      have : x ∈ nbV (latA gen) 2 (toQ 16 v) := heq.symm ▸ AddSubgroup.mem_sup_left hxs
      exact ⟨hx, dot_of_mem_nbV Nat.prime_two hA this⟩
  have hz : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  have hG : C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ c = C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ c' := by
    funext i
    have h1 := hsub (toQ 16 (C.B i)) (mem_latA.2 ⟨C.B i, C.row_mem i, rfl⟩)
    rw [mem_subV_iff_Lv2, mem_subV_iff_Lv2] at h1
    refine hz _ _ ?_
    rw [← coord_two C h i, ← coord_two C h' i]
    exact ⟨fun h2 => (h1.1 ⟨C.row_mem i, h2⟩).2, fun h2 => (h1.2 ⟨C.row_mem i, h2⟩).2⟩
  calc c = (C.Gi.map (Int.cast : ℤ → ZMod 2) * C.G.map (Int.cast : ℤ → ZMod 2)) *ᵥ c := by
        rw [C.Gm_inv, one_mulVec]
    _ = C.Gi.map (Int.cast : ℤ → ZMod 2) *ᵥ (C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ c) := by rw [mulVec_mulVec]
    _ = C.Gi.map (Int.cast : ℤ → ZMod 2) *ᵥ (C.G.map (Int.cast : ℤ → ZMod 2) *ᵥ c') := by rw [hG]
    _ = c' := by rw [mulVec_mulVec, C.Gm_inv, one_mulVec]

/-- The 2-neighbour of a line, along a chosen admissible lift. -/
noncomputable def lineNbr2 (c : Fin 16 → ZMod 2) : AddSubgroup V16 :=
  if h : c ∈ lines2 C.G then nbr2 gen (Classical.choose (C.exists_lift2 h)) else ⊥

theorem lineNbr2_eq {c : Fin 16 → ZMod 2} (hc : c ∈ lines2 C.G) {v : Fin 16 → ℤ} (h : IsLift2 C c v) :
    lineNbr2 C c = nbr2 gen v := by
  rw [lineNbr2, dif_pos hc]
  exact nbr2_eq_of_lift (Classical.choose_spec (C.exists_lift2 hc)) h

open Classical in
/-- **At 2, the lines of `L/2L` with 2-neighbour isometric to `X` are the 2-neighbours isometric to `X`.** -/
theorem card_lines_two (X : AddSubgroup V16) :
    ((lines2 C.G).filter fun c => ∃ v, IsLift2 C c v ∧ IsIsom (nbr2 gen v) X).card = nbCount 2 (latA gen) X := by
  set F := (lines2 C.G).filter fun c => ∃ v, IsLift2 C c v ∧ IsIsom (nbr2 gen v) X with hF
  have hmemF : ∀ c, c ∈ F ↔ c ∈ lines2 C.G ∧ ∃ v, IsLift2 C c v ∧ IsIsom (nbr2 gen v) X := by
    intro c
    rw [hF, Finset.mem_filter]
  have key := card_eq_mul_of_fibres F (lineNbr2 C) {B | B ∈ NbV 2 (latA gen) ∧ ∃ g : isoGroup, actL g X = B} 1
    (fun B => ?_) (fun l hl => ?_)
  · rw [one_mul] at key
    exact key
  · constructor
    · rintro ⟨⟨w, hw, rfl⟩, g, hg⟩
      obtain ⟨c, hc, v, rfl, hlift⟩ := lift2_of_admV C hw
      refine ⟨c, (hmemF c).2 ⟨hc, v, hlift, ?_⟩, ?_⟩
      · rw [nbr2_eq_nbV]
        exact (isIsom_iff_act.2 ⟨g, hg⟩).symm'
      · rw [lineNbr2_eq C hc hlift, nbr2_eq_nbV]
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨hl2, v, hlift, hiso⟩ := (hmemF l).1 hl
      rw [lineNbr2_eq C hl2 hlift]
      refine ⟨⟨toQ 16 v, admV_of_lift2 C hl2 hlift, nbr2_eq_nbV v⟩, ?_⟩
      exact isIsom_iff_act.1 hiso.symm'
  · obtain ⟨hl2, v, hlift, -⟩ := (hmemF l).1 hl
    rw [Finset.card_eq_one]
    refine ⟨l, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hl, rfl⟩, fun m hm => ?_⟩⟩
    obtain ⟨hm, hml⟩ := Finset.mem_filter.1 hm
    obtain ⟨hm2, v', hlift', -⟩ := (hmemF m).1 hm
    rw [lineNbr2_eq C hm2 hlift', lineNbr2_eq C hl2 hlift, nbr2_eq_nbV, nbr2_eq_nbV] at hml
    exact (line_eq_of_nbV2 C hl2 hm2 hlift hlift' hml.symm).symm

end TwoLines

/-! ## 8. At 2: the `18225` lines of `(E8 ⊕ E8)/2` outside class `0` give `D16⁺` -/

/-- The 2-neighbour of the line `c` is isometric to `X`. -/
def ClassTo {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) (X : AddSubgroup V16) (c : Fin 16 → ZMod 2) :
    Prop :=
  ∃ v, IsLift2 C c v ∧ IsIsom (nbr2 gen v) X

/-- **The class of a line towards any `X` is constant along reflections in roots.** -/
theorem classTo_Tr {gen : Matrix (Fin 8) (Fin 16) (ZMod 2)} (C : Cert gen) (X : AddSubgroup V16)
    {ρ : Fin 16 → ℤ} (hρ : ρ ⬝ᵥ (C.G *ᵥ ρ) = 2) (c : Fin 16 → ZMod 2) :
    ClassTo C X (Tr C ρ c) ↔ ClassTo C X c := by
  have hr : ρ ᵥ* C.B ∈ constrA gen := C.mem ρ
  have hrr : (ρ ᵥ* C.B) ⬝ᵥ (ρ ᵥ* C.B) = 4 := by rw [C.dot, hρ]; norm_num
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hrq := toQ_dot_r_two hrr
  have key : ∀ c', ClassTo C X c' → ClassTo C X (Tr C ρ c') := by
    rintro c' ⟨v, hv, f, hf, hmap⟩
    refine ⟨_, isLift2_rootRefl C hρ hv, f ∘ₗ refl (toQ 16 (ρ ᵥ* C.B)) 2, fun x y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hf, refl_dot h2 hrq], ?_⟩
    rw [nbr2_rootRefl C hr hrr hv.mem, AddSubgroup.map_map, ← hmap]
    congr 1
    ext x
    simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply, LinearMap.coe_comp]
    rw [refl_refl h2 hrq]
  exact ⟨fun h => Tr_Tr C hρ c ▸ key _ h, key c⟩

theorem classTo_word_lo (X : AddSubgroup V16) (l : List (Fin 8 → ℤ)) (hl : ∀ ρ ∈ l, ρ ⬝ᵥ (G8 *ᵥ ρ) = 2)
    (u w : Fin 8 → ZMod 2) :
    ClassTo certH X (Fin.append (applyWord l u) w) ↔ ClassTo certH X (Fin.append u w) := by
  induction l generalizing u with
  | nil => rfl
  | cons ρ l ih =>
    have hρ := hl ρ (List.mem_cons_self ..)
    rw [show applyWord (ρ :: l) u = applyWord l (T8 ρ u) from rfl,
      ih (fun ρ' h => hl ρ' (List.mem_cons_of_mem _ h)), ← Tr_lo, classTo_Tr certH X (root_lo ρ hρ)]

theorem classTo_word_hi (X : AddSubgroup V16) (l : List (Fin 8 → ℤ)) (hl : ∀ ρ ∈ l, ρ ⬝ᵥ (G8 *ᵥ ρ) = 2)
    (u w : Fin 8 → ZMod 2) :
    ClassTo certH X (Fin.append u (applyWord l w)) ↔ ClassTo certH X (Fin.append u w) := by
  induction l generalizing w with
  | nil => rfl
  | cons ρ l ih =>
    have hρ := hl ρ (List.mem_cons_self ..)
    rw [show applyWord (ρ :: l) w = applyWord l (T8 ρ w) from rfl,
      ih (fun ρ' h => hl ρ' (List.mem_cons_of_mem _ h)), ← Tr_hi, classTo_Tr certH X (root_hi ρ hρ)]

/-- **The `135²` lines of `(E8 ⊕ E8)/2` with both halves singular have 2-neighbour `D16⁺`.** -/
theorem classTo_D_of_S8 {u w : Fin 8 → ZMod 2} (hu : u ∈ S8) (hw : w ∈ S8) :
    ClassTo certH (latA d16Gen) (Fin.append u w) := by
  rw [← word_ok u hu, classTo_word_lo _ _ (wordOf_roots u), ← word_ok w hw, classTo_word_hi _ _ (wordOf_roots w),
    ← c2_eq]
  exact ⟨v2, lift_c2, by rw [nbr2_v2]; exact isIsom_refl _⟩

/-- **`N₂(E8 ⊕ E8, D16⁺) = 18225`**, as lattices. -/
theorem nbCount_two_ED : nbCount 2 (latA H2) (latA d16Gen) = 18225 := by
  classical
  rw [← card_lines_two certH, ← count2_certH_one]
  unfold count2
  congr 1
  refine Finset.filter_congr fun c hc => ?_
  simp only [InClass2, show (1 : Fin 2) ≠ 0 by decide, if_false]
  constructor
  · rintro ⟨v, hv, hD⟩ ⟨v', hv', hE⟩
    rw [nbr2_eq_of_lift hv hv'] at hD
    exact d16_not_e8e8 (hD.symm'.trans hE)
  · intro hn
    rw [class2_certH_iff hc, not_not] at hn
    have := classTo_D_of_S8 hn.1 hn.2
    rwa [append_lo_hi'] at this

/-- **`N₂(D16⁺, E8 ⊕ E8) = 12870`**, as lattices. -/
theorem nbCount_two_DE : nbCount 2 (latA d16Gen) (latA H2) = 12870 := by
  classical
  rw [← card_lines_two certD, ← count2_certD_zero]
  unfold count2
  congr 1

/-! ## 9. Reciprocity -/

/-- The order of the automorphism group of `L`. -/
noncomputable def autCount (L : AddSubgroup V16) : ℕ := Nat.card {g : isoGroup // actL g L = L}

/-- **Reciprocity for the lattices at every prime**: `N_p(E8 ⊕ E8, D16⁺) |Aut D16⁺| = N_p(D16⁺, E8 ⊕ E8) |Aut E8 ⊕ E8|`. -/
theorem recip_lattices {p : ℕ} (hp : p.Prime) :
    nbCount p (latA H2) (latA d16Gen) * autCount (latA d16Gen) =
      nbCount p (latA d16Gen) (latA H2) * autCount (latA H2) :=
  double_count actL actL_mul actL_one (NbV p) (fun g _ _ h => actL_mem_NbV g h) (latA H2) (latA d16Gen)
    (fun _ h => by obtain ⟨v, hv, hB⟩ := h; rw [hB]; exact symm_nbV goodLat_E hp hv)
    (fun _ h => by obtain ⟨v, hv, hB⟩ := h; rw [hB]; exact symm_nbV goodLat_D hp hv)

/-- **The ratio of the automorphism groups, from the 2-neighbours**: `18225 |Aut D16⁺| = 12870 |Aut E8 ⊕ E8|`, so
`|Aut E8 ⊕ E8| : |Aut D16⁺| = 405 : 286`, with no group order computed. -/
theorem aut_ratio : 18225 * autCount (latA d16Gen) = 12870 * autCount (latA H2) := by
  have h := recip_lattices Nat.prime_two
  rwa [nbCount_two_ED, nbCount_two_DE] at h

/-- **Reciprocity at every prime, with the model's automorphism orders**:
`N_p(E8 ⊕ E8, D16⁺) · 2¹⁵ 16! = N_p(D16⁺, E8 ⊕ E8) · 2 · 696729600²`. -/
theorem nbCount_balanced {p : ℕ} (hp : p.Prime) :
    nbCount p (latA H2) (latA d16Gen) * (2 ^ 15 * Nat.factorial 16) =
      nbCount p (latA d16Gen) (latA H2) * (2 * 696729600 ^ 2) := by
  have h1 := recip_lattices hp
  have h2 := aut_ratio
  have h3 : 18225 * (2 ^ 15 * Nat.factorial 16) = 12870 * (2 * 696729600 ^ 2) := by
    norm_num [Nat.factorial]
  have hd := card_stab_pos d16Gen
  set x := nbCount p (latA H2) (latA d16Gen)
  set y := nbCount p (latA d16Gen) (latA H2)
  set a := autCount (latA H2)
  set d := autCount (latA d16Gen)
  have key : (18225 * d) * (x * (2 ^ 15 * Nat.factorial 16)) = (18225 * d) * (y * (2 * 696729600 ^ 2)) := by
    calc (18225 * d) * (x * (2 ^ 15 * Nat.factorial 16)) = (x * d) * (18225 * (2 ^ 15 * Nat.factorial 16)) := by
          ring
      _ = (y * a) * (12870 * (2 * 696729600 ^ 2)) := by rw [h1, h3]
      _ = (y * (2 * 696729600 ^ 2)) * (12870 * a) := by ring
      _ = (y * (2 * 696729600 ^ 2)) * (18225 * d) := by rw [h2]
      _ = (18225 * d) * (y * (2 * 696729600 ^ 2)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) key

/-- **Witt's classification in rank 16** (Witt 1941; cited, not proved here): every even unimodular lattice of `ℚ¹⁶`
is isometric to `E8 ⊕ E8` or to `D16⁺`. -/
def WittRank16 : Prop := ∀ A : AddSubgroup V16, GoodLat A → IsIsom A (latA H2) ∨ IsIsom A (latA d16Gen)

theorem classGen_zero : classGen 0 = H2 := rfl
theorem classGen_one : classGen 1 = d16Gen := rfl

/-- `genusNbr p 1 0` counts the `p`-neighbours of `D16⁺` isometric to `E8 ⊕ E8`. -/
theorem genusNbr_one_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    genusNbr p 1 0 = nbCount p (latA d16Gen) (latA H2) := by
  classical
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have h : vecCount p d16Gen 0 = (p - 1) * nbCount p (latA d16Gen) (latA H2) := by
    rw [← card_lines_odd hp2 certD (latA H2)]
    unfold vecCount
    congr 1
  rw [genusNbr_eq, classGen_one, h, Nat.mul_div_cancel_left _ hp1]

/-- **With Witt's classification**, `genusNbr p 0 1` counts the `p`-neighbours of `E8 ⊕ E8` isometric to `D16⁺`. -/
theorem genusNbr_zero_one (hW : WittRank16) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    genusNbr p 0 1 = nbCount p (latA H2) (latA d16Gen) := by
  classical
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have h : vecCount p H2 1 = (p - 1) * nbCount p (latA H2) (latA d16Gen) := by
    rw [← card_lines_odd hp2 certH (latA d16Gen)]
    unfold vecCount
    congr 1
    refine Finset.filter_congr fun vb hvb => ?_
    rw [InClass, if_neg (by decide)]
    simp only [lineVecs, Finset.mem_filter, Finset.mem_univ, true_and] at hvb
    obtain ⟨v0, h0⟩ := exists_lift (gen := H2) hp2 hvb.1 hvb.2
    constructor
    · intro hn
      refine ⟨v0, h0, ?_⟩
      have hgood : GoodLat (nbrOf H2 p v0) := by
        rw [nbrOf_eq_nbV hp2 certH h0.1]
        exact goodLat_nbV goodLat_E Fact.out (admV_of_lift hp2 certH hvb.1 h0)
      rcases hW _ hgood with hE | hD
      · exact absurd ⟨v0, h0, hE⟩ hn
      · exact hD
    · rintro ⟨v, hv, hD⟩ ⟨v', hv', hE⟩
      rw [nbrOf_eq_of_lift hp2 hv hv'] at hD
      exact d16_not_e8e8 (hD.symm'.trans hE)
  rw [genusNbr_eq, classGen_zero, h, Nat.mul_div_cancel_left _ hp1]

/-- **Reciprocity of the lattices' own counts at every odd prime**, from Witt's classification:
`BalancedAt (rank16 genusNbr) p`. -/
theorem balancedAt_lattices_odd (hW : WittRank16) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    BalancedAt (rank16 genusNbr) p := by
  have : Fact p.Prime := ⟨hp⟩
  have h01 := genusNbr_zero_one hW hp2
  have h10 := genusNbr_one_zero hp2
  have hrec := nbCount_balanced hp
  intro i j
  simp only [if_neg hp2]
  fin_cases i <;> fin_cases j
  · rfl
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h01, h10]
    exact hrec
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h01, h10]
    exact hrec.symm
  · rfl

/-- **`WardBalanced16` for the lattices' own counts**, from Witt's classification: Kneser's row sums and reciprocity at
every prime. -/
theorem wardBalanced16_lattices (hW : WittRank16) : WardBalanced16 genusNbr := by
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨fun i => ?_, balancedAt_rank16_two genusNbr⟩
    simp only [rank16, Fin.sum_univ_two, d16Neighbours_two]
    fin_cases i <;> rfl
  · exact ⟨ward_rows_genusNbr p hp hp2, balancedAt_lattices_odd hW hp hp2⟩

/-- **The gap of the lattices' own walk is `691 t(p)` at every prime**, from Witt's classification
(`RH.D16Rung.massGap16_of_ward`). -/
theorem massGap_lattices_691 (hW : WittRank16) {p : ℕ} (hp : p.Prime) :
    (ham16 genusNbr p).mulVec ![1, 1] = 0 ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 genusNbr p).mulVec w = E • w → E = 0 ∨ E = 691 * (cuspT genusNbr p : ℚ)) ∧
    (ham16 genusNbr p).mulVec ![405, -286] = (691 * (cuspT genusNbr p : ℚ)) • ![405, -286] ∧
    (0 < 691 * (cuspT genusNbr p : ℚ) ↔ 0 < (rank16 genusNbr).nbr p 0 1) ∧
    (0 < (rank16 genusNbr).nbr p 0 1 → ∀ w, (ham16 genusNbr p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) :=
  massGap16_of_ward genusNbr p (wardBalanced16_lattices hW p hp).1 (wardBalanced16_lattices hW p hp).2

end RH.D16Rung

#print axioms RH.D16Rung.card_arrows
#print axioms RH.D16Rung.double_count
#print axioms RH.D16Rung.mem_actL
#print axioms RH.D16Rung.actL_mul
#print axioms RH.D16Rung.actL_one
#print axioms RH.D16Rung.dot_injective
#print axioms RH.D16Rung.isIsom_iff_act
#print axioms RH.D16Rung.IsIsom.symm'
#print axioms RH.D16Rung.goodLat_actL
#print axioms RH.D16Rung.mem_subV
#print axioms RH.D16Rung.mem_nbV
#print axioms RH.D16Rung.actL_subV
#print axioms RH.D16Rung.actL_nbV
#print axioms RH.D16Rung.actL_admV
#print axioms RH.D16Rung.actL_mem_NbV
#print axioms RH.D16Rung.dot_of_mem_nbV
#print axioms RH.D16Rung.exists_off
#print axioms RH.D16Rung.exists_shift
#print axioms RH.D16Rung.symm_nbV
#print axioms RH.D16Rung.goodLat_nbV
#print axioms RH.D16Rung.goodLat_latA
#print axioms RH.D16Rung.goodLat_E
#print axioms RH.D16Rung.goodLat_D
#print axioms RH.D16Rung.twoE16_mem
#print axioms RH.D16Rung.twoE16_dot
#print axioms RH.D16Rung.finite_norm4
#print axioms RH.D16Rung.finite_stab
#print axioms RH.D16Rung.card_stab_pos
#print axioms RH.D16Rung.card_eq_mul_of_fibres
#print axioms RH.D16Rung.prop_of_ker
#print axioms RH.D16Rung.two_p_dvd
#print axioms RH.D16Rung.map_Lv_eq_subV
#print axioms RH.D16Rung.nbrOf_eq_nbV
#print axioms RH.D16Rung.admV_of_lift
#print axioms RH.D16Rung.lift_of_admV
#print axioms RH.D16Rung.mem_subV_iff_Lv
#print axioms RH.D16Rung.line_eq_of_nbV
#print axioms RH.D16Rung.lineNbr_eq
#print axioms RH.D16Rung.card_lines_odd
#print axioms RH.D16Rung.map_Lv2_eq_subV
#print axioms RH.D16Rung.nbr2_eq_nbV
#print axioms RH.D16Rung.Cert.vecMul_inj
#print axioms RH.D16Rung.Cert.Gm_inv
#print axioms RH.D16Rung.admV_of_lift2
#print axioms RH.D16Rung.lift2_of_admV
#print axioms RH.D16Rung.coord_two
#print axioms RH.D16Rung.mem_subV_iff_Lv2
#print axioms RH.D16Rung.line_eq_of_nbV2
#print axioms RH.D16Rung.lineNbr2_eq
#print axioms RH.D16Rung.card_lines_two
#print axioms RH.D16Rung.classTo_Tr
#print axioms RH.D16Rung.classTo_word_lo
#print axioms RH.D16Rung.classTo_word_hi
#print axioms RH.D16Rung.classTo_D_of_S8
#print axioms RH.D16Rung.nbCount_two_ED
#print axioms RH.D16Rung.nbCount_two_DE
#print axioms RH.D16Rung.recip_lattices
#print axioms RH.D16Rung.aut_ratio
#print axioms RH.D16Rung.nbCount_balanced
#print axioms RH.D16Rung.classGen_zero
#print axioms RH.D16Rung.classGen_one
#print axioms RH.D16Rung.genusNbr_one_zero
#print axioms RH.D16Rung.genusNbr_zero_one
#print axioms RH.D16Rung.balancedAt_lattices_odd
#print axioms RH.D16Rung.wardBalanced16_lattices
#print axioms RH.D16Rung.massGap_lattices_691
