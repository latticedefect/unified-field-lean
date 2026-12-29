-- PORT: from openai/math `0364b3e06d1c3b91010358658966a9ae79491f15` (December 25 release, family 387), `lean/OAI/NumberTheory/
-- BirchSwinnertonDyer/BSD/Common/{CohomCharacter, Admissible, Parity}.lean`, Apache-2.0 (`Ports/OpenaiErh/LICENSE`).
-- Tom, 2026-12-29: "Ш ≅ M × M. Prove the strong form, two copies e and m, as OpenAI's Double does".
-- PORT: only the declarations `Double.alternating` needs, taken out of the strong-BSD cone (whose files import Selmer and Sha
-- machinery these lemmas do not use); `module`, `public` and `@[expose]` dropped (the tree's Vendor files are not on the module
-- system); every name under `RH.StrongBSD.OAIDouble`, so that nothing clashes if the cone is compiled. The proofs are OpenAI's.
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Data.Fintype.Lattice
import Mathlib.SetTheory.Cardinal.Finite

/-!
# OpenAI's `Double.alternating`: an alternating perfect pairing into `ℚ/ℤ` splits the group as `M × M`

`Double G` says `G ≃+ M × M` for some `M`: two copies. `Double.alternating`: a finite abelian group with an alternating pairing into
`ℚ/ℤ`, nondegenerate on the right, is `Double`. The proof is by strong induction on `|G|`. Take `y` of maximal order `n`; the
character `⟨·, y⟩` has order `n`, so some `x` has `⟨x, y⟩ = 1/n`. Then `⟨x⟩ ≅ ⟨y⟩ ≅ ℤ/n`, and `G = ⟨x⟩ ⊕ ⟨y⟩ ⊕ K` with `K` the joint
kernel of `⟨x, ·⟩` and `⟨y, ·⟩` (`orth`). The pairing restricted to `K` is again alternating and perfect, so
`G ≅ (ℤ/n × ℤ/n) × (M' × M') ≅ (ℤ/n × M') × (ℤ/n × M')`. In the toric code the two copies are the charges `e` and the fluxes `m`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD.OAIDouble

open Function

/-! ## `ℚ/ℤ` (from `CohomCharacter.lean`) -/

abbrev QModZ := AddCircle (1 : ℚ)

namespace QModZ

abbrev Dual (A : Type*) [AddCommGroup A] := A →+ QModZ

def torsion (n : ℕ) : AddSubgroup QModZ := (n • AddMonoidHom.id _).ker

variable {n : ℕ}

lemma mem_torsion {x : QModZ} : x ∈ torsion n ↔ n • x = 0 := Iff.rfl

abbrev generator (n : ℕ) : QModZ := ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ))

lemma order_generator [NeZero n] : addOrderOf (generator n) = n :=
  AddCircle.addOrderOf_period_div (NeZero.pos n)

lemma torsion_eq [NeZero n] : torsion n = AddSubgroup.zmultiples (generator n) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨m,-,hm⟩ :=
      (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp (mem_torsion.mp hx)
    rw [AddCircle.natCast_div_mul_eq_nsmul] at hm
    exact ⟨m, (natCast_zsmul _ _).trans hm⟩
  · rw [AddSubgroup.zmultiples_le, mem_torsion, ← addOrderOf_dvd_iff_nsmul_eq_zero,
      order_generator]

lemma card_torsion (n : ℕ) [NeZero n] : Nat.card (torsion n) = n := by
  rw [torsion_eq, Nat.card_zmultiples, order_generator]

instance [NeZero n] : Finite (torsion n) :=
  Nat.finite_of_card_ne_zero (by rw [card_torsion]; exact NeZero.ne n)

instance [NeZero n] : IsAddCyclic (torsion n) := by
  rw [torsion_eq]
  infer_instance

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

abbrev dual (f : A →+ B) : Dual B →+ Dual A := f.compHom'

@[simp]
lemma dual_apply (f : A →+ B) (χ : Dual B) (a : A) : dual f χ a = χ (f a) := rfl

end QModZ

/-! ## Groups killed by `n` (from `Admissible.lean`) -/

def KilledBy (n : ℕ) (X : Type*) [AddCommGroup X] :=
  ∀ x : X, n • x = 0

lemma KilledBy.card (X : Type*) [AddCommGroup X] [Finite X] : KilledBy (Nat.card X) X :=
  fun _ => addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)

/-! ## Two copies (from `Parity.lean`) -/

/-- Two copies of a group. -/
def Double (G : Type) [AddCommGroup G] : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M), Nonempty (G ≃+ M × M)

namespace Double

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

lemma card_square (h : Double G) : IsSquare (Nat.card G) := by
  obtain ⟨M, i, ⟨e⟩⟩ := h
  exact ⟨Nat.card M, (Nat.card_congr e.toEquiv).trans (Nat.card_prod _ _)⟩

lemma congr (h : Double G) (e : G ≃+ H) : Double H :=
  let ⟨M, i, ⟨f⟩⟩ := h
  ⟨M, i, ⟨e.symm.trans f⟩⟩

lemma prod (h : Double G) (k : Double H) : Double (G × H) := by
  obtain ⟨M, i, ⟨e⟩⟩ := h
  obtain ⟨N, j, ⟨f⟩⟩ := k
  refine ⟨M × N, inferInstance, ⟨(e.prodCongr f).trans ?_⟩⟩
  exact AddEquiv.prodProdProdComm M M N N

lemma of_subsingleton [Subsingleton G] : Double G :=
  ⟨G, inferInstance,
    ⟨{ toFun := fun _ => 0
       invFun := fun _ => 0
       left_inv := fun _ => Subsingleton.elim ..
       right_inv := fun _ => Subsingleton.elim ..
       map_add' := fun _ _ => Subsingleton.elim .. }⟩⟩

variable [Finite G]

open QModZ AddSubgroup

private lemma pair (b : G →+ G →+ QModZ) (h : ∀ y, (∀ x, b x y = 0) → y = 0)
    [Nontrivial G] :
    ∃ (n : ℕ) (x y : G), 1 < n ∧ addOrderOf x = n ∧ addOrderOf y = n ∧
      b x y = generator n := by
  obtain ⟨y,hy⟩ := Finite.exists_max addOrderOf (α := G)
  let n := addOrderOf y
  have hn : 1 < n := by
    obtain ⟨z,hz⟩ := exists_ne (0:G)
    refine lt_of_lt_of_le ?_ (hy z)
    have : addOrderOf z ≠ 1 := fun e => hz (by simpa [e] using addOrderOf_nsmul_eq_zero z)
    have := addOrderOf_pos z; omega
  have : NeZero n := ⟨by omega⟩
  let f : G →+ torsion n := AddMonoidHom.mk' (fun x => ⟨b x y, mem_torsion.mpr (by
    rw [← map_nsmul, show n • y = 0 from addOrderOf_nsmul_eq_zero _, map_zero])⟩)
      (fun x z => Subtype.ext (DFunLike.congr_fun (map_add b x z) y))

  have hn' : n ∣ Nat.card f.range := addOrderOf_dvd_iff_nsmul_eq_zero.mpr <|
    h _ fun x => (map_nsmul ..).trans (congrArg (fun z : f.range => z.val.val)
      (KilledBy.card f.range (f.rangeRestrict x)))
  have hb : Bijective f.range.subtype := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨f.range.subtype_injective, le_antisymm
      (Nat.card_le_card_of_injective _ f.range.subtype_injective) ?_⟩
    rw [card_torsion]
    exact Nat.le_of_dvd Nat.card_pos hn'
  have hm : generator n ∈ torsion n := by rw [torsion_eq]; exact mem_zmultiples _
  obtain ⟨⟨_,x,rfl⟩,hx⟩ := hb.2 ⟨_,hm⟩
  have hx' : b x y = generator n := congrArg Subtype.val hx
  refine ⟨n,x,y,hn, le_antisymm (hy x) (Nat.le_of_dvd (addOrderOf_pos x) ?_), rfl, hx'⟩
  rw [← order_generator (n := n), ← hx']
  exact addOrderOf_map_dvd ((torsion n).subtype.comp f) x

omit [Finite G] in
private lemma orth (b : G →+ G →+ QModZ) (ha : ∀ x, b x x = 0)
    {n : ℕ} [NeZero n] (x y : G) (hx : addOrderOf x = n) (hy : addOrderOf y = n)
    (e : b x y = generator n) :
    let K := (b x).ker ⊓ (b y).ker
    Bijective (fun p : (zmultiples x × zmultiples y) × K =>
      p.1.1.val + p.1.2.val + p.2.val) := by
  intro K
  let f := ((zmultiples x).subtype.coprod (zmultiples y).subtype).coprod K.subtype
  have e' : b y x = -generator n := by
    have h := ha (x + y)
    rw [map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply,ha,ha,zero_add,
      add_zero,e] at h
    exact eq_neg_of_add_eq_zero_left h
  change Bijective f
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨⟨⟨_,m,rfl⟩,⟨_,l,rfl⟩⟩,⟨k,hkx,hky⟩⟩ h
    change b x k = 0 at hkx
    change b y k = 0 at hky
    change m • x + l • y + k = 0 at h

    have hx' : m • x = 0 := by
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hx, ← order_generator (n := n),
        addOrderOf_dvd_iff_zsmul_eq_zero]
      simpa [hky,ha,e'] using congrArg (b y) h
    have hy' : l • y = 0 := by
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hy, ← order_generator (n := n),
        addOrderOf_dvd_iff_zsmul_eq_zero]
      simpa [hkx,ha,e] using congrArg (b x) h
    rw [hx',hy',zero_add,zero_add] at h
    exact Prod.ext (Prod.ext (Subtype.ext hx') (Subtype.ext hy')) (Subtype.ext h)
  · intro z
    have (w : G) (hw : addOrderOf w = n) : b w z ∈ zmultiples (generator n) := by
      rw [← torsion_eq, mem_torsion]
      simpa [← hw] using DFunLike.congr_fun (map_nsmul b n w).symm z
    obtain ⟨l,hl⟩ := this x hx
    obtain ⟨m,hm⟩ := this y hy
    change l • generator n = _ at hl
    change m • generator n = _ at hm
    refine ⟨((⟨_, -m,rfl⟩, ⟨_,l,rfl⟩), ⟨z - (-m • x + l • y), ?_, ?_⟩),
      add_sub_cancel ..⟩
    · simp [e,ha,hl]
    · simp [e',ha,hm]

/-- **An alternating pairing into `ℚ/ℤ`, nondegenerate on the right, splits a finite abelian group as two copies.** -/
lemma alternating (b : G →+ G →+ QModZ) (ha : ∀ x, b x x = 0)
    (h : ∀ y, (∀ x, b x y = 0) → y = 0) : Double G := by
  induction k : Nat.card G using Nat.strong_induction_on generalizing G with
  | h k ih =>
    subst k
    cases subsingleton_or_nontrivial G
    · exact of_subsingleton
    obtain ⟨n,x,y,hn,hx,hy,e⟩ := pair b h
    have : NeZero n := ⟨by omega⟩
    let K := (b x).ker ⊓ (b y).ker
    let f := AddEquiv.ofBijective
      (((zmultiples x).subtype.coprod (zmultiples y).subtype).coprod K.subtype)
      (orth b ha x y hx hy e)
    have lt : Nat.card K < Nat.card G := by
      rw [← Nat.card_congr f.toEquiv, Nat.card_prod,Nat.card_prod,Nat.card_zmultiples,
        Nat.card_zmultiples,hx,hy]
      exact lt_mul_of_one_lt_left Nat.card_pos
        (hn.trans (lt_mul_of_one_lt_left (NeZero.pos n) hn))
    refine congr (prod ?_ ?_) f
    · refine ⟨zmultiples x, inferInstance, ⟨(AddEquiv.refl _).prodCongr
        (addEquivOfAddCyclicCardEq ?_)⟩⟩
      rw [Nat.card_zmultiples,Nat.card_zmultiples,hx,hy]
    · refine ih _ lt ((QModZ.dual K.subtype).comp (b.comp K.subtype))
        (fun x => ha x.val) (fun z hz => Subtype.ext (h _ fun g => ?_)) rfl
      obtain ⟨⟨⟨⟨_,m,rfl⟩,⟨_,l,rfl⟩⟩,w⟩,rfl⟩ := f.surjective g

      have hw : b w.val z.val = 0 := hz w
      have ex : b x z.val = 0 := z.prop.1
      have ey : b y z.val = 0 := z.prop.2
      change b (m • x + l • y + w.val) z.val = 0
      simp [ex,ey,hw]

end Double

end RH.StrongBSD.OAIDouble
