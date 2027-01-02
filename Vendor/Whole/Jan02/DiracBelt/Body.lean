import Vendor.Whole.Jan02.DiracBelt.Loops
import Mathlib.Analysis.Quaternion

/-!
# A body with a symmetry: its closed ways of turning are its symmetries, doubled

Tom, 2027-01-02: "does this lock on to anything the symetry stuff dirac", "Write the join".

The belt is about a body that looks the same only when it is fully back: two closed ways of turning (`two_loops`). A body that looks the same after each turn of a finite group `G` has its places in `SO3 ⧸ G`, and there a part of a turn is closed already.

* `double G`: the spin matrices whose turn is in `G`. **`double_card`**: twice as many as `G` has.
* **`body_loops`**: the closed ways of turning the body, each up to motion with its ends held, are the group `double G`. **`body_count`**: there are `2 |G|`.
* **`body_phase`**: a phase that they give, `χ`, has `χ^(2|G|) = 1`. So a body with a threefold symmetry may give sixths, where a body without one gives a sign only (`no_third`).
* `quat`: a spin matrix as a quaternion of length one. **`set_body`**: a finite set of quaternions of length one that is closed under products and mirrors and holds `−1` is the double of a body, and is the group of its closed ways of turning.

**What it teaches.** The sign of the belt is in every one of these groups, and what is beside it is the symmetry of the body. Space gives the two, and the body gives the rest.

**Triviality check.** Classical: `SO(3)/G` is covered by the three-sphere with the group `double G`. Mathlib has the theorem on coverings (`fundamentalGroupEquiv`); what it needs is that the sphere is simply connected, `spin_loop_undone`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracBelt

open Quaternion

/-! ## 1. The double of a group of turns -/

/-- The spin matrices whose turn is a symmetry of the body. -/
def double (G : Subgroup SO3) : Subgroup SU2 := G.comap cover

theorem mem_double {G : Subgroup SO3} {A : SU2} : A ∈ double G ↔ cover A ∈ G := Iff.rfl

theorem minus_mem_double (G : Subgroup SO3) : minus ∈ double G := by rw [mem_double, cover_minus]; exact G.one_mem

theorem double_finite (G : Subgroup SO3) [Finite G] : ((double G : Subgroup SU2) : Set SU2).Finite := by
  have h : ((double G : Subgroup SU2) : Set SU2) = ⋃ g ∈ (G : Set SO3), cover ⁻¹' {g} := by ext A; simp [mem_double]
  rw [h]
  refine (Set.toFinite (G : Set SO3)).biUnion fun g _ => ?_
  obtain ⟨B, hB⟩ := cover_surjective g
  refine (Set.toFinite {B, minus * B}).subset fun A hA => ?_
  have e : cover (A * B⁻¹) = 1 := by rw [map_mul, map_inv, hB, show cover A = g from hA, mul_inv_cancel]
  rcases (cover_eq_one_iff _).1 e with k | k
  · exact .inl (mul_inv_eq_one.1 k)
  · exact .inr (mul_inv_eq_iff_eq_mul.1 k)

/-- **It has twice as many elements.** -/
theorem double_card (G : Subgroup SO3) [Finite G] : Nat.card (double G) = 2 * Nat.card G := by
  have s : Function.Surjective (cover.subgroupComap G) := MonoidHom.subgroupComap_surjective_of_surjective _ _ cover_surjective
  have k : Nat.card (cover.subgroupComap G).ker = 2 := by
    refine Nat.card_eq_two_iff.2 ⟨1, ⟨⟨minus, minus_mem_double G⟩, Subtype.ext cover_minus⟩, fun h => minus_ne_one (congrArg (fun x => (x.1.1 : SU2)) h).symm, ?_⟩
    refine Set.eq_univ_of_forall fun x => ?_
    have hx : cover x.1.1 = 1 := congrArg Subtype.val x.2
    rcases (cover_eq_one_iff _).1 hx with h | h
    · exact .inl (Subtype.ext (Subtype.ext h))
    · exact .inr (Subtype.ext (Subtype.ext h))
  have c := Subgroup.card_mul_index (cover.subgroupComap G).ker
  rw [k, Subgroup.index_ker, MonoidHom.range_eq_top.2 s, Subgroup.card_top] at c
  exact c.symm

/-! ## 2. The closed ways of turning the body -/

/-- The places of a body with the symmetries `G`. -/
abbrev Places (G : Subgroup SO3) := SO3 ⧸ G

/-- The place at the start. -/
abbrev start (G : Subgroup SO3) : Places G := QuotientGroup.mk (cover 1)

theorem body_cover (G : Subgroup SO3) [Finite G] : IsQuotientCoveringMap (fun A : SU2 => (QuotientGroup.mk (cover A) : Places G)) (double G).op := by
  refine Topology.IsQuotientMap.isQuotientCoveringMap_of_subgroupOp ?_ _ (double_finite G).isDiscrete ?_
  · exact (QuotientGroup.isQuotientMap_mk G).comp (Topology.IsQuotientMap.of_surjective_continuous cover_surjective continuous_cover)
  · intro a b; rw [QuotientGroup.eq, ← map_inv, ← map_mul]; rfl

/-- A group, turned round twice, is itself. -/
def opTwice (H : Subgroup SU2) : (H.op)ᵐᵒᵖ ≃* H where
  toFun x := ⟨x.unop.1.unop, x.unop.2⟩
  invFun y := MulOpposite.op ⟨MulOpposite.op y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- **The closed ways of turning a body with the symmetries `G` are the group `double G`.** -/
def body_loops (G : Subgroup SO3) [Finite G] : FundamentalGroup (Places G) (start G) ≃* double G :=
  ((body_cover G).fundamentalGroupEquiv ⟨1, rfl⟩).trans (opTwice _)

/-- **There are twice as many as the body has symmetries.** -/
theorem body_count (G : Subgroup SO3) [Finite G] : Nat.card (FundamentalGroup (Places G) (start G)) = 2 * Nat.card G := by
  rw [Nat.card_congr (body_loops G).toEquiv, double_card]

/-- **The phases they can give.** -/
theorem body_phase (G : Subgroup SO3) [Finite G] (χ : FundamentalGroup (Places G) (start G) →* ℂˣ) (g : FundamentalGroup (Places G) (start G)) : χ g ^ (2 * Nat.card G) = 1 := by
  rw [← map_pow, ← body_count, pow_card_eq_one', map_one]

/-- The body whose double is a given group of spin matrices. -/
def bodyOf (H : Subgroup SU2) : Subgroup SO3 := H.map cover

instance (H : Subgroup SU2) [Finite H] : Finite (bodyOf H) := Set.Finite.to_subtype ((Set.toFinite (H : Set SU2)).image cover)

/-- **Every group of spin matrices with `−1` in it is the double of a body.** -/
theorem double_bodyOf {H : Subgroup SU2} (h : minus ∈ H) : double (bodyOf H) = H := by
  refine Subgroup.comap_map_eq_self fun A hA => ?_
  rcases (mem_ker A).1 hA with rfl | rfl
  · exact H.one_mem
  · exact h

/-! ## 3. Spin matrices as quaternions -/

/-- The quaternion of a spin matrix. -/
def quat (A : SU2) : ℍ[ℝ] := ⟨(A.1 0 0).re, (A.1 0 0).im, (A.1 0 1).re, (A.1 0 1).im⟩

@[simp] theorem quat_re (A : SU2) : (quat A).re = (A.1 0 0).re := rfl
@[simp] theorem quat_imI (A : SU2) : (quat A).imI = (A.1 0 0).im := rfl
@[simp] theorem quat_imJ (A : SU2) : (quat A).imJ = (A.1 0 1).re := rfl
@[simp] theorem quat_imK (A : SU2) : (quat A).imK = (A.1 0 1).im := rfl

theorem quat_mul (A B : SU2) : quat (A * B) = quat A * quat B := by
  have e0 : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 - A.1 0 1 * star (B.1 0 1) := by
    show (A.1 * B.1) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, (su2_row B).2]; ring
  have e1 : (A * B).1 0 1 = A.1 0 0 * B.1 0 1 + A.1 0 1 * star (B.1 0 0) := by
    show (A.1 * B.1) 0 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, (su2_row B).1]
  ext
  · rw [Quaternion.re_mul, quat_re, e0]; simp; ring
  · rw [Quaternion.imI_mul, quat_imI, e0]; simp; ring
  · rw [Quaternion.imJ_mul, quat_imJ, e1]; simp; ring
  · rw [Quaternion.imK_mul, quat_imK, e1]; simp; ring

theorem quat_one : quat 1 = 1 := by ext <;> simp [quat]

theorem quat_minus : quat minus = -1 := by ext <;> simp [quat, minus_val]

theorem quat_norm (A : SU2) : Quaternion.normSq (quat A) = 1 := by rw [Quaternion.normSq_def']; exact su2_unit A

theorem quat_inv (A : SU2) : quat A⁻¹ = star (quat A) := by
  have h : quat A * quat A⁻¹ = 1 := by rw [← quat_mul, mul_inv_cancel, quat_one]
  have s : star (quat A) * quat A = 1 := by rw [Quaternion.star_mul_self, quat_norm]; rfl
  calc quat A⁻¹ = star (quat A) * quat A * quat A⁻¹ := by rw [s, one_mul]
    _ = star (quat A) := by rw [mul_assoc, h, mul_one]

theorem quat_injective : Function.Injective quat := fun A B h => by
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  have e0 : A.1 0 0 = B.1 0 0 := Complex.ext h0 h1
  have e1 : A.1 0 1 = B.1 0 1 := Complex.ext h2 h3
  exact su2_ext e0 e1 (by rw [(su2_row A).2, (su2_row B).2, e1]) (by rw [(su2_row A).1, (su2_row B).1, e0])

theorem quat_onto {q : ℍ[ℝ]} (h : Quaternion.normSq q = 1) : ∃ A : SU2, quat A = q := by
  rw [Quaternion.normSq_def'] at h
  exact ⟨suOf q.re q.imI q.imJ q.imK h, by ext <;> simp [quat, suOf]⟩

/-- A finite set of quaternions of length one that is a group and holds `−1`. -/
structure Turns (S : Set ℍ[ℝ]) : Prop where
  one : (1 : ℍ[ℝ]) ∈ S
  minus : (-1 : ℍ[ℝ]) ∈ S
  mul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S
  star : ∀ x ∈ S, star x ∈ S
  unit : ∀ x ∈ S, Quaternion.normSq x = 1
  fin : S.Finite

variable {S : Set ℍ[ℝ]}

/-- It, as a group of spin matrices. -/
def Turns.group (h : Turns S) : Subgroup SU2 where
  carrier := {A | quat A ∈ S}
  one_mem' := by show quat 1 ∈ S; rw [quat_one]; exact h.one
  mul_mem' {A B} a b := by show quat (A * B) ∈ S; rw [quat_mul]; exact h.mul _ a _ b
  inv_mem' {A} a := by show quat A⁻¹ ∈ S; rw [quat_inv]; exact h.star _ a

theorem Turns.mem (h : Turns S) {A : SU2} : A ∈ h.group ↔ quat A ∈ S := Iff.rfl

theorem Turns.minus_mem (h : Turns S) : DiracBelt.minus ∈ h.group := by rw [h.mem, quat_minus]; exact h.minus

theorem Turns.image (h : Turns S) : quat '' (h.group : Set SU2) = S := by
  ext q
  constructor
  · rintro ⟨A, hA, rfl⟩; exact hA
  · intro hq
    obtain ⟨A, rfl⟩ := quat_onto (h.unit q hq)
    exact ⟨A, hq, rfl⟩

instance (h : Turns S) : Finite h.group := by
  have : ((h.group : Set SU2)).Finite := Set.Finite.of_finite_image (by rw [h.image]; exact h.fin) quat_injective.injOn
  exact this.to_subtype

theorem Turns.card (h : Turns S) : Nat.card h.group = S.ncard := by
  have e := congrArg Set.ncard h.image
  rw [Set.ncard_image_of_injective _ quat_injective] at e
  exact e

/-- **Such a set is the group of the closed ways of turning a body**, and the body has half as many symmetries. -/
def Turns.loops (h : Turns S) : FundamentalGroup (Places (bodyOf h.group)) (start (bodyOf h.group)) ≃* h.group :=
  (body_loops _).trans (MulEquiv.subgroupCongr (double_bodyOf h.minus_mem))

theorem set_body (h : Turns S) : 2 * Nat.card (bodyOf h.group) = S.ncard ∧ Nat.card (FundamentalGroup (Places (bodyOf h.group)) (start (bodyOf h.group))) = S.ncard := by
  have e : 2 * Nat.card (bodyOf h.group) = S.ncard := by rw [← double_card, double_bodyOf h.minus_mem, h.card]
  exact ⟨e, by rw [body_count, e]⟩

end RH.DiracBelt

#print axioms RH.DiracBelt.double_card
#print axioms RH.DiracBelt.body_loops
#print axioms RH.DiracBelt.body_count
#print axioms RH.DiracBelt.body_phase
#print axioms RH.DiracBelt.Turns.loops
#print axioms RH.DiracBelt.set_body
