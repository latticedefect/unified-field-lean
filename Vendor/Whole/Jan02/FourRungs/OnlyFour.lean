import Mathlib

/-!
# Ways add, steps multiply, and the chances follow: only in dimensions 1, 2, 4 and 8

Tom, 2027-01-02: "integers, gaussian integers, quaternions, octavians seems to be the pattern here", on the question which waves interfere.

An amplitude is a vector, and its chance is its length squared. Two ways to one place add. One step after another multiplies, and then the chances multiply: `‖x y‖ = ‖x‖ ‖y‖`. `Steps A` is that, on a real space `A` with lengths, with a step `1` that does nothing. It does not ask that the product commutes or is associative, nor that `A` is finite.

* **`only_four`**: then the dimension of `A` is 1, 2, 4 or 8. This is Hurwitz's theorem of 1898. So the four rungs of the tree's ladder (`RH.LadderSeam`) are all there are.
* `assoc_of_room`: what has room beside it is associative. `comm_of_assoc_double`: what has an associative double commutes. These two end the ladder: each doubling costs a rule, first the order of two steps and then their grouping, and after the fourth rung there is none left to pay with.

**Triviality check.** The theorem is classical, and the proof is the doubling argument of Jacobson. A search of the tree and of Mathlib found no Lean proof of it.

**What it is not.** That nature's amplitudes multiply is put in.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FourRungs

open Module Submodule
open scoped InnerProductSpace

/-- **Ways add, steps multiply, chances follow.** -/
structure Steps (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A] where
  /-- One step after another. -/
  mul : A →ₗ[ℝ] A →ₗ[ℝ] A
  /-- The step that does nothing. -/
  one : A
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  /-- The chances multiply. -/
  norm_mul : ∀ x y, ‖mul x y‖ = ‖x‖ * ‖y‖

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

namespace Steps

variable (S : Steps A)

local notation "⟪" x ", " y "⟫" => inner ℝ x y

theorem sq_mul (x y : A) : ‖S.mul x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by rw [S.norm_mul, mul_pow]

/-- Taking both ways one step further stretches their third term by the chance of the step. -/
theorem left_scale (x y z : A) : ⟪S.mul x y, S.mul x z⟫ = ‖x‖ ^ 2 * ⟪y, z⟫ := by
  have h := S.sq_mul x (y + z)
  rw [map_add, norm_add_sq_real, norm_add_sq_real, S.sq_mul, S.sq_mul] at h
  linarith

theorem right_scale (x y z : A) : ⟪S.mul x y, S.mul z y⟫ = ⟪x, z⟫ * ‖y‖ ^ 2 := by
  have h := S.sq_mul (x + z) y
  rw [map_add, LinearMap.add_apply, norm_add_sq_real, norm_add_sq_real, S.sq_mul, S.sq_mul] at h
  linarith

theorem exchange (x y z w : A) : ⟪S.mul x y, S.mul z w⟫ + ⟪S.mul x w, S.mul z y⟫ = 2 * ⟪x, z⟫ * ⟪y, w⟫ := by
  have h := S.left_scale (x + z) y w
  have h1 := S.left_scale x y w
  have h2 := S.left_scale z y w
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, inner_add_right, h1, h2, norm_add_sq_real] at h
  rw [real_inner_comm (S.mul z y) (S.mul x w)]
  linarith

/-- The step backward. -/
def conj (x : A) : A := (2 * ⟪x, S.one⟫) • S.one - x

theorem norm_one [Nontrivial A] : ‖S.one‖ = 1 := by
  have h0 : S.one ≠ 0 := fun h => by
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    exact hx (by rw [← S.one_mul x, h, map_zero, LinearMap.zero_apply])
  have h := S.norm_mul S.one S.one
  rw [S.one_mul] at h
  exact (mul_eq_left₀ (norm_ne_zero_iff.2 h0)).1 h.symm

theorem one_inner [Nontrivial A] : ⟪S.one, S.one⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.norm_one, one_pow]

theorem conj_conj [Nontrivial A] (x : A) : S.conj (S.conj x) = x := by
  have : ⟪S.conj x, S.one⟫ = ⟪x, S.one⟫ := by rw [conj, inner_sub_left, real_inner_smul_left, S.one_inner]; ring
  rw [conj, this, conj, sub_sub_cancel]

theorem inner_conj (x y : A) : ⟪S.conj x, y⟫ = ⟪x, S.conj y⟫ := by
  rw [conj, conj, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm y S.one]; ring

theorem move_left (x y z : A) : ⟪S.mul x y, z⟫ = ⟪y, S.mul (S.conj x) z⟫ := by
  have h := S.exchange x y S.one z
  rw [S.one_mul, S.one_mul] at h
  rw [conj, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, S.one_mul, inner_sub_right, real_inner_smul_right, real_inner_comm (S.mul x z) y]
  linarith

theorem move_right (x y z : A) : ⟪S.mul x y, z⟫ = ⟪x, S.mul z (S.conj y)⟫ := by
  have h := S.exchange x y z S.one
  rw [S.mul_one, S.mul_one] at h
  rw [conj, map_sub, map_smul, S.mul_one, inner_sub_right, real_inner_smul_right]
  linarith

theorem conj_mul [Nontrivial A] (x y : A) : S.conj (S.mul x y) = S.mul (S.conj y) (S.conj x) := by
  refine ext_inner_right ℝ fun z => ?_
  rw [S.inner_conj, S.move_left, real_inner_comm, S.move_right, S.conj_conj, S.move_left (S.conj y), S.conj_conj]

theorem back [Nontrivial A] (x y z : A) : S.mul (S.conj x) (S.mul y z) + S.mul (S.conj y) (S.mul x z) = (2 * ⟪x, y⟫) • z := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_add_left, S.move_left (S.conj x), S.move_left (S.conj y), S.conj_conj, S.conj_conj, real_inner_smul_left]
  have h := S.exchange y z x w
  rw [real_inner_comm x y] at h
  rw [real_inner_comm (S.mul y w) (S.mul x z), h]

theorem back_right [Nontrivial A] (x y z : A) : S.mul (S.mul z x) (S.conj y) + S.mul (S.mul z y) (S.conj x) = (2 * ⟪x, y⟫) • z := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_add_left, S.move_right _ (S.conj y), S.move_right _ (S.conj x), S.conj_conj, S.conj_conj, real_inner_smul_left]
  have h := S.exchange z x w y
  linarith

/-! ## A part of the steps, and its double -/

/-- A part that has the step `1` and is closed under steps. -/
structure Part (B : Submodule ℝ A) : Prop where
  one_mem : S.one ∈ B
  mul_mem : ∀ {x y}, x ∈ B → y ∈ B → S.mul x y ∈ B

variable {S}

theorem Part.conj_mem {B : Submodule ℝ A} (h : S.Part B) {x : A} (hx : x ∈ B) : S.conj x ∈ B := B.sub_mem (B.smul_mem _ h.one_mem) hx

variable (S)

/-- A unit step at right angles to a part. -/
structure Beside (B : Submodule ℝ A) (i : A) : Prop where
  perp : ∀ x ∈ B, ⟪i, x⟫ = 0
  unit : ‖i‖ = 1

theorem exists_beside {B : Submodule ℝ A} [FiniteDimensional ℝ B] (h : B ≠ ⊤) : ∃ i, Beside B i := by
  have h1 : Bᗮ ≠ ⊥ := fun h2 => h (orthogonal_eq_bot_iff.1 h2)
  obtain ⟨v, hv, h0⟩ := exists_mem_ne_zero_of_ne_bot h1
  refine ⟨‖v‖⁻¹ • v, fun x hx => ?_, norm_smul_inv_norm' v h0⟩
  rw [real_inner_smul_left, real_inner_comm, (mem_orthogonal B v).1 hv x hx, mul_zero]
where
  norm_smul_inv_norm' (v : A) (h0 : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]

section Double

variable {S} [Nontrivial A] {B : Submodule ℝ A} (hB : S.Part B) {i : A} (hi : Beside B i)
include hB hi

omit [Nontrivial A] in
theorem conj_beside : S.conj i = -i := by rw [conj, hi.perp _ hB.one_mem, mul_zero, zero_smul, zero_sub]

theorem twice (z : A) : S.mul i (S.mul i z) = -z := by
  have h := S.back i i z
  rw [conj_beside hB hi, map_neg, LinearMap.neg_apply, real_inner_self_eq_norm_sq, hi.unit] at h
  have h2 : (2 : ℝ) • S.mul i (S.mul i z) = (2 : ℝ) • -z := by rw [two_smul, smul_neg, ← neg_eq_iff_eq_neg, neg_add, h]; norm_num
  exact smul_right_injective A two_ne_zero h2

/-- A step of the part passes the new step by turning backward. -/
theorem pass {b : A} (hb : b ∈ B) : S.mul i b = S.mul (S.conj b) i := by
  have h := S.back b i S.one
  rw [S.mul_one, S.mul_one, conj_beside hB hi, map_neg, LinearMap.neg_apply, real_inner_comm, hi.perp b hb, mul_zero, zero_smul] at h
  exact (add_neg_eq_zero.1 h).symm

theorem left_over {a : A} (ha : a ∈ B) (z : A) : S.mul a (S.mul i z) = S.mul i (S.mul (S.conj a) z) := by
  have h := S.back (S.conj a) i z
  rw [S.conj_conj, conj_beside hB hi, map_neg, LinearMap.neg_apply, real_inner_comm, hi.perp _ (hB.conj_mem ha), mul_zero, zero_smul] at h
  exact add_neg_eq_zero.1 h

theorem right_over {a b : A} (ha : a ∈ B) (hb : b ∈ B) : S.mul (S.mul i a) b = S.mul i (S.mul b a) := by
  have h := S.back_right i (S.conj b) (S.conj a)
  rw [S.conj_conj, conj_beside hB hi, map_neg, hi.perp _ (hB.conj_mem hb), mul_zero, zero_smul, ← S.conj_mul, ← pass hB hi ha, ← pass hB hi (hB.mul_mem hb ha)] at h
  exact add_neg_eq_zero.1 h

theorem both {a b : A} (ha : a ∈ B) (hb : b ∈ B) : S.mul (S.mul i a) (S.mul i b) = -S.mul b (S.conj a) := by
  have c : S.conj (S.mul i a) = -S.mul i a := by rw [S.conj_mul, conj_beside hB hi, map_neg, ← pass hB hi ha]
  have h := S.back (-S.mul i a) i b
  have c2 : S.conj (-S.mul i a) = S.mul i a := by rw [← c, S.conj_conj]
  have e : ⟪-S.mul i a, i⟫ = -⟪a, S.one⟫ := by
    have := S.left_scale i a S.one
    rw [S.mul_one, hi.unit] at this
    rw [inner_neg_left, this]; ring
  rw [c2, conj_beside hB hi, e, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, map_neg, neg_neg, right_over hB hi ha hb, twice hB hi] at h
  rw [conj, map_sub, map_smul, S.mul_one, eq_add_neg_of_add_eq h |>.trans (by rfl)]
  module

omit hB [Nontrivial A] in
theorem times_perp {a b : A} (hB : S.Part B) (ha : a ∈ B) (hb : b ∈ B) : ⟪a, S.mul i b⟫ = 0 := by
  rw [real_inner_comm, S.move_right, hi.perp _ (hB.mul_mem ha (hB.conj_mem hb))]

/-- **What has room beside it is associative.** -/
theorem assoc_of_room {a b c : A} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) : S.mul (S.mul a c) b = S.mul a (S.mul c b) := by
  have key : ∀ d ∈ B, ⟪S.mul (S.mul a c) b - S.mul a (S.mul c b), d⟫ = 0 := fun d hd => by
    have h := S.exchange a c (S.mul i b) (S.mul i d)
    rw [both hB hi hb hd, left_over hB hi ha, right_over hB hi hb hc, S.left_scale, hi.unit, times_perp hi hB ha hb, inner_neg_right, ← S.move_right, S.move_left (S.conj a), S.conj_conj,
      real_inner_comm (S.mul a (S.mul c b)) d] at h
    rw [inner_sub_left]; linarith
  have m := B.sub_mem (hB.mul_mem (hB.mul_mem ha hc) hb) (hB.mul_mem ha (hB.mul_mem hc hb))
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (key _ m))

end Double

/-- The double of a part. -/
def dbl (B : Submodule ℝ A) (i : A) : Submodule ℝ A := B ⊔ B.map (S.mul i)

theorem le_dbl (B : Submodule ℝ A) (i : A) : B ≤ S.dbl B i := le_sup_left

variable {S}

theorem mem_dbl {B : Submodule ℝ A} (hB : S.Part B) (i : A) : i ∈ S.dbl B i := by
  have := mem_sup_right (S := B) (mem_map_of_mem (f := S.mul i) hB.one_mem)
  rwa [S.mul_one] at this

variable [Nontrivial A] {B : Submodule ℝ A} (hB : S.Part B) {i : A} (hi : Beside B i)
include hB hi

theorem dbl_part : S.Part (S.dbl B i) where
  one_mem := S.le_dbl B i hB.one_mem
  mul_mem := by
    intro x y hx hy
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := mem_sup.1 hx
    obtain ⟨c, hc, _, ⟨d, hd, rfl⟩, rfl⟩ := mem_sup.1 hy
    have l : ∀ {z}, z ∈ B → z ∈ S.dbl B i := fun hz => mem_sup_left hz
    have r : ∀ {z}, z ∈ B → S.mul i z ∈ S.dbl B i := fun hz => mem_sup_right (mem_map_of_mem hz)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, left_over hB hi ha, right_over hB hi hb hc, both hB hi hb hd]
    exact add_mem (add_mem (l (hB.mul_mem ha hc)) (r (hB.mul_mem hc hb)))
      (add_mem (r (hB.mul_mem (hB.conj_mem ha) hd)) (neg_mem (l (hB.mul_mem hd (hB.conj_mem hb)))))

omit [Nontrivial A] in
theorem finrank_dbl [FiniteDimensional ℝ B] : finrank ℝ (S.dbl B i) = 2 * finrank ℝ B := by
  have inj : Function.Injective (S.mul i) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have := S.norm_mul i x
    rw [hx, norm_zero, hi.unit, _root_.one_mul] at this
    exact norm_eq_zero.1 this.symm
  have dis : B ⊓ B.map (S.mul i) = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨h1, b, hb, rfl⟩ := mem_inf.1 hx
    exact (mem_bot ℝ).2 (inner_self_eq_zero.1 (times_perp hi hB h1 hb))
  have h := finrank_sup_add_finrank_inf_eq B (B.map (S.mul i))
  rw [dis, finrank_bot, add_zero, LinearMap.finrank_map_eq_of_injective inj] at h
  rw [dbl, h, two_mul]
where
  LinearMap.finrank_map_eq_of_injective {f : A →ₗ[ℝ] A} (hf : Function.Injective f) : finrank ℝ (B.map f) = finrank ℝ B :=
    (LinearEquiv.finrank_eq (equivMapOfInjective f hf B)).symm

/-- **What has an associative double commutes.** -/
theorem comm_of_assoc_double (h : ∀ x ∈ S.dbl B i, ∀ y ∈ S.dbl B i, ∀ z ∈ S.dbl B i, S.mul (S.mul x y) z = S.mul x (S.mul y z)) {a b : A} (ha : a ∈ B) (hb : b ∈ B) :
    S.mul a b = S.mul b a := by
  have h1 := h i (mem_dbl hB i) a (S.le_dbl B i ha) b (S.le_dbl B i hb)
  rw [right_over hB hi ha hb] at h1
  have h2 := congrArg (S.mul i) h1
  rw [twice hB hi, twice hB hi] at h2
  exact (neg_injective h2).symm

end Steps

open Steps

/-- **Only four**: where ways add, steps multiply and the chances follow, the dimension is 1, 2, 4 or 8. -/
theorem only_four [Nontrivial A] (S : Steps A) : finrank ℝ A = 1 ∨ finrank ℝ A = 2 ∨ finrank ℝ A = 4 ∨ finrank ℝ A = 8 := by
  have n1 : S.one ≠ 0 := norm_ne_zero_iff.1 (by rw [S.norm_one]; exact one_ne_zero)
  have p0 : S.Part (span ℝ {S.one}) := ⟨mem_span_singleton_self _, fun {x y} hx hy => by
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 hx
    rw [map_smul, LinearMap.smul_apply, S.one_mul]; exact smul_mem _ _ hy⟩
  have d0 : finrank ℝ (span ℝ {S.one}) = 1 := finrank_span_singleton n1
  generalize span ℝ {S.one} = B0 at p0 d0
  have f0 : FiniteDimensional ℝ B0 := FiniteDimensional.of_finrank_pos (by omega)
  by_cases t0 : B0 = ⊤
  · left; rw [← finrank_top, ← t0, d0]
  obtain ⟨i, hi⟩ := exists_beside t0
  have p1 := dbl_part p0 hi
  have d1 := finrank_dbl p0 hi
  have i1 := mem_dbl p0 i
  have ci := conj_beside p0 hi
  rw [d0] at d1
  generalize S.dbl B0 i = B1 at p1 d1 i1
  have f1 : FiniteDimensional ℝ B1 := FiniteDimensional.of_finrank_pos (by omega)
  by_cases t1 : B1 = ⊤
  · right; left; rw [← finrank_top, ← t1, d1]
  obtain ⟨j, hj⟩ := exists_beside t1
  have p2 := dbl_part p1 hj
  have d2 := finrank_dbl p1 hj
  have i2 := S.le_dbl B1 j i1
  have j2 := mem_dbl p1 j
  have ji := pass p1 hj i1
  rw [d1] at d2
  generalize S.dbl B1 j = B2 at p2 d2 i2 j2
  have f2 : FiniteDimensional ℝ B2 := FiniteDimensional.of_finrank_pos (by omega)
  by_cases t2 : B2 = ⊤
  · right; right; left; rw [← finrank_top, ← t2, d2]
  obtain ⟨l, hl⟩ := exists_beside t2
  have p3 := dbl_part p2 hl
  have d3 := finrank_dbl p2 hl
  rw [d2] at d3
  have f3 : FiniteDimensional ℝ (S.dbl B2 l) := FiniteDimensional.of_finrank_pos (by omega)
  by_cases t3 : S.dbl B2 l = ⊤
  · right; right; right; rw [← finrank_top, ← t3, d3]
  obtain ⟨k, hk⟩ := exists_beside t3
  have cm := comm_of_assoc_double p2 hl (fun x hx y hy z hz => assoc_of_room p3 hk hx hz hy) i2 j2
  rw [ji, ci, map_neg, LinearMap.neg_apply] at cm
  have z : S.mul i j = 0 := by
    have h2 : (2 : ℝ) • S.mul i j = 0 := by rw [two_smul]; nth_rewrite 2 [cm]; exact add_neg_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have n := S.norm_mul i j
  rw [z, norm_zero, hi.unit, hj.unit] at n
  norm_num at n

end RH.FourRungs

#print axioms RH.FourRungs.only_four
