import Mathlib
import Vendor.Whole.Dec24.D16Rung.Reciprocity
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair

/-!
# Even unimodular lattices of `ℚⁿ` and their `p`-neighbours, in every rank

Tom, 2026-12-24 (the Niemeier job). `RH.D16Rung.GoodLat`, `subV`, `nbV`, `AdmV`, `goodLatN_nbVN` are written for `ℚ¹⁶`; their
proofs use nothing of the rank. Here they are the same statements for `ℚⁿ` (`GoodLatN`, `subVN`, `nbVN`, `AdmVN`,
`goodLatN_nbVN`), copied with `(Fin n → ℚ)` replaced by `Fin n → ℚ`, so that the rank-24 lattices of the table can be built as
neighbours of the code lattices.

* `nbVN_eq_kneserL'`: the neighbour is Kneser's `kneserL' (halfDot n) A p v` of `RH.AbsoluteShtuka`, so every step here is a
  `KneserData` step and `RH.D16Rung.map_nbrIso` applies to it.
* `goodLatN_latA`: Construction A of a `TypeII` code is a `GoodLatN`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder

variable {n : ℕ}

/-- **An even unimodular lattice of `ℚⁿ`** for `½ x · y`: integral, even, and its own dual. -/
structure GoodLatN (A : AddSubgroup (Fin n → ℚ)) : Prop where
  integral : ∀ x ∈ A, ∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t
  even : ∀ x ∈ A, ∃ t : ℤ, x ⬝ᵥ x = 4 * t
  dual : ∀ x : Fin n → ℚ, (∀ y ∈ A, ∃ t : ℤ, x ⬝ᵥ y = 2 * t) → x ∈ A

/-- `A_v = {y ∈ A : y · v ∈ 2pℤ}`, that is `½ y · v ∈ pℤ`. -/
def subVN (A : AddSubgroup (Fin n → ℚ)) (p : ℕ) (v : (Fin n → ℚ)) : AddSubgroup (Fin n → ℚ) where
  carrier := {y | y ∈ A ∧ ∃ t : ℤ, y ⬝ᵥ v = 2 * p * t}
  add_mem' := by
    rintro a b ⟨ha, s, hs⟩ ⟨hb, t, ht⟩
    exact ⟨add_mem ha hb, s + t, by rw [add_dotProduct, hs, ht]; push_cast; ring⟩
  zero_mem' := ⟨zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨ha, s, hs⟩
    exact ⟨neg_mem ha, -s, by rw [neg_dotProduct, hs]; push_cast; ring⟩

theorem mem_subVN {A : AddSubgroup (Fin n → ℚ)} {p : ℕ} {v y : (Fin n → ℚ)} :
    y ∈ subVN A p v ↔ y ∈ A ∧ ∃ t : ℤ, y ⬝ᵥ v = 2 * p * t := Iff.rfl

/-- **The `p`-neighbour of `A` along `v`**: `A_v + ℤ v/p`. -/
def nbVN (A : AddSubgroup (Fin n → ℚ)) (p : ℕ) (v : (Fin n → ℚ)) : AddSubgroup (Fin n → ℚ) :=
  subVN A p v ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • v)

theorem mem_nbVN {A : AddSubgroup (Fin n → ℚ)} {p : ℕ} {v z : (Fin n → ℚ)} :
    z ∈ nbVN A p v ↔ ∃ y ∈ subVN A p v, ∃ k : ℤ, z = y + k • ((p : ℚ)⁻¹ • v) := by
  rw [nbVN, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, w, hw, rfl⟩
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hw
    exact ⟨y, hy, k, rfl⟩
  · rintro ⟨y, hy, k, rfl⟩
    exact ⟨y, hy, _, AddSubgroup.mem_zmultiples_iff.2 ⟨k, rfl⟩, rfl⟩

/-- `v` is an admissible vector for a `p`-neighbour: `v ∈ A`, `v/p ∉ A`, `v · v ∈ 4p²ℤ`. -/
def AdmVN (A : AddSubgroup (Fin n → ℚ)) (p : ℕ) (v : (Fin n → ℚ)) : Prop :=
  v ∈ A ∧ (p : ℚ)⁻¹ • v ∉ A ∧ ∃ t : ℤ, v ⬝ᵥ v = 4 * p ^ 2 * t

section Symm

variable {A : AddSubgroup (Fin n → ℚ)} (hA : GoodLatN A) {p : ℕ} (hp : p.Prime) {v : (Fin n → ℚ)} (hv : AdmVN A p v)
include hA hp hv

omit hA in
/-- Every vector of the neighbour has `z · v ∈ 2pℤ`. -/
theorem dot_of_mem_nbVN {z : (Fin n → ℚ)} (hz : z ∈ nbVN A p v) : ∃ t : ℤ, z ⬝ᵥ v = 2 * p * t := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨y, ⟨-, s, hs⟩, k, rfl⟩ := mem_nbVN.1 hz
  obtain ⟨-, -, tv, htv⟩ := hv
  refine ⟨s + 2 * k * tv, ?_⟩
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hs, htv, zsmul_eq_mul, smul_eq_mul,
    show (p : ℚ)⁻¹ * (4 * p ^ 2 * tv) = 4 * p * tv * ((p : ℚ)⁻¹ * p) by ring, inv_mul_cancel₀ hp0]
  push_cast
  ring

/-- A vector of `A` off `A_v`: `a · v = 2m` with `p ∤ m`. -/
theorem exists_offN : ∃ a ∈ A, ∃ m : ℤ, a ⬝ᵥ v = 2 * m ∧ ¬ (p : ℤ) ∣ m := by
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
theorem exists_shiftN (hvA : v ∈ A) {a : (Fin n → ℚ)} (ha : a ∈ A) {m : ℤ} (hm : a ⬝ᵥ v = 2 * m) (hpm : ¬ (p : ℤ) ∣ m)
    {y : (Fin n → ℚ)} (hy : y ∈ A) : ∃ i : ℤ, y - i • a ∈ subVN A p v := by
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

/-- **The neighbour of an even unimodular lattice is even unimodular.** -/
theorem goodLatN_nbVN : GoodLatN (nbVN A p v) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨hvA, hvp, tv, htv⟩ := hv
  have hw : ((p : ℚ)⁻¹ • v) ⬝ᵥ ((p : ℚ)⁻¹ • v) = 4 * tv := by
    rw [smul_dotProduct, dotProduct_smul, htv, smul_eq_mul, smul_eq_mul,
      show (p : ℚ)⁻¹ * ((p : ℚ)⁻¹ * (4 * p ^ 2 * tv)) = (p : ℚ)⁻¹ * (p * ((p : ℚ)⁻¹ * (p * (4 * tv)))) by ring,
      inv_mul_cancel_left₀ hp0, inv_mul_cancel_left₀ hp0]
  have hyw : ∀ y ∈ subVN A p v, ∃ s : ℤ, y ⬝ᵥ ((p : ℚ)⁻¹ • v) = 2 * s := by
    rintro y ⟨-, s, hs⟩
    exact ⟨s, by rw [dotProduct_smul, hs, smul_eq_mul, show (p : ℚ)⁻¹ * (2 * p * s) = (p : ℚ)⁻¹ * (p * (2 * s)) by
      ring, inv_mul_cancel_left₀ hp0]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨x', ⟨hx'A, b, hb⟩, k, rfl⟩ := mem_nbVN.1 hx
    obtain ⟨y', ⟨hy'A, c, hc⟩, l, rfl⟩ := mem_nbVN.1 hy
    obtain ⟨a, ha⟩ := hA.integral x' hx'A y' hy'A
    refine ⟨a + l * b + k * c + 2 * k * l * tv, ?_⟩
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul]
    rw [ha, hb, dotProduct_comm v y', hc, htv]
    simp only [zsmul_eq_mul, smul_eq_mul]
    field_simp
    push_cast
    ring
  · intro x hx
    obtain ⟨x', ⟨hx'A, b, hb⟩, k, rfl⟩ := mem_nbVN.1 hx
    obtain ⟨a, ha⟩ := hA.even x' hx'A
    refine ⟨a + k * b + k ^ 2 * tv, ?_⟩
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul]
    rw [ha, hb, dotProduct_comm v x', hb, htv]
    simp only [zsmul_eq_mul, smul_eq_mul]
    field_simp
    push_cast
    ring
  · intro x hx
    obtain ⟨a, ha, m, hm, hpm⟩ := exists_offN hA hp ⟨hvA, hvp, tv, htv⟩
    -- `p x ∈ A`
    have hpx : (p : ℚ) • x ∈ A := by
      refine hA.dual _ fun y hy => ?_
      obtain ⟨n, hn⟩ := hA.integral y hy v hvA
      have hpy : (p : ℚ) • y ∈ nbVN A p v := by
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
    have hwB : (p : ℚ)⁻¹ • v ∈ nbVN A p v := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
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
      obtain ⟨i, hi⟩ := exists_shiftN hA hp hvA ha hm hpm hy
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
    have hx'v : x' ∈ subVN A p v := by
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

/-- **Construction A of a Type II code is even unimodular** (`RH.CodeLadder.even_unimodular_of_code`). -/
theorem goodLatN_latA {k l : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)} (h : RH.PlaneJoins.TypeII gen l) :
    GoodLatN (latA gen) := by
  obtain ⟨R, hR⟩ := h.rinv
  obtain ⟨h1, h2, h3, -⟩ := even_unimodular_of_code gen R h.orth hR (by rw [h.len, h.dim]; ring) h.rows
  refine ⟨?_, ?_, ?_⟩
  · rintro _ hx _ hy
    obtain ⟨x, hx', rfl⟩ := mem_latA.1 hx
    obtain ⟨y, hy', rfl⟩ := mem_latA.1 hy
    obtain ⟨t, ht⟩ := h1 x hx' y hy'
    exact ⟨t, by rw [toQ_dot, ht]; push_cast; ring⟩
  · rintro _ hx
    obtain ⟨x, hx', rfl⟩ := mem_latA.1 hx
    obtain ⟨t, ht⟩ := h2 x hx'
    exact ⟨t, by rw [toQ_dot, ht]; push_cast; ring⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (h3 x).1 fun y hy => hx _ (mem_latA.2 ⟨y, hy, rfl⟩)
    exact mem_latA.2 ⟨y, hy, rfl⟩

/-- `A_v` is Kneser's `M` for the form `½ x · y`. -/
theorem subVN_eq_kneserM (A : AddSubgroup (Fin n → ℚ)) (p : ℕ) (v : Fin n → ℚ) :
    subVN A p v = kneserM (halfDot n) A p v := by
  ext x
  show (x ∈ A ∧ ∃ t : ℤ, x ⬝ᵥ v = 2 * p * t) ↔ (x ∈ A ∧ ∃ z : ℤ, halfDot n x v = p * z)
  rw [halfDot_apply]
  refine and_congr Iff.rfl ⟨fun ⟨t, ht⟩ => ⟨t, by rw [ht]; ring⟩, fun ⟨t, ht⟩ => ⟨t, by linear_combination 2 * ht⟩⟩

/-- **The neighbour is Kneser's neighbour** `kneserL' (halfDot n) A p v`. -/
theorem nbVN_eq_kneserL' (A : AddSubgroup (Fin n → ℚ)) (p : ℕ) (v : Fin n → ℚ) :
    nbVN A p v = kneserL' (halfDot n) A p v := by
  rw [nbVN, kneserL', subVN_eq_kneserM]

/-- A `GoodLatN` is integral and even for `½ x · y`. -/
theorem GoodLatN.isIntegral {A : AddSubgroup (Fin n → ℚ)} (hA : GoodLatN A) : IsIntegral (halfDot n) A := by
  intro x hx y hy
  obtain ⟨t, ht⟩ := hA.integral x hx y hy
  exact ⟨t, by rw [halfDot_apply, ht]; ring⟩

theorem GoodLatN.isEven {A : AddSubgroup (Fin n → ℚ)} (hA : GoodLatN A) : IsEven (halfDot n) A := by
  intro x hx
  obtain ⟨t, ht⟩ := hA.even x hx
  exact ⟨t, by rw [halfDot_apply, ht]; ring⟩

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.mem_subVN
#print axioms RH.NiemeierClasses.mem_nbVN
#print axioms RH.NiemeierClasses.dot_of_mem_nbVN
#print axioms RH.NiemeierClasses.exists_offN
#print axioms RH.NiemeierClasses.exists_shiftN
#print axioms RH.NiemeierClasses.goodLatN_nbVN
#print axioms RH.NiemeierClasses.goodLatN_latA
#print axioms RH.NiemeierClasses.subVN_eq_kneserM
#print axioms RH.NiemeierClasses.nbVN_eq_kneserL'
#print axioms RH.NiemeierClasses.GoodLatN.isIntegral
#print axioms RH.NiemeierClasses.GoodLatN.isEven
