import Mathlib
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka
import Vendor.Whole.Dec14.CodeLadder.CodeLadder
import Definitions.Def_U64_Congruence691

/-!
# Kneser's count at rank 16, for the two lattices themselves

Tom, 2026-12-24: "I think we left the d16 but we should do it now".

`RH.GluedGenus.WardBalanced16` asks, at every prime, that each class of the rank-16 genus have `d16Neighbours p`
`p`-neighbours. A `p`-neighbour of an even unimodular `L` is one per isotropic line of `L/pL`, so the count is the number
of isotropic lines of `L/pL`. This file computes it for `E8 ⊕ E8` and `D16⁺` at every odd prime, from the lattices.

* **Sixteen squares are split** (`toHyp16_dot`, `hyp16Equiv`, `card_sumSq16_eq_hyp`): over `𝔽_p`, `p` odd, the sum of
  sixteen squares is the hyperbolic form `u · v` on `𝔽_p⁸ × 𝔽_p⁸`, block by block from the split quaternary form of
  `RH.HurwitzShtuka.toHyp` (`α² + β² = −1`, `ZMod.sq_add_sq`).
* **Its isotropic lines** (`sumSq16_isotropic`): `(p − 1) · d16Neighbours p` nonzero isotropic vectors, by
  `RH.ShtukaFamily.photonCount_isotropic` (`m = 7`), so `d16Neighbours p = (p⁸ − 1)(p⁷ + 1)/(p − 1)` lines.
* **Construction A mod an odd prime** (`two_smul_mem`, `redModP_surjective`, `redModP_eq_zero_iff`, `redModP_dot`): for
  any binary code, reduction mod `p` maps its Construction A onto `𝔽_pⁿ` with kernel `pL`, carrying `x · y` to the dot
  product. So `L/pL` is `𝔽_pⁿ` with the sum of squares (the lattice form is `½ x · y`, and `2` is a unit mod `p`).
* **`kneserCount16`**: for every binary code of length 16 at every odd prime: `L/pL ≅ 𝔽_p¹⁶` with the sum of squares,
  and `d16Neighbours p` isotropic lines. **`kneserCount_e8e8`, `kneserCount_d16p`**: the two classes, `E8 ⊕ E8` as
  Construction A of Hamming ⊕ Hamming (`RH.CodeLadder.rung16`) and `D16⁺` as Construction A of `d₁₆⁺`
  (`RH.CodeLadder.d16_even_unimodular`).

So the row-sum half of `WardBalanced16` is a theorem about the lattices: both classes have `d16Neighbours p` isotropic
lines mod every odd `p`, as the genus model assumes. What it does not do: say which class each line's neighbour is in.
-/

set_option autoImplicit false

namespace RH.D16Rung

open Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.ShtukaFamily RH.GluedGenus

/-! ## 1. Sixteen squares over `𝔽_p` are split -/

section Split

variable {p : ℕ} [Fact p.Prime]

/-- `Fin 4 × Fin 4 = Fin 16`. -/
def e44 : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv

/-- `Fin 4 × Fin 2 = Fin 8`. -/
def e42 : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv

/-- Sixteen coordinates as four blocks of four. -/
def blk4 (x : Fin 16 → ZMod p) (a : Fin 4) : Fin 4 → ZMod p := fun b => x (e44 (a, b))

/-- The sum of sixteen squares to the hyperbolic form, one block of four at a time. -/
def toHyp16 (α β : ZMod p) (x : Fin 16 → ZMod p) : (Fin (7 + 1) → ZMod p) × (Fin (7 + 1) → ZMod p) :=
  (fun i => (RH.HurwitzShtuka.toHyp α β (blk4 x (e42.symm i).1)).1 (e42.symm i).2,
    fun i => (RH.HurwitzShtuka.toHyp α β (blk4 x (e42.symm i).1)).2 (e42.symm i).2)

/-- Its inverse. -/
def ofHyp16 (α β : ZMod p) (uv : (Fin (7 + 1) → ZMod p) × (Fin (7 + 1) → ZMod p)) : Fin 16 → ZMod p :=
  fun i => RH.HurwitzShtuka.ofHyp α β
    (fun c => uv.1 (e42 ((e44.symm i).1, c)), fun c => uv.2 (e42 ((e44.symm i).1, c))) (e44.symm i).2

/-- **`x · x = u · v`**: the sum of sixteen squares is the hyperbolic form on `𝔽_p⁸ × 𝔽_p⁸`. -/
theorem toHyp16_dot {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) (x : Fin 16 → ZMod p) :
    (toHyp16 α β x).1 ⬝ᵥ (toHyp16 α β x).2 = x ⬝ᵥ x := by
  calc (toHyp16 α β x).1 ⬝ᵥ (toHyp16 α β x).2
      = ∑ q : Fin 4 × Fin 2, (RH.HurwitzShtuka.toHyp α β (blk4 x q.1)).1 q.2 *
          (RH.HurwitzShtuka.toHyp α β (blk4 x q.1)).2 q.2 :=
        Fintype.sum_equiv e42.symm _ _ fun _ => rfl
    _ = ∑ a : Fin 4, ∑ c : Fin 2, (RH.HurwitzShtuka.toHyp α β (blk4 x a)).1 c *
          (RH.HurwitzShtuka.toHyp α β (blk4 x a)).2 c := Fintype.sum_prod_type _
    _ = ∑ a : Fin 4, (RH.HurwitzShtuka.toHyp α β (blk4 x a)).1 ⬝ᵥ
          (RH.HurwitzShtuka.toHyp α β (blk4 x a)).2 := rfl
    _ = ∑ a : Fin 4, blk4 x a ⬝ᵥ blk4 x a :=
        Finset.sum_congr rfl fun a _ => RH.HurwitzShtuka.toHyp_dot h (blk4 x a)
    _ = ∑ a : Fin 4, ∑ b : Fin 4, x (e44 (a, b)) * x (e44 (a, b)) := rfl
    _ = ∑ q : Fin 4 × Fin 4, x (e44 q) * x (e44 q) :=
        (Fintype.sum_prod_type (fun q : Fin 4 × Fin 4 => x (e44 q) * x (e44 q))).symm
    _ = x ⬝ᵥ x := Fintype.sum_equiv e44 _ _ fun _ => rfl

/-- `toHyp16` is a bijection, with inverse `ofHyp16`. -/
def hyp16Equiv (hp2 : p ≠ 2) {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) :
    (Fin 16 → ZMod p) ≃ ((Fin (7 + 1) → ZMod p) × (Fin (7 + 1) → ZMod p)) where
  toFun := toHyp16 α β
  invFun := ofHyp16 α β
  left_inv x := by
    funext i
    have hl := (RH.HurwitzShtuka.hypEquiv hp2 h).left_inv (blk4 x (e44.symm i).1)
    have hl' : RH.HurwitzShtuka.ofHyp α β (RH.HurwitzShtuka.toHyp α β (blk4 x (e44.symm i).1)) =
        blk4 x (e44.symm i).1 := hl
    simp only [ofHyp16, toHyp16, Equiv.symm_apply_apply]
    rw [hl']
    simp [blk4]
  right_inv uv := by
    have hr : ∀ a : Fin 4,
        RH.HurwitzShtuka.toHyp α β (blk4 (ofHyp16 α β uv) a) =
          (fun c => uv.1 (e42 (a, c)), fun c => uv.2 (e42 (a, c))) := by
      intro a
      have hb : blk4 (ofHyp16 α β uv) a =
          RH.HurwitzShtuka.ofHyp α β (fun c => uv.1 (e42 (a, c)), fun c => uv.2 (e42 (a, c))) := by
        funext b
        simp [blk4, ofHyp16]
      rw [hb]
      exact (RH.HurwitzShtuka.hypEquiv hp2 h).right_inv _
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show (RH.HurwitzShtuka.toHyp α β (blk4 (ofHyp16 α β uv) (e42.symm i).1)).1 (e42.symm i).2 = uv.1 i
      rw [hr]
      simp
    · show (RH.HurwitzShtuka.toHyp α β (blk4 (ofHyp16 α β uv) (e42.symm i).1)).2 (e42.symm i).2 = uv.2 i
      rw [hr]
      simp

/-- **The sum of sixteen squares over `𝔽_p` is split**: its isotropic vectors are in bijection with those of the
hyperbolic form `u · v` on `𝔽_p⁸ × 𝔽_p⁸`. -/
theorem card_sumSq16_eq_hyp (hp2 : p ≠ 2) :
    ((univ : Finset (Fin 16 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card =
      ((univ : Finset ((Fin (7 + 1) → ZMod p) × (Fin (7 + 1) → ZMod p))).filter fun v => v.1 ⬝ᵥ v.2 = 0).card := by
  obtain ⟨α, β, h⟩ := ZMod.sq_add_sq p (-1)
  refine Finset.card_equiv (hyp16Equiv hp2 h) fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show hyp16Equiv hp2 h x = toHyp16 α β x from rfl, toHyp16_dot h]

/-- `photonCount 16 p` is `d16Neighbours p`. -/
theorem photonCount_sixteen (p : ℕ) : photonCount (2 * (7 + 1)) p = d16Neighbours p := rfl

/-- **The isotropic lines of sixteen squares mod `p`**: `(p − 1) · d16Neighbours p` nonzero isotropic vectors, so
`d16Neighbours p` lines. -/
theorem sumSq16_isotropic (hp2 : p ≠ 2) :
    ((((univ : Finset (Fin 16 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card : ℕ) : ℤ) - 1 =
      ((p : ℤ) - 1) * (d16Neighbours p : ℤ) := by
  rw [card_sumSq16_eq_hyp hp2, ← photonCount_sixteen]
  exact photonCount_isotropic p 7

end Split

/-! ## 2. Construction A mod an odd prime -/

section Reduction

variable {n k p : ℕ}

/-- Reduction mod `p` of an integer vector. -/
def redModP (n p : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod p) := AddMonoidHom.compLeft (Int.castAddHom (ZMod p)) (Fin n)

theorem redModP_apply (y : Fin n → ℤ) (i : Fin n) : redModP n p y i = (y i : ZMod p) := rfl

/-- `2ℤⁿ` lies in Construction A of every code. -/
theorem two_smul_mem (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (g : Fin n → ℤ) : (2 : ℤ) • g ∈ constrA gen := by
  show redN n ((2 : ℤ) • g) ∈ rowCode gen
  have h0 : redN n ((2 : ℤ) • g) = 0 := by
    funext i
    simp only [redN, AddMonoidHom.compLeft_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Int.coe_castAddHom,
      Int.cast_mul, Pi.zero_apply]
    rw [show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
  rw [h0]
  exact Submodule.zero_mem _

/-- The dot product is carried to the dot product mod `p`. -/
theorem redModP_dot (y y' : Fin n → ℤ) : ((y ⬝ᵥ y' : ℤ) : ZMod p) = redModP n p y ⬝ᵥ redModP n p y' := by
  simp [dotProduct, redModP_apply]

variable [Fact p.Prime]

/-- **Construction A maps onto `𝔽_pⁿ`** at an odd prime: `r` is the reduction of `2 · lift(r/2)`. -/
theorem redModP_surjective (hp2 : p ≠ 2) (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (r : Fin n → ZMod p) :
    ∃ y ∈ constrA gen, redModP n p y = r := by
  set g : Fin n → ℤ := fun i => ((((2 : ZMod p)⁻¹ * r i).val : ℕ) : ℤ) with hg
  refine ⟨(2 : ℤ) • g, two_smul_mem gen g, funext fun i => ?_⟩
  rw [redModP_apply]
  simp only [Pi.smul_apply, smul_eq_mul, hg]
  push_cast
  rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ (RH.HurwitzShtuka.two_ne_zero_zmod hp2), one_mul]

/-- **The kernel is `pL`** at an odd prime. -/
theorem redModP_eq_zero_iff (hp2 : p ≠ 2) (gen : Matrix (Fin k) (Fin n) (ZMod 2)) {y : Fin n → ℤ}
    (hy : y ∈ constrA gen) : redModP n p y = 0 ↔ ∃ z ∈ constrA gen, y = (p : ℤ) • z := by
  constructor
  · intro h
    have hd : ∀ i, (p : ℤ) ∣ y i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h i)
    choose z hz using hd
    have hyz : y = (p : ℤ) • z := funext fun i => by rw [Pi.smul_apply, hz i, smul_eq_mul]
    refine ⟨z, ?_, hyz⟩
    have hcop : IsCoprime (p : ℤ) 2 :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp2)
    obtain ⟨a, b, hab⟩ := hcop
    have hz' : z = a • y + b • ((2 : ℤ) • z) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz i]
      linear_combination (-(z i)) * hab
    rw [hz']
    exact add_mem (AddSubgroup.zsmul_mem _ hy a) (AddSubgroup.zsmul_mem _ (two_smul_mem gen z) b)
  · rintro ⟨z, -, rfl⟩
    funext i
    rw [redModP_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [ZMod.natCast_self, zero_mul, Pi.zero_apply]

end Reduction

/-! ## 3. The two classes of rank 16 -/

section Rank16

variable {p : ℕ} [Fact p.Prime]

/-- **Kneser's count for Construction A of any binary code of length 16**, at every odd prime: reduction mod `p` maps
`L` onto `𝔽_p¹⁶` with kernel `pL` and carries `x · y` to the dot product, and the sum of sixteen squares over `𝔽_p` has
`(p − 1) · d16Neighbours p` nonzero isotropic vectors. -/
theorem kneserCount16 (hp2 : p ≠ 2) {k : ℕ} (gen : Matrix (Fin k) (Fin 16) (ZMod 2)) :
    (∀ r : Fin 16 → ZMod p, ∃ y ∈ constrA gen, redModP 16 p y = r) ∧
    (∀ y ∈ constrA gen, redModP 16 p y = 0 ↔ ∃ z ∈ constrA gen, y = (p : ℤ) • z) ∧
    (∀ y y' : Fin 16 → ℤ, ((y ⬝ᵥ y' : ℤ) : ZMod p) = redModP 16 p y ⬝ᵥ redModP 16 p y') ∧
    ((((univ : Finset (Fin 16 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card : ℕ) : ℤ) - 1 =
      ((p : ℤ) - 1) * (d16Neighbours p : ℤ) :=
  ⟨redModP_surjective hp2 gen, fun _ hy => redModP_eq_zero_iff hp2 gen hy, redModP_dot, sumSq16_isotropic hp2⟩

/-- **`E8 ⊕ E8`** (Construction A of Hamming ⊕ Hamming, `RH.CodeLadder.rung16`): `d16Neighbours p` isotropic lines mod
every odd prime. -/
theorem kneserCount_e8e8 (hp2 : p ≠ 2) :
    (∀ r : Fin 16 → ZMod p, ∃ y ∈ constrA (hamPow 2), redModP 16 p y = r) ∧
    (∀ y ∈ constrA (hamPow 2), redModP 16 p y = 0 ↔ ∃ z ∈ constrA (hamPow 2), y = (p : ℤ) • z) ∧
    ((((univ : Finset (Fin 16 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card : ℕ) : ℤ) - 1 =
      ((p : ℤ) - 1) * (d16Neighbours p : ℤ) :=
  let h := kneserCount16 hp2 (hamPow 2)
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- **`D16⁺`** (Construction A of `d₁₆⁺`, `RH.CodeLadder.d16_even_unimodular`): `d16Neighbours p` isotropic lines mod
every odd prime. -/
theorem kneserCount_d16p (hp2 : p ≠ 2) :
    (∀ r : Fin 16 → ZMod p, ∃ y ∈ constrA d16Gen, redModP 16 p y = r) ∧
    (∀ y ∈ constrA d16Gen, redModP 16 p y = 0 ↔ ∃ z ∈ constrA d16Gen, y = (p : ℤ) • z) ∧
    ((((univ : Finset (Fin 16 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card : ℕ) : ℤ) - 1 =
      ((p : ℤ) - 1) * (d16Neighbours p : ℤ) :=
  let h := kneserCount16 hp2 d16Gen
  ⟨h.1, h.2.1, h.2.2.2⟩

end Rank16

end RH.D16Rung

#print axioms RH.D16Rung.toHyp16_dot
#print axioms RH.D16Rung.card_sumSq16_eq_hyp
#print axioms RH.D16Rung.photonCount_sixteen
#print axioms RH.D16Rung.sumSq16_isotropic
#print axioms RH.D16Rung.redModP_apply
#print axioms RH.D16Rung.two_smul_mem
#print axioms RH.D16Rung.redModP_dot
#print axioms RH.D16Rung.redModP_surjective
#print axioms RH.D16Rung.redModP_eq_zero_iff
#print axioms RH.D16Rung.kneserCount16
#print axioms RH.D16Rung.kneserCount_e8e8
#print axioms RH.D16Rung.kneserCount_d16p
