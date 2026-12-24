import Vendor.Whole.Dec14.Turyn.Turyn
import Vendor.Nov01.E8Arithmetic

/-!
# Two gluings compared: the tower's fifth root and the Turyn twist

The tree glues three copies of `E8` into a rootless even unimodular lattice of rank 24 by Turyn's map
`(a, b, x) ↦ (a + x, b + x, a + b + x)`, with `a, b` in `A = had(E8)` and `x` in a twisted copy `g(A)`
(`RH.Turyn.leech_from_three_E8`, twist `g = s₅s₃s₁s₀`). The tower `5, 25, 125, …` glues five copies of a level by a
fifth root. This file tests whether the second is the first.

* **As maps they differ** (`fifth_power_not_twist`, `turyn_twist_negates`): the fifth power on the 25th roots of unity
  is five-to-one; the Turyn twist of the code is a bijection of order two, the negation of the exponent in `F₈`.
* **What the Turyn gluing needs of a twist** (`IsTurynTwist`, `glued_even`, `glued_min`): that it is an isometry of `E8`
  and that `A` and its image meet in `2E8`. For any such twist the glued lattice is even and has no vector of norm below 4.
* **The fivefold turn is such a twist** (`KF_eq`, `fiveTurn_isTurynTwist`, `leech_from_fivefold_turn`): with `C` the
  Coxeter element of `E8`, the order-5 part `C⁶` moves `A` to a copy meeting it in `2E8`, and three copies of `E8` glued
  by it form a lattice isometric to `ℤ²⁴` with an even form of determinant `±1` and no roots.
* **The order-3 and order-6 parts are not** (`order_three_not_turynTwist`, `order_six_not_turynTwist`): `C¹⁰` and `C⁵`
  move `A` to a copy that meets it in more than `2E8`.
* `gluings_compared` states these together.

On the proof path: the fifth-root map of the tower is not the Turyn twist, but the fivefold turn that the tower is built
on does the Turyn twist's work on `E8`, and of the commuting parts of the Coxeter element it is the only one that does.
-/

set_option autoImplicit false

namespace RH.InversionPath

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.PrimeLadder RH.Turyn CartanMatrix

/-! ## 1. The two maps -/

/-- **The fifth-power map is not a twist.** On the exponents of the 25th roots of unity it is `x ↦ 5x`, which is not
injective; the Turyn twist `inv8` is a bijection and its own inverse. -/
theorem fifth_power_not_twist :
    ¬ Function.Injective (fun x : ZMod 25 => 5 * x) ∧ Function.Bijective inv8 ∧ ∀ x, inv8 (inv8 x) = x := by
  refine ⟨fun h => ?_, ⟨fun a b hab => ?_, fun y => ⟨inv8 y, inv8_inv8 y⟩⟩, inv8_inv8⟩
  · exact absurd (h (show (5 : ZMod 25) * 0 = 5 * 5 by decide)) (by decide)
  · have := congrArg inv8 hab
    rwa [inv8_inv8, inv8_inv8] at this

/-- **The Turyn twist negates the exponent**: on the powers of the generator of `F₈`, `inv8 (αⁱ) = α⁻ⁱ`. -/
theorem turyn_twist_negates : ∀ i : Fin 7, inv8 (expPt i) = expPt (-i) := by decide

/-! ## 2. What the Turyn gluing needs of a twist -/

/-- The copy of `A` moved by a twist with matrix `K` in the coordinates of `rootB`. -/
def twistLat (K : Matrix (Fin 8) (Fin 8) ℤ) : AddSubgroup (Fin 8 → ℤ) :=
  (LinearMap.range (Matrix.vecMulLinear (K * rootB))).toAddSubgroup

theorem mem_twistLat {K : Matrix (Fin 8) (Fin 8) ℤ} {x : Fin 8 → ℤ} : x ∈ twistLat K ↔ ∃ c, x = phi (c ᵥ* K) := by
  simp only [twistLat, Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.vecMulLinear_apply, phi,
    Matrix.vecMul_vecMul]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

/-- The tree's twisted copy `B` is the copy moved by `KB`. -/
theorem twistLat_KB : twistLat KB = latB := rfl

theorem twistLat_props {K : Matrix (Fin 8) (Fin 8) ℤ} (hK : K * E₈ * Kᵀ = (2 : ℤ) • E₈) {x : Fin 8 → ℤ}
    (hx : x ∈ twistLat K) : 8 ∣ x ⬝ᵥ x ∧ (x ≠ 0 → 8 ≤ x ⬝ᵥ x) := by
  obtain ⟨c, rfl⟩ := mem_twistLat.1 hx
  exact sim_props K hK c

theorem twistLat_le {K : Matrix (Fin 8) (Fin 8) ℤ} {x : Fin 8 → ℤ} (hx : x ∈ twistLat K) : x ∈ cA := by
  obtain ⟨c, rfl⟩ := mem_twistLat.1 hx
  exact phi_mem _

/-- **A Turyn twist**: a similarity of norm 2 of `E8` onto a copy of `A` that meets `A` in `2E8`. -/
def IsTurynTwist (K : Matrix (Fin 8) (Fin 8) ℤ) : Prop :=
  K * E₈ * Kᵀ = (2 : ℤ) • E₈ ∧ ∀ y, y ∈ latA → y ∈ twistLat K → ∃ e ∈ cA, y = (2 : ℤ) • e

/-- A mod-2 certificate gives the intersection: if `M` fixes the rows of `KA` and kills those of `K` modulo 2, a vector
in both copies is twice a vector of `E8`. -/
theorem inf_of_cert {K M RA RK : Matrix (Fin 8) (Fin 8) ℤ} (hA : KA * M = KA + (2 : ℤ) • RA)
    (hKc : K * M = (2 : ℤ) • RK) {y : Fin 8 → ℤ} (hyA : y ∈ latA) (hyK : y ∈ twistLat K) :
    ∃ e ∈ cA, y = (2 : ℤ) • e := by
  obtain ⟨c, rfl⟩ := mem_latA.1 hyA
  obtain ⟨d, hd⟩ := mem_twistLat.1 hyK
  have h := phi_injective hd
  have h1 : c ᵥ* KA ᵥ* M = c ᵥ* KA + (2 : ℤ) • (c ᵥ* RA) := by
    rw [Matrix.vecMul_vecMul, hA, Matrix.vecMul_add, Matrix.vecMul_smul]
  have h2 : d ᵥ* K ᵥ* M = (2 : ℤ) • (d ᵥ* RK) := by
    rw [Matrix.vecMul_vecMul, hKc, Matrix.vecMul_smul]
  rw [h, h2] at h1
  refine ⟨phi (d ᵥ* RK - c ᵥ* RA), phi_mem _, ?_⟩
  have key : c ᵥ* KA = (2 : ℤ) • (d ᵥ* RK - c ᵥ* RA) := by
    rw [smul_sub, h1, h]
    abel
  rw [key, phi, phi, Matrix.smul_vecMul]

/-- The tree's twist `s₅s₃s₁s₀` is a Turyn twist. -/
theorem tree_twist_isTurynTwist : IsTurynTwist KB :=
  ⟨KB_sim, fun _ hA hB => latA_inf_latB hA hB⟩

/-- A witness that a twist is not a Turyn twist: a vector of both copies with an odd coordinate. -/
theorem not_turynTwist_of_witness {K : Matrix (Fin 8) (Fin 8) ℤ} (c d : Fin 8 → ℤ) (h : c ᵥ* KA = d ᵥ* K)
    (i : Fin 8) (hodd : ¬ (2 : ℤ) ∣ (c ᵥ* KA) i) : ¬ IsTurynTwist K := by
  rintro ⟨-, hinf⟩
  have hyA : phi (c ᵥ* KA) ∈ latA := mem_latA.2 ⟨c, rfl⟩
  have hyK : phi (c ᵥ* KA) ∈ twistLat K := mem_twistLat.2 ⟨d, by rw [h]⟩
  obtain ⟨e, he, hy⟩ := hinf _ hyA hyK
  obtain ⟨e', rfl⟩ := phi_surjective he
  have h2 : c ᵥ* KA = (2 : ℤ) • e' := phi_injective (by rw [hy, phi, phi, Matrix.smul_vecMul])
  apply hodd
  rw [h2]
  exact ⟨e' i, by simp⟩

/-- **The lattice glued by a twist** `K`: `{(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ K(A)}`. -/
def glued (K : Matrix (Fin 8) (Fin 8) ℤ) : AddSubgroup (Fin 24 → ℤ) where
  carrier := {u | ∃ a ∈ latA, ∃ b ∈ latA, ∃ x ∈ twistLat K, u = glue3 (a + x) (b + x) (a + b + x)}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by simp [glue3_zero]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, x, hx, rfl⟩ ⟨a', ha', b', hb', x', hx', rfl⟩
    refine ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', x + x', add_mem hx hx', ?_⟩
    rw [← glue3_add]
    congr 1 <;> abel
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, x, hx, rfl⟩
    refine ⟨-a, neg_mem ha, -b, neg_mem hb, -x, neg_mem hx, ?_⟩
    rw [← glue3_neg]
    congr 1 <;> abel

/-- The lattice glued by a similarity of norm 2 is even: `8 ∣ u · u`. -/
theorem glued_even {K : Matrix (Fin 8) (Fin 8) ℤ} (hK : K * E₈ * Kᵀ = (2 : ℤ) • E₈) {u : Fin 24 → ℤ}
    (hu : u ∈ glued K) : 8 ∣ u ⬝ᵥ u := by
  obtain ⟨a, ha, b, hb, x, hx, rfl⟩ := hu
  rw [dot_glue3, dot_add_self, dot_add_self, dot_add_self]
  have hab : a + b ∈ latA := add_mem ha hb
  have h1 := (latA_props ha).1
  have h2 := (latA_props hb).1
  have h3 := (latA_props hab).1
  have h4 := (twistLat_props hK hx).1
  have h5 : 2 ∣ (a + b) ⬝ᵥ x := even_dot (latA_le hab) (twistLat_le hx)
  have e : (a + b) ⬝ᵥ x = a ⬝ᵥ x + b ⬝ᵥ x := add_dotProduct a b x
  omega

/-- **The lattice glued by a Turyn twist has no roots**: every nonzero vector has `u · u ≥ 16`, norm at least 4 in the
form `¼ u · u`. It is the tree's argument for its own twist, with the twist a parameter. -/
theorem glued_min {K : Matrix (Fin 8) (Fin 8) ℤ} (hT : IsTurynTwist K) {u : Fin 24 → ℤ} (hu : u ∈ glued K)
    (h0 : u ≠ 0) : 16 ≤ u ⬝ᵥ u := by
  have hev := glued_even hT.1 hu
  obtain ⟨a, ha, b, hb, x, hx, rfl⟩ := hu
  rw [dot_glue3] at hev ⊢
  have hab : a + b ∈ latA := add_mem ha hb
  by_cases hx2 : ∃ f ∈ cA, x = (2 : ℤ) • f
  · obtain ⟨f, hf, rfl⟩ := hx2
    have h2f := two_mem_latA hf
    refine blocks_min (add_mem ha h2f) (add_mem hb h2f) (add_mem hab h2f)
      (g := a + b + (3 : ℤ) • f) (add_mem (add_mem (latA_le ha) (latA_le hb)) (zsmul_mem hf 3)) ?_ ?_
    · simp only [smul_add, smul_smul]
      module
    · rintro ⟨h1, h2, h3⟩
      exact h0 (by rw [h1, h2, h3, glue3_zero])
  · have block : ∀ c ∈ latA, c + x ∈ cA ∧ c + x ≠ 0 := by
      intro c hc
      refine ⟨add_mem (latA_le hc) (twistLat_le hx), fun hcx => hx2 ?_⟩
      have hxA : x ∈ latA := by
        have : x = -c := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hcx
        rw [this]
        exact neg_mem hc
      exact hT.2 x hxA hx
    have h1 := e8_min (block a ha).1 (block a ha).2
    have h2 := e8_min (block b hb).1 (block b hb).2
    have h3 := e8_min (block (a + b) hab).1 (block (a + b) hab).2
    omega

/-! ## 3. The fivefold turn as the twist -/

/-- The doubling followed by the fivefold turn, in the coordinates of `rootB`: `KA (C⁶)ᵀ` (`KF_eq`). -/
def KF : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, 1, 2, 2, 2, 1;
     -1, 0, -1, -1, -1, 0, -1, 0;
     1, 2, 3, 5, 3, 2, 1, 0;
     -1, -2, -2, -4, -3, -3, -1, 0;
     1, 0, 1, 1, 1, 2, 1, 0;
     1, 2, 2, 3, 3, 1, 0, 0;
     -1, -2, -3, -3, -3, -2, -1, 0;
     1, 2, 2, 2, 1, 1, 1, 0]

/-- Certificate for `A ∩ C⁶(A) = 2E8`: mod 2, `certMF` fixes the rows of `KA` and kills those of `KF`. -/
def certMF : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 1;
     0, 1, 1, 1, 0, 0, 0, 1;
     0, 1, 0, 1, 0, 0, 1, 1;
     0, 1, 0, 1, 1, 0, 0, 1;
     0, 0, 1, 0, 0, 0, 1, 0;
     0, 1, 0, 1, 0, 0, 1, 1;
     0, 1, 0, 0, 0, 0, 1, 0]

/-- `KA certMF = KA + 2 certRAF`. -/
def certRAF : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 8, 3, 7, 1, -2, 6, 10;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 1;
     0, -2, 0, -2, 0, 0, -1, -3;
     0, 2, 0, 2, 0, 0, 1, 3;
     0, -3, -1, -3, 0, 1, -2, -4;
     0, 3, 1, 3, 0, -1, 2, 4;
     1, -9, -3, -8, -1, 2, -6, -10]

/-- `KF certMF = 2 certRF`. -/
def certRF : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 3, 1, 3, 1, 0, 3, 3;
     0, -2, -1, -2, -1, 0, -1, -2;
     0, 6, 3, 7, 2, 0, 4, 7;
     0, -5, -3, -6, -2, 0, -4, -6;
     0, 2, 2, 2, 1, 0, 2, 2;
     0, 4, 2, 5, 2, 0, 2, 5;
     0, -5, -3, -6, -2, 0, -3, -6;
     0, 3, 2, 4, 1, 0, 2, 4]

/-- The Gram form of the basis of the lattice glued by the fivefold turn: a quarter of its dot products. -/
def gluedG : Matrix (Fin 24) (Fin 24) ℤ :=
  !![4, 0, -2, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, -1, 1, 3, -3, 1, 0, 1, -1;
     0, 4, 0, -2, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, -2, -1, 1, 1, 1, -1, -1, -1;
     -2, 0, 4, -2, 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -3, 3;
     0, -2, -2, 4, -2, 0, 0, 0, 0, -1, -1, 2, -1, 0, 0, 0, 2, 0, -2, -1, 2, -1, 2, -1;
     0, 0, 0, -2, 4, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, -1, 1, 1, -3, 3, -1, -1;
     0, 0, 0, 0, -2, 4, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, -2, 0, 0, 1, 0, -2, 2, 1;
     0, 0, 0, 0, 0, -2, 4, -2, 0, 0, 0, 0, 0, -1, 2, -1, 2, -1, 1, -1, 1, -1, -1, 1;
     0, 0, 0, 0, 0, 0, -2, 4, 0, 0, 0, 0, 0, 0, -1, 2, -2, 2, 0, -1, 0, 1, 0, -1;
     2, 0, -1, 0, 0, 0, 0, 0, 4, 0, -2, 0, 0, 0, 0, 0, -1, 1, 3, -3, 1, 0, 1, -1;
     0, 2, 0, -1, 0, 0, 0, 0, 0, 4, 0, -2, 0, 0, 0, 0, -2, -1, 1, 1, 1, -1, -1, -1;
     -1, 0, 2, -1, 0, 0, 0, 0, -2, 0, 4, -2, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -3, 3;
     0, -1, -1, 2, -1, 0, 0, 0, 0, -2, -2, 4, -2, 0, 0, 0, 2, 0, -2, -1, 2, -1, 2, -1;
     0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, -2, 4, -2, 0, 0, 0, -1, 1, 1, -3, 3, -1, -1;
     0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, -2, 4, -2, 0, -2, 0, 0, 1, 0, -2, 2, 1;
     0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, 0, 0, -2, 4, -2, 2, -1, 1, -1, 1, -1, -1, 1;
     0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, -2, 4, -2, 2, 0, -1, 0, 1, 0, -1;
     -1, -2, 0, 2, 0, -2, 2, -2, -1, -2, 0, 2, 0, -2, 2, -2, 6, 0, -3, 0, 0, 0, 0, 0;
     1, -1, 1, 0, -1, 0, -1, 2, 1, -1, 1, 0, -1, 0, -1, 2, 0, 6, 0, -3, 0, 0, 0, 0;
     3, 1, -1, -2, 1, 0, 1, 0, 3, 1, -1, -2, 1, 0, 1, 0, -3, 0, 6, -3, 0, 0, 0, 0;
     -3, 1, 1, -1, 1, 1, -1, -1, -3, 1, 1, -1, 1, 1, -1, -1, 0, -3, -3, 6, -3, 0, 0, 0;
     1, 1, -1, 2, -3, 0, 1, 0, 1, 1, -1, 2, -3, 0, 1, 0, 0, 0, 0, -3, 6, -3, 0, 0;
     0, -1, 1, -1, 3, -2, -1, 1, 0, -1, 1, -1, 3, -2, -1, 1, 0, 0, 0, 0, -3, 6, -3, 0;
     1, -1, -3, 2, -1, 2, -1, 0, 1, -1, -3, 2, -1, 2, -1, 0, 0, 0, 0, 0, 0, -3, 6, -3;
     -1, -1, 3, -1, -1, 1, 1, -1, -1, -1, 3, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, -3, 6]

/-- The inverse of `gluedG`. -/
def gluedGinv : Matrix (Fin 24) (Fin 24) ℤ :=
  !![8, 10, 14, 20, 16, 12, 8, 4, 4, 5, 7, 10, 8, 6, 4, 2, 0, 0, -2, -2, -4, -4, -2, -2;
     10, 16, 20, 30, 24, 18, 12, 6, 5, 8, 10, 15, 12, 9, 6, 3, 2, 3, 1, 1, -2, -2, 0, -1;
     14, 20, 28, 40, 32, 24, 16, 8, 7, 10, 14, 20, 16, 12, 8, 4, 2, 3, 1, 1, -3, -4, -1, -3;
     20, 30, 40, 60, 48, 36, 24, 12, 10, 15, 20, 30, 24, 18, 12, 6, 4, 7, 4, 5, -2, -4, -1, -3;
     16, 24, 32, 48, 40, 30, 20, 10, 8, 12, 16, 24, 20, 15, 10, 5, 4, 7, 4, 6, 1, -2, 0, -2;
     12, 18, 24, 36, 30, 24, 16, 8, 6, 9, 12, 18, 15, 12, 8, 4, 4, 6, 4, 6, 2, 0, 0, -2;
     8, 12, 16, 24, 20, 16, 12, 6, 4, 6, 8, 12, 10, 8, 6, 3, 4, 7, 6, 10, 6, 4, 3, 0;
     4, 6, 8, 12, 10, 8, 6, 4, 2, 3, 4, 6, 5, 4, 3, 2, 4, 5, 6, 9, 6, 4, 3, 1;
     4, 5, 7, 10, 8, 6, 4, 2, 8, 10, 14, 20, 16, 12, 8, 4, 0, 0, -2, -2, -4, -4, -2, -2;
     5, 8, 10, 15, 12, 9, 6, 3, 10, 16, 20, 30, 24, 18, 12, 6, 2, 3, 1, 1, -2, -2, 0, -1;
     7, 10, 14, 20, 16, 12, 8, 4, 14, 20, 28, 40, 32, 24, 16, 8, 2, 3, 1, 1, -3, -4, -1, -3;
     10, 15, 20, 30, 24, 18, 12, 6, 20, 30, 40, 60, 48, 36, 24, 12, 4, 7, 4, 5, -2, -4, -1, -3;
     8, 12, 16, 24, 20, 15, 10, 5, 16, 24, 32, 48, 40, 30, 20, 10, 4, 7, 4, 6, 1, -2, 0, -2;
     6, 9, 12, 18, 15, 12, 8, 4, 12, 18, 24, 36, 30, 24, 16, 8, 4, 6, 4, 6, 2, 0, 0, -2;
     4, 6, 8, 12, 10, 8, 6, 3, 8, 12, 16, 24, 20, 16, 12, 6, 4, 7, 6, 10, 6, 4, 3, 0;
     2, 3, 4, 6, 5, 4, 3, 2, 4, 6, 8, 12, 10, 8, 6, 4, 4, 5, 6, 9, 6, 4, 3, 1;
     0, 2, 2, 4, 4, 4, 4, 4, 0, 2, 2, 4, 4, 4, 4, 4, 12, 15, 21, 30, 24, 18, 12, 6;
     0, 3, 3, 7, 7, 6, 7, 5, 0, 3, 3, 7, 7, 6, 7, 5, 15, 24, 30, 45, 36, 27, 18, 9;
     -2, 1, 1, 4, 4, 4, 6, 6, -2, 1, 1, 4, 4, 4, 6, 6, 21, 30, 42, 60, 48, 36, 24, 12;
     -2, 1, 1, 5, 6, 6, 10, 9, -2, 1, 1, 5, 6, 6, 10, 9, 30, 45, 60, 90, 72, 54, 36, 18;
     -4, -2, -3, -2, 1, 2, 6, 6, -4, -2, -3, -2, 1, 2, 6, 6, 24, 36, 48, 72, 60, 45, 30, 15;
     -4, -2, -4, -4, -2, 0, 4, 4, -4, -2, -4, -4, -2, 0, 4, 4, 18, 27, 36, 54, 45, 36, 24, 12;
     -2, 0, -1, -1, 0, 0, 3, 3, -2, 0, -1, -1, 0, 0, 3, 3, 12, 18, 24, 36, 30, 24, 18, 9;
     -2, -1, -3, -3, -2, -2, 0, 1, -2, -1, -3, -3, -2, -2, 0, 1, 6, 9, 12, 18, 15, 12, 9, 6]

/-- The upper half of `gluedG`: `gluedG = gluedU + gluedUᵀ`. -/
def gluedU : Matrix (Fin 24) (Fin 24) ℤ :=
  !![2, 0, -2, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, -1, 1, 3, -3, 1, 0, 1, -1;
     0, 2, 0, -2, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, -2, -1, 1, 1, 1, -1, -1, -1;
     0, 0, 2, -2, 0, 0, 0, 0, -1, 0, 2, -1, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -3, 3;
     0, 0, 0, 2, -2, 0, 0, 0, 0, -1, -1, 2, -1, 0, 0, 0, 2, 0, -2, -1, 2, -1, 2, -1;
     0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, 0, 0, -1, 1, 1, -3, 3, -1, -1;
     0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, -1, 2, -1, 0, -2, 0, 0, 1, 0, -2, 2, 1;
     0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, -1, 2, -1, 2, -1, 1, -1, 1, -1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 2, -2, 2, 0, -1, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, 0, -1, 1, 3, -3, 1, 0, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, 0, 0, -2, -1, 1, 1, 1, -1, -1, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -3, 3;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, 2, 0, -2, -1, 2, -1, 2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 0, -1, 1, 1, -3, 3, -1, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, -2, 0, 0, 1, 0, -2, 2, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, -1, 1, -1, 1, -1, -1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, 0, -1, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, -3, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, -3, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]

/-- The twist is the order-5 part of the Coxeter element of `E8`, acting on rows: `KF = KA (C⁶)ᵀ`. -/
theorem KF_eq : KF = KA * (RH.Connect.E8Arithmetic.coxE8 ^ 6)ᵀ := by decide +kernel

theorem KF_sim : KF * E₈ * KFᵀ = (2 : ℤ) • E₈ := by decide +kernel
theorem certF_A : KA * certMF = KA + (2 : ℤ) • certRAF := by decide +kernel
theorem certF_F : KF * certMF = (2 : ℤ) • certRF := by decide +kernel

/-- **The fivefold turn is a Turyn twist**: `C⁶` is an isometry of `E8` and `A ∩ C⁶(A) = 2E8`. -/
theorem fiveTurn_isTurynTwist : IsTurynTwist KF :=
  ⟨KF_sim, fun _ hA hK => inf_of_cert certF_A certF_F hA hK⟩

/-- **The order-3 part of the Coxeter element is not a Turyn twist**: `A` and `C¹⁰(A)` share a vector outside `2E8`. -/
theorem order_three_not_turynTwist : ¬ IsTurynTwist (KA * (RH.Connect.E8Arithmetic.coxE8 ^ 10)ᵀ) :=
  not_turynTwist_of_witness ![-1, 0, -1, -1, -1, -1, 0, 0] ![1, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) 1 (by decide +kernel)

/-- **The order-6 part of the Coxeter element is not a Turyn twist**: `A` and `C⁵(A)` share a vector outside `2E8`. -/
theorem order_six_not_turynTwist : ¬ IsTurynTwist (KA * (RH.Connect.E8Arithmetic.coxE8 ^ 5)ᵀ) :=
  not_turynTwist_of_witness ![0, 0, -1, -1, -1, -1, 0, 0] ![1, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) 2 (by decide +kernel)

/-! ### The basis of the lattice glued by the fivefold turn -/

/-- The rows `(Fᵢ, Fᵢ, Fᵢ)`, `Fᵢ` the fivefold turn of `had(rootB i)`. -/
def rowsSF : Matrix (Fin 8) (Fin 24) ℤ := Matrix.of fun i => turynZL (0, 0, (KF * rootB) i)

/-- The basis `(Aᵢ, 0, Aᵢ)`, `(0, Aᵢ, Aᵢ)`, `(Fᵢ, Fᵢ, Fᵢ)` of the lattice glued by the fivefold turn. -/
def gluedBasis : Matrix (Fin 24) (Fin 24) ℤ := glue3 rowsP rowsQ rowsSF

theorem turynZL_decompF (p q s : Fin 8 → ℤ) :
    turynZL (phi (p ᵥ* KA), phi (q ᵥ* KA), phi (s ᵥ* KF)) = p ᵥ* rowsP + q ᵥ* rowsQ + s ᵥ* rowsSF := by
  have hsplit : turynZL (phi (p ᵥ* KA), phi (q ᵥ* KA), phi (s ᵥ* KF)) =
      turynZL (phi (p ᵥ* KA), 0, 0) + turynZL (0, phi (q ᵥ* KA), 0) + turynZL (0, 0, phi (s ᵥ* KF)) := by
    rw [← map_add, ← map_add]
    simp
  rw [hsplit]
  simp only [phi, Matrix.vecMul_vecMul]
  congr 1
  · congr 1
    · exact map_vecMul (turynZL.comp (LinearMap.inl ℤ _ _)) p (KA * rootB)
    · exact map_vecMul (turynZL.comp ((LinearMap.inr ℤ _ _).comp (LinearMap.inl ℤ _ _))) q (KA * rootB)
  · exact map_vecMul (turynZL.comp ((LinearMap.inr ℤ _ _).comp (LinearMap.inr ℤ _ _))) s (KF * rootB)

theorem vecMul_gluedBasis (t : Fin (3 * 8) → ℤ) :
    t ᵥ* gluedBasis = blk 0 t ᵥ* rowsP + blk 1 t ᵥ* rowsQ + blk 2 t ᵥ* rowsSF := by
  rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum]
  rw [← (blockEquiv 8 3).sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_three]
  have h : ∀ (i : Fin 8) (j : Fin 3), gluedBasis (blockEquiv 8 3 (i, j)) = ![rowsP, rowsQ, rowsSF] j i :=
    fun i j => glue3_apply rowsP rowsQ rowsSF i j
  simp only [h]
  rfl

/-- The lattice glued by the fivefold turn is the span of `gluedBasis`. -/
theorem mem_glued_iff (u : Fin 24 → ℤ) : u ∈ glued KF ↔ ∃ t : Fin 24 → ℤ, u = t ᵥ* gluedBasis := by
  constructor
  · rintro ⟨a, ha, b, hb, x, hx, rfl⟩
    obtain ⟨p, rfl⟩ := mem_latA.1 ha
    obtain ⟨q, rfl⟩ := mem_latA.1 hb
    obtain ⟨s, rfl⟩ := mem_twistLat.1 hx
    refine ⟨glue3 p q s, ?_⟩
    rw [vecMul_gluedBasis, blk_glue3, blk_glue3, blk_glue3, ← turynZL_decompF]
    rfl
  · rintro ⟨t, rfl⟩
    rw [vecMul_gluedBasis, ← turynZL_decompF]
    exact ⟨_, mem_latA.2 ⟨_, rfl⟩, _, mem_latA.2 ⟨_, rfl⟩, _, mem_twistLat.2 ⟨_, rfl⟩, rfl⟩

theorem glued_gram : gluedBasis * gluedBasisᵀ = (4 : ℤ) • gluedG := by decide +kernel
theorem glued_inv : gluedGinv * gluedG = 1 := by decide +kernel
theorem glued_U : gluedG = gluedU + gluedUᵀ := by decide +kernel

/-- **Three copies of `E8` glued by the fivefold turn.** The twist is `C⁶`, the order-5 part of the Coxeter element;
it is a Turyn twist; the glued lattice `{(a + x, b + x, a + b + x) : a, b ∈ A, x ∈ C⁶(A)}` with `¼ u · u'` is isometric
to `ℤ²⁴` with an even form of determinant `±1`; and it has no vector of norm below 4. These are the properties the tree
proves of the lattice glued by its own twist, which by Conway's theorem (cited there) make it the Leech lattice. -/
theorem leech_from_fivefold_turn :
    KF = KA * (RH.Connect.E8Arithmetic.coxE8 ^ 6)ᵀ ∧ IsTurynTwist KF ∧
    (∃ e : (Fin 24 → ℤ) ≃+ glued KF,
      ∀ c c', (e c : Fin 24 → ℤ) ⬝ᵥ (e c' : Fin 24 → ℤ) = 4 * (c ⬝ᵥ (gluedG *ᵥ c'))) ∧
    (∀ c : Fin 24 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (gluedG *ᵥ c)) ∧ IsUnit gluedG.det ∧
    (∀ u ∈ glued KF, u ≠ 0 → 16 ≤ u ⬝ᵥ u) :=
  ⟨KF_eq, fiveTurn_isTurynTwist,
    iso_of_span (glued KF) gluedBasis gluedG gluedGinv 4 (by norm_num) mem_glued_iff glued_gram glued_inv,
    gram_even gluedG gluedU glued_U, det_isUnit gluedG gluedGinv glued_inv,
    fun _ hu h0 => glued_min fiveTurn_isTurynTwist hu h0⟩

/-! ## 4. Together -/

/-- **The gluings compared.** The fifth-power map is not injective and the Turyn twist is a bijection of order two that
negates the exponent, so they are different maps; the tree's twist and the fivefold turn `C⁶` are both Turyn twists, and
three copies of `E8` glued by the fivefold turn form an even unimodular lattice of rank 24 without roots; the order-3
and order-6 parts of the Coxeter element are not Turyn twists. -/
theorem gluings_compared :
    type_of% (fifth_power_not_twist) ∧ type_of% (turyn_twist_negates) ∧ IsTurynTwist KB ∧
    type_of% (leech_from_fivefold_turn) ∧ type_of% (order_three_not_turynTwist) ∧
    type_of% (order_six_not_turynTwist) :=
  ⟨fifth_power_not_twist, turyn_twist_negates, tree_twist_isTurynTwist, leech_from_fivefold_turn,
    order_three_not_turynTwist, order_six_not_turynTwist⟩

end RH.InversionPath
