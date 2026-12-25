import Mathlib
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessRungs

/-!
# Every glued rung is one lattice with its code lattice, after the plane is added

Tom, 2026-12-24: "then connect this to ther rest of lean please secach deeply in all parts of the tree e.g. vendor".

`RH.RootlessRungs.glueL A` is the tree's glued lattice `2Λ₀ ∪ (𝟙 + 2Λ₀)` of a self-dual doubly-even `A ⊆ ℤⁿ`
(`Λ₀ = {y ∈ A : 4 ∣ Σ y}`, form `⅛ x · y`), and `glueL_neighbour` says it shares `2Λ₀` with `2A`. Here that is put in
Kneser's form, for every `n`, and the plane is added.

* `glueQ`: the glued lattice in `ℚⁿ` for `½ x · y`, the halves of `glueL A`.
* **`glueQ_eq_neighbour`** (every `n`, every `A`): `glueQ A` is Kneser's neighbour at `p = 2` of `A` along the all-ones
  vector `𝟙`; Kneser's `M` is `Λ₀` (`sumFour_mem_kneserM`).
* **`glue_plane`** (every `n` with `16 ∣ n`, every self-dual doubly-even `A`): the map of that step, `nbrIso` with boost 2
  and dual `2e_i`, is an isometry of `ℚⁿ ⊕ U` that carries `glueQ A ⊕ U` onto `A ⊕ U`, and its inverse carries it back.
  The condition `16 ∣ n` is `½ 𝟙 · 𝟙 = n/2 ∈ 8ℤ`, the condition of `RH.RootlessRungs.glueL_even`.
* **`rootless32_rm_plane`**, **`rootless32_qr_plane`**: at rank 32, the rootless lattices `L32rm`, `L32qr` of
  `RH.RootlessRungs.rootless32_rm`, `rootless32_qr` and Construction A of `RM(2, 5)`, `QR(31)` (64 roots each) are one
  lattice at rank 34.

Why it is here: with `RH.D16Rung.e8_plane` (rank 10), `e8e8_d16_rank18` (18) and `RH.PlaneJoins.leech_rank26` (26) the
statement "the rootless rung and its rootful code lattice are one lattice once `U` is added" now stands at rank 34 too,
from one theorem for every `n` divisible by 16. At `n ≡ 8 (mod 16)` the glue is `𝟙 − 4e₀` in place of `𝟙` (rank 24:
`RH.PlaneJoins.leechQ_eq_neighbour`).

Not here: the case `n ≡ 8 (mod 16)` for general `A`; rank 48 (`QR(47)`, `RH.DeltaStep`), where `glue_plane` applies once
its Construction A is given as a `SelfDualEven`.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.RootlessRungs

section Glue

variable {n : ℕ} {A : AddSubgroup (Fin n → ℤ)}

/-- The glued lattice for `½ x · y`: the halves of the vectors of `glueL A`. -/
def glueQ (A : AddSubgroup (Fin n → ℤ)) (h1 : onesV n ∈ sumFour A) : AddSubgroup (Fin n → ℚ) :=
  ((glueL A h1).map (RH.D16Rung.toQ n)).map (DistribSMul.toAddMonoidHom (Fin n → ℚ) ((2 : ℚ)⁻¹))

theorem mem_glueQ {h1 : onesV n ∈ sumFour A} {q : Fin n → ℚ} :
    q ∈ glueQ A h1 ↔ ∃ z ∈ glueL A h1, (2 : ℚ)⁻¹ • RH.D16Rung.toQ n z = q := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

theorem half_dblV (y : Fin n → ℤ) : (2 : ℚ)⁻¹ • RH.D16Rung.toQ n (dblV y) = RH.D16Rung.toQ n y := by
  funext i
  simp only [Pi.smul_apply, toQ_apply, dblV, smul_eq_mul]
  push_cast
  ring

theorem half_glV (y : Fin n → ℤ) :
    (2 : ℚ)⁻¹ • RH.D16Rung.toQ n (glV y) =
      RH.D16Rung.toQ n y + ((2 : ℕ) : ℚ)⁻¹ • RH.D16Rung.toQ n (onesV n) := by
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, toQ_apply, glV, onesV, smul_eq_mul]
  push_cast
  ring

/-- A self-dual doubly-even `A` is integral for `½ x · y`. -/
theorem integral_of_selfDualEven (hA : SelfDualEven A) : IsIntegral (halfDot n) (A.map (RH.D16Rung.toQ n)) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
  obtain ⟨c, hc⟩ := hA.dot y hy y' hy'
  refine ⟨c, ?_⟩
  rw [halfDot_toQ, hc]
  push_cast
  ring

/-- And even. -/
theorem even_of_selfDualEven (hA : SelfDualEven A) : IsEven (halfDot n) (A.map (RH.D16Rung.toQ n)) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, hc⟩ := hA.even y hy
  refine ⟨c, ?_⟩
  rw [halfDot_toQ, hc]
  push_cast
  ring

/-- `Λ₀` is Kneser's `M` at 2 along the all-ones vector. -/
theorem sumFour_mem_kneserM {y : Fin n → ℤ} (hy : y ∈ sumFour A) :
    RH.D16Rung.toQ n y ∈
      kneserM (halfDot n) (A.map (RH.D16Rung.toQ n)) 2 (RH.D16Rung.toQ n (onesV n)) := by
  obtain ⟨hyA, z, hz⟩ := hy
  refine ⟨⟨y, hyA, rfl⟩, z, ?_⟩
  rw [halfDot_toQ, dotProduct_comm, onesV_dot, hz]
  push_cast
  ring

/-- **The glued lattice is the Kneser neighbour of `A` at 2 along `𝟙`**, for every `n` and every `A`. -/
theorem glueQ_eq_neighbour (h1 : onesV n ∈ sumFour A) :
    glueQ A h1 = kneserL' (halfDot n) (A.map (RH.D16Rung.toQ n)) 2 (RH.D16Rung.toQ n (onesV n)) := by
  apply le_antisymm
  · intro q hq
    show q ∈ kneserM (halfDot n) (A.map (RH.D16Rung.toQ n)) 2 (RH.D16Rung.toQ n (onesV n)) ⊔
      AddSubgroup.zmultiples (((2 : ℕ) : ℚ)⁻¹ • RH.D16Rung.toQ n (onesV n))
    obtain ⟨z, ⟨y, hy, rfl | rfl⟩, rfl⟩ := mem_glueQ.1 hq
    · rw [half_dblV]
      exact AddSubgroup.mem_sup_left (sumFour_mem_kneserM hy)
    · rw [half_glV]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (sumFour_mem_kneserM hy))
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
  · show kneserM (halfDot n) (A.map (RH.D16Rung.toQ n)) 2 (RH.D16Rung.toQ n (onesV n)) ⊔
      AddSubgroup.zmultiples (((2 : ℕ) : ℚ)⁻¹ • RH.D16Rung.toQ n (onesV n)) ≤ glueQ A h1
    refine sup_le ?_ ?_
    · rintro _ ⟨⟨y, hyA, rfl⟩, z, hz⟩
      rw [halfDot_toQ, dotProduct_comm, onesV_dot] at hz
      have h4 : (4 : ℤ) ∣ ∑ i, y i := by
        have h : ((∑ i, y i : ℤ) : ℚ) = ((4 * z : ℤ) : ℚ) := by
          push_cast at hz ⊢
          linarith
        exact ⟨z, by exact_mod_cast h⟩
      exact mem_glueQ.2 ⟨dblV y, ⟨y, ⟨hyA, h4⟩, Or.inl rfl⟩, half_dblV y⟩
    · rw [AddSubgroup.zmultiples_le]
      refine mem_glueQ.2 ⟨glV 0, ⟨0, (sumFour A).zero_mem, Or.inr rfl⟩, ?_⟩
      rw [half_glV, map_zero, zero_add]

theorem single_two_dot_ones (i0 : Fin n) : (Pi.single i0 2 : Fin n → ℤ) ⬝ᵥ onesV n = 2 := by
  rw [single_dotProduct]
  simp [onesV]

theorem ones_dot_ones : onesV n ⬝ᵥ onesV n = (n : ℤ) := by
  rw [onesV_dot]
  simp [onesV]

/-- **Every glued rung with `16 ∣ n` is one lattice with `A` after the plane is added.** For a self-dual doubly-even
`A ⊆ ℤⁿ`: the map of the step at 2 along `𝟙`, with dual `2e_i`, carries `glueQ A ⊕ U` onto `A ⊕ U`, its inverse carries
it back, and both keep the form. -/
theorem glue_plane (hA : SelfDualEven A) (h1 : onesV n ∈ sumFour A) (hn : (16 : ℤ) ∣ n) (i0 : Fin n) :
    (plusU (glueQ A h1)).map
        (nbrIso (halfDot n) 2 (RH.D16Rung.toQ n (onesV n)) (RH.D16Rung.toQ n (Pi.single i0 2))).toAddMonoidHom =
        plusU (A.map (RH.D16Rung.toQ n)) ∧
      (plusU (A.map (RH.D16Rung.toQ n))).map
        (nbrIsoInv (halfDot n) 2 (RH.D16Rung.toQ n (onesV n)) (RH.D16Rung.toQ n (Pi.single i0 2))).toAddMonoidHom =
        plusU (glueQ A h1) ∧
      (∀ X Y, formU (halfDot n)
        (nbrIso (halfDot n) 2 (RH.D16Rung.toQ n (onesV n)) (RH.D16Rung.toQ n (Pi.single i0 2)) X)
        (nbrIso (halfDot n) 2 (RH.D16Rung.toQ n (onesV n)) (RH.D16Rung.toQ n (Pi.single i0 2)) Y) =
          formU (halfDot n) X Y) ∧
      (∀ X Y, formU (halfDot n)
        (nbrIsoInv (halfDot n) 2 (RH.D16Rung.toQ n (onesV n)) (RH.D16Rung.toQ n (Pi.single i0 2)) X)
        (nbrIsoInv (halfDot n) 2 (RH.D16Rung.toQ n (onesV n)) (RH.D16Rung.toQ n (Pi.single i0 2)) Y) =
          formU (halfDot n) X Y) := by
  obtain ⟨z, hz⟩ := hn
  have hyv : halfDot n (RH.D16Rung.toQ n (Pi.single i0 2)) (RH.D16Rung.toQ n (onesV n)) =
      1 + ((2 : ℕ) : ℚ) * ((0 : ℤ) : ℚ) := by
    rw [halfDot_toQ, single_two_dot_ones]
    norm_num
  have hvv : halfDot n (RH.D16Rung.toQ n (onesV n)) (RH.D16Rung.toQ n (onesV n)) =
      2 * ((2 : ℕ) : ℚ) ^ 2 * ((z : ℤ) : ℚ) := by
    rw [halfDot_toQ, ones_dot_ones, hz]
    push_cast
    ring
  have hy : RH.D16Rung.toQ n (Pi.single i0 2) ∈ A.map (RH.D16Rung.toQ n) :=
    AddSubgroup.mem_map_of_mem _ (by convert two_single_mem' hA i0)
  have hv : RH.D16Rung.toQ n (onesV n) ∈ A.map (RH.D16Rung.toQ n) := ⟨onesV n, h1.1, rfl⟩
  have m1 := map_nbrIso (halfDot_symm n) (integral_of_selfDualEven hA) (even_of_selfDualEven hA) two_ne_zero hv hy
    hyv hvv
  have m2 := map_nbrIsoInv (halfDot_symm n) (integral_of_selfDualEven hA) (even_of_selfDualEven hA) two_ne_zero hv hy
    hyv hvv
  rw [← glueQ_eq_neighbour h1, Nat.cast_ofNat] at m1 m2
  exact ⟨m1, m2, formU_nbrIso _ (halfDot_symm n) two_ne_zero _ _, formU_nbrIsoInv _ (halfDot_symm n) two_ne_zero _ _⟩

end Glue

/-! ## Rank 32 -/

/-- **Rank 34, `RM(2, 5)`**: the rootless lattice `L32rm` and Construction A of `RM(2, 5)` are one lattice after the plane
is added. -/
theorem rootless32_rm_plane :
    (plusU (glueQ (constrA rmGenF) (onesV_mem_sumFour rm_selfDualEven (by norm_num)))).map
        (nbrIso (halfDot 32) 2 (RH.D16Rung.toQ 32 (onesV 32)) (RH.D16Rung.toQ 32 (Pi.single 0 2))).toAddMonoidHom =
        plusU (latA rmGenF) ∧
      (plusU (latA rmGenF)).map
        (nbrIsoInv (halfDot 32) 2 (RH.D16Rung.toQ 32 (onesV 32)) (RH.D16Rung.toQ 32 (Pi.single 0 2))).toAddMonoidHom =
        plusU (glueQ (constrA rmGenF) (onesV_mem_sumFour rm_selfDualEven (by norm_num))) :=
  ⟨(glue_plane rm_selfDualEven _ ⟨2, by norm_num⟩ 0).1, (glue_plane rm_selfDualEven _ ⟨2, by norm_num⟩ 0).2.1⟩

/-- **Rank 34, `QR(31)`**: the rootless lattice `L32qr` and Construction A of `QR(31)` are one lattice after the plane is
added. -/
theorem rootless32_qr_plane :
    (plusU (glueQ (constrA qrGenF) (onesV_mem_sumFour qr_selfDualEven (by norm_num)))).map
        (nbrIso (halfDot 32) 2 (RH.D16Rung.toQ 32 (onesV 32)) (RH.D16Rung.toQ 32 (Pi.single 0 2))).toAddMonoidHom =
        plusU (latA qrGenF) ∧
      (plusU (latA qrGenF)).map
        (nbrIsoInv (halfDot 32) 2 (RH.D16Rung.toQ 32 (onesV 32)) (RH.D16Rung.toQ 32 (Pi.single 0 2))).toAddMonoidHom =
        plusU (glueQ (constrA qrGenF) (onesV_mem_sumFour qr_selfDualEven (by norm_num))) :=
  ⟨(glue_plane qr_selfDualEven _ ⟨2, by norm_num⟩ 0).1, (glue_plane qr_selfDualEven _ ⟨2, by norm_num⟩ 0).2.1⟩

/-- The glued lattices here are the halves of the tree's `L32rm` and `L32qr`. -/
theorem glueQ_L32 :
    glueQ (constrA rmGenF) (onesV_mem_sumFour rm_selfDualEven (by norm_num)) =
        (L32rm.map (RH.D16Rung.toQ 32)).map (DistribSMul.toAddMonoidHom (Fin 32 → ℚ) ((2 : ℚ)⁻¹)) ∧
      glueQ (constrA qrGenF) (onesV_mem_sumFour qr_selfDualEven (by norm_num)) =
        (L32qr.map (RH.D16Rung.toQ 32)).map (DistribSMul.toAddMonoidHom (Fin 32 → ℚ) ((2 : ℚ)⁻¹)) :=
  ⟨rfl, rfl⟩

end RH.PlaneJoins

#print axioms RH.PlaneJoins.glueQ_eq_neighbour
#print axioms RH.PlaneJoins.glue_plane
#print axioms RH.PlaneJoins.rootless32_rm_plane
#print axioms RH.PlaneJoins.rootless32_qr_plane
#print axioms RH.PlaneJoins.glueQ_L32
