import Mathlib
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec14.LeechLattice.LeechLattice

/-!
# Rank 26: the Leech lattice and `N(A₁²⁴)` are one lattice

Tom, 2026-12-24: "do all of the above" (rank 26: if `RH.LeechLattice.leech_a1_neighbours` is a Kneser step,
`RH.D16Rung.map_nbrIso` gives Leech `⊕ U` = that lattice `⊕ U` with boost 2).

`RH.LeechLattice.leech_a1_neighbours` says that `√8 Λ` and Construction A of the Golay code share the sublattice
`Λ₀ = {y : Σ y ≡ 0 (mod 4)}` of index 2 in both. Here that is put in Kneser's form and the plane is added.

* `leechQ`: the Leech lattice in `ℚ²⁴` for `½ x · y`, the halves of the vectors of `√8 Λ` (`halfDot_leechQ`:
  `½ q · q' = x · x'/8`, the inner product of `RH.LeechLattice.inner_leechVec`).
* **`leechQ_eq_neighbour`**: `leechQ` is Kneser's neighbour at `p = 2` of Construction A of the Golay code
  (`N(A₁²⁴)`, `RH.OpenAIERH.Tensor.constrA golayLeech`), along `v = (−3, 1, …, 1)`, the last row of the Leech
  generator matrix. Its `M = {y : ½ y · v ∈ 2ℤ}` is `Λ₀` (`dot_leechV`: `y · v = Σ y − 4 y₀`).
* **`leech_rank26`**: so the map of that step, `nbrIso` with boost 2 and dual `2e₁`, is an isometry of `ℚ²⁴ ⊕ U` that
  carries `Λ ⊕ U` onto `N(A₁²⁴) ⊕ U`, and its inverse carries it back.
* `leechQ_min`, `leech_not_isIsom`, **`leech_one_lattice`**: every nonzero vector of `leechQ` has norm at least 4
  (`RH.LeechLattice.leechInt_min`), `N(A₁²⁴)` has the root `2e₁`, so the two are not isometric; with the plane added they
  are, in both directions. Rootless and rootful at rank 24, one lattice at rank 26.

Why it is here: the thesis's ladder has the rootless Leech lattice at the top and rootful lattices below, and says that
passing between them "requires an additional selection or dynamical map" (Ch. 4 §4.4.1). This is that map for the first
edge: one shear by `v/2`, the boost by 2, one shear by `2e₁`. With `RH.D16Rung.e8e8_d16_rank18` and
`RH.D16Rung.e8_plane` the same statement now stands at ranks 10, 18 and 26.

Not here: the other 23 Niemeier lattices (each edge of their neighbour graph is another instance of
`RH.D16Rung.map_nbrIso`; the edges are not built); in particular the chain from `N(A₁²⁴)` to `E8³`.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.LeechLattice

/-! ## 1. The Leech lattice in `ℚ²⁴` -/

/-- The Leech lattice for `½ x · y`: the halves of the vectors of `√8 Λ`. -/
def leechQ : AddSubgroup (Fin 24 → ℚ) :=
  (leechInt.map (RH.D16Rung.toQ 24)).map (DistribSMul.toAddMonoidHom (Fin 24 → ℚ) ((2 : ℚ)⁻¹))

theorem mem_leechQ {q : Fin 24 → ℚ} : q ∈ leechQ ↔ ∃ x ∈ leechInt, (2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x = q := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

/-- **Its form is the Leech lattice's**: `½ q · q' = x · x'/8`. -/
theorem halfDot_leechQ (x x' : Fin 24 → ℤ) :
    halfDot 24 ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x) ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x') = ((x ⬝ᵥ x' : ℤ) : ℚ) / 8 := by
  rw [halfDot_apply, smul_dotProduct, dotProduct_smul, toQ_dot, smul_eq_mul, smul_eq_mul]
  ring

/-- It is the inner product of the tree's `Λ ⊂ ℝ²⁴`. -/
theorem halfDot_leechQ_inner (x x' : Fin 24 → ℤ) :
    ((halfDot 24 ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x) ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x') : ℚ) : ℝ) =
      inner ℝ (leechVec x) (leechVec x') := by
  rw [halfDot_leechQ, inner_leechVec]
  push_cast
  ring

/-! ## 2. It is a Kneser neighbour of Construction A of the Golay code -/

/-- The row `(−3, 1, …, 1)` of the Leech generator matrix lies in Construction A of the Golay code. -/
theorem leechV_mem_constrA : leechM 23 ∈ constrA golayLeech :=
  ((two_smul_mem_leechInt_iff (leechM 23)).1 (leechInt.zsmul_mem leechM_23_mem 2)).1

/-- `y · (−3, 1, …, 1) = Σ y − 4 y₀`. -/
theorem dot_leechV (y : Fin 24 → ℤ) : y ⬝ᵥ leechM 23 = ∑ i, y i - 4 * y 0 := by
  have h : ∀ i, y i * leechM 23 i = y i - (if i = 0 then 4 * y 0 else 0) := by
    intro i
    rw [leechM_23_apply]
    split_ifs with h
    · subst h
      ring
    · ring
  rw [dotProduct, Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib]
  simp

theorem leechV_dot : leechM 23 ⬝ᵥ leechM 23 = 32 := by
  rw [dot_leechV]
  decide +kernel

/-- The dual of the step: `2e₁`. -/
def leechY : Fin 24 → ℤ := (2 : ℤ) • Pi.single 1 1

theorem leechY_mem : leechY ∈ constrA golayLeech := two_smul_mem golayLeech _

theorem leechY_dot : leechY ⬝ᵥ leechM 23 = 2 := by
  rw [dot_leechV]
  decide +kernel

theorem leechY_dot_self : leechY ⬝ᵥ leechY = 4 := by decide +kernel

/-- `Λ₀` is Kneser's `M` along `v = (−3, 1, …, 1)`. -/
theorem leechHalf_mem_kneserM {y : Fin 24 → ℤ} (hy : y ∈ leechHalf) :
    RH.D16Rung.toQ 24 y ∈ kneserM (halfDot 24) (latA golayLeech) 2 (RH.D16Rung.toQ 24 (leechM 23)) := by
  obtain ⟨hyc, z, hz⟩ := hy
  refine ⟨⟨y, hyc, rfl⟩, z - y 0, ?_⟩
  rw [halfDot_toQ, dot_leechV, hz]
  push_cast
  ring

theorem half_two_smul (y : Fin 24 → ℤ) :
    (2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 ((2 : ℤ) • y) = RH.D16Rung.toQ 24 y := by
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  norm_num

/-- **The Leech lattice is the Kneser neighbour of `N(A₁²⁴)` at 2 along `(−3, 1, …, 1)`.** -/
theorem leechQ_eq_neighbour :
    leechQ = kneserL' (halfDot 24) (latA golayLeech) 2 (RH.D16Rung.toQ 24 (leechM 23)) := by
  apply le_antisymm
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_leechQ.1 hq
    show _ ∈ kneserM (halfDot 24) (latA golayLeech) 2 (RH.D16Rung.toQ 24 (leechM 23)) ⊔
      AddSubgroup.zmultiples (((2 : ℕ) : ℚ)⁻¹ • RH.D16Rung.toQ 24 (leechM 23))
    rcases zmod2_cases (x 0 : ZMod 2) with h0 | h0
    · have hev : x ∈ leechEven := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by rw [leechInt_mod_two hx i, h0])
      obtain ⟨y, hy, rfl⟩ := (leechInt_even_iff x).1 ⟨hx, hev⟩
      rw [half_two_smul]
      exact AddSubgroup.mem_sup_left (leechHalf_mem_kneserM hy)
    · have hxv : x - leechM 23 ∈ leechInt := leechInt.sub_mem hx leechM_23_mem
      have hev : x - leechM 23 ∈ leechEven := fun i => by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
        have h1 : (x i : ZMod 2) = 1 := by rw [leechInt_mod_two hx i, h0]
        have h2 : (leechM 23 i : ZMod 2) = 1 := by
          rw [leechM_23_apply]
          split_ifs <;> decide
        rw [Pi.sub_apply, Int.cast_sub, h1, h2, sub_self]
      obtain ⟨y, hy, hxy⟩ := (leechInt_even_iff _).1 ⟨hxv, hev⟩
      have hx' : x = (2 : ℤ) • y + leechM 23 := sub_eq_iff_eq_add.1 hxy
      have e : (2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x =
          RH.D16Rung.toQ 24 y + ((2 : ℕ) : ℚ)⁻¹ • RH.D16Rung.toQ 24 (leechM 23) := by
        rw [hx', map_add, smul_add, half_two_smul]
        norm_num
      rw [e]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (leechHalf_mem_kneserM hy))
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
  · show kneserM (halfDot 24) (latA golayLeech) 2 (RH.D16Rung.toQ 24 (leechM 23)) ⊔
      AddSubgroup.zmultiples (((2 : ℕ) : ℚ)⁻¹ • RH.D16Rung.toQ 24 (leechM 23)) ≤ leechQ
    refine sup_le ?_ ?_
    · rintro _ ⟨⟨y, hyc, rfl⟩, z, hz⟩
      rw [halfDot_toQ, dot_leechV] at hz
      have h4 : (4 : ℤ) ∣ ∑ i, y i := by
        have h : ((∑ i, y i - 4 * y 0 : ℤ) : ℚ) = ((4 * z : ℤ) : ℚ) := by
          push_cast at hz ⊢
          linarith
        have h' : ∑ i, y i - 4 * y 0 = 4 * z := by exact_mod_cast h
        exact ⟨z + y 0, by linarith⟩
      have h2y : (2 : ℤ) • y ∈ leechInt := ((leechInt_even_iff _).2 ⟨y, ⟨hyc, h4⟩, rfl⟩).1
      exact mem_leechQ.2 ⟨(2 : ℤ) • y, h2y, half_two_smul y⟩
    · rw [AddSubgroup.zmultiples_le]
      exact mem_leechQ.2 ⟨leechM 23, leechM_23_mem, by norm_num⟩

/-! ## 3. Rank 26 -/

/-- **The Leech lattice and `N(A₁²⁴)` are one lattice at rank 26.** The map of the step at 2 along `(−3, 1, …, 1)`, with
dual `2e₁`, is an isometry of `ℚ²⁴ ⊕ U` that carries `Λ ⊕ U` onto `N(A₁²⁴) ⊕ U`; its inverse carries it back. -/
theorem leech_rank26 :
    (plusU leechQ).map
        (nbrIso (halfDot 24) 2 (RH.D16Rung.toQ 24 (leechM 23)) (RH.D16Rung.toQ 24 leechY)).toAddMonoidHom =
        plusU (latA golayLeech) ∧
      (plusU (latA golayLeech)).map
        (nbrIsoInv (halfDot 24) 2 (RH.D16Rung.toQ 24 (leechM 23)) (RH.D16Rung.toQ 24 leechY)).toAddMonoidHom =
        plusU leechQ ∧
      (∀ X Y, formU (halfDot 24) (nbrIso (halfDot 24) 2 (RH.D16Rung.toQ 24 (leechM 23)) (RH.D16Rung.toQ 24 leechY) X)
        (nbrIso (halfDot 24) 2 (RH.D16Rung.toQ 24 (leechM 23)) (RH.D16Rung.toQ 24 leechY) Y) =
          formU (halfDot 24) X Y) ∧
      (∀ X Y, formU (halfDot 24)
        (nbrIsoInv (halfDot 24) 2 (RH.D16Rung.toQ 24 (leechM 23)) (RH.D16Rung.toQ 24 leechY) X)
        (nbrIsoInv (halfDot 24) 2 (RH.D16Rung.toQ 24 (leechM 23)) (RH.D16Rung.toQ 24 leechY) Y) =
          formU (halfDot 24) X Y) := by
  have hint : IsIntegral (halfDot 24) (latA golayLeech) := latA_integral golayLeech_orth
  have hev : IsEven (halfDot 24) (latA golayLeech) :=
    latA_even fun y hy => constrA_even_of_doublyEven golayLeech golayLeech_doublyEven hy
  have hyv : halfDot 24 (RH.D16Rung.toQ 24 leechY) (RH.D16Rung.toQ 24 (leechM 23)) =
      1 + ((2 : ℕ) : ℚ) * ((0 : ℤ) : ℚ) := by
    rw [halfDot_toQ, leechY_dot]
    norm_num
  have hvv : halfDot 24 (RH.D16Rung.toQ 24 (leechM 23)) (RH.D16Rung.toQ 24 (leechM 23)) =
      2 * ((2 : ℕ) : ℚ) ^ 2 * ((2 : ℤ) : ℚ) := by
    rw [halfDot_toQ, leechV_dot]
    norm_num
  have hy : RH.D16Rung.toQ 24 leechY ∈ latA golayLeech := ⟨leechY, leechY_mem, rfl⟩
  have hv : RH.D16Rung.toQ 24 (leechM 23) ∈ latA golayLeech := ⟨leechM 23, leechV_mem_constrA, rfl⟩
  have h1 := map_nbrIso (halfDot_symm 24) hint hev two_ne_zero hv hy hyv hvv
  have h2 := map_nbrIsoInv (halfDot_symm 24) hint hev two_ne_zero hv hy hyv hvv
  rw [← leechQ_eq_neighbour, Nat.cast_ofNat] at h1 h2
  exact ⟨h1, h2, formU_nbrIso _ (halfDot_symm 24) two_ne_zero _ _,
    formU_nbrIsoInv _ (halfDot_symm 24) two_ne_zero _ _⟩

/-- **The Leech lattice has no roots**: every nonzero vector of `leechQ` has `½ q · q ≥ 4`. -/
theorem leechQ_min {q : Fin 24 → ℚ} (hq : q ∈ leechQ) (h0 : q ≠ 0) : 4 ≤ halfDot 24 q q := by
  obtain ⟨x, hx, rfl⟩ := mem_leechQ.1 hq
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  have h := leechInt_min x hx hx0
  rw [halfDot_leechQ]
  have h' : (32 : ℚ) ≤ ((x ⬝ᵥ x : ℤ) : ℚ) := by exact_mod_cast h
  linarith

/-- **`N(A₁²⁴)` has the root `2e₁`.** -/
theorem golay_root : RH.D16Rung.toQ 24 leechY ∈ latA golayLeech ∧
    halfDot 24 (RH.D16Rung.toQ 24 leechY) (RH.D16Rung.toQ 24 leechY) = 2 := by
  refine ⟨⟨leechY, leechY_mem, rfl⟩, ?_⟩
  rw [halfDot_toQ, leechY_dot_self]
  norm_num

/-- **At rank 24 they are different lattices**: no isometry of `ℚ²⁴` carries `N(A₁²⁴)` onto the Leech lattice. -/
theorem leech_not_isIsom : ¬ IsIsom (latA golayLeech) leechQ := by
  rintro ⟨f, hf, hmap⟩
  have hr : f (RH.D16Rung.toQ 24 leechY) ∈ leechQ := by
    rw [← hmap]
    exact ⟨_, golay_root.1, rfl⟩
  have hd : halfDot 24 (f (RH.D16Rung.toQ 24 leechY)) (f (RH.D16Rung.toQ 24 leechY)) = 2 := by
    rw [halfDot_apply, hf, ← halfDot_apply]
    exact golay_root.2
  have hne : f (RH.D16Rung.toQ 24 leechY) ≠ 0 := by
    intro h
    rw [h] at hd
    simp at hd
  have := leechQ_min hr hne
  linarith

/-- **Rootless and rootful at rank 24, one lattice at rank 26.** -/
theorem leech_one_lattice :
    IsIsomU (halfDot 24) leechQ (latA golayLeech) ∧ IsIsomU (halfDot 24) (latA golayLeech) leechQ ∧
      ¬ IsIsom (latA golayLeech) leechQ :=
  ⟨⟨_, leech_rank26.2.2.1, leech_rank26.1⟩, ⟨_, leech_rank26.2.2.2, leech_rank26.2.1⟩, leech_not_isIsom⟩

end RH.PlaneJoins

#print axioms RH.PlaneJoins.halfDot_leechQ
#print axioms RH.PlaneJoins.halfDot_leechQ_inner
#print axioms RH.PlaneJoins.dot_leechV
#print axioms RH.PlaneJoins.leechQ_eq_neighbour
#print axioms RH.PlaneJoins.leech_rank26
#print axioms RH.PlaneJoins.leechQ_min
#print axioms RH.PlaneJoins.leech_not_isIsom
#print axioms RH.PlaneJoins.leech_one_lattice
