import Vendor.Whole.Dec14.LeechLattice.LeechLattice
import Vendor.Whole.Dec24.InversionPath.Gluings

/-!
# Three `E8`s glued are the tree's Leech lattice: the isometry, checked by the kernel

`RH.Turyn.leech_from_three_E8` glues three copies of `E8` into a rootless even unimodular lattice of rank 24, `leechT`
with the form `¼ u · u'`, and `RH.InversionPath.leech_from_fivefold_turn` does the same with the fivefold turn `C⁶` of
`E8` as the twist, `glued KF`. That these are the Leech lattice was cited there as Conway's theorem. Here it is an explicit
map onto `RH.LeechLattice.leechInt = √8 Λ`, whose form is `x · x'/8`.

**The map.** On each of the three blocks apply the Hadamard doubling `had` of the tree (`(y, y') ↦ (y + y', y − y')` on
the bit-0 pairs, `RH.Turyn.had`), then permute the coordinates and change four signs (`carry ε f`, `carry_apply`):
* for the Turyn twist, `turynMap`: swap the two halves of the third block (`x ↦ x + 4` on its cube) and change the signs of
  the coordinates `2, 3, 4, 5`;
* for the fivefold turn, `fiveMap`: `x ↦ x + 2` on the cube of the third block, and the signs of `0, 1, 2, 3`.

The reason such a map can exist: both twisted copies contain `2E8`, so the glued lattice contains every `4eᵢ`, hence
`4(e₂ₖ ± e₂ₖ₊₁)`, which `had` sends to `8e₂ₖ`, `8e₂ₖ₊₁`: the coordinate frame of `√8 Λ`. What is left to match is the Golay
code and the signs.

**What is proved.**
* `carry_dot`: `carry u · carry u' = 2 (u · u')`, so `¼ u · u' = x · x'/8`.
* `certT`, `certF`: the basis of the glued lattice, moved by the map, is an integral unimodular combination `P M` of the rows of
  the Leech generator matrix `M = leechM` (`QT_mul_PT`, `QF_mul_PF`); `leechG_eq`, `gluedG_eq`: `P G_Λ Pᵀ` is the Gram matrix of
  the glued basis.
* **`turyn_isometry`**: `turynMap` maps `leechT` one-to-one onto `leechInt`; **`leechIso : leechT ≃+ leechInt`** with
  `leechIso_dot`. **`five_isometry`**, **`fiveIso : glued KF ≃+ leechInt`**, `fiveIso_dot`, and **`gluings_isometric`**: the two
  glued lattices are isometric, by `gluingIso : leechT ≃+ glued KF`.
* **`mem_Λ_iff_turyn`**, `inner_turyn`: the same onto the real lattice `Λ ⊂ ℝ²⁴`, with its inner product.
* **`leechT_shell_int`**, `glued_shell_int`: the shells have the same number of vectors, and
  **`leechT_min_ncard`**, `glued_min_ncard`: each glued lattice has exactly 196560 vectors with `¼ u · u = 4`.

Used by name: `RH.Turyn.mem_leechT_iff`, `RH.InversionPath.mem_glued_iff`, `RH.LeechLattice.mem_leechInt`,
`RH.LeechLattice.mem_Λ_iff`, `RH.LeechLattice.inner_leechVec`, `RH.LeechLattice.leechMin_ncard`, `RH.CodeLadder.blockGen_mul`.
The matrices `P`, `Q` were computed in Sage (permutation equivalence of the two Golay codes, then a linear system mod 2 for
the signs); the kernel checks the products.
-/

set_option autoImplicit false

namespace RH.LeechIsometry

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.Turyn RH.InversionPath RH.LeechLattice

/-! ## 1. The map: `had` on each block, a permutation, signs -/

/-- `had` on each of the three blocks of eight coordinates. -/
def had24 : Matrix (Fin 24) (Fin 24) ℤ := blockGen (m := 8) (n := 8) fun _ : Fin 3 => had

theorem had_sym : hadᵀ = had := by decide +kernel
theorem had_sq : had * had = (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide +kernel

theorem had24_sym : had24ᵀ = had24 := by
  have h : (fun _ : Fin 3 => hadᵀ) = fun _ : Fin 3 => had := by rw [had_sym]
  exact (blockGen_transpose (fun _ : Fin 3 => had)).trans (congrArg blockGen h)

theorem had24_sq : had24 * had24 = (2 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by
  have h : (fun _ : Fin 3 => had * had) = fun _ : Fin 3 => (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by rw [had_sq]
  refine (blockGen_mul (fun _ : Fin 3 => had) (fun _ : Fin 3 => had)).trans ((congrArg blockGen h).trans ?_)
  rw [blockGen_smul, blockGen_one]

/-- `had24` is `had` on each block. -/
theorem had24_glue3 (u v w : Fin 8 → ℤ) :
    had24 *ᵥ glue3 u v w = glue3 (had *ᵥ u) (had *ᵥ v) (had *ᵥ w) := by
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv 8 3).surjective t
  rw [glue3_apply]
  show ∑ s, had24 (blockEquiv 8 3 (i, j)) s * glue3 u v w s = _
  rw [← (blockEquiv 8 3).sum_comp, Fintype.sum_prod_type]
  have h : ∀ (r : Fin 8) (l : Fin 3), had24 (blockEquiv 8 3 (i, j)) (blockEquiv 8 3 (r, l)) *
      glue3 u v w (blockEquiv 8 3 (r, l)) = if j = l then had i r * ![u, v, w] l r else 0 := by
    intro r l
    rw [glue3_apply, had24, blockGen_apply]
    split_ifs <;> simp
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  fin_cases j <;> rfl

/-- `had24` doubles the dot product. -/
theorem had24_dot (u u' : Fin 24 → ℤ) : (had24 *ᵥ u) ⬝ᵥ (had24 *ᵥ u') = 2 * (u ⬝ᵥ u') := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, had24_sym, Matrix.mulVec_mulVec, had24_sq, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]

/-- The map `u ↦ (εᵢ · (had24 u)_{f i})ᵢ`: `had` on each block, then the coordinates moved by `f` and signed by `ε`. -/
def carry (ε : Fin 24 → ℤ) (f : Equiv.Perm (Fin 24)) : (Fin 24 → ℤ) →+ (Fin 24 → ℤ) where
  toFun u i := ε i * (had24 *ᵥ u) (f i)
  map_zero' := by funext i; simp
  map_add' u v := by funext i; simp [Matrix.mulVec_add, mul_add]

theorem carry_apply (ε : Fin 24 → ℤ) (f : Equiv.Perm (Fin 24)) (u : Fin 24 → ℤ) (i : Fin 24) :
    carry ε f u i = ε i * (had24 *ᵥ u) (f i) := rfl

/-- **The map doubles the dot product**: `¼ u · u' = x · x'/8` for `x = carry u`. -/
theorem carry_dot {ε : Fin 24 → ℤ} (hε : ∀ i, ε i * ε i = 1) (f : Equiv.Perm (Fin 24)) (u u' : Fin 24 → ℤ) :
    carry ε f u ⬝ᵥ carry ε f u' = 2 * (u ⬝ᵥ u') := by
  rw [← had24_dot]
  show ∑ i, ε i * (had24 *ᵥ u) (f i) * (ε i * (had24 *ᵥ u') (f i)) = ∑ i, (had24 *ᵥ u) i * (had24 *ᵥ u') i
  rw [← Equiv.sum_comp f fun i => (had24 *ᵥ u) i * (had24 *ᵥ u') i]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (had24 *ᵥ u) (f i) * (had24 *ᵥ u') (f i) * hε i

theorem carry_injective {ε : Fin 24 → ℤ} (hε : ∀ i, ε i * ε i = 1) (f : Equiv.Perm (Fin 24)) :
    Function.Injective (carry ε f) := by
  intro u u' h
  have h0 : carry ε f (u - u') = 0 := by rw [map_sub, h, sub_self]
  have h1 := carry_dot hε f (u - u') (u - u')
  rw [h0, zero_dotProduct] at h1
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (by linarith))

/-- The matrix of the map, acting on rows. -/
def carryMat (ε : Fin 24 → ℤ) (f : Equiv.Perm (Fin 24)) : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun r i => ε i * had24 (f i) r

theorem carry_eq_vecMul (ε : Fin 24 → ℤ) (f : Equiv.Perm (Fin 24)) (u : Fin 24 → ℤ) :
    carry ε f u = u ᵥ* carryMat ε f := by
  funext i
  show ε i * ∑ r, had24 (f i) r * u r = ∑ r, u r * (ε i * had24 (f i) r)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-! ## 2. From a certificate to an isometry onto `√8 Λ` -/

section Transport

variable {L : AddSubgroup (Fin 24 → ℤ)} {B P Q : Matrix (Fin 24) (Fin 24) ℤ} {ε : Fin 24 → ℤ} {f : Equiv.Perm (Fin 24)}

/-- If the moved basis is `P M` with `P` invertible over `ℤ`, the map carries the lattice onto `√8 Λ`: `u ∈ L` exactly when
its image is in `√8 Λ`, and every vector of `√8 Λ` is an image. -/
theorem carry_onto (hε : ∀ i, ε i * ε i = 1) (hL : ∀ u, u ∈ L ↔ ∃ t : Fin 24 → ℤ, u = t ᵥ* B)
    (hcert : B * carryMat ε f = P * leechM) (hQP : Q * P = 1) :
    (∀ u, carry ε f u ∈ leechInt ↔ u ∈ L) ∧ ∀ x ∈ leechInt, ∃ u ∈ L, carry ε f u = x := by
  have himg : ∀ t : Fin 24 → ℤ, carry ε f (t ᵥ* B) = (t ᵥ* P) ᵥ* leechM := fun t => by
    rw [carry_eq_vecMul, Matrix.vecMul_vecMul, hcert, Matrix.vecMul_vecMul]
  have hsurj : ∀ x ∈ leechInt, ∃ u ∈ L, carry ε f u = x := by
    intro x hx
    obtain ⟨c, rfl⟩ := mem_leechInt.1 hx
    refine ⟨(c ᵥ* Q) ᵥ* B, (hL _).2 ⟨_, rfl⟩, ?_⟩
    rw [himg, Matrix.vecMul_vecMul c, hQP, Matrix.vecMul_one]
  refine ⟨fun u => ⟨fun h => ?_, fun h => ?_⟩, hsurj⟩
  · obtain ⟨u', hu', e⟩ := hsurj _ h
    exact carry_injective hε f e ▸ hu'
  · obtain ⟨t, rfl⟩ := (hL u).1 h
    rw [himg]
    exact mem_leechInt.2 ⟨_, rfl⟩

/-- The isomorphism `L ≃+ √8 Λ` that the map gives. -/
noncomputable def carryEquiv (hε : ∀ i, ε i * ε i = 1)
    (h : (∀ u, carry ε f u ∈ leechInt ↔ u ∈ L) ∧ ∀ x ∈ leechInt, ∃ u ∈ L, carry ε f u = x) : L ≃+ leechInt :=
  AddEquiv.ofBijective
    (((carry ε f).comp L.subtype).codRestrict leechInt fun u => (h.1 u).2 u.2)
    ⟨fun _ _ e => Subtype.ext (carry_injective hε f (congrArg Subtype.val e)), fun x => by
      obtain ⟨u, hu, e⟩ := h.2 x x.2
      exact ⟨⟨u, hu⟩, Subtype.ext e⟩⟩

theorem carryEquiv_coe (hε : ∀ i, ε i * ε i = 1)
    (h : (∀ u, carry ε f u ∈ leechInt ↔ u ∈ L) ∧ ∀ x ∈ leechInt, ∃ u ∈ L, carry ε f u = x) (u : L) :
    (carryEquiv hε h u : Fin 24 → ℤ) = carry ε f u := rfl

/-- The shells correspond: the vectors of `L` with `u · u = n` and those of `√8 Λ` with `x · x = 2n` are equally many. -/
theorem carry_shell (hε : ∀ i, ε i * ε i = 1)
    (h : (∀ u, carry ε f u ∈ leechInt ↔ u ∈ L) ∧ ∀ x ∈ leechInt, ∃ u ∈ L, carry ε f u = x) (n : ℤ) :
    {u : Fin 24 → ℤ | u ∈ L ∧ u ⬝ᵥ u = n}.ncard = {x : Fin 24 → ℤ | x ∈ leechInt ∧ x ⬝ᵥ x = 2 * n}.ncard := by
  rw [← Set.ncard_image_of_injective _ (carry_injective hε f)]
  congr 1
  ext x
  constructor
  · rintro ⟨u, ⟨hu, hn⟩, rfl⟩
    exact ⟨(h.1 u).2 hu, by rw [carry_dot hε, hn]⟩
  · rintro ⟨hx, hn⟩
    obtain ⟨u, hu, rfl⟩ := h.2 x hx
    rw [carry_dot hε] at hn
    exact ⟨u, ⟨hu, by linarith⟩, rfl⟩

end Transport

/-! ## 3. The Turyn twist -/

/-- The coordinates: the two halves of the third block are swapped, `x ↦ x + 4` on its cube. -/
def permT : Equiv.Perm (Fin 24) where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 16, 17, 18, 19]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23, 16, 17, 18, 19]
  left_inv := by decide
  right_inv := by decide

/-- The signs. -/
def signT : Fin 24 → ℤ := ![1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem signT_sq : ∀ i, signT i * signT i = 1 := by decide

/-- **The isometry for the lattice of three `E8`s glued by the Turyn twist**: `had` on each block, `permT`, `signT`. -/
def turynMap : (Fin 24 → ℤ) →+ (Fin 24 → ℤ) := carry signT permT

/-- The moved basis in the rows of the Leech generator matrix (Sage). -/
def PT : Matrix (Fin 24) (Fin 24) ℤ :=
  !![-4, 1, 2, 1, 0, 0, 0, 1, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 1, 1, -2, 1, 1, -2;
     -4, 2, 1, 0, 2, 0, -1, 2, 2, 1, 0, 0, 1, -2, 0, 0, 1, -2, 0, 0, -2, 2, 0, 0;
     4, -1, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0;
     6, -2, -2, -2, -2, -1, 0, -1, -1, -1, -1, 1, 0, 1, 1, -1, 0, 1, 1, -1, 2, -2, -2, 2;
     -6, 1, 1, 2, 3, 1, 1, 0, 2, 0, 1, 0, 1, 0, -2, 0, 1, 0, -2, 0, -2, 0, 2, 0;
     0, 1, 1, 1, -1, 0, 0, -1, -2, 0, 0, -1, -1, 0, 1, 1, -2, 1, 1, 1, 0, 1, 0, -2;
     0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0, -2, 2, 1, 1, 1, -1, 0, 0, 0, 0, 0, -1, -1, 1, 0, 0, 0, 0;
     -4, 2, 2, 1, 0, 0, -1, 1, 0, 2, 0, -2, 0, -1, 1, 1, 0, -1, 1, 1, -2, 1, 1, -2;
     -4, 1, 1, 0, 2, 0, -1, 2, 2, 2, 0, 0, 1, -2, 0, 0, 1, -2, 0, 0, -2, 2, 0, 0;
     3, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0;
     8, -2, -3, -2, -2, -1, 0, -1, -2, -2, -2, 2, 0, 1, 1, -1, 0, 1, 1, -1, 2, -2, -2, 2;
     -7, 1, 2, 2, 3, 1, 1, 0, 2, 0, 2, 0, 1, 0, -2, 0, 1, 0, -2, 0, -2, 0, 2, 0;
     1, 1, 1, 1, -2, 0, 0, -1, -2, 0, 0, -2, -2, 1, 1, 1, -2, 1, 1, 1, 0, 1, 0, -2;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     -5, 1, 2, 1, 1, 1, 0, 0, 2, 2, 2, -2, 0, -1, -1, 1, 0, -1, -1, 1, 0, 0, 0, 0;
     3, -1, -1, 0, -1, 0, 1, -1, -1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 1, 0;
     -3, 2, 3, 3, -2, 0, 0, -1, -2, 1, 1, -4, -2, 1, 1, 2, -2, 1, 1, 2, -1, 1, 1, -3;
     1, 1, 0, -1, 0, -1, -1, 1, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, -1, 1, -1, 1;
     -5, 0, 0, 1, 3, 1, 1, 0, 2, -1, 1, 2, 2, 0, -2, -1, 2, 0, -2, -1, -1, 0, 1, 0;
     3, -1, -1, -2, -1, 0, -1, 1, 0, 1, -1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 1, -1, -1, 1;
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, -1;
     5, -1, -1, -1, -3, -1, 0, -1, -2, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, -1, -1, 1;
     -6, 1, 2, 2, 2, 1, 0, 0, 2, 1, 3, -2, 0, 0, -2, 1, 0, 0, -2, 1, -1, 0, 1, 0]

/-- The inverse of `PT`, integral. -/
def QT : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 1, 2, 3, 3, 4, 2, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 2, 2, 4, 5, 4, 4, 2, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 3, 3, 5, 4, 4, 2, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, -1, -1, -2, -1, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 2, 1, 0, 2, 2, 3, 5, 5, 4, 2, 1;
     0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -4, -4, -3, -2, -1, 0, 2, 1, 2, 2, 2, 2, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -3, -3, -2, -2, -1, -1, 2, 3, 4, 5, 5, 4, 2, 1;
     0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 1, 2, 3, 3, 4, 2, 1;
     0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 2, 4, 5, 4, 4, 2, 1;
     0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 1, 2, 3, 2, 2, 1, 1;
     0, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 4, 5, 4, 4, 2, 1;
     0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 2, 2, 3, 5, 4, 4, 3, 1;
     0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 2, 2, 4, 5, 4, 4, 2, 1;
     -1, -1, -2, -2, -2, -1, -1, 0, -1, -1, -2, -2, -1, -1, 0, 0, 2, 1, 2, 2, 2, 2, 1, 0;
     -1, -2, -3, -4, -3, -2, -2, -1, -1, -1, -2, -2, -2, -2, -1, -1, 2, 2, 3, 4, 4, 4, 3, 2;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, -1, -1, -2, -1, 0, -1, 0;
     0, 0, 0, 1, 1, 1, 1, 0, -1, -1, -2, -2, -1, -1, 0, -1, 1, 1, 2, 2, 3, 3, 1, 1;
     1, 1, 1, 2, 1, 1, 1, 0, 1, 2, 2, 4, 3, 2, 2, 0, 1, 1, 1, 2, 2, 2, 0, 1;
     1, 1, 1, 2, 2, 2, 2, 1, 0, 0, 0, 1, 1, 1, 2, 1, 0, -2, -1, -3, -2, -1, -2, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0]

theorem QT_mul_PT : QT * PT = 1 := by decide +kernel

/-- **The certificate**: the basis of the glued lattice, moved by the map, is `PT` times the Leech generator matrix. -/
theorem certT : leechB * carryMat signT permT = PT * leechM := by decide +kernel

/-- In coordinates: `PT` carries the Gram matrix of the tree's Leech basis to that of the glued basis. -/
theorem leechG_eq : PT * leechGram * PTᵀ = leechG := by decide +kernel

theorem turyn_onto : (∀ u, turynMap u ∈ leechInt ↔ u ∈ leechT) ∧ ∀ x ∈ leechInt, ∃ u ∈ leechT, turynMap u = x :=
  carry_onto signT_sq mem_leechT_iff certT QT_mul_PT

/-- **Three `E8`s glued are the Leech lattice.** `turynMap` is one-to-one, maps `leechT` onto `√8 Λ` (and nothing else into
it), and doubles the dot product, so the form `¼ u · u'` of `leechT` is the form `x · x'/8` of `√8 Λ`. -/
theorem turyn_isometry :
    Function.Injective turynMap ∧ leechT.map turynMap = leechInt ∧ (∀ u, turynMap u ∈ leechInt ↔ u ∈ leechT) ∧
      ∀ u u', turynMap u ⬝ᵥ turynMap u' = 2 * (u ⬝ᵥ u') := by
  refine ⟨carry_injective signT_sq permT, ?_, turyn_onto.1, carry_dot signT_sq permT⟩
  ext x
  exact ⟨fun ⟨u, hu, e⟩ => e ▸ (turyn_onto.1 u).2 hu, fun hx => turyn_onto.2 x hx⟩

/-- **The isometry as an isomorphism of groups.** -/
noncomputable def leechIso : leechT ≃+ leechInt := carryEquiv signT_sq turyn_onto

theorem leechIso_coe (u : leechT) : (leechIso u : Fin 24 → ℤ) = turynMap u := rfl

/-- It carries one form to the other: `x · x' = 2 (u · u')`, i.e. `x · x'/8 = ¼ u · u'`. -/
theorem leechIso_dot (u u' : leechT) :
    (leechIso u : Fin 24 → ℤ) ⬝ᵥ (leechIso u' : Fin 24 → ℤ) = 2 * ((u : Fin 24 → ℤ) ⬝ᵥ (u' : Fin 24 → ℤ)) :=
  carry_dot signT_sq permT u u'

/-! ## 4. The fivefold turn -/

/-- The coordinates: `x ↦ x + 2` on the cube of the third block. -/
def permF : Equiv.Perm (Fin 24) where
  toFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 16, 17, 22, 23, 20, 21]
  invFun := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 16, 17, 22, 23, 20, 21]
  left_inv := by decide
  right_inv := by decide

/-- The signs. -/
def signF : Fin 24 → ℤ := ![-1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem signF_sq : ∀ i, signF i * signF i = 1 := by decide

/-- **The isometry for the lattice of three `E8`s glued by the fivefold turn**: `had` on each block, `permF`, `signF`. -/
def fiveMap : (Fin 24 → ℤ) →+ (Fin 24 → ℤ) := carry signF permF

/-- The moved basis in the rows of the Leech generator matrix (Sage). -/
def PF : Matrix (Fin 24) (Fin 24) ℤ :=
  !![-2, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, -1, -1, 0, 0, 1, 0, -1, -1, 1, 0, 1, 1, -2;
     0, -1, 1, 1, -1, 0, -1, 0, 0, 1, 1, -2, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0;
     2, 0, 0, -1, -1, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0;
     -1, 1, 0, 0, 1, 1, 1, -1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     6, -2, -2, -2, -2, -1, -1, 1, 0, 0, -1, 1, 0, 0, 1, -1, 0, -1, 1, -1, 2, -1, -2, 2;
     -7, 1, 2, 2, 4, 1, 1, 0, 2, 0, 1, 0, 1, 0, -2, 0, 1, 0, -2, 0, -2, 0, 2, 0;
     -1, 1, 1, 0, -1, -1, -2, 2, 0, 1, 0, -1, 0, -1, 1, 1, 0, -1, 1, 1, -2, 2, 0, -2;
     -3, 1, 1, 1, 0, 1, -1, 1, 0, 2, 1, -2, -1, -1, 1, 1, 0, -1, -1, 1, 0, 1, 1, -2;
     -1, 0, 1, 1, -1, 0, -1, 0, 0, 2, 1, -2, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0;
     2, 0, 0, -1, -1, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0;
     1, 0, -1, 0, 1, 1, 1, -1, -1, -2, -1, 2, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
     7, -2, -2, -2, -2, -2, -1, 1, 0, 0, -1, 0, -1, 1, 1, -1, 0, -1, 1, -1, 2, -1, -2, 2;
     -7, 1, 2, 2, 3, 1, 1, 0, 2, 0, 1, 0, 2, 0, -2, 0, 1, 0, -2, 0, -2, 0, 2, 0;
     -7, 3, 3, 1, 1, 1, 0, 0, 1, 2, 1, -2, 0, -2, 0, 2, 0, -1, 1, 1, -2, 2, 0, -2;
     0, 0, -1, 0, 2, 1, 2, -2, -1, -3, -1, 3, 1, 1, -1, -1, 0, 2, -1, -1, 0, -1, 1, 0;
     -4, 2, 2, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, 1, 1, -1, 1, 1, -3;
     -6, 1, 2, 2, 1, 0, -1, 2, 2, 3, 2, -3, 0, -1, 0, 1, 1, -2, -1, 1, -1, 1, 1, -1;
     8, -3, -3, -2, -2, -1, 0, -1, -1, -2, -1, 2, 0, 2, 0, -2, 0, 1, 1, -1, 2, -2, -2, 3;
     -3, 1, 2, 1, 1, 1, 0, 0, 0, 1, 0, -1, 0, -1, 0, 1, -1, 0, -1, 1, -1, 1, 1, -1;
     1, 1, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, -1, -1, 1, 1, 0, 0, 1, 0, 0, 1, 0, -1;
     2, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 0, -1, -1, 1, -1, -1, 1;
     1, 0, 0, -1, 0, -1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 1]

/-- The inverse of `PF`, integral. -/
def QF : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 1, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, -1, -2, -1, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -2, -1, -3, -2, -2, -1, -1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -2, -2, -2, -1, 0, 0, -1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2, -4, -3, -2, -1, 0, 2, 2, 4, 5, 5, 4, 3, 1;
     0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -3, -5, -4, -4, -3, -1, 0, -1, 0, -1, 0, 0, 1, 1;
     0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, -1;
     0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, -1;
     0, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2, -1, -3, -2, -2, -1, -1;
     0, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, -2, -1, -2, -2, -2, -1, 0;
     -1, -1, -2, -2, -2, -1, -1, 0, -1, -1, -1, -2, -1, -1, -1, 0, 2, 1, 3, 3, 3, 2, 1, 1;
     -1, -2, -3, -4, -3, -2, -2, -1, -1, -1, -1, -2, -2, -2, -2, -1, -2, -4, -4, -7, -5, -4, -3, -1;
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -2, -1, -2, -2, -1, -1, -1, -1, -2, -1, -2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, -1, 0, -1, -1, -1, 0, 0;
     0, 0, -1, -1, 0, 0, 0, 0, -1, 0, -1, -2, -1, -1, -1, 0, 1, 0, 0, 0, 1, 1, 1, 1;
     1, 1, 1, 2, 2, 1, 0, 0, 1, 2, 2, 3, 3, 1, 0, 0, -1, -2, -3, -5, -4, -4, -2, 0;
     2, 2, 3, 5, 4, 2, 1, 1, 2, 3, 4, 6, 5, 3, 2, 1, 0, 0, 0, 0, -1, -2, -1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

theorem QF_mul_PF : QF * PF = 1 := by decide +kernel

/-- **The certificate**: the basis of the glued lattice, moved by the map, is `PF` times the Leech generator matrix. -/
theorem certF : gluedBasis * carryMat signF permF = PF * leechM := by decide +kernel

/-- In coordinates: `PF` carries the Gram matrix of the tree's Leech basis to that of the glued basis. -/
theorem gluedG_eq : PF * leechGram * PFᵀ = gluedG := by decide +kernel

theorem five_onto : (∀ u, fiveMap u ∈ leechInt ↔ u ∈ glued KF) ∧ ∀ x ∈ leechInt, ∃ u ∈ glued KF, fiveMap u = x :=
  carry_onto signF_sq mem_glued_iff certF QF_mul_PF

/-- **Three `E8`s glued by the fivefold turn are the Leech lattice**: the same statement for `glued KF`. -/
theorem five_isometry :
    Function.Injective fiveMap ∧ (glued KF).map fiveMap = leechInt ∧ (∀ u, fiveMap u ∈ leechInt ↔ u ∈ glued KF) ∧
      ∀ u u', fiveMap u ⬝ᵥ fiveMap u' = 2 * (u ⬝ᵥ u') := by
  refine ⟨carry_injective signF_sq permF, ?_, five_onto.1, carry_dot signF_sq permF⟩
  ext x
  exact ⟨fun ⟨u, hu, e⟩ => e ▸ (five_onto.1 u).2 hu, fun hx => five_onto.2 x hx⟩

/-- The isometry of the fivefold gluing as an isomorphism of groups. -/
noncomputable def fiveIso : glued KF ≃+ leechInt := carryEquiv signF_sq five_onto

theorem fiveIso_coe (u : glued KF) : (fiveIso u : Fin 24 → ℤ) = fiveMap u := rfl

theorem fiveIso_dot (u u' : glued KF) :
    (fiveIso u : Fin 24 → ℤ) ⬝ᵥ (fiveIso u' : Fin 24 → ℤ) = 2 * ((u : Fin 24 → ℤ) ⬝ᵥ (u' : Fin 24 → ℤ)) :=
  carry_dot signF_sq permF u u'

/-! ## 5. The two gluings, and the real lattice -/

/-- The isometry between the two glued lattices, through `√8 Λ`. -/
noncomputable def gluingIso : leechT ≃+ glued KF := leechIso.trans fiveIso.symm

/-- **The lattice glued by the Turyn twist and the one glued by the fivefold turn are isometric.** -/
theorem gluings_isometric (u u' : leechT) :
    (gluingIso u : Fin 24 → ℤ) ⬝ᵥ (gluingIso u' : Fin 24 → ℤ) = (u : Fin 24 → ℤ) ⬝ᵥ (u' : Fin 24 → ℤ) := by
  have h := fiveIso_dot (gluingIso u) (gluingIso u')
  have e : ∀ v : leechT, fiveIso (gluingIso v) = leechIso v := fun v => fiveIso.apply_symm_apply _
  rw [e, e, leechIso_dot] at h
  linarith

/-- **The real Leech lattice `Λ ⊂ ℝ²⁴` is the glued lattice**: its points are the `turynMap u/√8`, `u ∈ leechT`. -/
theorem mem_Λ_iff_turyn (v : EuclideanSpace ℝ (Fin 24)) : v ∈ Λ ↔ ∃ u ∈ leechT, v = leechVec (turynMap u) := by
  rw [mem_Λ_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := turyn_onto.2 x hx
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (turyn_onto.1 u).2 hu, rfl⟩

/-- The inner product of `Λ` is `¼ u · u'`. -/
theorem inner_turyn (u u' : Fin 24 → ℤ) :
    inner ℝ (leechVec (turynMap u)) (leechVec (turynMap u')) = ((u ⬝ᵥ u' : ℤ) : ℝ) / 4 := by
  rw [inner_leechVec, turyn_isometry.2.2.2]
  push_cast
  ring

/-! ## 6. The shells -/

/-- The vectors of `leechT` with `u · u = n` are as many as those of `√8 Λ` with `x · x = 2n`. -/
theorem leechT_shell_int (n : ℤ) :
    {u : Fin 24 → ℤ | u ∈ leechT ∧ u ⬝ᵥ u = n}.ncard = {x : Fin 24 → ℤ | x ∈ leechInt ∧ x ⬝ᵥ x = 2 * n}.ncard :=
  carry_shell signT_sq turyn_onto n

/-- The same for the lattice glued by the fivefold turn. -/
theorem glued_shell_int (n : ℤ) :
    {u : Fin 24 → ℤ | u ∈ glued KF ∧ u ⬝ᵥ u = n}.ncard = {x : Fin 24 → ℤ | x ∈ leechInt ∧ x ⬝ᵥ x = 2 * n}.ncard :=
  carry_shell signF_sq five_onto n

/-- **Three `E8`s glued have 196560 shortest vectors**: `¼ u · u = 4` for exactly 196560 vectors of `leechT`. -/
theorem leechT_min_ncard : {u : Fin 24 → ℤ | u ∈ leechT ∧ u ⬝ᵥ u = 16}.ncard = 196560 :=
  (leechT_shell_int 16).trans leechMin_ncard

/-- The same count for the fivefold gluing. -/
theorem glued_min_ncard : {u : Fin 24 → ℤ | u ∈ glued KF ∧ u ⬝ᵥ u = 16}.ncard = 196560 :=
  (glued_shell_int 16).trans leechMin_ncard

end RH.LeechIsometry

#print axioms RH.LeechIsometry.carry_onto
#print axioms RH.LeechIsometry.certT
#print axioms RH.LeechIsometry.leechG_eq
#print axioms RH.LeechIsometry.turyn_isometry
#print axioms RH.LeechIsometry.leechIso_dot
#print axioms RH.LeechIsometry.certF
#print axioms RH.LeechIsometry.gluedG_eq
#print axioms RH.LeechIsometry.five_isometry
#print axioms RH.LeechIsometry.fiveIso_dot
#print axioms RH.LeechIsometry.gluings_isometric
#print axioms RH.LeechIsometry.mem_Λ_iff_turyn
#print axioms RH.LeechIsometry.inner_turyn
#print axioms RH.LeechIsometry.leechT_shell_int
#print axioms RH.LeechIsometry.leechT_min_ncard
#print axioms RH.LeechIsometry.glued_min_ncard
