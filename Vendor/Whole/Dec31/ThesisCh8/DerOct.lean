import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Definitions.Def_RH_Lattice_Octavians
import Vendor.Whole.Dec20.LisiTriality.Triality

/-!
# Thesis chapter 8 (September text), §8.1.2: `dim Der(𝕆) = 14`, and the stabiliser of `e₇` has dimension 8

Tom, 2027-01-01: "work on the open items of chapter 8", "can we not prove this in lean", "did you sreach what we have".
Work list items #2, #3, #24.

**Searched first.** The tree has the octonions (`RH.Connect.Octavians.Oct`, `Oct.mul`) and one automorphism of them:
`RH.LisiTriality.adQ_mul`, conjugation by `t = −½(1 + e₁ + e₃ + e₅)`, of order 3 (`tQ_cube`). It has no derivation algebra:
`G₂` appears only as the constant `dim_G2 = 14` (`Constants.dim_G2_eq_genus`). So `Der(𝕆)` is built here, on the tree's
product.

**What is proved here.**
* **`finrank_der`**: the derivations of `𝕆` over `ℚ` (linear maps `D` with `D(eᵢeⱼ) = D(eᵢ)eⱼ + eᵢD(eⱼ)` on the basis, so on
  all of `𝕆` by bilinearity; `der`) form a space of dimension **14**: `Lie(G₂) = Der(𝕆)`, `dim G₂ = 14` as a theorem about
  the tree's multiplication.
* **`finrank_stab`**: those killing `e₇` (`stab`) form a space of dimension **8**: the dimension of `su(3)`, the chapter's
  `Stab_{G₂}(e₇) = SU(3)` at the level of Lie algebras, in dimension. **`e7_images`**: the other six basis derivations move
  `e₇` in six independent directions, the tangent space of `G₂/SU(3) = S⁶` (`14 − 8 = 6`).
* **`adQ_in_G2`**: the tree's `adQ` is an automorphism of `𝕆` fixing `1` and `u = e₁ + e₃ + e₅`, of order 3 on the unit
  octavians (`adOct_cube`): an element of order 3 in `Stab_{G₂}(u)`, the chapter's `C₃ ⊂ G₂` fixing a time direction.

**Method.** `der` is the kernel of the linear map `D ↦ (D(eᵢeⱼ) − D(eᵢ)eⱼ − eᵢD(eⱼ))ᵢⱼ` (`derL`). Lower bound: fourteen
explicit integer matrices `derB k` are derivations (`derB_mem`) and are independent, the coordinate functionals `coordF`
being dual to them (`coordF_derB`). Upper bound: a rational certificate (`cert`, from Sage, denominators 2) writes `2·D`
for every `D` through fifty Leibniz components and the fourteen coordinates (`cert_id`), so a derivation with zero
coordinates is zero (`der_coord_injective`). The last six coordinates are entries of `D e₇`, so the same certificate
bounds the stabiliser.

**What it teaches.** `G₂ = Aut(𝕆)` and `SU(3) = Stab(e₇)` are now dimensions of spaces computed from the tree's octonion
table, not constants; with `RH.ThesisCh8.colour_frame` (`Im 𝕆 = 1 ⊕ 3 ⊕ 3̄` under `J_{e₇}`) and
`hurwitz_lines_meet_at_time` (the `E₈` octavians single out `e₇`), the algebraic half of §8.1.2 is in Lean. That the
8-dimensional stabiliser is `su(3)` as a Lie algebra (not only in dimension) is not proved here.

**Triviality check.** Kernel computations with the tree's `Oct.mul` on basis vectors; the finrank bounds are an injective
linear map and an independent family.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Matrix RH.Connect.Octavians

/-- Vectors and octonions over `ℚ`. -/
def ofV (x : Fin 8 → ℚ) : Oct ℚ := ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩
def toV (o : Oct ℚ) : Fin 8 → ℚ := ![o.x0, o.x1, o.x2, o.x3, o.x4, o.x5, o.x6, o.x7]

/-- The octonion product on `ℚ⁸`. -/
def omulV (x y : Fin 8 → ℚ) : Fin 8 → ℚ := toV (Oct.mul (ofV x) (ofV y))

theorem omulV_add_left (x x' y : Fin 8 → ℚ) : omulV (x + x') y = omulV x y + omulV x' y := by
  funext k; fin_cases k <;> simp [omulV, toV, ofV, Oct.mul] <;> ring
theorem omulV_add_right (x y y' : Fin 8 → ℚ) : omulV x (y + y') = omulV x y + omulV x y' := by
  funext k; fin_cases k <;> simp [omulV, toV, ofV, Oct.mul] <;> ring
theorem omulV_smul_left (c : ℚ) (x y : Fin 8 → ℚ) : omulV (c • x) y = c • omulV x y := by
  funext k; fin_cases k <;> simp [omulV, toV, ofV, Oct.mul] <;> ring
theorem omulV_smul_right (c : ℚ) (x y : Fin 8 → ℚ) : omulV x (c • y) = c • omulV x y := by
  funext k; fin_cases k <;> simp [omulV, toV, ofV, Oct.mul] <;> ring

/-- The basis vectors. -/
def bv (i : Fin 8) : Fin 8 → ℚ := fun k => if k = i then 1 else 0

/-- The Leibniz defect of `D` on `eᵢ, eⱼ`. -/
def leib (D : Matrix (Fin 8) (Fin 8) ℚ) (i j : Fin 8) : Fin 8 → ℚ :=
  D *ᵥ omulV (bv i) (bv j) - omulV (D *ᵥ bv i) (bv j) - omulV (bv i) (D *ᵥ bv j)

/-! Integer versions, for the kernel. -/

def ofZv (x : Fin 8 → ℤ) : Oct ℤ := ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩
def toZv (o : Oct ℤ) : Fin 8 → ℤ := ![o.x0, o.x1, o.x2, o.x3, o.x4, o.x5, o.x6, o.x7]
def omulZ (x y : Fin 8 → ℤ) : Fin 8 → ℤ := toZv (Oct.mul (ofZv x) (ofZv y))
def bz (i : Fin 8) : Fin 8 → ℤ := fun k => if k = i then 1 else 0
def leibZ (D : Matrix (Fin 8) (Fin 8) ℤ) (i j : Fin 8) : Fin 8 → ℤ :=
  D *ᵥ omulZ (bz i) (bz j) - omulZ (D *ᵥ bz i) (bz j) - omulZ (bz i) (D *ᵥ bz j)

theorem omul_cast (x y : Fin 8 → ℤ) :
    omulV (fun k => (x k : ℚ)) (fun k => (y k : ℚ)) = fun k => (omulZ x y k : ℚ) := by
  funext k; fin_cases k <;> simp [omulV, omulZ, toV, toZv, ofV, ofZv, Oct.mul]
theorem bv_cast (i : Fin 8) : bv i = fun k => (bz i k : ℚ) := by
  funext k; simp only [bv, bz]; split_ifs <;> simp
theorem mulVec_cast (D : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    (D.map (Int.cast : ℤ → ℚ)) *ᵥ (fun k => (v k : ℚ)) = fun k => ((D *ᵥ v) k : ℚ) := by
  funext k; simp [Matrix.mulVec, dotProduct]
/-- The Leibniz defect commutes with `ℤ → ℚ`. -/
theorem leib_cast (D : Matrix (Fin 8) (Fin 8) ℤ) (i j : Fin 8) :
    leib (D.map (Int.cast : ℤ → ℚ)) i j = fun k => (leibZ D i j k : ℚ) := by
  simp only [leib, leibZ, bv_cast, omul_cast, mulVec_cast]
  funext k; simp
theorem single_cast (a b : Fin 8) :
    (Matrix.single a b (1 : ℚ)) = (Matrix.single a b (1 : ℤ)).map (Int.cast : ℤ → ℚ) := by
  ext i j; simp [Matrix.single_apply]

/-- The Leibniz defect as a linear map. -/
def derL : Matrix (Fin 8) (Fin 8) ℚ →ₗ[ℚ] (Fin 8 → Fin 8 → Fin 8 → ℚ) where
  toFun D i j := leib D i j
  map_add' D D' := by
    funext i j
    simp only [leib, Matrix.add_mulVec, omulV_add_left, omulV_add_right, Pi.add_apply]
    abel
  map_smul' c D := by
    funext i j
    simp only [leib, Matrix.smul_mulVec, omulV_smul_left, omulV_smul_right, RingHom.id_apply, Pi.smul_apply,
      smul_sub]

/-- **The derivations of `𝕆`.** -/
def der : Submodule ℚ (Matrix (Fin 8) (Fin 8) ℚ) := LinearMap.ker derL

/-- `D ↦ D e₇`. -/
def atE7 : Matrix (Fin 8) (Fin 8) ℚ →ₗ[ℚ] (Fin 8 → ℚ) where
  toFun D r := D r 7
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The derivations killing `e₇`.** -/
def stab : Submodule ℚ (Matrix (Fin 8) (Fin 8) ℚ) := der ⊓ LinearMap.ker atE7

/-- The fourteen basis derivations (Sage, dual to `coordF`; the first eight kill `e₇`). -/
def derBZ : Fin 14 → Matrix (Fin 8) (Fin 8) ℤ := ![
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0, 0],
    !![0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, -1, 0]]
def derB (k : Fin 14) : Matrix (Fin 8) (Fin 8) ℚ := (derBZ k).map (Int.cast : ℤ → ℚ)

/-- The fourteen coordinates `D ↦ D_rc`; the last six are entries of `D e₇`. -/
def coordIx : Fin 14 → Fin 8 × Fin 8 := ![(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]
def coordF (l : Fin 14) (D : Matrix (Fin 8) (Fin 8) ℚ) : ℚ := D (coordIx l).1 (coordIx l).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derBZ_leib : ∀ k i j, leibZ (derBZ k) i j = 0 := by decide +kernel

theorem derB_leib (k : Fin 14) (i j : Fin 8) : leib (derB k) i j = 0 := by
  rw [derB, leib_cast, derBZ_leib k i j]; funext x; simp

theorem derB_mem (k : Fin 14) : derB k ∈ der := by
  show derL (derB k) = 0
  funext i j
  exact derB_leib k i j

set_option maxRecDepth 100000 in
theorem coordZ : ∀ l k, derBZ k (coordIx l).1 (coordIx l).2 = if l = k then 1 else 0 := by decide +kernel

theorem coordF_derB (l k : Fin 14) : coordF l (derB k) = if l = k then 1 else 0 := by
  simp only [coordF, derB, Matrix.map_apply, coordZ]; split_ifs <;> simp

set_option maxRecDepth 100000 in
theorem derBZ_stab : ∀ k : Fin 14, (k : ℕ) < 8 → ∀ r, derBZ k r 7 = 0 := by decide +kernel

theorem derB_stab (k : Fin 14) (hk : (k : ℕ) < 8) (r : Fin 8) : derB k r 7 = 0 := by
  simp [derB, derBZ_stab k hk r]

theorem coord_e7 : ∀ l : Fin 14, 8 ≤ (l : ℕ) → (coordIx l).2 = 7 := by decide

/-- The fifty Leibniz components used, `(i, j, k)`, and the certificate (twice a rational matrix). -/
def selIx : Fin 50 → Fin 8 × Fin 8 × Fin 8 := ![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6), (0, 0, 7), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 6, 0), (1, 6, 1), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 6, 5), (1, 6, 6), (1, 6, 7), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 4, 0), (2, 4, 1), (2, 4, 2), (2, 4, 3), (2, 4, 4), (2, 4, 5), (2, 4, 6), (2, 4, 7), (3, 4, 0), (3, 4, 1), (3, 4, 2), (3, 4, 3), (4, 4, 0)]
def cert : Matrix (Fin 64) (Fin 50) ℤ := !![-2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1; 0, 3, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0; 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0; -2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0; -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1]

/-- The Leibniz component `(i, j, k)` of the matrix unit at `(a, b)`. -/
def leibUnit (t : Fin 50) (a b : Fin 8) : ℚ := leib (Matrix.single a b 1) (selIx t).1 (selIx t).2.1 (selIx t).2.2

/-- The fifty Leibniz rows on the 64 matrix units, written out (Sage). -/
def leibTab : Matrix (Fin 50) (Fin 64) ℤ := !![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -2, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leibUnitZ : ∀ t a b,
    leibZ (Matrix.single a b 1) (selIx t).1 (selIx t).2.1 (selIx t).2.2 = leibTab t (finProdFinEquiv (a, b)) := by
  decide +kernel

theorem leibUnit_eq (t : Fin 50) (a b : Fin 8) : leibUnit t a b = (leibTab t (finProdFinEquiv (a, b)) : ℚ) := by
  unfold leibUnit
  rw [single_cast, leib_cast]
  simp only [leibUnitZ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **The certificate**, over `ℤ`: `2δ = ∑_t cert_(a,b),t · leibTab_t,(a',b') + ∑_l 2 (derBZ l)_ab [coordIx l = (a', b')]`. -/
theorem certZ : ∀ a b a' b' : Fin 8,
    2 * (if a = a' ∧ b = b' then 1 else 0) =
      (∑ t, cert (finProdFinEquiv (a, b)) t * leibTab t (finProdFinEquiv (a', b'))) +
        ∑ l, 2 * derBZ l a b * (if coordIx l = (a', b') then 1 else 0) := by
  decide +kernel

theorem cert_id (a b a' b' : Fin 8) :
    (2 : ℚ) * (if a = a' ∧ b = b' then 1 else 0) =
      (∑ t, (cert (finProdFinEquiv (a, b)) t : ℚ) * (leibTab t (finProdFinEquiv (a', b')) : ℚ)) +
        ∑ l, 2 * derB l a b * (if coordIx l = (a', b') then 1 else 0) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (certZ a b a' b')
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_ofNat] at h
  simpa [derB] using h

theorem smul_single_one (a b : Fin 8) (c : ℚ) : Matrix.single a b c = c • Matrix.single a b (1 : ℚ) := by
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

theorem leib_expand (D : Matrix (Fin 8) (Fin 8) ℚ) (i j k : Fin 8) :
    leib D i j k = ∑ a', ∑ b', D a' b' * leib (Matrix.single a' b' 1) i j k := by
  have h := congrArg (fun M => derL M i j k) (Matrix.matrix_eq_sum_single D)
  simp only [map_sum, Finset.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_)
  rw [smul_single_one, map_smul]
  rfl

theorem swap3 {ι : Type*} [Fintype ι] (g : Fin 8 → Fin 8 → ι → ℚ) :
    ∑ a, ∑ b, ∑ t, g a b t = ∑ t, ∑ a, ∑ b, g a b t := by
  rw [← Fintype.sum_prod_type', Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Fintype.sum_prod_type' (fun a b => g a b t)

/-- **A derivation with zero coordinates is zero.** -/
theorem der_coord_injective (D : Matrix (Fin 8) (Fin 8) ℚ) (hD : D ∈ der) (hc : ∀ l, coordF l D = 0) : D = 0 := by
  have hl : ∀ i j k, leib D i j k = 0 := fun i j k => congrFun (congrFun (congrFun hD i) j) k
  have hz : ∀ t, ∑ a', ∑ b', D a' b' * (leibTab t (finProdFinEquiv (a', b')) : ℚ) = 0 := fun t => by
    have := hl (selIx t).1 (selIx t).2.1 (selIx t).2.2
    rw [leib_expand] at this
    have h' := fun a b => leibUnit_eq t a b
    simp only [leibUnit] at h'
    simpa only [h'] using this
  ext a b
  have key : (2 : ℚ) * D a b = ∑ a', ∑ b', D a' b' * ((2 : ℚ) * (if a = a' ∧ b = b' then 1 else 0)) := by
    rw [Finset.sum_eq_single a (fun a' _ h => Finset.sum_eq_zero fun b' _ => by simp [Ne.symm h]) (by simp),
      Finset.sum_eq_single b (fun b' _ h => by simp [Ne.symm h]) (by simp)]
    simp; ring
  have h2 : (2 : ℚ) * D a b = 0 := by
    rw [key]
    have e : ∀ a' b', D a' b' * ((2 : ℚ) * (if a = a' ∧ b = b' then 1 else 0)) =
        (∑ t, (cert (finProdFinEquiv (a, b)) t : ℚ) * (D a' b' * (leibTab t (finProdFinEquiv (a', b')) : ℚ))) +
          ∑ l, (if coordIx l = (a', b') then 2 * derB l a b * D a' b' else 0) := by
      intro a' b'
      rw [cert_id, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => by ring
      · exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib]
    rw [swap3 (fun a' b' t => (cert (finProdFinEquiv (a, b)) t : ℚ) * (D a' b' * (leibTab t (finProdFinEquiv (a', b')) : ℚ))),
      swap3 (fun a' b' l => if coordIx l = (a', b') then 2 * derB l a b * D a' b' else 0)]
    have z1 : ∀ t, ∑ a', ∑ b', (cert (finProdFinEquiv (a, b)) t : ℚ) *
        (D a' b' * (leibTab t (finProdFinEquiv (a', b')) : ℚ)) = 0 := fun t => by
      simp only [← Finset.mul_sum, hz t, mul_zero]
    have z2 : ∀ l, ∑ a', ∑ b', (if coordIx l = (a', b') then 2 * derB l a b * D a' b' else 0) = 0 := fun l => by
      rw [Finset.sum_eq_single (coordIx l).1
          (fun a' _ h => Finset.sum_eq_zero fun b' _ => if_neg fun h' => h (by rw [h'])) (by simp),
        Finset.sum_eq_single (coordIx l).2 (fun b' _ h => if_neg fun h' => h (by rw [h'])) (by simp)]
      have := hc l
      simp only [coordF] at this
      simp [this]
    simp [z1, z2]
  simp only [Matrix.zero_apply]
  linarith

/-- **`dim Der(𝕆) = 14`.** -/
theorem finrank_der : Module.finrank ℚ der = 14 := by
  apply le_antisymm
  · let Φ : der →ₗ[ℚ] (Fin 14 → ℚ) :=
      { toFun := fun D l => coordF l D.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective Φ := by
      intro D D' h
      have h0 : (D - D' : der).1 = 0 := der_coord_injective _ (D - D').2 fun l => by
        have := congrFun h l
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, coordF] at this
        simp only [coordF, Submodule.coe_sub, Matrix.sub_apply, this, sub_self]
      exact sub_eq_zero.1 (Subtype.ext h0)
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  · have hli : LinearIndependent ℚ (fun k => (⟨derB k, derB_mem k⟩ : der)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc l
      have := congrArg (fun D : der => coordF l D.1) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at this
      have h2 : coordF l (∑ k, c k • derB k) = c l := by
        have : coordF l (∑ k, c k • derB k) = ∑ k, c k * coordF l (derB k) := by
          simp [coordF, Matrix.sum_apply]
        rw [this]; simp [coordF_derB]
      rw [h2] at this
      simpa [coordF] using this
    simpa using hli.fintype_card_le_finrank

/-- **The stabiliser of `e₇` in `Der(𝕆)` has dimension 8.** -/
theorem finrank_stab : Module.finrank ℚ stab = 8 := by
  apply le_antisymm
  · let Φ : stab →ₗ[ℚ] (Fin 8 → ℚ) :=
      { toFun := fun D l => coordF (Fin.castLE (by norm_num) l) D.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective Φ := by
      intro D D' h
      have hs := (D - D').2
      have h0 : (D - D' : stab).1 = 0 := der_coord_injective _ hs.1 fun l => by
        by_cases hl : (l : ℕ) < 8
        · have := congrFun h ⟨l, hl⟩
          have e : Fin.castLE (by norm_num : 8 ≤ 14) ⟨l, hl⟩ = l := Fin.ext rfl
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, e, coordF] at this
          simp only [coordF, Submodule.coe_sub, Matrix.sub_apply, this, sub_self]
        · have h7 := coord_e7 l (by omega)
          have := congrFun hs.2 (coordIx l).1
          simp only [coordF, h7]
          exact this
      exact sub_eq_zero.1 (Subtype.ext h0)
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  · have hmem : ∀ k : Fin 8, derB (Fin.castLE (by norm_num) k) ∈ stab := fun k =>
      ⟨derB_mem _, by funext r; exact derB_stab _ k.2 r⟩
    have hli : LinearIndependent ℚ (fun k : Fin 8 => (⟨derB (Fin.castLE (by norm_num) k), hmem k⟩ : stab)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc l
      have := congrArg (fun D : stab => coordF (Fin.castLE (by norm_num) l) D.1) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at this
      have h2 : coordF (Fin.castLE (by norm_num) l) (∑ k, c k • derB (Fin.castLE (by norm_num) k)) = c l := by
        have : coordF (Fin.castLE (by norm_num) l) (∑ k, c k • derB (Fin.castLE (by norm_num) k))
            = ∑ k, c k * coordF (Fin.castLE (by norm_num) l) (derB (Fin.castLE (by norm_num) k)) := by
          simp [coordF, Matrix.sum_apply]
        rw [this]; simp [coordF_derB, Fin.castLE_inj]
      rw [h2] at this
      simpa [coordF] using this
    simpa using hli.fintype_card_le_finrank

/-- **The six directions of `D e₇`**: `(derB k) e₇` at the six `e₇` coordinates is the identity, so the last six basis
derivations move `e₇` independently (the tangent space of `G₂/SU(3) = S⁶`). -/
theorem e7_images : ∀ l k : Fin 14, 8 ≤ (l : ℕ) → derB k (coordIx l).1 7 = if l = k then 1 else 0 := by
  intro l k hl
  have := coordF_derB l k
  simp only [coordF, coord_e7 l hl] at this
  exact this

/-- **`adQ ∈ G₂`, fixing `1` and `e₁ + e₃ + e₅`, of order 3 on the 240 unit octavians** (which span `𝕆`;
`RH.LisiTriality.adOct_cube`). -/
theorem adQ_in_G2 :
    (∀ x y, RH.LisiTriality.adQ (Oct.mul x y) = Oct.mul (RH.LisiTriality.adQ x) (RH.LisiTriality.adQ y)) ∧
    RH.LisiTriality.adQ ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ ∧
    RH.LisiTriality.adQ ⟨0, 1, 0, 1, 0, 1, 0, 0⟩ = ⟨0, 1, 0, 1, 0, 1, 0, 0⟩ ∧
    (∀ u ∈ RH.Connect.Octavians.Omega,
      RH.LisiTriality.adOct (RH.LisiTriality.adOct (RH.LisiTriality.adOct u)) = u) := by
  refine ⟨RH.LisiTriality.adQ_mul, ?_, ?_, RH.LisiTriality.adOct_cube⟩
  · simp only [RH.LisiTriality.adQ, RH.LisiTriality.tQ, Oct.mul, Oct.conj]; norm_num
  · simp only [RH.LisiTriality.adQ, RH.LisiTriality.tQ, Oct.mul, Oct.conj]; norm_num

end RH.ThesisCh8.Sept
