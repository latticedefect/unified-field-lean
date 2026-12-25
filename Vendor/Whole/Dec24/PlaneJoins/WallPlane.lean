import Mathlib
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec21.FrontierDeSitter.WallLattice
import Vendor.Whole.Dec24.ColourLattice.E8Models

/-!
# The M-theory walls are the `E8 ⊕ U` of the neighbour step

Tom, 2026-12-24: "do all of the above" (`RH.WallLattice` has `E8 ⊕ U` and `RH.D16Rung.e8_plane` acts on `E8 ⊕ U`, in
different coordinates, and no theorem joins them).

`RH.WallLattice.split_gram`, `split_mem`, `split_span` say that the walls of the eleven-dimensional billiard (integral
vectors of `ℤ¹⁰` with sum divisible by 3, pairing `RH.WallLattice.pair`) have the basis `simple`, `deltaZ`, `dual` with
Gram `E₈ ⊕ U`. Here that basis is made a linear map from `ℚ⁸ ⊕ U` of `RH.D16Rung.Rank18`, and the maps of that file are
read on the walls.

* `cartanQ`, `wallMap`, **`pair_wallMap`**, **`map_wallMap`**: with the Cartan form on `ℚ⁸`, `wallMap (c, a, b) =
  Σ cᵢ simpleᵢ + a δ + b dual` carries `formU` to the pairing of the walls and `ℤ⁸ ⊕ U` onto the lattice of walls. The
  five-planes' null root `δ` is the null direction `e = (0, 1, 0)` (`wallMap_delta`), the sourced flux is a root of the
  `E₈` (`wallMap_flux`) and the curvature is `δ` minus it (`wallMap_curv`).
* `reflU`, **`reflU_reflU`** (any `V`, any `B`): for `B(α, α) = 2`, the reflection in `α` after the reflection in
  `e − α` is the shear `shearE (−α)`.
* **`balance_shear`**: so the product of the reflections in the sourced-flux wall and the curvature wall, the parabolic
  element of `RH.WallLattice.balance_parabolic`, is the shear of `RH.D16Rung` along the five-planes' null root by minus
  the flux; it fixes that root (`balance_fixes_delta`).
* `kneser_walls`: every Kneser step of this `E₈` carries its neighbour plus the plane onto the lattice of walls.
* `cartanCoords`, `cartanQ_cartanCoords`, `map_e8_cartanCoords`: the Cartan coordinates of
  `RH.OpenAIERH.Tensor.rootB` are a linear isometry `(ℚ⁸, ½ x · y) ≃ (ℚ⁸, E₈)` carrying `RH.AbsoluteShtuka.e8` onto `ℤ⁸`
  (Mathlib's `CartanMatrix.E₈` is the record's `cartanE8`, `cartan_eq`).
* **`e8_walls`**: so the Kneser step of `E8` at every prime `p` (`RH.AbsoluteShtuka.e8Kneser`, carried by
  `RH.ColourLattice.kneserMap`) maps its neighbour plus the plane onto the M-theory walls: a shear, the boost by `p`, a
  shear, then `wallMap`.

Why it is here: the two shears of a neighbour step are the same kind of map as the balance of curvature and flux in the
vacuum of De Luca–Silverstein–Torroba (arXiv:2612.30255), and the step's boost acts on the plane spanned by the
five-planes' null root and its dual.

Not here: that a Kneser step preserves the energies of the vacuum (it does not need to; it moves the lattice of walls
onto itself from a neighbour, not the five energy walls); any statement about `E₁₀` beyond its lattice of walls.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor

/-! ## 1. Two reflections make a shear -/

section Reflection

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)

/-- The reflection of `V ⊕ U` in a vector `r` with `⟨r, r⟩ = 2`: `X ↦ X − ⟨X, r⟩ r`. -/
def reflU (r X : V × ℚ × ℚ) : V × ℚ × ℚ := X - formU B X r • r

theorem reflU_e_sub (α x : V) (a b : ℚ) :
    reflU B (-α, 1, 0) (x, a, b) = (x + (b - B x α) • α, a - (b - B x α), b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show x - (B x (-α) + (a * 0 + b * 1)) • (-α) = x + (b - B x α) • α
    rw [map_neg]
    module
  · show a - (B x (-α) + (a * 0 + b * 1)) * 1 = a - (b - B x α)
    rw [map_neg]
    ring
  · show b - (B x (-α) + (a * 0 + b * 1)) * 0 = b
    ring

theorem reflU_root (α x : V) (a b : ℚ) : reflU B (α, 0, 0) (x, a, b) = (x - B x α • α, a, b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show x - (B x α + (a * 0 + b * 0)) • α = x - B x α • α
    rw [mul_zero, mul_zero, add_zero, add_zero]
  · show a - (B x α + (a * 0 + b * 0)) * 0 = a
    ring
  · show b - (B x α + (a * 0 + b * 0)) * 0 = b
    ring

/-- **Two reflections make a shear.** For `B(α, α) = 2`: the reflection in `e − α`, then the reflection in `α`, is the
shear along `e` by `−α`. -/
theorem reflU_reflU {α : V} (hα : B α α = 2) (X : V × ℚ × ℚ) :
    reflU B (α, 0, 0) (reflU B (-α, 1, 0) X) = shearE B (-α) X := by
  obtain ⟨x, a, b⟩ := X
  rw [reflU_e_sub, reflU_root, shearE_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show x + (b - B x α) • α - B (x + (b - B x α) • α) α • α = x + b • -α
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hα, smul_eq_mul]
    module
  · show a - (b - B x α) = a - B x (-α) - b * (B (-α) (-α) / 2)
    simp only [map_neg, LinearMap.neg_apply, neg_neg, hα]
    ring

/-- The shear along `e` fixes `e`. -/
theorem shearE_e (w : V) : shearE B w (0, 1, 0) = (0, 1, 0) := by
  rw [shearE_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show (0 : V) + (0 : ℚ) • w = 0
    rw [zero_smul, add_zero]
  · show (1 : ℚ) - B 0 w - 0 * (B w w / 2) = 1
    rw [map_zero, LinearMap.zero_apply]
    ring

end Reflection

/-! ## 2. The walls as `ℤ⁸ ⊕ U` -/

/-- The Cartan matrix of `E₈` over `ℚ`, in the record's labelling. -/
def cartanM : Matrix (Fin 8) (Fin 8) ℚ := RH.Connect.Octavians.cartanE8.map (Int.cast : ℤ → ℚ)

/-- The Cartan form of `E₈` on `ℚ⁸`. -/
def cartanQ : LinearMap.BilinForm ℚ (Fin 8 → ℚ) :=
  LinearMap.mk₂ ℚ (fun c c' => c ⬝ᵥ (cartanM *ᵥ c'))
    (fun c d c' => by rw [add_dotProduct])
    (fun r c c' => by rw [smul_dotProduct])
    (fun c c' d' => by rw [Matrix.mulVec_add, dotProduct_add])
    (fun r c c' => by rw [Matrix.mulVec_smul, dotProduct_smul])

theorem cartanQ_apply (c c' : Fin 8 → ℚ) : cartanQ c c' = c ⬝ᵥ (cartanM *ᵥ c') := rfl

/-- The pairing of the walls as a bilinear form. -/
def pairB : LinearMap.BilinForm ℚ (Fin 10 → ℚ) :=
  LinearMap.mk₂ ℚ RH.WallLattice.pair
    (fun a a' b => by
      simp only [RH.WallLattice.pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun r a b => by
      have h1 : ∑ i, (r • a) i * b i = r * ∑ i, a i * b i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
      have h2 : ∑ i, (r • a) i = r * ∑ i, a i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]
      simp only [RH.WallLattice.pair, h1, h2, smul_eq_mul]
      ring)
    (fun a b b' => by
      simp only [RH.WallLattice.pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun r a b => by
      have h1 : ∑ i, a i * (r • b) i = r * ∑ i, a i * b i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
      have h2 : ∑ i, (r • b) i = r * ∑ i, b i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]
      simp only [RH.WallLattice.pair, h1, h2, smul_eq_mul]
      ring)

theorem pairB_apply (a b : Fin 10 → ℚ) : pairB a b = RH.WallLattice.pair a b := rfl

theorem pairB_comm (a b : Fin 10 → ℚ) : pairB a b = pairB b a := by
  simp only [pairB_apply, RH.WallLattice.pair]
  rw [Finset.sum_congr rfl fun i _ => mul_comm (a i) (b i), mul_comm (∑ i, a i)]

/-- The eight simple walls, the null root and its dual, over `ℚ`. -/
def sQ (i : Fin 8) : Fin 10 → ℚ := RH.D16Rung.toQ 10 (RH.WallLattice.simple i)
def dQ : Fin 10 → ℚ := RH.D16Rung.toQ 10 RH.WallLattice.deltaZ
def uQ : Fin 10 → ℚ := RH.D16Rung.toQ 10 RH.WallLattice.dual

theorem pairB_ss (i j : Fin 8) : pairB (sQ i) (sQ j) = ((RH.Connect.Octavians.cartanE8 i j : ℤ) : ℚ) :=
  RH.WallLattice.split_gram.1 i j

theorem pairB_ds (i : Fin 8) : pairB dQ (sQ i) = 0 := (RH.WallLattice.split_gram.2.1 i).1
theorem pairB_us (i : Fin 8) : pairB uQ (sQ i) = 0 := (RH.WallLattice.split_gram.2.1 i).2
theorem pairB_sd (i : Fin 8) : pairB (sQ i) dQ = 0 := by rw [pairB_comm, pairB_ds]
theorem pairB_su (i : Fin 8) : pairB (sQ i) uQ = 0 := by rw [pairB_comm, pairB_us]
theorem pairB_dd : pairB dQ dQ = 0 := RH.WallLattice.split_gram.2.2.1
theorem pairB_uu : pairB uQ uQ = 0 := RH.WallLattice.split_gram.2.2.2.1
theorem pairB_du : pairB dQ uQ = 1 := RH.WallLattice.split_gram.2.2.2.2
theorem pairB_ud : pairB uQ dQ = 1 := by rw [pairB_comm, pairB_du]

/-- **The walls from `ℚ⁸ ⊕ U`**: `(c, a, b) ↦ Σ cᵢ simpleᵢ + a δ + b dual`. -/
def wallMap : ((Fin 8 → ℚ) × ℚ × ℚ) →ₗ[ℚ] (Fin 10 → ℚ) where
  toFun X := ∑ i, X.1 i • sQ i + X.2.1 • dQ + X.2.2 • uQ
  map_add' X Y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r X := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add,
      Finset.smul_sum]

theorem wallMap_apply (c : Fin 8 → ℚ) (a b : ℚ) : wallMap (c, a, b) = ∑ i, c i • sQ i + a • dQ + b • uQ := rfl

theorem pairB_sum_sum (c c' : Fin 8 → ℚ) : pairB (∑ i, c i • sQ i) (∑ j, c' j • sQ j) = cartanQ c c' := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, pairB_ss]
  rw [cartanQ_apply]
  simp only [dotProduct, Matrix.mulVec, cartanM, Matrix.map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pairB_sum_d (c : Fin 8 → ℚ) : pairB (∑ i, c i • sQ i) dQ = 0 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, pairB_sd, mul_zero,
    Finset.sum_const_zero]

theorem pairB_sum_u (c : Fin 8 → ℚ) : pairB (∑ i, c i • sQ i) uQ = 0 := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, pairB_su, mul_zero,
    Finset.sum_const_zero]

theorem pairB_d_sum (c : Fin 8 → ℚ) : pairB dQ (∑ i, c i • sQ i) = 0 := by rw [pairB_comm, pairB_sum_d]
theorem pairB_u_sum (c : Fin 8 → ℚ) : pairB uQ (∑ i, c i • sQ i) = 0 := by rw [pairB_comm, pairB_sum_u]

/-- **`wallMap` carries the form of `ℚ⁸ ⊕ U` to the pairing of the walls.** -/
theorem pair_wallMap (X Y : (Fin 8 → ℚ) × ℚ × ℚ) :
    RH.WallLattice.pair (wallMap X) (wallMap Y) = formU cartanQ X Y := by
  obtain ⟨c, a, b⟩ := X
  obtain ⟨c', a', b'⟩ := Y
  rw [← pairB_apply, wallMap_apply, wallMap_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, pairB_sum_sum, pairB_sum_d,
    pairB_sum_u, pairB_d_sum, pairB_u_sum, pairB_dd, pairB_uu, pairB_du, pairB_ud]
  unfold formU
  ring

/-- The integral walls: vectors of `ℤ¹⁰` whose sum is a multiple of 3. -/
def wallZ : AddSubgroup (Fin 10 → ℤ) where
  carrier := {w | (3 : ℤ) ∣ ∑ i, w i}
  add_mem' := fun {a b} ha hb => by
    show (3 : ℤ) ∣ ∑ i, (a + b) i
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add ha hb
  zero_mem' := by
    show (3 : ℤ) ∣ ∑ i, (0 : Fin 10 → ℤ) i
    simp
  neg_mem' := fun {a} ha => by
    show (3 : ℤ) ∣ ∑ i, (-a) i
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, dvd_neg]
    exact ha

/-- The lattice of walls in `ℚ¹⁰`. -/
def wallLat : AddSubgroup (Fin 10 → ℚ) := wallZ.map (RH.D16Rung.toQ 10)

/-- `ℤ⁸` in `ℚ⁸`. -/
def intLat : AddSubgroup (Fin 8 → ℚ) := (RH.D16Rung.toQ 8).range

theorem wallMap_int (c : Fin 8 → ℤ) (a b : ℤ) :
    wallMap (RH.D16Rung.toQ 8 c, (a : ℚ), (b : ℚ)) =
      RH.D16Rung.toQ 10 (∑ i, c i • RH.WallLattice.simple i + a • RH.WallLattice.deltaZ + b • RH.WallLattice.dual) := by
  rw [wallMap_apply, map_add, map_add, map_sum]
  simp only [map_zsmul, toQ_apply, ← Int.cast_smul_eq_zsmul ℚ]
  rfl

/-- **`wallMap` carries `ℤ⁸ ⊕ U` onto the lattice of walls.** -/
theorem map_wallMap : (plusU intLat).map wallMap.toAddMonoidHom = wallLat := by
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨x, a', b'⟩ := X
    obtain ⟨⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_plusU.1 hX
    dsimp only at hc ha hb
    subst hc ha hb
    show wallMap (RH.D16Rung.toQ 8 c, (a : ℚ), (b : ℚ)) ∈ wallLat
    rw [wallMap_int]
    exact AddSubgroup.mem_map_of_mem _ (add_mem (add_mem
      (AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (RH.WallLattice.split_mem.1 i) _)
      (AddSubgroup.zsmul_mem _ RH.WallLattice.split_mem.2.1 a)) (AddSubgroup.zsmul_mem _ RH.WallLattice.split_mem.2.2 b))
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, a, b, h⟩ := RH.WallLattice.split_span w hw
    refine ⟨(RH.D16Rung.toQ 8 c, (a : ℚ), (b : ℚ)), mem_plusU.2 ⟨⟨c, rfl⟩, ⟨a, rfl⟩, ⟨b, rfl⟩⟩, ?_⟩
    show wallMap (RH.D16Rung.toQ 8 c, (a : ℚ), (b : ℚ)) = RH.D16Rung.toQ 10 w
    rw [wallMap_int]
    congr 1
    funext j
    rw [h j]
    simp [Finset.sum_apply]

/-! ## 3. The named walls and the balance -/

/-- The sourced flux in the simple roots of the `E₈`. -/
def fluxRoot : Fin 8 → ℤ := ![1, 1, 1, 2, 2, 1, 1, 1]

/-- **The five-planes' null root is the null direction `e` of the plane.** -/
theorem wallMap_delta : wallMap (0, 1, 0) = RH.WallLattice.delta := by decide +kernel

/-- **The sourced flux is a root of the `E₈`.** -/
theorem wallMap_flux : wallMap (RH.D16Rung.toQ 8 fluxRoot, 0, 0) = RH.WallLattice.wFlux := by decide +kernel

/-- **The curvature is the null root minus the sourced flux.** -/
theorem wallMap_curv : wallMap (-RH.D16Rung.toQ 8 fluxRoot, 1, 0) = RH.WallLattice.wCurv := by decide +kernel

theorem fluxRoot_norm : cartanQ (RH.D16Rung.toQ 8 fluxRoot) (RH.D16Rung.toQ 8 fluxRoot) = 2 := by
  have h := pair_wallMap (RH.D16Rung.toQ 8 fluxRoot, 0, 0) (RH.D16Rung.toQ 8 fluxRoot, 0, 0)
  rw [wallMap_flux] at h
  have h2 : RH.WallLattice.pair RH.WallLattice.wFlux RH.WallLattice.wFlux = 2 := RH.WallLattice.wall_gram 1 1
  rw [h2] at h
  rw [h]
  unfold formU
  ring

/-- The reflection of the walls in a wall `r` of norm 2. -/
def reflW (r w : Fin 10 → ℚ) : Fin 10 → ℚ := w - RH.WallLattice.pair w r • r

theorem reflW_wallMap (R X : (Fin 8 → ℚ) × ℚ × ℚ) :
    reflW (wallMap R) (wallMap X) = wallMap (reflU cartanQ R X) := by
  unfold reflW reflU
  rw [pair_wallMap, map_sub, map_smul]

/-- **The balance of curvature and sourced flux is a shear along the five-planes' null root.** The reflection in the
curvature wall, then the reflection in the sourced-flux wall, is the shear `shearE` by minus the flux. -/
theorem balance_shear (X : (Fin 8 → ℚ) × ℚ × ℚ) :
    reflW RH.WallLattice.wFlux (reflW RH.WallLattice.wCurv (wallMap X)) =
      wallMap (shearE cartanQ (-RH.D16Rung.toQ 8 fluxRoot) X) := by
  rw [← wallMap_flux, ← wallMap_curv, reflW_wallMap, reflW_wallMap, reflU_reflU cartanQ fluxRoot_norm]

/-- **It fixes the five-planes' null root.** -/
theorem balance_fixes_delta :
    reflW RH.WallLattice.wFlux (reflW RH.WallLattice.wCurv RH.WallLattice.delta) = RH.WallLattice.delta := by
  rw [← wallMap_delta, balance_shear, shearE_e]

/-! ## 4. Kneser steps on the walls -/

/-- **Every Kneser step of this `E₈` carries its neighbour plus the plane onto the lattice of walls.** -/
theorem kneser_walls (K : KneserData cartanQ) (hL : K.L = intLat) :
    (plusU K.L').map (wallMap ∘ₗ nbrIso cartanQ K.p K.v K.y).toAddMonoidHom = wallLat := by
  have h := (kneser_plane K).1
  rw [hL] at h
  rw [← map_wallMap, ← h, AddSubgroup.map_map]
  rfl

/-- Mathlib's `E₈` is the record's. -/
theorem cartan_eq : CartanMatrix.E₈ = RH.Connect.Octavians.cartanE8 := by decide

/-- The basis `rootB` of Construction A, over `ℚ`, and its inverse. -/
def rootBQ : Matrix (Fin 8) (Fin 8) ℚ := rootB.map (Int.cast : ℤ → ℚ)
def rootBinvQ : Matrix (Fin 8) (Fin 8) ℚ := (2 : ℚ)⁻¹ • (rootBᵀ * e8Inv).map (Int.cast : ℤ → ℚ)

theorem rootBQ_mul_inv : rootBQ * rootBinvQ = 1 := by decide +kernel
theorem rootBinvQ_mul : rootBinvQ * rootBQ = 1 := by decide +kernel
theorem rootBinvQ_gram : rootBinvQ * (cartanM * rootBinvQᵀ) = (2 : ℚ)⁻¹ • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
  decide +kernel

/-- **The Cartan coordinates of `ℚ⁸`**: the inverse of `c ↦ c ᵥ* rootB`. -/
def cartanCoords : (Fin 8 → ℚ) ≃ₗ[ℚ] (Fin 8 → ℚ) :=
  LinearEquiv.ofLinearMap (Matrix.vecMulLinear rootBinvQ) (Matrix.vecMulLinear rootBQ)
    (LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, rootBQ_mul_inv,
        Matrix.vecMul_one, LinearMap.id_apply])
    (LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, rootBinvQ_mul,
        Matrix.vecMul_one, LinearMap.id_apply])

theorem cartanCoords_apply (y : Fin 8 → ℚ) : cartanCoords y = y ᵥ* rootBinvQ := rfl

/-- **They carry `½ x · y` to the Cartan form.** -/
theorem cartanQ_cartanCoords (y y' : Fin 8 → ℚ) : cartanQ (cartanCoords y) (cartanCoords y') = halfDot 8 y y' := by
  rw [cartanCoords_apply, cartanCoords_apply, cartanQ_apply, ← Matrix.mulVec_transpose rootBinvQ y',
    Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, rootBinvQ_gram, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, halfDot_apply]
  ring

theorem cast_phi (c : Fin 8 → ℤ) : castVec 8 (phi c) = RH.D16Rung.toQ 8 c ᵥ* rootBQ := by
  funext j
  show ((phi c j : ℤ) : ℚ) = _
  simp [phi, Matrix.vecMul, dotProduct, rootBQ, toQ_apply]

/-- **They carry `RH.AbsoluteShtuka.e8` onto `ℤ⁸`.** -/
theorem map_e8_cartanCoords : e8.map (cartanCoords : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) = intLat := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨yz, hyz, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := phi_surjective hyz
    show cartanCoords (castVec 8 (phi c)) ∈ intLat
    rw [cast_phi, cartanCoords_apply, Matrix.vecMul_vecMul, rootBQ_mul_inv, Matrix.vecMul_one]
    exact ⟨c, rfl⟩
  · rintro _ ⟨c, rfl⟩
    refine ⟨castVec 8 (phi c), ⟨phi c, phi_mem c, rfl⟩, ?_⟩
    show cartanCoords (castVec 8 (phi c)) = RH.D16Rung.toQ 8 c
    rw [cast_phi, cartanCoords_apply, Matrix.vecMul_vecMul, rootBQ_mul_inv, Matrix.vecMul_one]

/-- The Kneser step of `E8` at `p` in Cartan coordinates. -/
noncomputable def e8KneserC (p : ℕ) (hp : p.Prime) : KneserData cartanQ :=
  RH.ColourLattice.kneserMap cartanCoords cartanQ_cartanCoords (e8Kneser p hp)

theorem e8KneserC_L (p : ℕ) (hp : p.Prime) : (e8KneserC p hp).L = intLat := map_e8_cartanCoords

/-- Its neighbour is the neighbour of `RH.AbsoluteShtuka.e8Kneser`, in Cartan coordinates. -/
theorem e8KneserC_L' (p : ℕ) (hp : p.Prime) :
    (e8KneserC p hp).L' = (e8Kneser p hp).L'.map (cartanCoords : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)) :=
  RH.ColourLattice.kneserMap_L' cartanCoords cartanQ_cartanCoords (e8Kneser p hp)

/-- **Every Kneser step of `E8` acts on the M-theory walls.** At every prime `p`, the neighbour of `E8` plus the plane is
carried onto the lattice of walls by a shear, the boost by `p`, a shear, and `wallMap`. -/
theorem e8_walls (p : ℕ) (hp : p.Prime) :
    (plusU ((e8Kneser p hp).L'.map (cartanCoords : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)))).map
        (wallMap ∘ₗ nbrIso cartanQ p (cartanCoords (e8Kneser p hp).v) (cartanCoords (e8Kneser p hp).y)).toAddMonoidHom =
      wallLat := by
  have h := kneser_walls (e8KneserC p hp) (e8KneserC_L p hp)
  rw [e8KneserC_L'] at h
  exact h

end RH.PlaneJoins

#print axioms RH.PlaneJoins.reflU_reflU
#print axioms RH.PlaneJoins.pair_wallMap
#print axioms RH.PlaneJoins.map_wallMap
#print axioms RH.PlaneJoins.wallMap_delta
#print axioms RH.PlaneJoins.wallMap_flux
#print axioms RH.PlaneJoins.wallMap_curv
#print axioms RH.PlaneJoins.balance_shear
#print axioms RH.PlaneJoins.balance_fixes_delta
#print axioms RH.PlaneJoins.kneser_walls
#print axioms RH.PlaneJoins.cartan_eq
#print axioms RH.PlaneJoins.cartanQ_cartanCoords
#print axioms RH.PlaneJoins.map_e8_cartanCoords
#print axioms RH.PlaneJoins.e8_walls
