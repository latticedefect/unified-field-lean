import Mathlib
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec24.PlaneJoins.BoostWick
import Vendor.Whole.Dec24.PlaneJoins.HalfSpacePlane
import Vendor.Whole.Dec24.PlaneJoins.HoleStep
import Vendor.Whole.Nov18.H4Fold.H4FoldClock
import Vendor.Whole.Nov08.GoldenResidue
import Vendor.Whole.Nov17.YmGapNewer.GoldenTree
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine
import Vendor.Dec13.PhaseIndependence
import Definitions.Def_RH_ZQSwitch_SwitchAlgebra
import Lib.DiscreteSeries.Bruhat.EichlerMaps

/-!
# The plane over any field, and the golden clock of the `E8 → H4` fold as its boost

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"

`RH.D16Rung.Rank18` states the plane `V ⊕ U`, its shears and its boost over `ℚ`, and `HalfSpacePlane` repeats the formulas
over `ℝ`. The clock of the icosian fold multiplies by `φ²`, which is not in `ℚ`. Here the plane is over any field `K` with `2 ≠ 0`; the two files are the cases `K = ℚ` and `K = ℝ`, by `rfl`; and the clock is a boost,
over `ℝ` and over the golden field `ℚ(ω)` itself.

**The plane over a field.**
* `formK`, `shearEK`, `shearFK`, `boostK`, `stepK`, `stepKInv`: the form is `B` plus the tree's `RH.ZQSwitch.hypB`
  (`hypB_dualProd`: Mathlib's `LinearMap.dualProd` at rank one).
* `formK_shearEK`, `formK_shearFK`, `formK_boostK`, **`formK_stepK`**: each map keeps the form; `shearEK_neg`,
  `shearFK_neg`, `boostK_inv`, **`stepKInv_stepK`**, `stepK_stepKInv`: the inverses. `boostK_boostK`: multipliers multiply.
  `boostK_shearEK`: a boost rescales a shear. `boostK_lorentz`: the boost on `a + b`, `a − b`.
* **`rat_case`**, **`real_case`**: `RH.D16Rung` is `K = ℚ`, `RH.PlaneJoins.RealPlane` is `K = ℝ`.
* `base_boostK`, `base_formK`, `base_shearEK`, `base_shearFK`, **`base_stepK`**, **`nbrIso_real`**: the maps change field;
  a Kneser step over `ℚ`, read over `ℝ`, is the shear, boost, shear of `RealPlane`.
* **`shearEK_eichler`**: over any field with the trivial star the shear is grh-compact's `eichlerMap`.

**The golden clock** (`RH.Connect.H4Fold.clock`, on the squared lengths `par`, `perp` of `YangMills.E8Block.Ico`).
* **`clock_eq_boost`**, `clock_pow_eq_boost`: the clock is `boostK φ⁻²` on `(par, perp)`, `n` ticks `boostK φ⁻²ⁿ`;
  `lightCone_form`: the form there is `2N`. `clock_length_boost`: on the two lengths it is `boostK φ⁻¹`.
* **`clock_eq_boost_gold`**, `goldCone_real`: over the golden field `RH.GoldenResidue.K`, on the reduced norm and its Galois
  conjugate, it is `boostK (ω²)⁻¹`; read at `φ` this is the real statement.
* **`clock_rapidity`**: rapidity `2 log φ`, `cosh = 3/2`, `sinh = √5/2`, `tanh = √5/3`, from `euler_bridge_vendored`;
  `clock_pow_rapidity`: `2 cosh = L_{2n}` after `n` ticks; `clock_lorentz`: the matrix `[[3/2, √5/2], [√5/2, 3/2]]`.
* **`clock_wick`**: `wickAngle (φ²)` is the angle on the lengths and `wickAngle (φ⁴)` the angle on the squared lengths.
  Changed from the statement first asked for, which gave the boost of rapidity `2 log φ` the angle `wickAngle (φ²)`: that
  angle has rapidity `log φ`.
* **`clock_golden_element`**, **`clock_hole`**: `[[2, 1], [1, 1]]`, the tree's `goldenClass`, is the clock on the integers `(B, A)` of the reduced norm
  `A + Bφ`, the two readings diagonalise it to the boost, and its hole is `RH.ModularHole.golden_hole`, horizons `φ^{±2}/2`.
* **`e8_norm_plane`**, `e8_norm_tick`: twice the `E8` norm is the pairing of `(par, perp)` with one fixed vector of the plane
  (`norm_eq_twisted_trace` read on the plane), and a tick moves that vector instead. **`roots_two_points`**: the 240 roots
  are the two points `(4, 4)` and its boost, one tick apart.

Why it is here: a Kneser step is a shear, a boost of rapidity `log p`, a shear. The clock of the fold is a boost of the same
plane of rapidity `2 log φ`, and the golden element, the golden hole and the two 600-cells are that one boost.

Not here: a Kneser step whose boost is the clock. The clock's boost acts on the two squared
lengths, which are quadratic in the lattice vector; the clock itself changes the `E8` norm (`qi_clock_three_term`).
-/

set_option autoImplicit false

namespace RH.PlaneJoins.FieldPlane

open Matrix

/-! ## 1. `V ⊕ U` over a field with `2 ≠ 0` -/

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)

/-- The form of `V ⊕ U` over a field `K`: `B` on `V` plus the tree's hyperbolic form `RH.ZQSwitch.hypB` on `K × K`. -/
def formK (X Y : V × K × K) : K := B X.1 Y.1 + RH.ZQSwitch.hypB X.2 Y.2

/-- The shear along `e` by `w`: `(x, a, b) ↦ (x + b w, a − B(x, w) − b B(w, w)/2, b)`. -/
def shearEK (w : V) : (V × K × K) →ₗ[K] (V × K × K) where
  toFun X := (X.1 + X.2.2 • w, X.2.1 - B X.1 w - X.2.2 * (B w w / 2), X.2.2)
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [Prod.fst_add, Prod.snd_add]
      module
    · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring
  map_smul' c X := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

/-- The shear along `f` by `u`: `(x, a, b) ↦ (x + a u, a, b − B(x, u) − a B(u, u)/2)`. -/
def shearFK (u : V) : (V × K × K) →ₗ[K] (V × K × K) where
  toFun X := (X.1 + X.2.1 • u, X.2.1, X.2.2 - B X.1 u - X.2.1 * (B u u / 2))
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only [Prod.fst_add, Prod.snd_add]
      module
    · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring
  map_smul' c X := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

/-- The boost by `c`: `(x, a, b) ↦ (x, a / c, c b)`. -/
def boostK (c : K) : (V × K × K) →ₗ[K] (V × K × K) where
  toFun X := (X.1, X.2.1 / c, c * X.2.2)
  map_add' X Y := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
    · simp only [Prod.snd_add]
      ring
  map_smul' a X := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      ring

theorem formK_apply (x x' : V) (a b a' b' : K) :
    formK B (x, a, b) (x', a', b') = B x x' + (a * b' + b * a') := rfl

theorem shearEK_apply (w x : V) (a b : K) :
    shearEK B w (x, a, b) = (x + b • w, a - B x w - b * (B w w / 2), b) := rfl

theorem shearFK_apply (u x : V) (a b : K) :
    shearFK B u (x, a, b) = (x + a • u, a, b - B x u - a * (B u u / 2)) := rfl

theorem boostK_apply (c : K) (x : V) (a b : K) : boostK c (x, a, b) = (x, a / c, c * b) := rfl

/-- The plane is Mathlib's `LinearMap.dualProd` at rank one: `a` is read as the functional `a · _`. -/
theorem hypB_dualProd (u v : K × K) :
    RH.ZQSwitch.hypB u v = LinearMap.dualProd K K (u.1 • LinearMap.id, u.2) (v.1 • LinearMap.id, v.2) := by
  simp only [RH.ZQSwitch.hypB, LinearMap.dualProd_apply_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  ring

/-- The shear along `e` keeps the form. -/
theorem formK_shearEK [NeZero (2 : K)] (hB : ∀ x y, B x y = B y x) (w : V) (X Y : V × K × K) :
    formK B (shearEK B w X) (shearEK B w Y) = formK B X Y := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨x', a', b'⟩ := Y
  have h : 2 * (B w w / 2) = B w w := mul_div_cancel₀ _ two_ne_zero
  simp only [shearEK_apply, formK_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hB w x']
  linear_combination (-(b * b')) * h

/-- The shear along `f` keeps the form. -/
theorem formK_shearFK [NeZero (2 : K)] (hB : ∀ x y, B x y = B y x) (u : V) (X Y : V × K × K) :
    formK B (shearFK B u X) (shearFK B u Y) = formK B X Y := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨x', a', b'⟩ := Y
  have h : 2 * (B u u / 2) = B u u := mul_div_cancel₀ _ two_ne_zero
  simp only [shearFK_apply, formK_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hB u x']
  linear_combination (-(a * a')) * h

/-- The boost keeps the form, in every characteristic. -/
theorem formK_boostK {c : K} (hc : c ≠ 0) (X Y : V × K × K) :
    formK B (boostK c X) (boostK c Y) = formK B X Y := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨x', a', b'⟩ := Y
  simp only [boostK_apply, formK_apply]
  field_simp

theorem shearEK_neg [NeZero (2 : K)] (w : V) (X : V × K × K) : shearEK B (-w) (shearEK B w X) = X := by
  obtain ⟨x, a, b⟩ := X
  have h : 2 * (B w w / 2) = B w w := mul_div_cancel₀ _ two_ne_zero
  simp only [shearEK_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show x + b • w + b • -w = x
    module
  · show a - B x w - b * (B w w / 2) - B (x + b • w) (-w) - b * (B (-w) (-w) / 2) = a
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      smul_eq_mul, neg_neg]
    linear_combination (-b) * h

theorem shearFK_neg [NeZero (2 : K)] (u : V) (X : V × K × K) : shearFK B (-u) (shearFK B u X) = X := by
  obtain ⟨x, a, b⟩ := X
  have h : 2 * (B u u / 2) = B u u := mul_div_cancel₀ _ two_ne_zero
  simp only [shearFK_apply]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show x + a • u + a • -u = x
    module
  · show b - B x u - a * (B u u / 2) - B (x + a • u) (-u) - a * (B (-u) (-u) / 2) = b
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      smul_eq_mul, neg_neg]
    linear_combination (-a) * h

/-- Two boosts are one: the multipliers multiply. -/
theorem boostK_boostK (c d : K) (X : V × K × K) : boostK c (boostK d X) = boostK (c * d) X := by
  obtain ⟨x, a, b⟩ := X
  simp only [boostK_apply]
  exact Prod.ext rfl (Prod.ext (by rw [div_div, mul_comm]) (mul_assoc c d b).symm)

theorem boostK_one (X : V × K × K) : boostK (1 : K) X = X := by
  obtain ⟨x, a, b⟩ := X
  rw [boostK_apply, div_one, one_mul]

theorem boostK_inv {c : K} (hc : c ≠ 0) (X : V × K × K) : boostK c⁻¹ (boostK c X) = X := by
  rw [boostK_boostK, inv_mul_cancel₀ hc, boostK_one]

/-- **A boost rescales a shear**: `boost c ∘ shearE (c w) = shearE w ∘ boost c`. -/
theorem boostK_shearEK {c : K} (hc : c ≠ 0) (w : V) (X : V × K × K) :
    boostK c (shearEK B (c • w) X) = shearEK B w (boostK c X) := by
  obtain ⟨x, a, b⟩ := X
  simp only [shearEK_apply, boostK_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show x + b • c • w = x + (c * b) • w
    rw [smul_smul, mul_comm b c]
  · show (a - c * B x w - b * (c * (c * B w w) / 2)) / c = a / c - B x w - c * b * (B w w / 2)
    have h1 : (a - c * B x w - b * (c * (c * B w w) / 2)) / c =
        a / c - (c / c) * B x w - (c / c) * (c * b * (B w w / 2)) := by ring
    rw [h1, div_self hc, one_mul, one_mul]

/-- **The step map over `K`**: the shear by `y`, the boost by `p`, the shear by `v / p`. -/
def stepK (p : K) (v y : V) : (V × K × K) →ₗ[K] (V × K × K) :=
  shearEK B (p⁻¹ • v) ∘ₗ boostK p ∘ₗ shearFK B y

/-- Its inverse. -/
def stepKInv (p : K) (v y : V) : (V × K × K) →ₗ[K] (V × K × K) :=
  shearFK B (-y) ∘ₗ boostK p⁻¹ ∘ₗ shearEK B (-(p⁻¹ • v))

/-- **The step map keeps the form over every field with `2 ≠ 0`.** -/
theorem formK_stepK [NeZero (2 : K)] (hB : ∀ x y, B x y = B y x) {p : K} (hp : p ≠ 0) (v y : V) (X Y : V × K × K) :
    formK B (stepK B p v y X) (stepK B p v y Y) = formK B X Y := by
  simp only [stepK, LinearMap.comp_apply]
  rw [formK_shearEK B hB, formK_boostK B hp, formK_shearFK B hB]

theorem stepKInv_stepK [NeZero (2 : K)] {p : K} (hp : p ≠ 0) (v y : V) (X : V × K × K) :
    stepKInv B p v y (stepK B p v y X) = X := by
  simp only [stepK, stepKInv, LinearMap.comp_apply]
  rw [shearEK_neg, boostK_inv hp, shearFK_neg]

theorem stepK_stepKInv [NeZero (2 : K)] {p : K} (hp : p ≠ 0) (v y : V) (X : V × K × K) :
    stepK B p v y (stepKInv B p v y X) = X := by
  simp only [stepK, stepKInv, LinearMap.comp_apply]
  have h1 := shearFK_neg B (-y) (boostK p⁻¹ (shearEK B (-(p⁻¹ • v)) X))
  have h2 := boostK_inv (inv_ne_zero hp) (shearEK B (-(p⁻¹ • v)) X)
  have h3 := shearEK_neg B (-(p⁻¹ • v)) X
  rw [neg_neg] at h1 h3
  rw [inv_inv] at h2
  rw [h1, h2, h3]

/-- On `s = a + b`, `τ = a − b` the boost has the matrix with entries `(c + 1/c)/2` and `−(c − 1/c)/2`. -/
theorem boostK_lorentz [NeZero (2 : K)] (c : K) (X : V × K × K) :
    (boostK c X).2.1 + (boostK c X).2.2 =
        (c + c⁻¹) / 2 * (X.2.1 + X.2.2) - (c - c⁻¹) / 2 * (X.2.1 - X.2.2) ∧
      (boostK c X).2.1 - (boostK c X).2.2 =
        (c + c⁻¹) / 2 * (X.2.1 - X.2.2) - (c - c⁻¹) / 2 * (X.2.1 + X.2.2) := by
  obtain ⟨x, a, b⟩ := X
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [boostK_apply, div_eq_mul_inv a c]
  constructor <;> (field_simp; ring)

end Field

/-! ## 2. The two copies in the tree are `K = ℚ` and `K = ℝ` -/

section Compare

variable {V : Type*} [AddCommGroup V]

/-- **`RH.D16Rung` is the case `K = ℚ`**: form, shears, boost, and the step map of a Kneser neighbour with its inverse. -/
theorem rat_case [Module ℚ V] (B : LinearMap.BilinForm ℚ V) :
    formK B = RH.D16Rung.formU B ∧ shearEK B = RH.D16Rung.shearE B ∧ shearFK B = RH.D16Rung.shearF B ∧
      (boostK : ℚ → (V × ℚ × ℚ) →ₗ[ℚ] (V × ℚ × ℚ)) = RH.D16Rung.boostU ∧
      stepK B = RH.D16Rung.nbrIso B ∧ stepKInv B = RH.D16Rung.nbrIsoInv B :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`RH.PlaneJoins.RealPlane` is the case `K = ℝ`.** -/
theorem real_case [Module ℝ V] (B : LinearMap.BilinForm ℝ V) :
    formK B = RealPlane.formR B ∧ (∀ w X, shearEK B w X = RealPlane.shE B w X) ∧
      (∀ u X, shearFK B u X = RealPlane.shF B u X) ∧
      ∀ (c : ℝ) (X : V × ℝ × ℝ), boostK c X = RealPlane.bo c X :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Compare

/-! ## 3. Change of field -/

section BaseChange

variable {K L V W : Type*} [Field K] [Field L] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  (σ : K →+* L) (f : V →ₛₗ[σ] W)

/-- A plane vector over `K` read over `L`. -/
def base (X : V × K × K) : W × L × L := (f X.1, σ X.2.1, σ X.2.2)

/-- The boost by `c` becomes the boost by `σ c`. -/
theorem base_boostK (c : K) (X : V × K × K) : base σ f (boostK c X) = boostK (σ c) (base σ f X) :=
  Prod.ext rfl (Prod.ext (map_div₀ σ _ _) (map_mul σ _ _))

variable {B : LinearMap.BilinForm K V} {B' : LinearMap.BilinForm L W}

theorem base_formK (hf : ∀ x y, B' (f x) (f y) = σ (B x y)) (X Y : V × K × K) :
    formK B' (base σ f X) (base σ f Y) = σ (formK B X Y) := by
  simp only [formK, base, RH.ZQSwitch.hypB, hf, map_add, map_mul]

theorem base_shearEK (hf : ∀ x y, B' (f x) (f y) = σ (B x y)) (w : V) (X : V × K × K) :
    base σ f (shearEK B w X) = shearEK B' (f w) (base σ f X) := by
  obtain ⟨x, a, b⟩ := X
  simp only [base, shearEK_apply, hf, map_add, map_sub, map_mul, map_div₀, map_ofNat, LinearMap.map_smulₛₗ]

theorem base_shearFK (hf : ∀ x y, B' (f x) (f y) = σ (B x y)) (u : V) (X : V × K × K) :
    base σ f (shearFK B u X) = shearFK B' (f u) (base σ f X) := by
  obtain ⟨x, a, b⟩ := X
  simp only [base, shearFK_apply, hf, map_add, map_sub, map_mul, map_div₀, map_ofNat, LinearMap.map_smulₛₗ]

/-- **The step map changes field**: read over `L`, the step at `p` is the step at `σ p`. -/
theorem base_stepK (hf : ∀ x y, B' (f x) (f y) = σ (B x y)) (p : K) (v y : V) (X : V × K × K) :
    base σ f (stepK B p v y X) = stepK B' (σ p) (f v) (f y) (base σ f X) := by
  simp only [stepK, LinearMap.comp_apply]
  rw [base_shearEK σ f hf, base_boostK, base_shearFK σ f hf, LinearMap.map_smulₛₗ, map_inv₀]

end BaseChange

/-- **A Kneser step over `ℚ` is a shear, a boost, a shear of the real plane**, on the maps of `HalfSpacePlane`. -/
theorem nbrIso_real {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₛₗ[Rat.castHom ℝ] W) {B : LinearMap.BilinForm ℚ V} {B' : LinearMap.BilinForm ℝ W}
    (hf : ∀ x y, B' (f x) (f y) = ((B x y : ℚ) : ℝ)) (p : ℚ) (v y : V) (X : V × ℚ × ℚ) :
    base (Rat.castHom ℝ) f (RH.D16Rung.nbrIso B p v y X) =
      RealPlane.shE B' ((p : ℝ)⁻¹ • f v) (RealPlane.bo (p : ℝ) (RealPlane.shF B' (f y) (base (Rat.castHom ℝ) f X))) :=
  base_stepK (Rat.castHom ℝ) f hf p v y X

/-! ## 4. The shear over `K` is grh-compact's Eichler map -/

section Eichler

variable {K : Type*} [Field K] {n : Type*} [Fintype n]

/-- `J` plus the plane, as a matrix. -/
def planeMat (J : Matrix n n K) : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) K := fromBlocks J 0 0 !![0, 1; 1, 0]

/-- A plane vector as a column. -/
def col (X : (n → K) × K × K) : n ⊕ Fin 2 → K := Sum.elim X.1 ![X.2.1, X.2.2]

variable [DecidableEq n]

theorem col_form (J : Matrix n n K) (X Y : (n → K) × K × K) :
    col X ⬝ᵥ (planeMat J *ᵥ col Y) = formK (Matrix.toBilin' J) X Y := by
  simp [col, planeMat, formK, RH.ZQSwitch.hypB, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks]

/-- **`shearEK w` is `eichlerMap` with `x = e`, `u = −w`, `ς = B(w, w)/2`**, over every field with the trivial star. -/
theorem shearEK_eichler [StarRing K] [TrivialStar K] (J : Matrix n n K)
    (hJ : ∀ x y, Matrix.toBilin' J x y = Matrix.toBilin' J y x) (w : n → K) (X : (n → K) × K × K) :
    col (shearEK (Matrix.toBilin' J) w X) =
      eichlerMap (planeMat J) (col (0, 1, 0)) (col (-w, 0, 0)) (Matrix.toBilin' J w w / 2) *ᵥ col X := by
  rw [eichlerMap_mulVec]
  have s1 : star (col (-w, (0 : K), (0 : K))) = col (-w, 0, 0) := by funext i; exact star_trivial _
  have s2 : star (col ((0 : n → K), (1 : K), (0 : K))) = col (0, 1, 0) := by funext i; exact star_trivial _
  rw [s1, s2, col_form, col_form]
  obtain ⟨x, a, b⟩ := X
  have e1 : formK (Matrix.toBilin' J) (-w, 0, 0) (x, a, b) = -Matrix.toBilin' J x w := by
    rw [formK_apply, map_neg, LinearMap.neg_apply, hJ w x]; ring
  have e2 : formK (Matrix.toBilin' J) (0, 1, 0) (x, a, b) = b := by
    rw [formK_apply, map_zero, LinearMap.zero_apply]; ring
  rw [e1, e2, shearEK_apply]
  funext i
  rcases i with i | i
  · simp only [col, Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply]
    ring
  · fin_cases i
    · simp [col]; ring
    · simp [col]

end Eichler

/-! ## 5. The golden clock is a boost -/

section Clock

-- grh-compact's `Lib` puts classical decidable equality ahead of the computing instances; this puts the one of `Fin n`
-- first again, so that the matrices below are those of `H4FoldClock`, `HoleStep` and `GoldenTree`.
attribute [local instance 10000] instDecidableEqFin

open Real YangMills.E8Block RH.Connect.H4Fold

theorem goldenConj_sq_eq : goldenConj ^ 2 = (goldenRatio ^ 2)⁻¹ := by
  rw [← inv_pow, inv_goldenRatio, neg_sq]

theorem goldenRatio_sq_ne : goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 goldenRatio_ne_zero

theorem golden_sq_add_inv : goldenRatio ^ 2 + (goldenRatio ^ 2)⁻¹ = 3 := by
  rw [← goldenConj_sq_eq]
  linear_combination goldenRatio_sq + goldenConj_sq + goldenRatio_add_goldenConj

theorem golden_sq_sub_inv : goldenRatio ^ 2 - (goldenRatio ^ 2)⁻¹ = √5 := by
  rw [← goldenConj_sq_eq]
  linear_combination goldenRatio_sq - goldenConj_sq + goldenRatio_sub_goldenConj

/-- The two squared lengths of the icosian of a lattice vector, as a vector of the plane over `ℝ`: `a = par`, the
squared length at `φ`, and `b = perp`, the squared length at `ψ`. The `V` part is a spectator `x`. -/
noncomputable def lightCone {V : Type*} (x : V) (v : Fin 8 → ℤ) : V × ℝ × ℝ :=
  (x, Ico.par (icoOf v), Ico.perp (icoOf v))

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The golden clock is the boost of the plane by `c = φ⁻²`** on the pair `(par, perp)`. -/
theorem clock_eq_boost (x : V) (v : Fin 8 → ℤ) :
    lightCone x (clock *ᵥ v) = boostK (goldenRatio ^ 2)⁻¹ (lightCone x v) := by
  obtain ⟨h1, h2, -, -⟩ := clock_boost v
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show Ico.par (icoOf (clock *ᵥ v)) = Ico.par (icoOf v) / (goldenRatio ^ 2)⁻¹
    rw [h1, div_inv_eq_mul, mul_comm]
  · show Ico.perp (icoOf (clock *ᵥ v)) = (goldenRatio ^ 2)⁻¹ * Ico.perp (icoOf v)
    rw [h2, goldenConj_sq_eq]

/-- `n` ticks are the boost by `φ⁻²ⁿ`. -/
theorem clock_pow_eq_boost (x : V) (n : ℕ) (v : Fin 8 → ℤ) :
    lightCone x ((clock ^ n) *ᵥ v) = boostK ((goldenRatio ^ 2)⁻¹ ^ n) (lightCone x v) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mulVec, boostK_one]
  | succ n ih => rw [pow_succ' clock, ← mulVec_mulVec, clock_eq_boost, ih, boostK_boostK, ← pow_succ']

/-- **The form of the plane on the pair is twice the field norm** `N = par · perp`; the clock keeps it because a boost
keeps the form. -/
theorem lightCone_form (B : LinearMap.BilinForm ℝ V) (v : Fin 8 → ℤ) :
    formK B (lightCone 0 v) (lightCone 0 v) = 2 * (Ico.N (icoOf v) : ℝ) ∧
      formK B (lightCone 0 (clock *ᵥ v)) (lightCone 0 (clock *ᵥ v)) = 2 * (Ico.N (icoOf v) : ℝ) := by
  have h : formK B (lightCone 0 v) (lightCone 0 v) = 2 * (Ico.N (icoOf v) : ℝ) := by
    rw [Ico.N_eq_par_mul_perp, lightCone, formK_apply, map_zero]
    ring
  exact ⟨h, by rw [clock_eq_boost, formK_boostK B (inv_ne_zero goldenRatio_sq_ne), h]⟩

/-- **On the two lengths the clock is the boost by `φ⁻¹`**: the norm of the fold and the norm of its conjugate. -/
theorem clock_length_boost (x : V) (v : Fin 8 → ℤ) :
    ((x, ‖foldQ (clock *ᵥ v)‖, ‖GoldenIcosian.R goldenConj (foldZ (toSRE (clock *ᵥ v))).half‖) : V × ℝ × ℝ) =
      boostK goldenRatio⁻¹ (x, ‖foldQ v‖, ‖GoldenIcosian.R goldenConj (foldZ (toSRE v)).half‖) := by
  obtain ⟨-, -, h3, h4⟩ := clock_boost v
  rw [h3, h4, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos goldenRatio_pos,
    abs_of_neg goldenConj_neg, ← inv_goldenRatio, boostK_apply, div_inv_eq_mul, mul_comm goldenRatio]

/-! ### Over the golden field itself -/

open QuadraticAlgebra in
/-- The reduced norm `A + B ω` of a doubled icosian in the golden field `RH.GoldenResidue.K = ℚ(ω)`, `ω² = ω + 1`. -/
def nrdK (y : Ico) : RH.GoldenResidue.K := ⟨(Ico.A y : ℚ), (Ico.B y : ℚ)⟩

/-- Its two real readings are the two squared lengths. -/
theorem nrdK_readings (y : Ico) :
    RH.GoldenResidue.σp (nrdK y) = Ico.par y ∧ RH.GoldenResidue.σm (nrdK y) = Ico.perp y := by
  rw [RH.GoldenResidue.σp_apply, RH.GoldenResidue.σm_apply]
  simp only [nrdK, Ico.par, Ico.perp, Rat.cast_intCast, and_self]

/-- The Galois conjugation of the golden field exchanges the two readings. -/
theorem σp_star (z : RH.GoldenResidue.K) : RH.GoldenResidue.σp (star z) = RH.GoldenResidue.σm z := by
  rw [RH.GoldenResidue.σp_apply, RH.GoldenResidue.σm_apply, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  push_cast
  linear_combination (-(z.im : ℝ)) * goldenRatio_add_goldenConj

theorem omega_sq_star : (QuadraticAlgebra.omega ^ 2 : RH.GoldenResidue.K) * star (QuadraticAlgebra.omega ^ 2) = 1 := by
  rw [sq]
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> rfl

theorem nrdK_up (y : Ico) : nrdK (Ico.up y) = QuadraticAlgebra.omega ^ 2 * nrdK y := by
  rw [sq]
  ext
  · simp [nrdK, Ico.A_up, Ico.B_up, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  · simp [nrdK, Ico.A_up, Ico.B_up, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring

/-- The reduced norm and its conjugate, as a vector of the plane over the golden field. -/
def goldCone (y : Ico) : RH.GoldenResidue.K × RH.GoldenResidue.K × RH.GoldenResidue.K := (0, nrdK y, star (nrdK y))

/-- **The clock is a boost over the golden field**: on `(nrd, nrd̄)` over `ℚ(ω)` it is `boostK (ω²)⁻¹`. The multiplier is
in the field, so no real numbers are needed. -/
theorem clock_eq_boost_gold (v : Fin 8 → ℤ) :
    goldCone (icoOf (clock *ᵥ v)) = boostK (QuadraticAlgebra.omega ^ 2)⁻¹ (goldCone (icoOf v)) := by
  have hs : star (QuadraticAlgebra.omega ^ 2 : RH.GoldenResidue.K) = (QuadraticAlgebra.omega ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right omega_sq_star
  rw [goldCone, goldCone, boostK_apply, icoOf_clock, nrdK_up, div_inv_eq_mul, star_mul', hs, mul_comm (_ ^ 2) (nrdK _)]

/-- Read at `φ`, the golden vector is the real pair `(par, perp)`, and the golden multiplier is `φ⁻²`. -/
theorem goldCone_real (v : Fin 8 → ℤ) :
    base (RH.GoldenResidue.σp : RH.GoldenResidue.K →+* ℝ)
        (RH.GoldenResidue.σp : RH.GoldenResidue.K →+* ℝ).toSemilinearMap (goldCone (icoOf v)) =
      lightCone (0 : ℝ) v ∧
    RH.GoldenResidue.σp (QuadraticAlgebra.omega ^ 2)⁻¹ = (goldenRatio ^ 2)⁻¹ := by
  refine ⟨Prod.ext (map_zero _) (Prod.ext (nrdK_readings _).1 ((σp_star _).trans (nrdK_readings _).2)), ?_⟩
  rw [map_inv₀, map_pow, RH.GoldenResidue.σp_apply]
  simp

/-! ### Rapidity -/

/-- **The clock's rapidity is `2 log φ`**: `cosh = 3/2`, `sinh = √5/2`, `tanh = √5/3`, from the tree's
`cosh (log φ) = √5/2`, `sinh (log φ) = 1/2`; and `log c = −2 log φ`. -/
theorem clock_rapidity :
    Real.log (goldenRatio ^ 2)⁻¹ = -(2 * Real.log goldenRatio) ∧ Real.cosh (2 * Real.log goldenRatio) = 3 / 2 ∧
      Real.sinh (2 * Real.log goldenRatio) = √5 / 2 ∧ Real.tanh (2 * Real.log goldenRatio) = √5 / 3 := by
  obtain ⟨-, -, hs, hc, -⟩ := RH.PhaseIndependence.euler_bridge_vendored
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : Real.cosh (2 * Real.log goldenRatio) = 3 / 2 := by
    rw [Real.cosh_two_mul, hs, hc]
    linear_combination h5 / 4
  have h2 : Real.sinh (2 * Real.log goldenRatio) = √5 / 2 := by
    rw [Real.sinh_two_mul, hs, hc]
    ring
  refine ⟨?_, h1, h2, ?_⟩
  · rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  · rw [Real.tanh_eq_sinh_div_cosh, h1, h2]
    ring

/-- `n` ticks have `2 cosh = L_{2n}` and `2 sinh = √5 F_{2n}`: the tree's golden boost at even steps. -/
theorem clock_pow_rapidity (n : ℕ) :
    2 * Real.cosh (n * (2 * Real.log goldenRatio)) = RH.LucasDiophantine.lucas (2 * n) ∧
      2 * Real.sinh (n * (2 * Real.log goldenRatio)) = √5 * Nat.fib (2 * n) := by
  have h := RH.LucasDiophantine.golden_boost_even (even_two_mul n)
  rwa [show ((2 * n : ℕ) : ℝ) * Real.log goldenRatio = n * (2 * Real.log goldenRatio) by push_cast; ring] at h

/-- **The clock in Lorentz form**: on `s = par + perp`, `τ = par − perp` it is `[[3/2, √5/2], [√5/2, 3/2]]`. -/
theorem clock_lorentz (v : Fin 8 → ℤ) :
    Ico.par (icoOf (clock *ᵥ v)) + Ico.perp (icoOf (clock *ᵥ v)) =
        3 / 2 * (Ico.par (icoOf v) + Ico.perp (icoOf v)) + √5 / 2 * (Ico.par (icoOf v) - Ico.perp (icoOf v)) ∧
      Ico.par (icoOf (clock *ᵥ v)) - Ico.perp (icoOf (clock *ᵥ v)) =
        3 / 2 * (Ico.par (icoOf v) - Ico.perp (icoOf v)) + √5 / 2 * (Ico.par (icoOf v) + Ico.perp (icoOf v)) := by
  obtain ⟨h1, h2⟩ := boostK_lorentz (goldenRatio ^ 2)⁻¹ (lightCone (0 : ℝ) v)
  rw [← clock_eq_boost, inv_inv] at h1 h2
  have hp := golden_sq_add_inv
  have hm := golden_sq_sub_inv
  dsimp only [lightCone] at h1 h2
  constructor
  · linear_combination h1 + (Ico.par (icoOf v) + Ico.perp (icoOf v)) / 2 * hp +
      (Ico.par (icoOf v) - Ico.perp (icoOf v)) / 2 * hm
  · linear_combination h2 + (Ico.par (icoOf v) - Ico.perp (icoOf v)) / 2 * hp +
      (Ico.par (icoOf v) + Ico.perp (icoOf v)) / 2 * hm

/-! ### The Wick angle -/

/-- **The clock's two Wick angles.** On the lengths (multiplier `φ`, rung `q = φ²`) the angle is
`wickAngle (φ²) = 2 arctan φ − π/2`, with sine `1/√5` and secant `cosh (log φ) = √5/2`. On the squared lengths (multiplier
`φ²`, rung `q = φ⁴`) it is `wickAngle (φ⁴)`, with cosine `2/3` and sine `√5/3`. The sine of the first is the tangent of half
the second. -/
theorem clock_wick :
    (WickAngle.wickAngle (goldenRatio ^ 2) = 2 * Real.arctan goldenRatio - π / 2 ∧
        Real.sin (WickAngle.wickAngle (goldenRatio ^ 2)) = 1 / √5 ∧
        1 / Real.cos (WickAngle.wickAngle (goldenRatio ^ 2)) = √5 / 2) ∧
      (Real.cos (WickAngle.wickAngle ((goldenRatio ^ 2) ^ 2)) = 2 / 3 ∧
        Real.sin (WickAngle.wickAngle ((goldenRatio ^ 2) ^ 2)) = √5 / 3) ∧
      Real.sin (WickAngle.wickAngle (goldenRatio ^ 2)) =
        Real.tan (WickAngle.wickAngle ((goldenRatio ^ 2) ^ 2) / 2) := by
  have hpos : 0 < goldenRatio ^ 2 := pow_pos goldenRatio_pos 2
  obtain ⟨hc, -, hs⟩ := RH.PlaneJoins.boost_wick hpos
  refine ⟨⟨WickAngle.wickAngle_goldenSq, WickAngle.sin_wickAngle_goldenSq, ?_⟩, ⟨?_, ?_⟩,
    WickAngle.sin_wickAngle_eq_tan_half _⟩
  · rw [RH.PlaneJoins.wickAngle_sq goldenRatio_pos, WickAngle.cos_gd, one_div_one_div]
    exact RH.PhaseIndependence.euler_bridge_vendored.2.2.2.1
  · rw [hc, golden_sq_add_inv]
    norm_num
  · rw [hs, golden_sq_add_inv, golden_sq_sub_inv]

/-! ## 6. The clock's hole is the golden hole -/

/-- The matrix of the two readings of `A + Bω`, on the coordinates `(B, A)`: `(φB + A, ψB + A)`. -/
noncomputable def readings : Matrix (Fin 2) (Fin 2) ℝ := !![goldenRatio, 1; goldenConj, 1]

/-- **The golden element `[[2, 1], [1, 1]]` (`YangMills.GoldenTree.goldenClass`) is the clock on the integers `(B, A)`** of the reduced norm `A + Bφ`, and the
matrix `readings` carries it to the boost `boostMat φ⁻²` on `(par, perp)`. -/
theorem clock_golden_element (v : Fin 8 → ℤ) :
    YangMills.GoldenTree.goldenClass *ᵥ ![(Ico.B (icoOf v) : ℝ), (Ico.A (icoOf v) : ℝ)] =
        ![(Ico.B (icoOf (clock *ᵥ v)) : ℝ), (Ico.A (icoOf (clock *ᵥ v)) : ℝ)] ∧
      readings *ᵥ ![(Ico.B (icoOf v) : ℝ), (Ico.A (icoOf v) : ℝ)] =
        ![Ico.par (icoOf v), Ico.perp (icoOf v)] ∧
      readings * YangMills.GoldenTree.goldenClass =
        boostMat (goldenRatio ^ 2)⁻¹ * readings ∧
      readings.det = √5 := by
  have hφ := goldenRatio_sq
  have hψ := goldenConj_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [icoOf_clock, Ico.A_up, Ico.B_up]
    ext i
    fin_cases i <;> simp [YangMills.GoldenTree.goldenClass, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, readings, Ico.par, Ico.perp] <;> ring
  · rw [readings, YangMills.GoldenTree.goldenClass, boostMat, inv_inv, ← goldenConj_sq_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
        | linear_combination (-goldenRatio - 1) * hφ
        | linear_combination (-goldenConj - 1) * hψ
        | linear_combination -hφ
        | linear_combination -hψ
  · rw [readings, Matrix.det_fin_two_of]
    linear_combination goldenRatio_sub_goldenConj

/-- **The clock's boost is the golden hole**: `boostMat φ⁻²` acts on `(par, perp)` as the clock, its trace is `3`, the trace
of `[[2, 1], [1, 1]]`, and the horizons of its hole are `φ²/2` and `φ⁻²/2` (`RH.ModularHole.golden_hole`). -/
theorem clock_hole (v : Fin 8 → ℤ) :
    boostMat (goldenRatio ^ 2)⁻¹ *ᵥ ![Ico.par (icoOf v), Ico.perp (icoOf v)] =
        ![Ico.par (icoOf (clock *ᵥ v)), Ico.perp (icoOf (clock *ᵥ v))] ∧
      (boostMat (goldenRatio ^ 2)⁻¹).trace = 3 ∧
      RH.HeckeHoles.kerrDelta ((boostMat (goldenRatio ^ 2)⁻¹).trace / 4) (√1 / 2) (goldenRatio ^ 2 / 2) = 0 ∧
      RH.HeckeHoles.kerrDelta ((boostMat (goldenRatio ^ 2)⁻¹).trace / 4) (√1 / 2) ((goldenRatio ^ 2)⁻¹ / 2) = 0 := by
  obtain ⟨h1, h2, -, -⟩ := clock_boost v
  have ht : (boostMat (goldenRatio ^ 2)⁻¹).trace = 3 := by
    rw [boostMat_trace, inv_inv, add_comm, golden_sq_add_inv]
  refine ⟨?_, ht, ?_, ?_⟩
  · rw [h1, h2, goldenConj_sq_eq, boostMat, inv_inv]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ht]
    exact RH.ModularHole.golden_hole.1
  · rw [ht]
    exact RH.ModularHole.golden_hole.2

/-! ## 7. The `E8` norm and the roots on the plane -/

/-- `par` and `perp` are four times the squared norms of the icosian read at `φ` and at `ψ`. -/
theorem par_perp_normSq (v : Fin 8 → ℤ) :
    Ico.par (icoOf v) = 4 * Quaternion.normSq (GoldenIcosian.R goldenRatio (foldZ (toSRE v)).half) ∧
      Ico.perp (icoOf v) = 4 * Quaternion.normSq (GoldenIcosian.R goldenConj (foldZ (toSRE v)).half) := by
  rw [Ico.par_eq_sum_sq, Ico.perp_eq_sum_sq, Quaternion.normSq_def', Quaternion.normSq_def']
  simp only [icoOf, toIco, GoldenIcosian.R, GoldenIcosian.cv]
  constructor <;> ring

/-- The vector `(0, φ/√5, φ⁻¹/√5)` of the plane. -/
noncomputable def observer : V × ℝ × ℝ := (0, goldenRatio / √5, goldenRatio⁻¹ / √5)

/-- **The `E8` norm is a pairing on the plane**: twice `vᵀ E₈ v` is the plane form of `(par, perp)` with the fixed vector
`(φ/√5, φ⁻¹/√5)`, which has form `2/5`. This is `norm_eq_twisted_trace`, the sum of the two conjugate icosian norms over
`(5 ± √5)/2 = √5 φ^{±1}`, read on the plane. -/
theorem e8_norm_plane (B : LinearMap.BilinForm ℝ V) (v : Fin 8 → ℤ) :
    formK B (lightCone 0 v) observer = 2 * ((v ⬝ᵥ (CartanMatrix.E₈ *ᵥ v) : ℤ) : ℝ) ∧
      formK B observer (observer : V × ℝ × ℝ) = 2 / 5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : √5 ≠ 0 := by positivity
  have e1 : (5 + √5) / 2 = √5 * goldenRatio := by rw [goldenRatio]; linear_combination (-1 / 2) * h5
  have e2 : (5 - √5) / 2 = √5 * goldenRatio⁻¹ := by
    rw [inv_goldenRatio, goldenConj]; linear_combination (-1 / 2) * h5
  have hφ : goldenRatio ≠ 0 := goldenRatio_ne_zero
  constructor
  · rw [norm_eq_twisted_trace, e1, e2, lightCone, observer, formK_apply, (par_perp_normSq v).1, (par_perp_normSq v).2,
      map_zero]
    field_simp
    ring
  · rw [observer, formK_apply, map_zero]
    field_simp
    linear_combination (-2) * h5

/-- **A tick of the clock moves the fixed vector instead**: the `E8` norm of `Cⁿ v` is the pairing of `v` with the vector
boosted by `φ²ⁿ`. -/
theorem e8_norm_tick (B : LinearMap.BilinForm ℝ V) (n : ℕ) (v : Fin 8 → ℤ) :
    2 * ((((clock ^ n) *ᵥ v) ⬝ᵥ (CartanMatrix.E₈ *ᵥ ((clock ^ n) *ᵥ v)) : ℤ) : ℝ) =
      formK B (lightCone 0 v) (boostK ((goldenRatio ^ 2) ^ n) observer) := by
  have hc : (goldenRatio ^ 2) ^ n ≠ 0 := pow_ne_zero n goldenRatio_sq_ne
  rw [← (e8_norm_plane B _).1, clock_pow_eq_boost, ← formK_boostK B hc, boostK_boostK, inv_pow, mul_inv_cancel₀ hc,
    boostK_one]

theorem units_AB : ∀ u ∈ GoldenIcosian.units, Ico.A (toIco u) = 4 ∧ Ico.B (toIco u) = 0 := by decide +kernel

/-- **The 240 roots of `E8` are two points of the plane, one tick apart**: every root has `(par, perp) = (4, 4)` or the
boost of `(4, 4)` by `φ⁻²`, the pair `(4φ², 4φ⁻²)`: the two 600-cells of the fold. -/
theorem roots_two_points (x : V) {v : Fin 8 → ℤ} (hv : v ∈ RH.E8Hodge.rootList) :
    lightCone x v = (x, 4, 4) ∨ lightCone x v = boostK (goldenRatio ^ 2)⁻¹ (x, 4, 4) := by
  have key : ∀ u ∈ GoldenIcosian.units, Ico.par (toIco u) = 4 ∧ Ico.perp (toIco u) = 4 := by
    intro u hu
    obtain ⟨hA, hB⟩ := units_AB u hu
    simp [Ico.par, Ico.perp, hA, hB]
  have hmem : (foldZ (toSRE v)).half ∈ GoldenIcosian.roots := fold_roots_perm.subset (List.mem_map_of_mem hv)
  simp only [GoldenIcosian.roots, List.mem_append, List.mem_map] at hmem
  rcases hmem with hu | ⟨u, hu, hEq⟩
  · left
    exact Prod.ext rfl (Prod.ext (key _ hu).1 (key _ hu).2)
  · right
    have e : icoOf v = Ico.up (toIco u) := by rw [icoOf, ← hEq]; rfl
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show Ico.par (icoOf v) = 4 / (goldenRatio ^ 2)⁻¹
      rw [e, Ico.par_up, (key u hu).1, div_inv_eq_mul, mul_comm]
    · show Ico.perp (icoOf v) = (goldenRatio ^ 2)⁻¹ * 4
      rw [e, Ico.perp_up, (key u hu).2, goldenConj_sq_eq]

end Clock

end RH.PlaneJoins.FieldPlane

#print axioms RH.PlaneJoins.FieldPlane.hypB_dualProd
#print axioms RH.PlaneJoins.FieldPlane.boostK_shearEK
#print axioms RH.PlaneJoins.FieldPlane.formK_stepK
#print axioms RH.PlaneJoins.FieldPlane.stepKInv_stepK
#print axioms RH.PlaneJoins.FieldPlane.stepK_stepKInv
#print axioms RH.PlaneJoins.FieldPlane.boostK_lorentz
#print axioms RH.PlaneJoins.FieldPlane.rat_case
#print axioms RH.PlaneJoins.FieldPlane.real_case
#print axioms RH.PlaneJoins.FieldPlane.base_stepK
#print axioms RH.PlaneJoins.FieldPlane.nbrIso_real
#print axioms RH.PlaneJoins.FieldPlane.shearEK_eichler
#print axioms RH.PlaneJoins.FieldPlane.clock_eq_boost
#print axioms RH.PlaneJoins.FieldPlane.clock_pow_eq_boost
#print axioms RH.PlaneJoins.FieldPlane.lightCone_form
#print axioms RH.PlaneJoins.FieldPlane.clock_length_boost
#print axioms RH.PlaneJoins.FieldPlane.clock_eq_boost_gold
#print axioms RH.PlaneJoins.FieldPlane.goldCone_real
#print axioms RH.PlaneJoins.FieldPlane.clock_rapidity
#print axioms RH.PlaneJoins.FieldPlane.clock_pow_rapidity
#print axioms RH.PlaneJoins.FieldPlane.clock_lorentz
#print axioms RH.PlaneJoins.FieldPlane.clock_wick
#print axioms RH.PlaneJoins.FieldPlane.clock_golden_element
#print axioms RH.PlaneJoins.FieldPlane.clock_hole
#print axioms RH.PlaneJoins.FieldPlane.e8_norm_plane
#print axioms RH.PlaneJoins.FieldPlane.e8_norm_tick
#print axioms RH.PlaneJoins.FieldPlane.roots_two_points
