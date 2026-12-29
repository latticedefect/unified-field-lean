import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.RankinPower

/-!
# The universal short Weierstrass curve over `U = {4A³ + 27B² ≠ 0}`

Tom, 2026-12-29: "build the universal curve for tau too".

* `disc k = 4A³ + 27B² ∈ k[A, B]`, `Coord k = k[A, B][1/Δ]`, `U k = Spec (Coord k)` over `Spec k`;
* `univCurve k = shortW A B : WeierstrassCurve (Coord k)`, the tree's `RH.TowerCancellation.shortW` at the coordinates;
  `univCurve_Δ`: its discriminant is `−16(4A³ + 27B²)`, and `univCurve_isElliptic`: it is elliptic once `2 ≠ 0` in `k`;
* `pointEquiv`: the `k`-algebra maps `Coord k → F` are the pairs `(a, b) ∈ F²` with `4a³ + 27b² ≠ 0`;
* `overHomEquiv`: the `F`-points of `U k` over `Spec k` (morphisms `Spec F ⟶ U k` in `Over (Spec k)`) are the `k`-algebra
  maps `Coord k → F`; `fibre`: the fibre of `univCurve k` at such a point, `fibre_eq`: it is `shortW (φ A) (φ B)`, elliptic for `2 ≠ 0`
  (`fibre_isElliptic`); `fibreAt`: the fibre at a scheme point;
* `cuspEquiv`: for `2, 3 ≠ 0` the discriminant curve `4a³ + 27b² = 0` is the image of `t ↦ (−3t², 2t³)`, a bijection
  `F ≃ {Δ = 0}`; **`card_points`**: `#{(a, b) : 4a³ + 27b² ≠ 0} = q² − q`; **`natCard_U`**: `#U(F) = q² − q`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial
open RH.TowerCancellation

universe u

namespace RH.WeilFamily

/-! ## The surface and the curve -/

section Curve

variable (k : Type u) [Field k]

/-- The discriminant form `Δ = 4A³ + 27B² ∈ k[A, B]`. -/
def disc : MvPolynomial (Fin 2) k := 4 * X 0 ^ 3 + 27 * X 1 ^ 2

/-- The coordinate ring `k[A, B][1/Δ]` of `U = {4A³ + 27B² ≠ 0}`. -/
abbrev Coord : Type u := Localization.Away (disc k)

/-- The coordinate `A` on `U`. -/
def coordA : Coord k := algebraMap (MvPolynomial (Fin 2) k) (Coord k) (X 0)

/-- The coordinate `B` on `U`. -/
def coordB : Coord k := algebraMap (MvPolynomial (Fin 2) k) (Coord k) (X 1)

/-- **The universal short Weierstrass curve** `y² = x³ + A x + B` over `k[A, B][1/Δ]`. -/
def univCurve : WeierstrassCurve (Coord k) := shortW (coordA k) (coordB k)

/-- **The surface `U = Spec k[A, B][1/Δ]` over `Spec k`.** -/
def U : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Coord k))))

theorem disc_coord : 4 * coordA k ^ 3 + 27 * coordB k ^ 2 =
    algebraMap (MvPolynomial (Fin 2) k) (Coord k) (disc k) := by
  simp [coordA, coordB, disc, map_add, map_mul, map_pow, map_ofNat]

/-- `4A³ + 27B²` is a unit on `U`. -/
theorem isUnit_disc : IsUnit (4 * coordA k ^ 3 + 27 * coordB k ^ 2) := by
  rw [disc_coord]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The discriminant of the universal curve is `−16(4A³ + 27B²)`. -/
theorem univCurve_Δ : (univCurve k).Δ = -16 * (4 * coordA k ^ 3 + 27 * coordB k ^ 2) := by
  simp only [univCurve, shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- **The universal curve is elliptic** when `2 ≠ 0` in `k`: `Δ = −16(4A³ + 27B²)` is a unit on `U`. -/
theorem univCurve_isElliptic (h2 : (2 : k) ≠ 0) : (univCurve k).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, univCurve_Δ]
  refine IsUnit.mul ?_ (isUnit_disc k)
  have h16 : (-16 : k) ≠ 0 := by
    have : (-16 : k) = -(2 ^ 4) := by norm_num
    rw [this, neg_ne_zero]
    exact pow_ne_zero 4 h2
  have : (-16 : Coord k) = algebraMap k (Coord k) (-16) := by rw [map_neg, map_ofNat]
  rw [this]
  exact (isUnit_iff_ne_zero.2 h16).map _

end Curve

/-! ## Points -/

section Points

variable (k : Type u) [Field k] (F : Type u) [Field F] [Algebra k F]

/-- The pairs `(a, b) ∈ F²` with `4a³ + 27b² ≠ 0`. -/
abbrev Pairs : Type u := {ab : F × F // 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0}

theorem aeval_disc (a b : F) : MvPolynomial.aeval ![a, b] (disc k) = 4 * a ^ 3 + 27 * b ^ 2 := by
  simp [disc]

/-- The `k`-algebra map `Coord k → F` sending `(A, B)` to `(a, b)`. -/
def ofPair (ab : Pairs F) : Coord k →ₐ[k] F :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (disc k)) (f := MvPolynomial.aeval ![ab.1.1, ab.1.2]) (by
    rintro ⟨y, n, rfl⟩
    simp only [map_pow, aeval_disc]
    exact (isUnit_iff_ne_zero.2 ab.2).pow n)

theorem ofPair_apply_algebraMap (ab : Pairs F) (P : MvPolynomial (Fin 2) k) :
    ofPair k F ab (algebraMap (MvPolynomial (Fin 2) k) (Coord k) P) = MvPolynomial.aeval ![ab.1.1, ab.1.2] P := by
  simp [ofPair, IsLocalization.lift_eq]

theorem ofPair_A (ab : Pairs F) : ofPair k F ab (coordA k) = ab.1.1 := by
  rw [coordA, ofPair_apply_algebraMap]; simp

theorem ofPair_B (ab : Pairs F) : ofPair k F ab (coordB k) = ab.1.2 := by
  rw [coordB, ofPair_apply_algebraMap]; simp

/-- The pair `(φ A, φ B)` of a `k`-algebra map `φ : Coord k → F`. -/
def toPair (φ : Coord k →ₐ[k] F) : Pairs F :=
  ⟨(φ (coordA k), φ (coordB k)), by
    have h := ((isUnit_disc k).map φ).ne_zero
    simpa [map_add, map_mul, map_pow, map_ofNat] using h⟩

/-- **The points of `U` as pairs**: `k`-algebra maps `k[A, B][1/Δ] → F` are the `(a, b) ∈ F²` with `4a³ + 27b² ≠ 0`. -/
def pointEquiv : (Coord k →ₐ[k] F) ≃ Pairs F where
  toFun := toPair k F
  invFun := ofPair k F
  left_inv φ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (disc k))
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change ofPair k F (toPair k F φ) (coordA k) = φ (coordA k)
      rw [ofPair_A]; rfl
    · change ofPair k F (toPair k F φ) (coordB k) = φ (coordB k)
      rw [ofPair_B]; rfl
  right_inv ab := by
    apply Subtype.ext
    simp [toPair, ofPair_A, ofPair_B]

/-- `Spec F` over `Spec k`. -/
abbrev specPt : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k F)))

/-- The underlying morphism of schemes `Spec F ⟶ Spec k[A, B][1/Δ]` of a point of `U`. -/
def homLeft (g : specPt k F ⟶ U k) : Spec (.of F) ⟶ Spec (.of (Coord k)) := g.left

/-- **The `F`-points of the scheme `U` over `Spec k` are the `k`-algebra maps `k[A, B][1/Δ] → F`** (`Spec` is fully
faithful: `Spec.preimage`, `Spec.map_injective`). -/
def overHomEquiv : (specPt k F ⟶ U k) ≃ (Coord k →ₐ[k] F) where
  toFun g :=
    { (Spec.preimage (homLeft k F g)).hom with
      commutes' := fun r => by
        have hw : homLeft k F g ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Coord k))) =
            Spec.map (CommRingCat.ofHom (algebraMap k F)) := Over.w g
        have h : Spec.map (CommRingCat.ofHom (algebraMap k (Coord k)) ≫ Spec.preimage (homLeft k F g)) =
            Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
          rw [Spec.map_comp, Spec.map_preimage]; exact hw
        have := congrArg (fun f => f.hom r) (Spec.map_injective h)
        simpa using this }
  invFun φ := Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext r
    simp)
  left_inv g := by
    ext1
    change Spec.map (Spec.preimage (homLeft k F g)) = homLeft k F g
    exact Spec.map_preimage _
  right_inv φ := by
    apply AlgHom.ext
    intro x
    change (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom x = φ x
    rw [Spec.preimage_map]
    rfl

/-- The fibre of the universal curve at a point `φ : k[A, B][1/Δ] → F` of `U`. -/
def fibre (φ : Coord k →ₐ[k] F) : WeierstrassCurve F := (univCurve k).map φ.toRingHom

/-- **The fibre at `φ` is `y² = x³ + φ(A) x + φ(B)`.** -/
theorem fibre_eq (φ : Coord k →ₐ[k] F) : fibre k F φ = shortW (φ (coordA k)) (φ (coordB k)) := by
  simp [fibre, univCurve, shortW, WeierstrassCurve.map]

/-- The fibre at the point `(a, b)` is `shortW a b`. -/
theorem fibre_ofPair (ab : Pairs F) : fibre k F (ofPair k F ab) = shortW ab.1.1 ab.1.2 := by
  rw [fibre_eq, ofPair_A, ofPair_B]

/-- Every fibre is elliptic when `2 ≠ 0` in `F`. -/
theorem fibre_isElliptic (h2 : (2 : F) ≠ 0) (φ : Coord k →ₐ[k] F) : (fibre k F φ).IsElliptic := by
  rw [fibre_eq]
  exact RH.RankinPower.isElliptic_shortW h2 _ _ (toPair k F φ).2

/-- The fibre as a base change: for any `Coord k`-algebra `F`, `univCurve.baseChange F = shortW (A|_F) (B|_F)`. -/
theorem baseChange_univCurve (F' : Type u) [CommRing F'] [Algebra (Coord k) F'] :
    (univCurve k).baseChange F' = shortW (algebraMap (Coord k) F' (coordA k)) (algebraMap (Coord k) F' (coordB k)) := by
  simp [WeierstrassCurve.baseChange, univCurve, shortW, WeierstrassCurve.map]

/-- The fibre of the universal curve over a scheme point `u : Spec F ⟶ U` over `Spec k`. -/
def fibreAt (u : specPt k F ⟶ U k) : WeierstrassCurve F := fibre k F (overHomEquiv k F u)

end Points

/-! ## The count -/

section Count

variable {F : Type*} [Field F]

theorem twentyseven_ne_zero (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := by
  have : (27 : F) = 3 ^ 3 := by norm_num
  rw [this]; exact pow_ne_zero 3 h3

/-- **The discriminant curve `4a³ + 27b² = 0` is the cuspidal cubic `t ↦ (−3t², 2t³)`**, a bijection from `F` when
`2, 3 ≠ 0`; the inverse is `(a, b) ↦ −3b/(2a)` (and `(0, 0) ↦ 0`). -/
def cuspEquiv [DecidableEq F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    F ≃ {ab : F × F // 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0} where
  toFun t := ⟨(-3 * t ^ 2, 2 * t ^ 3), by ring⟩
  invFun ab := if ab.1.1 = 0 then 0 else -3 * ab.1.2 / (2 * ab.1.1)
  left_inv t := by
    by_cases ht : t = 0
    · simp [ht]
    · have h : (-3 * t ^ 2 : F) ≠ 0 := mul_ne_zero (neg_ne_zero.2 h3) (pow_ne_zero 2 ht)
      simp only [h, if_false]
      field_simp
  right_inv := by
    rintro ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    by_cases ha : a = 0
    · have hb : b = 0 := by
        subst ha
        have h0 : 27 * b ^ 2 = 0 := by simpa using hab
        exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h0).resolve_left (twentyseven_ne_zero h3))
      simp [ha, hb]
    · simp only [ha, if_false]
      have hab' : 4 * a ^ 3 + 27 * b ^ 2 = 0 := hab
      refine Prod.ext ?_ ?_
      · simp only
        field_simp
        linear_combination -hab'
      · simp only
        field_simp
        linear_combination (-b) * hab'

/-- **`#{(a, b) ∈ F² : 4a³ + 27b² ≠ 0} = q² − q`** for `2, 3 ≠ 0` in `F`: the discriminant curve has `q` points. -/
theorem card_points [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Fintype.card (Pairs F) = Fintype.card F ^ 2 - Fintype.card F := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod, ← Fintype.card_congr (cuspEquiv h2 h3), sq]

end Count

section SchemeCount

variable (k : Type u) [Field k] (F : Type u) [Field F] [Algebra k F] [Finite F]

/-- **`#U(F) = q² − q`**: the `F`-points of the scheme `U` over `Spec k`, for `2, 3 ≠ 0` in `F`. -/
theorem natCard_U (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (specPt k F ⟶ U k) = Nat.card F ^ 2 - Nat.card F := by
  classical
  have := Fintype.ofFinite F
  rw [Nat.card_congr ((overHomEquiv k F).trans (pointEquiv k F)), Nat.card_eq_fintype_card,
    card_points h2 h3, Nat.card_eq_fintype_card]

end SchemeCount

end RH.WeilFamily
