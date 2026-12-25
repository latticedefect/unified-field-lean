import Mathlib
import Vendor.Whole.Dec24.D16Rung.TwoNeighbours
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka

/-!
# `E8 ⊕ E8` and `D16⁺` are one lattice at rank 18

Tom, 2026-12-24: "so if my dimension reduction folding just string compactification?", then "Write the join": state and
prove `E8 ⊕ E8` and `D16⁺` as one rank-18 lattice, beside `D16Rung`.

`RH.D16Rung.d16_not_e8e8` says the two rank-16 lattices are different. This file proves that they become the same lattice
once a hyperbolic plane `U` is added, and that this is what a Kneser neighbour is, for every even lattice and every prime.

**The plane.** `V ⊕ U` is `V × ℚ × ℚ` with the form `B(x, x') + a b' + b a'` (`formU`): `e = (0, 1, 0)` and `f = (0, 0, 1)`
are null and pair to 1. It is the plane of `RH.WallLattice.split_gram` (`δ`, `dual`), of `RH.E8Hodge.U2` and of
`RH.GrossKeatingHeight.hyp`. `A ⊕ U` is `plusU A`: a vector of `A` and two integers. In the coordinates `a + b`, `a − b` the plane
is Lorentzian (`formU_lorentz`).

**Three moves.** `shearE w` and `shearF u` are the shears along the two null directions (Eichler's maps), and `boostU c` is
`(a, b) ↦ (a / c, c b)`. Each keeps the form (`formU_shearE`, `formU_shearF`, `formU_boostU`), and `boostU c` is the
Lorentz boost with `cosh = (c + 1/c)/2`, `sinh = (c − 1/c)/2` (`boostU_lorentz`): rapidity `log c` (`boost_rapidity`).

**The theorem** (`map_nbrIso`, `map_nbrIsoInv`, and for the tree's Kneser steps `kneser_plane`). Let `L` be integral and
even for a symmetric form `B`, `p ≠ 0`, `v ∈ L` with `B(v, v) = 2p²z`, and `y ∈ L` with `B(y, v) = 1 + p t`. Let
`L' = {x ∈ L : B(x, v) ∈ pℤ} + ℤ v/p` be Kneser's neighbour (`RH.AbsoluteShtuka.kneserL'`). Then

  `nbrIso = shearE (v/p) ∘ boostU p ∘ shearF y`

is an isometry of `V ⊕ U` that carries `L' ⊕ U` onto `L ⊕ U`, with inverse `nbrIsoInv`. So a step of the neighbour walk at
`p` is a boost of rapidity `log p` in the plane, between two shears: the first by the line `v/p`, the second by its dual
`y`. No property of `p` beyond `p ≠ 0` enters, and `L` need not be unimodular.

**Rank 18** (`e8e8_d16_rank18`, `e8e8_d16_one_lattice`). At `p = 2`, `RH.D16Rung.nbr2_v2` says the neighbour of `E8 ⊕ E8`
along `v = 2g` is `D16⁺` itself, so one explicit isometry of `ℚ¹⁶ ⊕ U` carries `D16⁺ ⊕ U` onto `E8 ⊕ E8 ⊕ U`: two classes
at rank 16, one lattice at rank 18 (the even unimodular lattice of signature `(17, 1)`). At every odd prime the
`D16⁺`-neighbour of `RH.D16Rung.exists_d16_neighbour` gives the same identification with boost `p`
(`e8e8_d16_rank18_odd`), and for Construction A of any self-orthogonal doubly-even code every neighbour along a nonzero
isotropic line does (`nbrOf_plane`, `nbrOf_plane_of_lift`). At rank 8, every Kneser step of `E8`
(`RH.AbsoluteShtuka.e8Kneser`) is such a map on `E8 ⊕ U`, the wall lattice of `RH.WallLattice` (`e8_plane`).

Why it is here: `RH.WLevel.B16` carries `U ⊕ (E8 ⊕ E8)(−1)` as a real form and says in words that `D16⁺` has the same one.
This is the statement over `ℤ`. Read in string language (a reading, not proved here): `U` is the momentum and winding
lattice of one circle, `boostU p` changes its radius by the factor `p`, the shears are Wilson lines, and the statement is
the equivalence of the two heterotic strings on a circle (Ginsparg, Phys. Rev. D 35 (1987) 648; Narain–Sarmadi–Witten,
Nucl. Phys. B 279 (1987) 369). An integral matrix for the rank-18 identification is given in Plamadeala–Mulligan–Nayak,
arXiv:1304.0772 (cited from its abstract and text, not checked here); it is not used.

Not here: that the rank-18 lattice is unique in its genus; the same statement at rank 26 for the Niemeier lattices
(the theorem above applies to each neighbour step, the steps are not built here); any identification of this `U` with a
physical circle.
-/

set_option autoImplicit false

namespace RH.D16Rung

open Matrix RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder

/-! ## 1. A lattice plus the plane `U` -/

section Plane

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)

/-- The form of `V ⊕ U`: `B(x, x') + a b' + b a'`. The plane has the null directions `e = (0, 1, 0)` and `f = (0, 0, 1)`,
which pair to 1. -/
def formU (X Y : V × ℚ × ℚ) : ℚ := B X.1 Y.1 + (X.2.1 * Y.2.2 + X.2.2 * Y.2.1)

/-- The integers in `ℚ`. -/
def intQ : AddSubgroup ℚ := (Int.castAddHom ℚ).range

theorem mem_intQ {q : ℚ} : q ∈ intQ ↔ ∃ z : ℤ, (z : ℚ) = q := by
  unfold intQ
  exact AddMonoidHom.mem_range

/-- `A ⊕ U`: a vector of `A` and two integers on the null directions. -/
def plusU (A : AddSubgroup V) : AddSubgroup (V × ℚ × ℚ) := A.prod (intQ.prod intQ)

omit [Module ℚ V] in
theorem mem_plusU {A : AddSubgroup V} {X : V × ℚ × ℚ} :
    X ∈ plusU A ↔ X.1 ∈ A ∧ (∃ a : ℤ, (a : ℚ) = X.2.1) ∧ ∃ b : ℤ, (b : ℚ) = X.2.2 := by
  rw [plusU, AddSubgroup.mem_prod, AddSubgroup.mem_prod, mem_intQ, mem_intQ]

/-- **In the coordinates `a + b`, `a − b` the plane is Lorentzian**: `a b' + b a' = ½ (s s' − τ τ')`. -/
theorem formU_lorentz (X Y : V × ℚ × ℚ) :
    formU B X Y = B X.1 Y.1 + ((X.2.1 + X.2.2) * (Y.2.1 + Y.2.2) - (X.2.1 - X.2.2) * (Y.2.1 - Y.2.2)) / 2 := by
  unfold formU
  ring

/-- **The shear along `e` by `w`**: `(x, a, b) ↦ (x + b w, a − B(x, w) − b B(w, w)/2, b)`. -/
def shearE (w : V) : (V × ℚ × ℚ) →ₗ[ℚ] (V × ℚ × ℚ) where
  toFun X := (X.1 + X.2.2 • w, X.2.1 - B X.1 w - X.2.2 * (B w w / 2), X.2.2)
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.snd_add]
      module
    · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring
    · simp only [Prod.snd_add]
  map_smul' c X := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, RingHom.id_apply]

/-- **The shear along `f` by `u`**: `(x, a, b) ↦ (x + a u, a, b − B(x, u) − a B(u, u)/2)`. -/
def shearF (u : V) : (V × ℚ × ℚ) →ₗ[ℚ] (V × ℚ × ℚ) where
  toFun X := (X.1 + X.2.1 • u, X.2.1, X.2.2 - B X.1 u - X.2.1 * (B u u / 2))
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.snd_add]
      module
    · simp only [Prod.fst_add, Prod.snd_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring
  map_smul' c X := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

/-- **The boost of the plane by `c`**: `(x, a, b) ↦ (x, a / c, c b)`. -/
def boostU (c : ℚ) : (V × ℚ × ℚ) →ₗ[ℚ] (V × ℚ × ℚ) where
  toFun X := (X.1, X.2.1 / c, c * X.2.2)
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add]
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
    · simp only [Prod.snd_add]
      ring
  map_smul' a X := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, RingHom.id_apply]
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
      ring

theorem shearE_apply (w x : V) (a b : ℚ) :
    shearE B w (x, a, b) = (x + b • w, a - B x w - b * (B w w / 2), b) := rfl

theorem shearF_apply (u x : V) (a b : ℚ) :
    shearF B u (x, a, b) = (x + a • u, a, b - B x u - a * (B u u / 2)) := rfl

theorem boostU_apply (c : ℚ) (x : V) (a b : ℚ) : boostU c (x, a, b) = (x, a / c, c * b) := rfl

/-- The shear along `e` keeps the form. -/
theorem formU_shearE (hB : ∀ x y, B x y = B y x) (w : V) (X Y : V × ℚ × ℚ) :
    formU B (shearE B w X) (shearE B w Y) = formU B X Y := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨x', a', b'⟩ := Y
  simp only [shearE_apply, formU, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hB w x']
  ring

/-- The shear along `f` keeps the form. -/
theorem formU_shearF (hB : ∀ x y, B x y = B y x) (u : V) (X Y : V × ℚ × ℚ) :
    formU B (shearF B u X) (shearF B u Y) = formU B X Y := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨x', a', b'⟩ := Y
  simp only [shearF_apply, formU, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hB u x']
  ring

/-- The boost keeps the form. -/
theorem formU_boostU {c : ℚ} (hc : c ≠ 0) (X Y : V × ℚ × ℚ) :
    formU B (boostU c X) (boostU c Y) = formU B X Y := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨x', a', b'⟩ := Y
  simp only [boostU_apply, formU]
  field_simp

/-- **The boost is a Lorentz boost**: on `s = a + b`, `τ = a − b` it is the matrix with `cosh = (c + 1/c)/2` and
`sinh = (c − 1/c)/2`. -/
theorem boostU_lorentz {c : ℚ} (hc : c ≠ 0) (X : V × ℚ × ℚ) :
    (boostU c X).2.1 + (boostU c X).2.2 =
        (c + c⁻¹) / 2 * (X.2.1 + X.2.2) - (c - c⁻¹) / 2 * (X.2.1 - X.2.2) ∧
      (boostU c X).2.1 - (boostU c X).2.2 =
        (c + c⁻¹) / 2 * (X.2.1 - X.2.2) - (c - c⁻¹) / 2 * (X.2.1 + X.2.2) := by
  obtain ⟨x, a, b⟩ := X
  simp only [boostU_apply]
  constructor <;> field_simp <;> ring

/-- **Its rapidity is `log c`.** -/
theorem boost_rapidity {c : ℝ} (hc : 0 < c) :
    Real.cosh (Real.log c) = (c + c⁻¹) / 2 ∧ Real.sinh (Real.log c) = (c - c⁻¹) / 2 :=
  ⟨Real.cosh_log hc, Real.sinh_log hc⟩

theorem shearE_neg (w : V) (X : V × ℚ × ℚ) : shearE B (-w) (shearE B w X) = X := by
  obtain ⟨x, a, b⟩ := X
  simp only [shearE_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show x + b • w + b • -w = x
    module
  · show a - B x w - b * (B w w / 2) - B (x + b • w) (-w) - b * (B (-w) (-w) / 2) = a
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem shearE_neg' (w : V) (X : V × ℚ × ℚ) : shearE B w (shearE B (-w) X) = X := by
  have h := shearE_neg B (-w) X
  rwa [neg_neg] at h

theorem shearF_neg (u : V) (X : V × ℚ × ℚ) : shearF B (-u) (shearF B u X) = X := by
  obtain ⟨x, a, b⟩ := X
  simp only [shearF_apply]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show x + a • u + a • -u = x
    module
  · show b - B x u - a * (B u u / 2) - B (x + a • u) (-u) - a * (B (-u) (-u) / 2) = b
    simp only [map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem shearF_neg' (u : V) (X : V × ℚ × ℚ) : shearF B u (shearF B (-u) X) = X := by
  have h := shearF_neg B (-u) X
  rwa [neg_neg] at h

theorem boostU_inv {c : ℚ} (hc : c ≠ 0) (X : V × ℚ × ℚ) : boostU c⁻¹ (boostU c X) = X := by
  obtain ⟨x, a, b⟩ := X
  simp only [boostU_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show a / c / c⁻¹ = a
    field_simp
  · show c⁻¹ * (c * b) = b
    field_simp

theorem boostU_inv' {c : ℚ} (hc : c ≠ 0) (X : V × ℚ × ℚ) : boostU c (boostU c⁻¹ X) = X := by
  have h := boostU_inv (inv_ne_zero hc) X
  rwa [inv_inv] at h

/-- **The map of a neighbour step**: the shear by `y`, the boost by `p`, the shear by `v / p`. -/
def nbrIso (p : ℚ) (v y : V) : (V × ℚ × ℚ) →ₗ[ℚ] (V × ℚ × ℚ) :=
  shearE B (p⁻¹ • v) ∘ₗ boostU p ∘ₗ shearF B y

/-- Its inverse. -/
def nbrIsoInv (p : ℚ) (v y : V) : (V × ℚ × ℚ) →ₗ[ℚ] (V × ℚ × ℚ) :=
  shearF B (-y) ∘ₗ boostU p⁻¹ ∘ₗ shearE B (-(p⁻¹ • v))

/-- The map of a neighbour step keeps the form. -/
theorem formU_nbrIso (hB : ∀ x y, B x y = B y x) {p : ℚ} (hp : p ≠ 0) (v y : V) (X Y : V × ℚ × ℚ) :
    formU B (nbrIso B p v y X) (nbrIso B p v y Y) = formU B X Y := by
  simp only [nbrIso, LinearMap.comp_apply]
  rw [formU_shearE B hB, formU_boostU B hp, formU_shearF B hB]

/-- So does its inverse. -/
theorem formU_nbrIsoInv (hB : ∀ x y, B x y = B y x) {p : ℚ} (hp : p ≠ 0) (v y : V) (X Y : V × ℚ × ℚ) :
    formU B (nbrIsoInv B p v y X) (nbrIsoInv B p v y Y) = formU B X Y := by
  simp only [nbrIsoInv, LinearMap.comp_apply]
  rw [formU_shearF B hB, formU_boostU B (inv_ne_zero hp), formU_shearE B hB]

theorem nbrIsoInv_nbrIso {p : ℚ} (hp : p ≠ 0) (v y : V) (X : V × ℚ × ℚ) :
    nbrIsoInv B p v y (nbrIso B p v y X) = X := by
  simp only [nbrIso, nbrIsoInv, LinearMap.comp_apply]
  rw [shearE_neg, boostU_inv hp, shearF_neg]

theorem nbrIso_nbrIsoInv {p : ℚ} (hp : p ≠ 0) (v y : V) (X : V × ℚ × ℚ) :
    nbrIso B p v y (nbrIsoInv B p v y X) = X := by
  simp only [nbrIso, nbrIsoInv, LinearMap.comp_apply]
  rw [shearF_neg', boostU_inv' hp, shearE_neg']

/-- The map of a neighbour step in closed form. -/
theorem nbrIso_apply {p : ℚ} (hp : p ≠ 0) (v y x : V) (a b : ℚ) :
    nbrIso B p v y (x, a, b) =
      (x + a • y + (b - B x y - a * (B y y / 2)) • v,
        p⁻¹ * (a - B x v - a * B y v - (b - B x y - a * (B y y / 2)) * (B v v / 2)),
        p * (b - B x y - a * (B y y / 2))) := by
  simp only [nbrIso, LinearMap.comp_apply, shearF_apply, boostU_apply, shearE_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show x + a • y + (p * (b - B x y - a * (B y y / 2))) • p⁻¹ • v = x + a • y + (b - B x y - a * (B y y / 2)) • v
    rw [smul_smul, mul_comm p, mul_inv_cancel_right₀ hp]
  · show a / p - B (x + a • y) (p⁻¹ • v) - p * (b - B x y - a * (B y y / 2)) * (B (p⁻¹ • v) (p⁻¹ • v) / 2) =
      p⁻¹ * (a - B x v - a * B y v - (b - B x y - a * (B y y / 2)) * (B v v / 2))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    ring

variable {B}

/-- **A neighbour plus the plane goes into the lattice plus the plane.** -/
theorem nbrIso_mem (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hint : IsIntegral B L) (hev : IsEven B L)
    {p : ℕ} (hp : p ≠ 0) {v y : V} (hv : v ∈ L) (hy : y ∈ L) {t z : ℤ} (hyv : B y v = 1 + p * t)
    (hvv : B v v = 2 * p ^ 2 * z) {X : V × ℚ × ℚ} (hX : X ∈ plusU (kneserL' B L p v)) :
    nbrIso B p v y X ∈ plusU L := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨x, a', b'⟩ := X
  obtain ⟨hx, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_plusU.1 hX
  dsimp only at hx ha hb
  subst ha hb
  have hx' : x ∈ kneserM B L p v ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • v) := hx
  obtain ⟨m, hm, u, hu, rfl⟩ := AddSubgroup.mem_sup.1 hx'
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hu
  obtain ⟨hmL, j, hj⟩ := hm
  obtain ⟨β, hβ⟩ := hint m hmL y hy
  obtain ⟨e, he⟩ := hev y hy
  have hvy : B v y = 1 + p * t := by rw [hB, hyv]
  have hxy : B (m + k • (p : ℚ)⁻¹ • v) y = β + k * ((p : ℚ)⁻¹ * (1 + p * t)) := by
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hβ, hvy,
      zsmul_eq_mul, smul_eq_mul]
  have hxv : B (m + k • (p : ℚ)⁻¹ • v) v = p * j + k * ((p : ℚ)⁻¹ * (2 * p ^ 2 * z)) := by
    rw [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hj, hvv,
      zsmul_eq_mul, smul_eq_mul]
  have hb₁ : (b : ℚ) - B (m + k • (p : ℚ)⁻¹ • v) y - a * (B y y / 2) =
      ((b - β - k * t - a * e : ℤ) : ℚ) - k * (p : ℚ)⁻¹ := by
    rw [hxy, he]
    push_cast
    field_simp
    ring
  rw [nbrIso_apply B hp', hb₁]
  refine mem_plusU.2 ⟨?_, ⟨-j - k * z - a * t - p * (b - β - k * t - a * e) * z, ?_⟩,
    ⟨p * (b - β - k * t - a * e) - k, ?_⟩⟩
  · have h : m + k • (p : ℚ)⁻¹ • v + (a : ℚ) • y + (((b - β - k * t - a * e : ℤ) : ℚ) - k * (p : ℚ)⁻¹) • v =
        m + a • y + (b - β - k * t - a * e) • v := by
      rw [← Int.cast_smul_eq_zsmul ℚ k, ← Int.cast_smul_eq_zsmul ℚ a,
        ← Int.cast_smul_eq_zsmul ℚ (b - β - k * t - a * e)]
      module
    show m + k • (p : ℚ)⁻¹ • v + (a : ℚ) • y + (((b - β - k * t - a * e : ℤ) : ℚ) - k * (p : ℚ)⁻¹) • v ∈ L
    rw [h]
    exact L.add_mem (L.add_mem hmL (L.zsmul_mem hy a)) (L.zsmul_mem hv _)
  · show ((-j - k * z - a * t - p * (b - β - k * t - a * e) * z : ℤ) : ℚ) =
      (p : ℚ)⁻¹ * (a - B (m + k • (p : ℚ)⁻¹ • v) v - a * B y v -
        (((b - β - k * t - a * e : ℤ) : ℚ) - k * (p : ℚ)⁻¹) * (B v v / 2))
    rw [hxv, hyv, hvv]
    push_cast
    field_simp
    ring
  · show ((p * (b - β - k * t - a * e) - k : ℤ) : ℚ) =
      (p : ℚ) * (((b - β - k * t - a * e : ℤ) : ℚ) - k * (p : ℚ)⁻¹)
    push_cast
    field_simp

/-- **Every vector of the lattice plus the plane comes from the neighbour plus the plane.** -/
theorem exists_nbrIso_eq (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hint : IsIntegral B L) (hev : IsEven B L)
    {p : ℕ} (hp : p ≠ 0) {v y : V} (hv : v ∈ L) (hy : y ∈ L) {t z : ℤ} (hyv : B y v = 1 + p * t)
    (hvv : B v v = 2 * p ^ 2 * z) {Z : V × ℚ × ℚ} (hZ : Z ∈ plusU L) :
    ∃ X ∈ plusU (kneserL' B L p v), nbrIso B p v y X = Z := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨x, a', b'⟩ := Z
  obtain ⟨hx, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_plusU.1 hZ
  dsimp only at hx ha hb
  subst ha hb
  obtain ⟨γ, hγ⟩ := hint x hx v hv
  obtain ⟨β, hβ⟩ := hint x hx y hy
  obtain ⟨e, he⟩ := hev y hy
  have hvy : B v y = 1 + p * t := by rw [hB, hyv]
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = p * a + γ - b * p * z := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℤ, C = β - b * t - A * e := ⟨_, rfl⟩
  have hxy : B (x - (A : ℚ) • y - ((b : ℚ) * (p : ℚ)⁻¹) • v) y =
      β - A * (2 * e) - b * (p : ℚ)⁻¹ * (1 + p * t) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hβ, he, hvy, smul_eq_mul, smul_eq_mul]
  have hxv : B (x - (A : ℚ) • y - ((b : ℚ) * (p : ℚ)⁻¹) • v) v =
      γ - A * (1 + p * t) - b * (p : ℚ)⁻¹ * (2 * p ^ 2 * z) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hγ, hyv, hvv, smul_eq_mul, smul_eq_mul]
  have hb₁ : (C : ℚ) - B (x - (A : ℚ) • y - ((b : ℚ) * (p : ℚ)⁻¹) • v) y - (A : ℚ) * (B y y / 2) =
      b * (p : ℚ)⁻¹ := by
    rw [hxy, he, hC]
    push_cast
    field_simp
    ring
  refine ⟨(x - (A : ℚ) • y - ((b : ℚ) * (p : ℚ)⁻¹) • v, (A : ℚ), (C : ℚ)),
    mem_plusU.2 ⟨?_, ⟨A, rfl⟩, ⟨C, rfl⟩⟩, ?_⟩
  · show x - (A : ℚ) • y - ((b : ℚ) * (p : ℚ)⁻¹) • v ∈
      kneserM B L p v ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • v)
    refine AddSubgroup.mem_sup.2 ⟨x - A • y, ⟨L.sub_mem hx (L.zsmul_mem hy A), -a + b * z - A * t, ?_⟩,
      (-b) • (p : ℚ)⁻¹ • v, AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) _, ?_⟩
    · rw [map_sub, LinearMap.sub_apply, map_zsmul, LinearMap.smul_apply, hγ, hyv, zsmul_eq_mul, hA]
      push_cast
      ring
    · rw [← Int.cast_smul_eq_zsmul ℚ A, ← Int.cast_smul_eq_zsmul ℚ (-b)]
      push_cast
      module
  · rw [nbrIso_apply B hp', hb₁]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show x - (A : ℚ) • y - ((b : ℚ) * (p : ℚ)⁻¹) • v + (A : ℚ) • y + ((b : ℚ) * (p : ℚ)⁻¹) • v = x
      module
    · show (p : ℚ)⁻¹ * ((A : ℚ) - B (x - (A : ℚ) • y - ((b : ℚ) * (p : ℚ)⁻¹) • v) v - (A : ℚ) * B y v -
        (b : ℚ) * (p : ℚ)⁻¹ * (B v v / 2)) = a
      rw [hxv, hyv, hvv, hA]
      push_cast
      field_simp
      ring
    · show (p : ℚ) * ((b : ℚ) * (p : ℚ)⁻¹) = b
      field_simp

/-- **A neighbour is the same lattice after the plane is added.** `L` integral and even for a symmetric `B`, `p ≠ 0`,
`v ∈ L` with `B(v, v) = 2p²z`, `y ∈ L` with `B(y, v) = 1 + p t`: the map `nbrIso` carries `L' ⊕ U` onto `L ⊕ U`. -/
theorem map_nbrIso (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hint : IsIntegral B L) (hev : IsEven B L)
    {p : ℕ} (hp : p ≠ 0) {v y : V} (hv : v ∈ L) (hy : y ∈ L) {t z : ℤ} (hyv : B y v = 1 + p * t)
    (hvv : B v v = 2 * p ^ 2 * z) :
    (plusU (kneserL' B L p v)).map (nbrIso B p v y).toAddMonoidHom = plusU L := by
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact nbrIso_mem hB hint hev hp hv hy hyv hvv hX
  · intro Z hZ
    obtain ⟨X, hX, rfl⟩ := exists_nbrIso_eq hB hint hev hp hv hy hyv hvv hZ
    exact ⟨X, hX, rfl⟩

/-- And its inverse carries `L ⊕ U` onto `L' ⊕ U`. -/
theorem map_nbrIsoInv (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hint : IsIntegral B L) (hev : IsEven B L)
    {p : ℕ} (hp : p ≠ 0) {v y : V} (hv : v ∈ L) (hy : y ∈ L) {t z : ℤ} (hyv : B y v = 1 + p * t)
    (hvv : B v v = 2 * p ^ 2 * z) :
    (plusU L).map (nbrIsoInv B p v y).toAddMonoidHom = plusU (kneserL' B L p v) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  apply le_antisymm
  · rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨X, hX, rfl⟩ := exists_nbrIso_eq hB hint hev hp hv hy hyv hvv hZ
    show nbrIsoInv B p v y (nbrIso B p v y X) ∈ _
    rw [nbrIsoInv_nbrIso B hp']
    exact hX
  · intro X hX
    exact ⟨nbrIso B p v y X, nbrIso_mem hB hint hev hp hv hy hyv hvv hX, nbrIsoInv_nbrIso B hp' v y X⟩

/-- **Every Kneser step is one lattice after the plane is added.** For the tree's `KneserData` (any even lattice over `ℚ`,
any prime): the map carries `L' ⊕ U` onto `L ⊕ U`, its inverse carries `L ⊕ U` onto `L' ⊕ U`, and both keep the form. -/
theorem kneser_plane (K : KneserData B) :
    (plusU K.L').map (nbrIso B K.p K.v K.y).toAddMonoidHom = plusU K.L ∧
      (plusU K.L).map (nbrIsoInv B K.p K.v K.y).toAddMonoidHom = plusU K.L' ∧
      (∀ X Y, formU B (nbrIso B K.p K.v K.y X) (nbrIso B K.p K.v K.y Y) = formU B X Y) ∧
      (∀ X Y, formU B (nbrIsoInv B K.p K.v K.y X) (nbrIsoInv B K.p K.v K.y Y) = formU B X Y) ∧
      (∀ X, nbrIsoInv B K.p K.v K.y (nbrIso B K.p K.v K.y X) = X) ∧
      ∀ X, nbrIso B K.p K.v K.y (nbrIsoInv B K.p K.v K.y X) = X := by
  obtain ⟨z, hz⟩ := K.hvv
  have hyv : B K.y K.v = 1 + K.p * ((0 : ℤ) : ℚ) := by rw [K.hyv]; push_cast; ring
  exact ⟨map_nbrIso K.symm K.integral K.even K.hp.ne_zero K.hv K.hy hyv hz,
    map_nbrIsoInv K.symm K.integral K.even K.hp.ne_zero K.hv K.hy hyv hz,
    formU_nbrIso B K.symm K.p_ne_zero K.v K.y, formU_nbrIsoInv B K.symm K.p_ne_zero K.v K.y,
    nbrIsoInv_nbrIso B K.p_ne_zero K.v K.y, nbrIso_nbrIsoInv B K.p_ne_zero K.v K.y⟩

variable (B)

/-- `A ⊕ U` and `A' ⊕ U` are isometric: a linear map of `V ⊕ U` keeps the form and carries one onto the other. -/
def IsIsomU (A A' : AddSubgroup V) : Prop :=
  ∃ f : (V × ℚ × ℚ) →ₗ[ℚ] (V × ℚ × ℚ),
    (∀ X Y, formU B (f X) (f Y) = formU B X Y) ∧ (plusU A).map f.toAddMonoidHom = plusU A'

variable {B}

theorem IsIsomU.trans {A A' A'' : AddSubgroup V} (h₁ : IsIsomU B A A') (h₂ : IsIsomU B A' A'') :
    IsIsomU B A A'' := by
  obtain ⟨f, hf, hfA⟩ := h₁
  obtain ⟨g, hg, hgA⟩ := h₂
  refine ⟨g ∘ₗ f, fun X Y => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, hf], ?_⟩
  rw [← hgA, ← hfA, AddSubgroup.map_map]
  rfl

end Plane

/-! ## 2. Construction A: the record's neighbours are Kneser's -/

section ConstrA

variable {n k : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)}

theorem halfDot_toQ (y y' : Fin n → ℤ) : halfDot n (toQ n y) (toQ n y') = ((y ⬝ᵥ y' : ℤ) : ℚ) / 2 := by
  rw [halfDot_apply, toQ_dot]

/-- Construction A of a self-orthogonal code is integral for `½ x · y`. -/
theorem latA_integral (horth : gen * genᵀ = 0) : IsIntegral (halfDot n) (latA gen) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
  obtain ⟨c, hc⟩ := constrA_even_dot gen horth hy hy'
  refine ⟨c, ?_⟩
  rw [halfDot_toQ, hc]
  push_cast
  ring

/-- Construction A of a doubly-even code is even for `½ x · y`. -/
theorem latA_even (hdbl : ∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y) : IsEven (halfDot n) (latA gen) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, hc⟩ := hdbl y hy
  refine ⟨c, ?_⟩
  rw [halfDot_toQ, hc]
  push_cast
  ring

/-- **At an odd prime the record's neighbour is Kneser's `L'` for `½ x · y`.** -/
theorem nbrOf_eq_kneserL' (horth : gen * genᵀ = 0) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {v : Fin n → ℤ}
    (hv : v ∈ constrA gen) : nbrOf gen p v = kneserL' (halfDot n) (latA gen) p (toQ n v) := by
  unfold nbrOf kneserL'
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hyv⟩, rfl⟩
    obtain ⟨c, hc⟩ := constrA_even_dot gen horth hy hv
    obtain ⟨d, rfl⟩ : (p : ℤ) ∣ c := p_dvd_of_dvd_two_mul hp2 (hc ▸ hyv)
    refine ⟨⟨y, hy, rfl⟩, d, ?_⟩
    rw [halfDot_toQ, hc]
    push_cast
    ring
  · rintro ⟨⟨y, hy, rfl⟩, d, hd⟩
    refine ⟨y, ⟨hy, 2 * d, ?_⟩, rfl⟩
    rw [halfDot_toQ] at hd
    have h : ((y ⬝ᵥ v : ℤ) : ℚ) = ((p * (2 * d) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h

/-- **At `p = 2` too**: `4 ∣ y · v` is `½ y · v ∈ 2ℤ`. -/
theorem nbr2_eq_kneserL' (gen : Matrix (Fin 8) (Fin 16) (ZMod 2)) (v : Fin 16 → ℤ) :
    nbr2 gen v = kneserL' (halfDot 16) (latA gen) 2 (toQ 16 v) := by
  unfold nbr2 kneserL'
  rw [Nat.cast_ofNat]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hy, c, hc⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, c, ?_⟩
    rw [halfDot_toQ, hc]
    push_cast
    ring
  · rintro ⟨⟨y, hy, rfl⟩, d, hd⟩
    refine ⟨y, ⟨hy, d, ?_⟩, rfl⟩
    rw [halfDot_toQ] at hd
    have h : ((y ⬝ᵥ v : ℤ) : ℚ) = ((4 * d : ℤ) : ℚ) := by
      push_cast at hd ⊢
      linarith
    exact_mod_cast h

/-- A vector that is not zero mod `p` has a dual in `2ℤⁿ` up to `p`: `y · v = 2 (1 + p t)`. -/
theorem exists_dual (gen : Matrix (Fin k) (Fin n) (ZMod 2)) {p : ℕ} [Fact p.Prime] {v : Fin n → ℤ}
    (hv : redModP n p v ≠ 0) : ∃ y ∈ constrA gen, ∃ t : ℤ, y ⬝ᵥ v = 2 * (1 + p * t) := by
  obtain ⟨i, hi⟩ : ∃ i, (v i : ZMod p) ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (((v i : ZMod p)⁻¹).val : ℤ) := ⟨_, rfl⟩
  have hcv : ((c * v i - 1 : ℤ) : ZMod p) = 0 := by
    rw [hc]
    push_cast
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hi, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hcv
  refine ⟨c • ((2 : ℤ) • Pi.single i 1), AddSubgroup.zsmul_mem _ (two_smul_mem gen _) c, t, ?_⟩
  rw [smul_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, smul_eq_mul, one_mul]
  linarith

/-- **A neighbour at an odd prime is the same lattice after the plane is added**, for Construction A of every
self-orthogonal doubly-even code: `v` in the lattice with `p² ∣ v · v`, and `y` in the lattice with
`y · v = 2 (1 + p t)`. -/
theorem nbrOf_plane (horth : gen * genᵀ = 0) (hdbl : ∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y) {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {v y : Fin n → ℤ} (hv : v ∈ constrA gen) (hvv : (p : ℤ) ^ 2 ∣ v ⬝ᵥ v) (hy : y ∈ constrA gen)
    {t : ℤ} (hyv : y ⬝ᵥ v = 2 * (1 + p * t)) :
    (plusU (nbrOf gen p v)).map (nbrIso (halfDot n) p (toQ n v) (toQ n y)).toAddMonoidHom = plusU (latA gen) ∧
      (plusU (latA gen)).map (nbrIsoInv (halfDot n) p (toQ n v) (toQ n y)).toAddMonoidHom =
        plusU (nbrOf gen p v) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcop : IsCoprime ((p : ℤ) ^ 2) ((2 : ℤ) ^ 2) :=
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp2)).pow
  obtain ⟨z, hz⟩ : (p : ℤ) ^ 2 * (2 : ℤ) ^ 2 ∣ v ⬝ᵥ v := hcop.mul_dvd hvv (by simpa using hdbl v hv)
  have hvv' : halfDot n (toQ n v) (toQ n v) = 2 * (p : ℚ) ^ 2 * z := by
    rw [halfDot_toQ, hz]
    push_cast
    ring
  have hyv' : halfDot n (toQ n y) (toQ n v) = 1 + (p : ℚ) * t := by
    rw [halfDot_toQ, hyv]
    push_cast
    ring
  rw [nbrOf_eq_kneserL' horth hp2 hv]
  exact ⟨map_nbrIso (halfDot_symm n) (latA_integral horth) (latA_even hdbl) hp0 ⟨v, hv, rfl⟩ ⟨y, hy, rfl⟩ hyv' hvv',
    map_nbrIsoInv (halfDot_symm n) (latA_integral horth) (latA_even hdbl) hp0 ⟨v, hv, rfl⟩ ⟨y, hy, rfl⟩ hyv' hvv'⟩

/-- **Along every nonzero isotropic line**: an admissible lift of a nonzero line has a dual, so its neighbour plus the
plane is the lattice plus the plane. -/
theorem nbrOf_plane_of_lift (horth : gen * genᵀ = 0) (hdbl : ∀ y ∈ constrA gen, (4 : ℤ) ∣ y ⬝ᵥ y) {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {vb : Fin n → ZMod p} (hvb : vb ≠ 0) {v : Fin n → ℤ} (h : IsLift gen p vb v) :
    ∃ y : Fin n → ℤ,
      (plusU (nbrOf gen p v)).map (nbrIso (halfDot n) p (toQ n v) (toQ n y)).toAddMonoidHom = plusU (latA gen) ∧
      (plusU (latA gen)).map (nbrIsoInv (halfDot n) p (toQ n v) (toQ n y)).toAddMonoidHom =
        plusU (nbrOf gen p v) := by
  obtain ⟨hv, ⟨a, ha, hav⟩, hvv⟩ := h
  have hne : redModP n p v ≠ 0 := by
    rw [hav]
    exact smul_ne_zero ha hvb
  obtain ⟨y, hy, t, hyv⟩ := exists_dual gen hne
  exact ⟨y, nbrOf_plane horth hdbl hp2 hv hvv hy hyv⟩

/-- An isometry of `ℚⁿ` gives one of `ℚⁿ ⊕ U`. -/
theorem IsIsom.toPlane {A A' : AddSubgroup (Fin n → ℚ)} (h : IsIsom A A') : IsIsomU (halfDot n) A A' := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨f.prodMap LinearMap.id, fun X Y => ?_, ?_⟩
  · simp only [formU, LinearMap.prodMap_apply, LinearMap.id_apply, halfDot_apply, hf]
  · ext Z
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨hX1, ha, hb⟩ := mem_plusU.1 hX
      exact mem_plusU.2 ⟨⟨X.1, hX1, rfl⟩, ha, hb⟩
    · intro hZ
      obtain ⟨⟨x, hx, hxe⟩, ha, hb⟩ := mem_plusU.1 hZ
      exact ⟨(x, Z.2), mem_plusU.2 ⟨hx, ha, hb⟩, Prod.ext hxe rfl⟩

end ConstrA

/-! ## 3. Rank 18 -/

theorem v2_mem : v2 ∈ constrA H2 := two_smul_mem H2 g2

theorem bh_dot_v2 : BH 0 ⬝ᵥ v2 = 2 := by decide +kernel

theorem v2_dot_v2 : v2 ⬝ᵥ v2 = 16 := by decide +kernel

/-- **`E8 ⊕ E8` and `D16⁺` are one lattice at rank 18.** The map of the neighbour step at `p = 2` along `v = 2g`, with dual
the first row of the certified basis of `E8 ⊕ E8`, is an isometry of `ℚ¹⁶ ⊕ U` that carries `D16⁺ ⊕ U` onto
`E8 ⊕ E8 ⊕ U`; its inverse carries `E8 ⊕ E8 ⊕ U` onto `D16⁺ ⊕ U`. -/
theorem e8e8_d16_rank18 :
    (plusU (latA d16Gen)).map (nbrIso (halfDot 16) 2 (toQ 16 v2) (toQ 16 (BH 0))).toAddMonoidHom =
        plusU (latA H2) ∧
      (plusU (latA H2)).map (nbrIsoInv (halfDot 16) 2 (toQ 16 v2) (toQ 16 (BH 0))).toAddMonoidHom =
        plusU (latA d16Gen) ∧
      (∀ X Y, formU (halfDot 16) (nbrIso (halfDot 16) 2 (toQ 16 v2) (toQ 16 (BH 0)) X)
        (nbrIso (halfDot 16) 2 (toQ 16 v2) (toQ 16 (BH 0)) Y) = formU (halfDot 16) X Y) ∧
      (∀ X Y, formU (halfDot 16) (nbrIsoInv (halfDot 16) 2 (toQ 16 v2) (toQ 16 (BH 0)) X)
        (nbrIsoInv (halfDot 16) 2 (toQ 16 v2) (toQ 16 (BH 0)) Y) = formU (halfDot 16) X Y) := by
  have hint : IsIntegral (halfDot 16) (latA H2) := latA_integral certH.horth
  have hev : IsEven (halfDot 16) (latA H2) := latA_even certH.hdbl
  have hyv : halfDot 16 (toQ 16 (BH 0)) (toQ 16 v2) = 1 + ((2 : ℕ) : ℚ) * ((0 : ℤ) : ℚ) := by
    rw [halfDot_toQ, bh_dot_v2]
    norm_num
  have hvv : halfDot 16 (toQ 16 v2) (toQ 16 v2) = 2 * ((2 : ℕ) : ℚ) ^ 2 * ((1 : ℤ) : ℚ) := by
    rw [halfDot_toQ, v2_dot_v2]
    norm_num
  have hy : toQ 16 (BH 0) ∈ latA H2 := ⟨BH 0, certH.row_mem 0, rfl⟩
  have hv : toQ 16 v2 ∈ latA H2 := ⟨v2, v2_mem, rfl⟩
  have h1 := map_nbrIso (halfDot_symm 16) hint hev (two_ne_zero) hv hy hyv hvv
  have h2 := map_nbrIsoInv (halfDot_symm 16) hint hev (two_ne_zero) hv hy hyv hvv
  rw [← nbr2_eq_kneserL', nbr2_v2, Nat.cast_ofNat] at h1 h2
  exact ⟨h1, h2, formU_nbrIso _ (halfDot_symm 16) two_ne_zero _ _,
    formU_nbrIsoInv _ (halfDot_symm 16) two_ne_zero _ _⟩

/-- **Two classes at rank 16, one lattice at rank 18.** `D16⁺ ⊕ U` and `E8 ⊕ E8 ⊕ U` are isometric, in both directions,
and `D16⁺` and `E8 ⊕ E8` are not (`RH.D16Rung.d16_not_e8e8`). -/
theorem e8e8_d16_one_lattice :
    IsIsomU (halfDot 16) (latA d16Gen) (latA H2) ∧ IsIsomU (halfDot 16) (latA H2) (latA d16Gen) ∧
      ¬ IsIsom (latA d16Gen) (latA H2) :=
  ⟨⟨_, e8e8_d16_rank18.2.2.1, e8e8_d16_rank18.1⟩, ⟨_, e8e8_d16_rank18.2.2.2, e8e8_d16_rank18.2.1⟩, d16_not_e8e8⟩

/-- **The same at every odd prime, with boost `p`.** The `D16⁺`-neighbour of `E8 ⊕ E8` at `p`
(`RH.D16Rung.exists_d16_neighbour`), plus the plane, is carried onto `E8 ⊕ E8 ⊕ U` by the map of its step. -/
theorem e8e8_d16_rank18_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ v y : Fin 16 → ℤ, IsIsom (latA d16Gen) (nbrOf H2 p v) ∧
      (plusU (nbrOf H2 p v)).map (nbrIso (halfDot 16) p (toQ 16 v) (toQ 16 y)).toAddMonoidHom = plusU (latA H2) ∧
      (plusU (latA H2)).map (nbrIsoInv (halfDot 16) p (toQ 16 v) (toQ 16 y)).toAddMonoidHom =
        plusU (nbrOf H2 p v) := by
  obtain ⟨vb, hvb, ⟨v, hlift, hiso⟩, -⟩ := exists_d16_neighbour p hp2
  have hvb0 : vb ≠ 0 := by
    simp only [lineVecs, Finset.mem_filter, Finset.mem_univ, true_and] at hvb
    exact hvb.1
  obtain ⟨y, hy⟩ := nbrOf_plane_of_lift certH.horth certH.hdbl hp2 hvb0 hlift
  exact ⟨v, y, hiso, hy⟩

/-- So at every odd prime `D16⁺ ⊕ U` is isometric to `E8 ⊕ E8 ⊕ U` through the neighbour at that prime. -/
theorem e8e8_d16_isIsomU_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : IsIsomU (halfDot 16) (latA d16Gen) (latA H2) := by
  obtain ⟨v, y, hiso, h1, -⟩ := e8e8_d16_rank18_odd p hp2
  have hp0 : ((p : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact hiso.toPlane.trans ⟨_, formU_nbrIso _ (halfDot_symm 16) hp0 _ _, h1⟩

/-- **Rank 10: every Kneser step of `E8` is such a map on `E8 ⊕ U`**, the lattice of `RH.WallLattice.split_gram`. -/
theorem e8_plane (p : ℕ) (hp : p.Prime) :
    (plusU (e8Kneser p hp).L').map
        (nbrIso (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y).toAddMonoidHom = plusU e8 ∧
      (plusU e8).map (nbrIsoInv (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y).toAddMonoidHom =
        plusU (e8Kneser p hp).L' :=
  ⟨(kneser_plane (e8Kneser p hp)).1, (kneser_plane (e8Kneser p hp)).2.1⟩

end RH.D16Rung

#print axioms RH.D16Rung.formU_lorentz
#print axioms RH.D16Rung.boostU_lorentz
#print axioms RH.D16Rung.boost_rapidity
#print axioms RH.D16Rung.formU_nbrIso
#print axioms RH.D16Rung.formU_nbrIsoInv
#print axioms RH.D16Rung.nbrIsoInv_nbrIso
#print axioms RH.D16Rung.nbrIso_nbrIsoInv
#print axioms RH.D16Rung.map_nbrIso
#print axioms RH.D16Rung.map_nbrIsoInv
#print axioms RH.D16Rung.kneser_plane
#print axioms RH.D16Rung.nbrOf_eq_kneserL'
#print axioms RH.D16Rung.nbr2_eq_kneserL'
#print axioms RH.D16Rung.nbrOf_plane
#print axioms RH.D16Rung.nbrOf_plane_of_lift
#print axioms RH.D16Rung.e8e8_d16_rank18
#print axioms RH.D16Rung.e8e8_d16_one_lattice
#print axioms RH.D16Rung.e8e8_d16_rank18_odd
#print axioms RH.D16Rung.e8e8_d16_isIsomU_odd
#print axioms RH.D16Rung.e8_plane
