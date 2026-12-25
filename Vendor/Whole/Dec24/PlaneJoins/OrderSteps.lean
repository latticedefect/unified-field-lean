import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.HurwitzHecke
import Vendor.Whole.Dec24.PlaneJoins.ShtukaStep
import Vendor.Whole.Dec24.ColourLattice.Orders
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_exists_intCast_eq_nrd_and_exists_intCast_eq_trd
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder
import Definitions.Def_U64_BrandtGenus
import Definitions.Def_RH_Thesis_Bridge167
import Vendor.Oct31.CMOrders
import Vendor.Whole.Nov06.FltLaws.Order167
import Theorems.Thm_RH_Thesis_FLT167_brandt167_eq_card_isoNbr
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum

/-!
# Quaternion orders, Eichler orders and Brandt matrices as Kneser steps

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree".

A Kneser step `RH.AbsoluteShtuka.KneserData` needs an even integral lattice for a symmetric form over `ℚ`. Every
`ℤ`-order of a quaternion algebra over `ℚ` (`QuaternionAlgebra.IsOrder`, the FLT definitions) is one, for the trace
form `trd(x ȳ)`: its reduced norms are integers (FLT's `IsOrder.exists_intCast_eq_nrd_and_exists_intCast_eq_trd`), and
`trd(x ȳ) = nrd(x + y) − nrd x − nrd y`, `trd(x x̄) = 2 nrd x`. So every order, every Eichler order of every level, and
every maximal order of the tree has Kneser steps, and `RH.D16Rung.map_nbrIso` applies to them.

* **The Hurwitz order** (`ℍ(ℚ)` with `RH.BilliardBound.hurTr`):
  - `hurStep`, **`hurwitz_step`**: at every odd prime `p` a step exists (`D₄`'s `RH.HurwitzShtuka.d4Kneser` read on the
    order by `RH.BilliardBound.toHurKneser`); its map `nbrIso` carries `L' ⊕ U` onto `𝒪 ⊕ U`; after the sandwich
    `x ↦ E x F / p` of `RH.BilliardBound.hurwitz_kneser_one_class` it is an automorphism of `𝒪 ⊕ U`; and its matrix
    `RH.PlaneJoins.stepM p v y` lies in the Hecke set `Hk hurwitz p²` of `RH.QuaternionRung`.
  - `toD4Kneser`, **`no_hurwitz_step_two`**: at `2` there is none: a step of the Hurwitz order read on `D₄` is a step of
    `D₄`, and `RH.HurwitzShtuka.no_d4Kneser_two`. (Corrected from "at every prime": `2` ramifies in the order.)
  - **`hurwitz_step_aut`**: every step of the Hurwitz order, at every prime, with its sandwich, is an automorphism of
    `𝒪 ⊕ U` keeping the form (the analogue of `d4_step_aut`).
  - **`hurwitz_step_count`**: the two sandwich factors of every step lie in the set of Hurwitz quaternions of norm `p`,
    which has `24 (p + 1)` elements (`RH.ColourLattice.ncard_hurwitzQ_norm_prime`), `24` the units
    (`RH.QuaternionRung.ncard_norm_one`): `p + 1` left ideals of norm `p`, the Brandt matrix of the one-class order.
* **Every order** (`ℍ[ℚ, a, b]`, FLT's `nrd`, `trd`):
  - `trdForm`, `trdForm_eq_trd`, `trdForm_self`, `trdForm_polar`: the trace form `trd(x ȳ)`, `2 nrd x` on the diagonal.
  - **`trdForm_integral`**, **`trdForm_even`**: on every order it is integral and even.
  - **`orderKneser`**: the `KneserData` of an order from `α, β` in it with `nrd α ∈ p²ℤ`, `trd(β ᾱ) = 1`.
  - **`order_plane`**: from `α, β` in an order with `nrd α = p² z`, `trd(β ᾱ) = 1 + p t`, the map `nbrIso` carries the
    neighbour `⊕ U` onto the order `⊕ U` and keeps the form.
  - **`eichlerKneser`**, **`eichler_plane`**: the same for an Eichler order of any level `N` (FLT's `IsEichlerOrder`).
* **Joins by name**:
  - `trdForm_hurTr`: on `ℍ[ℚ, −1, −1]` the trace form is `hurTr`; **`hurwitzOrder_plane`**: the maximal order
    `RH.CdBalance.hurwitzOrder` of Deuring's prime `2`.
  - **`brandtGenus_theta_trdForm`**: the theta series of `RH.GluedGenus.brandtGenus` (whose `nbr` is the Brandt matrix
    `classSetHeckeMatrix … (primeHeckeSet R p)`) counts vectors with `trdForm x x = 2n`, the lattice the steps act on.
  - **`lam1_step_two`**, **`level167_two`**: the maximal order `Lam1 m` of `ℍ[ℚ, −1, −(4m + 3)]` has a step at `2` for
    every odd `m` (`v = f2 + f3`, `y = 1`); at `m = 41` (level `167`) with `RH.Order167.isMaximalOrder_Lam1_41`, the row
    sums `3` of `brandt167` and its entries as counts of the 2-isogeny table `RH.Thesis.FLT167.isoNbr`.
  - **`bridge167_plane`**: for any order `S` carrying the tree's `RH.Thesis.Bridge167.Bridge167` structure, FLT's
    2-Hecke matrix of `S` counts `isoNbr`, and every pair `α, β` of `S` with the norm and trace conditions is a step.

Why it is here: the tree's Brandt matrices are FLT's `classSetHeckeMatrix` on adelic class sets and numeric tables;
the plane maps are statements about `KneserData`. This gives every quaternion order of the tree its `KneserData` and
its map, so the two can be read on one object.

Not here: that the entry `(i, j)` of a Brandt matrix counts the Kneser steps from class `i` landing in class `j` (the
tree has no map from FLT's `ClassSet` to lattice classes of `trdForm`); that `brandt167` is the 2-Hecke matrix of
`Lam1 41` (the tree states it as the hypothesis `Bridge167.hT2`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneJoins

open scoped Quaternion
open RH.D16Rung RH.AbsoluteShtuka

/-! ## 1. The Hurwitz order -/

section Hurwitz

open Quaternion RH.QuaternionRung
open RH.BilliardBound (hurTr hurTr_sandwich toHurKneser d4Coord d4Coord_isometry mem_d4_of_hur
  hurwitz_kneser_one_class hurSandwich)

/-- **The Hurwitz order's step at an odd prime**: `D₄`'s step `RH.HurwitzShtuka.d4Kneser` read on the order. -/
def hurStep (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : KneserData hurTr :=
  toHurKneser (RH.HurwitzShtuka.d4Kneser p hp hp2) rfl

theorem hurStep_L (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (hurStep p hp hp2).L = RH.DLadder.Four.Hur.toAddSubgroup := rfl

theorem hurStep_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : (hurStep p hp hp2).p = p := rfl

/-- A step of the Hurwitz order read on `D₄` through `q ↦ (1 + i) q`. -/
def toD4Kneser (K : KneserData hurTr) (hL : K.L = RH.DLadder.Four.Hur.toAddSubgroup) :
    KneserData (RH.HurwitzShtuka.dotForm 4) where
  L := RH.HurwitzShtuka.d4
  p := K.p
  hp := K.hp
  v := d4Coord K.v
  y := d4Coord K.y
  hv := mem_d4_of_hur (by have h := K.hv; rw [hL] at h; exact h)
  hy := mem_d4_of_hur (by have h := K.hy; rw [hL] at h; exact h)
  hyv := by rw [d4Coord_isometry]; exact K.hyv
  hvv := by
    obtain ⟨z, hz⟩ := K.hvv
    exact ⟨z, by rw [d4Coord_isometry]; exact hz⟩
  symm := RH.HurwitzShtuka.dotForm_symm 4
  integral := RH.HurwitzShtuka.d4_integral
  even := RH.HurwitzShtuka.d4_even

/-- **The Hurwitz order has no step at `2`.** -/
theorem no_hurwitz_step_two (K : KneserData hurTr) (hL : K.L = RH.DLadder.Four.Hur.toAddSubgroup) : K.p ≠ 2 :=
  RH.HurwitzShtuka.no_d4Kneser_two (toD4Kneser K hL) rfl

/-- **Every step of the Hurwitz order is an automorphism of `𝒪 ⊕ U`.** The neighbour is `E 𝒪 F / p`
(`RH.BilliardBound.hurwitz_kneser_one_class`); the sandwich `⊕ 1` followed by the map of the step carries `𝒪 ⊕ U`
onto itself and keeps the form. -/
theorem hurwitz_step_aut (K : KneserData hurTr) (hL : K.L = RH.DLadder.Four.Hur.toAddSubgroup) :
    ∃ E F : ℍ[ℚ], E ∈ RH.DLadder.Four.Hur ∧ F ∈ RH.DLadder.Four.Hur ∧ normSq E = K.p ∧ normSq F = K.p ∧
      (plusU RH.DLadder.Four.Hur.toAddSubgroup).map
          (nbrIso hurTr K.p K.v K.y ∘ₗ (hurSandwich E F (K.p : ℚ)⁻¹).prodMap LinearMap.id).toAddMonoidHom =
        plusU RH.DLadder.Four.Hur.toAddSubgroup ∧
      ∀ X Y, formU hurTr ((nbrIso hurTr K.p K.v K.y ∘ₗ (hurSandwich E F (K.p : ℚ)⁻¹).prodMap LinearMap.id) X)
          ((nbrIso hurTr K.p K.v K.y ∘ₗ (hurSandwich E F (K.p : ℚ)⁻¹).prodMap LinearMap.id) Y) =
        formU hurTr X Y := by
  obtain ⟨E, F, hE, hF, hEn, hFn, hK⟩ := hurwitz_kneser_one_class K hL
  refine ⟨E, F, hE, hF, hEn, hFn, ?_, fun X Y => ?_⟩
  · show (plusU _).map ((nbrIso hurTr K.p K.v K.y).toAddMonoidHom.comp
        ((hurSandwich E F (K.p : ℚ)⁻¹).prodMap LinearMap.id).toAddMonoidHom) = _
    rw [← AddSubgroup.map_map, plusU_map_prodMap, ← hK, (kneser_plane K).1, hL]
  · show formU hurTr (nbrIso hurTr K.p K.v K.y ((hurSandwich E F (K.p : ℚ)⁻¹).prodMap LinearMap.id X))
        (nbrIso hurTr K.p K.v K.y ((hurSandwich E F (K.p : ℚ)⁻¹).prodMap LinearMap.id Y)) = _
    rw [(kneser_plane K).2.2.1]
    simp only [formU, LinearMap.prodMap_apply, LinearMap.id_apply, hurTr_sandwich K.p_ne_zero hEn hFn]

/-- **The Hurwitz order at every odd prime**: a step exists; its map carries `L' ⊕ U` onto `𝒪 ⊕ U`; with its sandwich
it is an automorphism of `𝒪 ⊕ U`; and its matrix `stepM p v y` lies in the Hecke set `Hk hurwitz p²`. -/
theorem hurwitz_step (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ K : KneserData hurTr, K.L = RH.DLadder.Four.Hur.toAddSubgroup ∧ K.p = p ∧
      (plusU K.L').map (nbrIso hurTr p K.v K.y).toAddMonoidHom = plusU RH.DLadder.Four.Hur.toAddSubgroup ∧
      (∃ E F : ℍ[ℚ], E ∈ RH.DLadder.Four.Hur ∧ F ∈ RH.DLadder.Four.Hur ∧ normSq E = p ∧ normSq F = p ∧
        (plusU RH.DLadder.Four.Hur.toAddSubgroup).map
            (nbrIso hurTr p K.v K.y ∘ₗ (hurSandwich E F (p : ℚ)⁻¹).prodMap LinearMap.id).toAddMonoidHom =
          plusU RH.DLadder.Four.Hur.toAddSubgroup ∧
        ∀ X Y, formU hurTr ((nbrIso hurTr p K.v K.y ∘ₗ (hurSandwich E F (p : ℚ)⁻¹).prodMap LinearMap.id) X)
            ((nbrIso hurTr p K.v K.y ∘ₗ (hurSandwich E F (p : ℚ)⁻¹).prodMap LinearMap.id) Y) =
          formU hurTr X Y) ∧
      stepM p K.v K.y ∈ Hk hurwitz ((p : ℝ) ^ 2) := by
  set K := hurStep p hp hp2
  have hL : K.L = RH.DLadder.Four.Hur.toAddSubgroup := rfl
  have hKp : K.p = p := rfl
  have hv : K.v ∈ hurwitzQ := by
    have h := K.hv
    rw [hL] at h
    rw [← RH.QuaternionRung.hur_eq_hurwitzQ]
    exact h
  have hy : K.y ∈ hurwitzQ := by
    have h := K.hy
    rw [hL] at h
    rw [← RH.QuaternionRung.hur_eq_hurwitzQ]
    exact h
  refine ⟨K, hL, hKp, ?_, ?_, stepM_mem_Hk hp.ne_zero hv hy⟩
  · have h := (kneser_plane K).1
    rw [hL, hKp] at h
    exact h
  · have h := hurwitz_step_aut K hL
    rw [hKp] at h
    exact h

/-- **The sandwich factors of a step are among the `24 (p + 1)` Hurwitz quaternions of norm `p`**, `24` the units:
`p + 1` left ideals of norm `p`, the Brandt matrix of the one-class Hurwitz order at `p`. -/
theorem hurwitz_step_count (K : KneserData hurTr) (hL : K.L = RH.DLadder.Four.Hur.toAddSubgroup) :
    ∃ E F : ℍ[ℚ], E ∈ {x : ℍ[ℚ] | x ∈ hurwitzQ ∧ normSq x = K.p} ∧
      F ∈ {x : ℍ[ℚ] | x ∈ hurwitzQ ∧ normSq x = K.p} ∧
      K.L' = RH.DLadder.Four.Hur.toAddSubgroup.map (hurSandwich E F (K.p : ℚ)⁻¹).toAddMonoidHom ∧
      Set.ncard {x : ℍ[ℚ] | x ∈ hurwitzQ ∧ normSq x = K.p} = 24 * (K.p + 1) ∧
      Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = (1 : ℕ)} = 24 := by
  obtain ⟨E, F, hE, hF, hEn, hFn, hK⟩ := hurwitz_kneser_one_class K hL
  rw [RH.QuaternionRung.hur_eq_hurwitzQ] at hE hF
  exact ⟨E, F, ⟨hE, hEn⟩, ⟨hF, hFn⟩, hK,
    RH.ColourLattice.ncard_hurwitzQ_norm_prime K.hp (no_hurwitz_step_two K hL), RH.QuaternionRung.ncard_norm_one⟩

end Hurwitz

/-! ## 2. Every order of a quaternion algebra over `ℚ` -/

section Orders

open QuaternionAlgebra

variable {a b : ℚ}

/-- **The trace form** `trd(x ȳ)` on `ℍ[ℚ, a, b]`. -/
def trdForm (a b : ℚ) : LinearMap.BilinForm ℚ ℍ[ℚ, a, b] :=
  LinearMap.mk₂ ℚ
    (fun x y => 2 * (x.re * y.re - a * x.imI * y.imI - b * x.imJ * y.imJ + a * b * x.imK * y.imK))
    (fun x x' y => by simp; ring)
    (fun c x y => by simp [smul_eq_mul]; ring)
    (fun x y y' => by simp; ring)
    (fun c x y => by simp [smul_eq_mul]; ring)

theorem trdForm_apply (x y : ℍ[ℚ, a, b]) :
    trdForm a b x y = 2 * (x.re * y.re - a * x.imI * y.imI - b * x.imJ * y.imJ + a * b * x.imK * y.imK) := rfl

theorem trdForm_symm (x y : ℍ[ℚ, a, b]) : trdForm a b x y = trdForm a b y x := by
  rw [trdForm_apply, trdForm_apply]
  ring

/-- It is `trd(x ȳ)`. -/
theorem trdForm_eq_trd (x y : ℍ[ℚ, a, b]) : trdForm a b x y = trd (x * star y) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [trdForm_apply, star_mk, mk_mul_mk, trd_mk]
  ring

/-- `trd(x x̄) = 2 nrd x`. -/
theorem trdForm_self (x : ℍ[ℚ, a, b]) : trdForm a b x x = 2 * nrd x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [trdForm_apply, nrd_mk]
  ring

/-- `trd(x ȳ) = nrd(x + y) − nrd x − nrd y`. -/
theorem trdForm_polar (x y : ℍ[ℚ, a, b]) : trdForm a b x y = nrd (x + y) - nrd x - nrd y := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [trdForm_apply, mk_add_mk, nrd_mk]
  ring

/-- **The trace form is integral on every order.** -/
theorem trdForm_integral {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) : IsIntegral (trdForm a b) Λ.toAddSubgroup := by
  intro x hx y hy
  obtain ⟨⟨n, hn⟩, -⟩ := hΛ.exists_intCast_eq_nrd_and_exists_intCast_eq_trd (Λ.add_mem hx hy)
  obtain ⟨⟨n1, hn1⟩, -⟩ := hΛ.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hx
  obtain ⟨⟨n2, hn2⟩, -⟩ := hΛ.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hy
  exact ⟨n - n1 - n2, by rw [trdForm_polar, ← hn, ← hn1, ← hn2]; push_cast; ring⟩

/-- **The trace form is even on every order.** -/
theorem trdForm_even {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) : IsEven (trdForm a b) Λ.toAddSubgroup := by
  intro x hx
  obtain ⟨⟨n, hn⟩, -⟩ := hΛ.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hx
  exact ⟨n, by rw [trdForm_self, ← hn]⟩

/-- **The Kneser data of an order**: `α, β` in the order with `nrd α = p² z` and `trd(β ᾱ) = 1`. -/
def orderKneser (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) (p : ℕ) (hp : p.Prime) (α β : ℍ[ℚ, a, b])
    (hα : α ∈ Λ) (hβ : β ∈ Λ) (hβα : trd (β * star α) = 1) (z : ℤ) (hαα : nrd α = p ^ 2 * z) :
    KneserData (trdForm a b) where
  L := Λ.toAddSubgroup
  p := p
  hp := hp
  v := α
  y := β
  hv := hα
  hy := hβ
  hyv := by rw [trdForm_eq_trd]; exact hβα
  hvv := ⟨z, by rw [trdForm_self, hαα]; ring⟩
  symm := trdForm_symm
  integral := trdForm_integral hΛ
  even := trdForm_even hΛ

/-- **A step of an order is one lattice after the plane is added.** For `α, β` in an order with `nrd α = p² z` and
`trd(β ᾱ) = 1 + p t`: `nbrIso` carries the neighbour `⊕ U` onto the order `⊕ U`, and keeps the form. -/
theorem order_plane {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) {p : ℕ} (hp : p ≠ 0) {α β : ℍ[ℚ, a, b]}
    (hα : α ∈ Λ) (hβ : β ∈ Λ) {t z : ℤ} (hβα : trd (β * star α) = 1 + p * t) (hαα : nrd α = p ^ 2 * z) :
    (plusU (kneserL' (trdForm a b) Λ.toAddSubgroup p α)).map (nbrIso (trdForm a b) p α β).toAddMonoidHom =
        plusU Λ.toAddSubgroup ∧
      ∀ X Y, formU (trdForm a b) (nbrIso (trdForm a b) p α β X) (nbrIso (trdForm a b) p α β Y) =
        formU (trdForm a b) X Y :=
  ⟨map_nbrIso trdForm_symm (trdForm_integral hΛ) (trdForm_even hΛ) hp hα hβ (by rw [trdForm_eq_trd, hβα])
      (by rw [trdForm_self, hαα]; ring),
    formU_nbrIso _ trdForm_symm (by exact_mod_cast hp) α β⟩

/-- **The Kneser data of an Eichler order of level `N`.** -/
def eichlerKneser {Λ : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hΛ : IsEichlerOrder Λ N) (p : ℕ) (hp : p.Prime)
    (α β : ℍ[ℚ, a, b]) (hα : α ∈ Λ) (hβ : β ∈ Λ) (hβα : trd (β * star α) = 1) (z : ℤ)
    (hαα : nrd α = p ^ 2 * z) : KneserData (trdForm a b) :=
  orderKneser Λ hΛ.isOrder p hp α β hα hβ hβα z hαα

/-- **A step of an Eichler order of every level is one lattice after the plane is added.** -/
theorem eichler_plane {Λ : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hΛ : IsEichlerOrder Λ N) {p : ℕ} (hp : p ≠ 0)
    {α β : ℍ[ℚ, a, b]} (hα : α ∈ Λ) (hβ : β ∈ Λ) {t z : ℤ} (hβα : trd (β * star α) = 1 + p * t)
    (hαα : nrd α = p ^ 2 * z) :
    (plusU (kneserL' (trdForm a b) Λ.toAddSubgroup p α)).map (nbrIso (trdForm a b) p α β).toAddMonoidHom =
        plusU Λ.toAddSubgroup ∧
      ∀ X Y, formU (trdForm a b) (nbrIso (trdForm a b) p α β X) (nbrIso (trdForm a b) p α β Y) =
        formU (trdForm a b) X Y :=
  order_plane hΛ.isOrder hp hα hβ hβα hαα

end Orders

/-! ## 3. Joins by name -/

section Joins

open QuaternionAlgebra

/-- **On `ℍ[ℚ, −1, −1]` the trace form is `hurTr`.** -/
theorem trdForm_hurTr (x y : ℍ[ℚ]) :
    trdForm (-1) (-1) (RH.CdBalance.toH x) (RH.CdBalance.toH y) = RH.BilliardBound.hurTr x y := by
  rw [trdForm_apply, RH.BilliardBound.hurTr_apply]
  simp only [RH.CdBalance.toH]
  ring

/-- **The maximal order of Deuring's prime `2`** (`RH.CdBalance.hurwitzOrder`, `isMaximalOrder_hurwitzOrder`): its
steps are one lattice after the plane is added. -/
theorem hurwitzOrder_plane {p : ℕ} (hp : p ≠ 0) {α β : ℍ[ℚ, -1, -1]} (hα : α ∈ RH.CdBalance.hurwitzOrder)
    (hβ : β ∈ RH.CdBalance.hurwitzOrder) {t z : ℤ} (hβα : trd (β * star α) = 1 + p * t)
    (hαα : nrd α = p ^ 2 * z) :
    IsMaximalOrder RH.CdBalance.hurwitzOrder ∧
      (plusU (kneserL' (trdForm (-1) (-1)) RH.CdBalance.hurwitzOrder.toAddSubgroup p α)).map
          (nbrIso (trdForm (-1) (-1)) p α β).toAddMonoidHom = plusU RH.CdBalance.hurwitzOrder.toAddSubgroup :=
  ⟨RH.CdBalance.isMaximalOrder_hurwitzOrder,
    (order_plane RH.CdBalance.isOrder_hurwitzOrder hp hα hβ hβα hαα).1⟩

/-- **The theta series of the Brandt genus counts the trace form.** `RH.GluedGenus.brandtGenus R` has as `nbr` the
Brandt matrix `classSetHeckeMatrix … (primeHeckeSet R p)` and as `theta i n` the elements of reduced norm `n` of the order
of class `i`; these are the vectors with `trdForm x x = 2n`, the form the steps of `order_plane` act on. -/
theorem brandtGenus_theta_trdForm {a b : ℚ} (R : Submodule ℤ ℍ[ℚ, a, b])
    [Fintype (QuaternionAlgebra.ClassSet (Submodule.finiteIdeleStabilizer R))]
    (i : (RH.GluedGenus.brandtGenus R).ι) (n : ℕ) :
    (RH.GluedGenus.brandtGenus R).theta i n = Nat.card {x : ℍ[ℚ, a, b] //
      x ∈ Submodule.conjByFiniteIdele R (Quotient.out i) ∧ trdForm a b x x = 2 * n} := by
  show Nat.card {x : ℍ[ℚ, a, b] // x ∈ Submodule.conjByFiniteIdele R (Quotient.out i) ∧ nrd x = (n : ℚ)} = _
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [trdForm_self]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩

open RH.Thesis.Ricci.CMOrders in
/-- **The maximal order `Lam1 m` has a step at `2` for every odd `m`.** `v = f2 + f3 = (1 + i + j + k)/2` has
`nrd v = 2m + 2 ∈ 4ℤ` and `trd(1 · v̄) = 1`. -/
theorem lam1_step_two (m k : ℤ) (hm : m = 2 * k + 1) :
    ∃ K : KneserData (trdForm (-1) (-(4 * (m : ℚ) + 3))), K.L = (Lam1 m).toAddSubgroup ∧ K.p = 2 ∧
      K.v = f2 m + f3 m ∧ K.y = 1 ∧
      (plusU K.L').map (nbrIso (trdForm (-1) (-(4 * (m : ℚ) + 3))) 2 K.v K.y).toAddMonoidHom =
        plusU (Lam1 m).toAddSubgroup := by
  have h2 : f2 m ∈ Lam1 m := Submodule.subset_span (by simp)
  have h3 : f3 m ∈ Lam1 m := Submodule.subset_span (by simp)
  have htr : trd ((1 : BB m) * star (f2 m + f3 m)) = 1 := by
    simp [trd, f2, f3]
  have hnrd : nrd (f2 m + f3 m) = ((2 : ℕ) : ℚ) ^ 2 * ((k + 1 : ℤ) : ℚ) := by
    simp [nrd, f2, f3, hm]
    ring
  set K := orderKneser (Lam1 m) (isOrder_Lam1_vendored m) 2 Nat.prime_two (f2 m + f3 m) 1
    (add_mem h2 h3) (isOrder_Lam1_vendored m).one_mem htr (k + 1) hnrd
  exact ⟨K, rfl, rfl, rfl, rfl, (kneser_plane K).1⟩

open RH.Thesis.Ricci.CMOrders RH.Thesis.Ramanujan167 Matrix in
/-- **Level `167` at the prime `2`.** `Lam1 41` is a maximal order of `ℍ[ℚ, −1, −167]`
(`RH.Order167.isMaximalOrder_Lam1_41`) and has a step at `2` whose map carries the neighbour `⊕ U` onto `Lam1 41 ⊕ U`;
the tree's `brandt167` has row sums `3 = 2 + 1` and its entries count the 2-isogeny table `RH.Thesis.FLT167.isoNbr`. -/
theorem level167_two :
    IsMaximalOrder (Lam1 41) ∧
      (∃ K : KneserData (trdForm (-1) (-(4 * ((41 : ℤ) : ℚ) + 3))), K.L = (Lam1 41).toAddSubgroup ∧ K.p = 2 ∧
        (plusU K.L').map (nbrIso (trdForm (-1) (-(4 * ((41 : ℤ) : ℚ) + 3))) 2 K.v K.y).toAddMonoidHom =
          plusU (Lam1 41).toAddSubgroup) ∧
      brandt167 *ᵥ (fun _ => 1) = (fun _ => 3) ∧
      ∀ i j, brandt167 i j = ((Finset.univ.filter fun l => RH.Thesis.FLT167.isoNbr i l = j).card : ℤ) := by
  obtain ⟨K, hL, hp, -, -, hK⟩ := lam1_step_two 41 20 (by norm_num)
  refine ⟨RH.Order167.isMaximalOrder_Lam1_41, ⟨K, hL, hp, hK⟩, brandt167_row_sum, fun i j => ?_⟩
  convert RH.Thesis.FLT167.brandt167_eq_card_isoNbr i j

open RH.Thesis.Ramanujan167 in
/-- **Under the tree's bridge at `167`.** For an order `S` with a `RH.Thesis.Bridge167.Bridge167 S` (definite, ramified
exactly at `167`, Eichler of level `1`, FLT's 2-Hecke matrix is `brandt167`): FLT's 2-Hecke matrix of `S` counts the
2-isogeny table `isoNbr`, and every `α, β` of `S` with `nrd α = p² z`, `trd(β ᾱ) = 1 + p t` is a step whose map carries
the neighbour `⊕ U` onto `S ⊕ U`. -/
theorem bridge167_plane {a b : ℚ} {S : Submodule ℤ ℍ[ℚ, a, b]} (br : RH.Thesis.Bridge167.Bridge167 S) :
    (∀ i j, CerednikDrinfeld.classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S)
        (QuaternionAlgebra.primeHeckeSet S 2) (br.e.symm i) (br.e.symm j) =
      ((Finset.univ.filter fun l => RH.Thesis.FLT167.isoNbr i l = j).card : ℤ)) ∧
    ∀ {p : ℕ}, p ≠ 0 → ∀ {α β : ℍ[ℚ, a, b]}, α ∈ S → β ∈ S → ∀ {t z : ℤ}, trd (β * star α) = 1 + p * t →
      nrd α = p ^ 2 * z →
      (plusU (kneserL' (trdForm a b) S.toAddSubgroup p α)).map (nbrIso (trdForm a b) p α β).toAddMonoidHom =
        plusU S.toAddSubgroup :=
  ⟨fun i j => by rw [br.hT2]; convert RH.Thesis.FLT167.brandt167_eq_card_isoNbr i j,
    fun hp _ _ hα hβ _ _ hβα hαα => (eichler_plane br.hS hp hα hβ hβα hαα).1⟩

end Joins

end RH.PlaneJoins

end

#print axioms RH.PlaneJoins.no_hurwitz_step_two
#print axioms RH.PlaneJoins.hurwitz_step_aut
#print axioms RH.PlaneJoins.hurwitz_step
#print axioms RH.PlaneJoins.hurwitz_step_count
#print axioms RH.PlaneJoins.trdForm_eq_trd
#print axioms RH.PlaneJoins.trdForm_polar
#print axioms RH.PlaneJoins.trdForm_integral
#print axioms RH.PlaneJoins.trdForm_even
#print axioms RH.PlaneJoins.orderKneser
#print axioms RH.PlaneJoins.order_plane
#print axioms RH.PlaneJoins.eichlerKneser
#print axioms RH.PlaneJoins.eichler_plane
#print axioms RH.PlaneJoins.trdForm_hurTr
#print axioms RH.PlaneJoins.hurwitzOrder_plane
#print axioms RH.PlaneJoins.brandtGenus_theta_trdForm
#print axioms RH.PlaneJoins.lam1_step_two
#print axioms RH.PlaneJoins.level167_two
#print axioms RH.PlaneJoins.bridge167_plane
