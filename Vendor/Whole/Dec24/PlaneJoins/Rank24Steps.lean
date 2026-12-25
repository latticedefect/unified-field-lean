import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.GenusSteps
import Vendor.Whole.Dec24.PlaneJoins.LeechPlane
import Vendor.Whole.Dec14.ShtukaThree.ShtukaThree
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair

/-!
# The rank-24 table and Kneser steps: the Leech row on lattices

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree" (the rank-24 sequel of
`RH.PlaneJoins.GenusSteps`).

`RH.ShtukaThree.nbr24Two` is Chenevier–Lannes' table of 2-neighbours of the 24 Niemeier classes, cited as data. The tree has
two of the 24 classes as lattices of `ℚ²⁴` with `½ x · y`: `N(A₁²⁴) = latA golayLeech` and the Leech lattice `leechQ`
(`RH.PlaneJoins.leechQ_eq_neighbour`). Here the steps between them are built from the lattices.

* **`refl4`**, **`refl4_isometry`**, **`refl4_refl4`**, **`kneser_two_refl`**: for every even lattice of any symmetric form
  over `ℚ`, a Kneser step at `2` whose `v` is `a + 2w` with `a ∈ L`, `B(a, a) = 4`, `w ∈ L`, has neighbour `s_a(L)`, the
  image of `L` under the reflection in `a`. So a step along a class of `L/2L` that holds a vector of norm `4` returns to
  the class of `L`.
* **`golay_kneser_on_line`**, **`golay_lift_of_step`**, **`e8cube_kneser_on_line`**, **`e8cube_lift_of_step`**: at every
  odd prime, the isotropic lines of `N(A₁²⁴)/p` and of `E8³/p` are exactly the lines of Kneser steps
  (`RH.PlaneJoins.kneser_on_line`, `lift_of_step` at length `24`).
* **`golayStep`**, **`leechA1Step`**, **`leechSelfStep`**: three 2-steps from the lattices. `N(A₁²⁴) → Λ` along
  `(−3, 1, …, 1)`; its reverse `Λ → N(A₁²⁴)` (`RH.PlaneJoins.kneserReverse`); and `Λ → Λ` along `a + 2w`,
  `a = (2, 2, 0, …, 0)` of norm `4`, `w = ½ (−3, 1, …, 1)`, whose neighbour is `s_a(Λ)` (`leechSelf_isIsom`).
* **`cls24`**, **`cls24_of_isIsom`**, **`cls24_leech`**, **`cls24_golay`**: the class map of these two lattices into the
  table's 24 classes (`23` Leech, `22` `N(A₁²⁴)`), an isometry invariant.
* **`leech_row_steps`**: each nonzero entry of the Leech row and the entry `N(A₁²⁴) → Λ`, `98280`, `8292375`, `4096`, has
  a step from the lattices with that class pair and its map `nbrIso`.
* **`absShtuka24`**, **`leech_absShtukas`**: the absolute shtuka of each of these steps with the rank-24 table as moduli,
  given the Frobenius equation `GlobalHolonomy (rank24 nbrOdd)`, with `nbrIso` carrying `L' ⊕ U` onto `L ⊕ U`.

* **`exists_pair_one`**, **`step_of_norm4`**: in every even unimodular lattice a vector of norm `4` pairs to `1` with a
  lattice vector, so it is the `a` of a 2-step `a + 2w` back to the lattice's class (`RH.HurwitzShtuka.kneserOfIsotropic`).
* **`leechN_gram`**, **`leechQ_dual`**: `leechQ` is its own dual for `½ x · y` (`Nᵀ N = 8 G⁻¹`).
* **`leech_norm4_steps`**: each of the `196560` vectors of norm `4` of `Λ` (`leechQ_shell_two`) gives a 2-step from `Λ`
  whose neighbour is a reflection of `Λ`, in class `23`, with its map.
* **`nbr_pos_symm`**, **`connected_of_transpose`**, **`connected_of_matching`**, **`counted_of_transpose`**: positivity
  and `RH.ShtukaFamily.Connected` move along a bijection of classes that matches two tables, transposed or not; the form
  in which `RH.GluedGenus.hecke_eq_heckeAt_brandtGenus` matches the supersingular genus `ssGenus` (which reads
  `ssHeckeFamilyC` transposed) with the quaternion genus `brandtGenus`.

Why it is here: `GenusSteps` read the rank-16 table as a count of steps. At rank 24 the table is cited; this puts the
Leech row's entries on steps built from the lattices, and gives the reflection lemma that makes every norm-4 class of
`Λ/2Λ` a step from `Λ` back to its own class.

Not here: the counts themselves at rank 24 (that the `98280` norm-4 classes of `Λ/2Λ` and the `8292375` frames are all
the singular lines and give distinct neighbours, and that a frame's neighbour is `N(A₁²⁴)`); the other 22 classes as
lattices.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.GluedGenus RH.CodeLadder RH.LeechLattice
open RH.ShtukaThree (nbr24Two rank24 rank24_nbr_two)

-- an imported port makes the classical instances global; `decide` needs the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. A step along a norm-4 class is a reflection -/

section Refl

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)

/-- The reflection in a vector `a` of norm `4`: `x ↦ x − (B(x, a)/2) a`. -/
def refl4 (a : V) : V →ₗ[ℚ] V where
  toFun x := x - (B x a / 2) • a
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, add_div, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [smul_sub, smul_smul, mul_div_assoc]

theorem refl4_apply (a x : V) : refl4 B a x = x - (B x a / 2) • a := rfl

/-- It keeps the form. -/
theorem refl4_isometry (hB : ∀ x y, B x y = B y x) {a : V} (ha : B a a = 4) (x y : V) :
    B (refl4 B a x) (refl4 B a y) = B x y := by
  simp only [refl4_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ha]
  rw [hB a y]
  ring

/-- It is an involution. -/
theorem refl4_refl4 {a : V} (ha : B a a = 4) (x : V) : refl4 B a (refl4 B a x) = x := by
  simp only [refl4_apply, map_sub, map_smul, ha]
  module

variable {B}

/-- **A Kneser step at `2` along a norm-4 class is the reflection.** For a step `K` at `2` with `v = a + 2w`, `a, w ∈ L`,
`B(a, a) = 4`, the neighbour is the image of `L` under the reflection in `a`. -/
theorem kneser_two_refl (K : KneserData B) (hp : K.p = 2) {a w : V} (ha : a ∈ K.L) (hw : w ∈ K.L)
    (haa : B a a = 4) (hv : K.v = a + (2 : ℚ) • w) :
    K.L' = K.L.map (refl4 B a).toAddMonoidHom := by
  have hzs : ∀ (m : ℤ) {x : V}, x ∈ K.L → (m : ℚ) • x ∈ K.L := fun m x hx => by
    rw [Int.cast_smul_eq_zsmul]
    exact K.L.zsmul_mem hx m
  obtain ⟨c, hc⟩ := K.integral a ha w hw
  obtain ⟨e, he⟩ := K.even w hw
  obtain ⟨z, hz⟩ := K.hvv
  have hwa : B w a = c := by rw [K.symm, hc]
  have hp2 : (K.p : ℚ) = 2 := by rw [hp]; norm_num
  have hav : ∀ x, B x K.v = B x a + 2 * B x w := fun x => by
    rw [hv, map_add, map_smul, smul_eq_mul]
  have hvv' : B K.v K.v = 4 + 4 * c + 8 * e := by
    rw [hav, hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, haa, hc, hwa, he]
    ring
  obtain ⟨d, hd⟩ : ∃ d : ℤ, c = 2 * d + 1 := by
    have h1 : ((1 + c : ℤ) : ℚ) = ((2 * (z - e) : ℤ) : ℚ) := by
      rw [hp2] at hz
      push_cast
      linarith
    have h2 : 1 + c = 2 * (z - e) := by exact_mod_cast h1
    exact ⟨z - e - 1, by linarith⟩
  subst hd
  have hKw : K.w = (2 : ℚ)⁻¹ • a + w := by
    show (K.p : ℚ)⁻¹ • K.v = _
    rw [hp2, hv, smul_add, smul_smul]
    norm_num
  have hrefl_mem : ∀ x ∈ K.L, refl4 B a x ∈ K.L' := by
    intro x hx
    obtain ⟨t, ht⟩ := K.integral x hx a ha
    obtain ⟨s, hs⟩ := K.integral x hx w hw
    rcases Int.even_or_odd' t with ⟨m, rfl | rfl⟩
    · have hr : refl4 B a x = x - (m : ℚ) • a := by
        rw [refl4_apply, ht]
        push_cast
        module
      rw [hr]
      refine K.M_le_L' ⟨K.L.sub_mem hx (hzs m ha), -m + s - m * (2 * d + 1), ?_⟩
      rw [hav]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ht, hs, haa, hc, hp2]
      push_cast
      ring
    · have hr : refl4 B a x = (x - (m : ℚ) • a + w) - K.w := by
        rw [refl4_apply, ht, hKw]
        push_cast
        module
      have hM : x - (m : ℚ) • a + w ∈ K.M := by
        refine ⟨K.L.add_mem (K.L.sub_mem hx (hzs m ha)) hw, -m + 1 + d + s - m * (2 * d + 1) + 2 * e, ?_⟩
        rw [hav]
        simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, ht, hs, haa, hc, hwa, he, hp2]
        push_cast
        ring
      rw [hr]
      exact K.L'.sub_mem (K.M_le_L' hM) K.w_mem_L'
  have hrefl_L' : ∀ x ∈ K.L', refl4 B a x ∈ K.L := by
    intro x hx
    obtain ⟨m', hm', k, rfl⟩ := K.mem_L'_iff.mp hx
    obtain ⟨hmL, z1, hz1⟩ := hm'
    obtain ⟨t, ht⟩ := K.integral m' hmL a ha
    obtain ⟨s, hs⟩ := K.integral m' hmL w hw
    have ht2 : t = 2 * (z1 - s) := by
      have h := hav m'
      rw [hz1, ht, hs, hp2] at h
      have h' : ((t : ℤ) : ℚ) = ((2 * (z1 - s) : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h'
    have hr1 : refl4 B a m' = m' - ((z1 - s : ℤ) : ℚ) • a := by
      rw [refl4_apply, ht, ht2]
      push_cast
      module
    have hBwa : B K.w a = 2 + ((2 * d + 1 : ℤ) : ℚ) := by
      rw [hKw]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, haa, hwa]
      ring
    have hr2 : refl4 B a K.w = w - ((d + 1 : ℤ) : ℚ) • a := by
      rw [refl4_apply, hBwa, hKw]
      push_cast
      module
    rw [map_add, map_zsmul, hr1, hr2]
    exact K.L.add_mem (K.L.sub_mem hmL (hzs _ ha)) (K.L.zsmul_mem (K.L.sub_mem hw (hzs _ ha)) k)
  apply le_antisymm
  · intro x hx
    exact ⟨refl4 B a x, hrefl_L' x hx, refl4_refl4 B haa x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hrefl_mem x hx

end Refl

/-! ## 2. Isometry of lattices in `ℚⁿ`, in both directions -/

section Isom

variable {n : ℕ}

theorem isIsom_refl' (A : AddSubgroup (Fin n → ℚ)) : IsIsom A A :=
  ⟨LinearMap.id, fun _ _ => rfl, AddSubgroup.map_id _⟩

/-- `IsIsom` is symmetric in every rank. -/
theorem isIsom_symm {A A' : AddSubgroup (Fin n → ℚ)} (h : IsIsom A A') : IsIsom A' A := by
  obtain ⟨f, hf, hmap⟩ := h
  have hinj : Function.Injective f := fun x y hxy => by
    have : (x - y) ⬝ᵥ (x - y) = 0 := by rw [← hf, map_sub, hxy, sub_self, zero_dotProduct]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
  let e := LinearEquiv.ofInjectiveEndo f hinj
  have he : ∀ x, e x = f x := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo f hinj) x
  refine ⟨e.symm.toLinearMap, fun x y => ?_, ?_⟩
  · have h1 := hf (e.symm x) (e.symm y)
    rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1.symm
  · rw [← hmap, AddSubgroup.map_map]
    ext x
    simp only [AddSubgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      show e.symm (f y) ∈ A
      rwa [← he, e.symm_apply_apply]
    · intro hx
      exact ⟨x, hx, by show e.symm (f x) = x; rw [← he, e.symm_apply_apply]⟩

/-- **A 2-step along a norm-4 class returns to the class of the lattice**, for `½ x · y` on `ℚⁿ`. -/
theorem isIsom_of_two_refl (K : KneserData (halfDot n)) (hp : K.p = 2) {a w : Fin n → ℚ} (ha : a ∈ K.L)
    (hw : w ∈ K.L) (haa : halfDot n a a = 4) (hv : K.v = a + (2 : ℚ) • w) : IsIsom K.L K.L' := by
  refine ⟨refl4 (halfDot n) a, fun x y => ?_, (kneser_two_refl K hp ha hw haa hv).symm⟩
  have h := refl4_isometry (halfDot n) (halfDot_symm n) haa x y
  rw [halfDot_apply, halfDot_apply] at h
  linarith

end Isom

/-! ## 3. Lines and steps at rank 24, odd primes -/

theorem golay_cov : ∀ i, ∃ r, golayLeech r i ≠ 0 := by decide +kernel

theorem e8cube_cov : ∀ i, ∃ r, hamPow 3 r i ≠ 0 := by decide +kernel

theorem golay_dbl : ∀ y ∈ constrA golayLeech, (4 : ℤ) ∣ y ⬝ᵥ y :=
  fun _ hy => constrA_even_of_doublyEven golayLeech golayLeech_doublyEven hy

/-- **`N(A₁²⁴)`: every nonzero isotropic line mod an odd prime is the line of a Kneser step.** -/
theorem golay_kneser_on_line {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {vb : Fin 24 → ZMod p} (hvb : vb ≠ 0)
    (hiso : vb ⬝ᵥ vb = 0) :
    ∃ K : KneserData (halfDot 24), K.L = latA golayLeech ∧ K.p = p ∧
      (∃ v, IsLift golayLeech p vb v ∧ K.v = toQ 24 v) ∧ ∀ v, IsLift golayLeech p vb v → K.L' = nbrOf golayLeech p v :=
  kneser_on_line golayLeech_orth golay_dbl golay_cov hp2 hvb hiso

/-- **`N(A₁²⁴)`: every Kneser step at an odd prime comes from a line.** -/
theorem golay_lift_of_step {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (K : KneserData (halfDot 24))
    (hL : K.L = latA golayLeech) (hKp : K.p = p) :
    ∃ v, toQ 24 v = K.v ∧ redModP 24 p v ≠ 0 ∧ redModP 24 p v ⬝ᵥ redModP 24 p v = 0 ∧
      IsLift golayLeech p (redModP 24 p v) v ∧ K.L' = nbrOf golayLeech p v :=
  lift_of_step golayLeech_orth hp2 K hL hKp

/-- **`E8³`: every nonzero isotropic line mod an odd prime is the line of a Kneser step.** -/
theorem e8cube_kneser_on_line {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {vb : Fin (3 * 8) → ZMod p} (hvb : vb ≠ 0)
    (hiso : vb ⬝ᵥ vb = 0) :
    ∃ K : KneserData (halfDot (3 * 8)), K.L = latA (hamPow 3) ∧ K.p = p ∧
      (∃ v, IsLift (hamPow 3) p vb v ∧ K.v = toQ (3 * 8) v) ∧
      ∀ v, IsLift (hamPow 3) p vb v → K.L' = nbrOf (hamPow 3) p v :=
  kneser_on_line (hamPow_orth 3) (hamPow_even_unimodular 3).2.1 e8cube_cov hp2 hvb hiso

/-- **`E8³`: every Kneser step at an odd prime comes from a line.** -/
theorem e8cube_lift_of_step {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (K : KneserData (halfDot (3 * 8)))
    (hL : K.L = latA (hamPow 3)) (hKp : K.p = p) :
    ∃ v, toQ (3 * 8) v = K.v ∧ redModP (3 * 8) p v ≠ 0 ∧ redModP (3 * 8) p v ⬝ᵥ redModP (3 * 8) p v = 0 ∧
      IsLift (hamPow 3) p (redModP (3 * 8) p v) v ∧ K.L' = nbrOf (hamPow 3) p v :=
  lift_of_step (hamPow_orth 3) hp2 K hL hKp

/-! ## 4. Three 2-steps between `N(A₁²⁴)` and `Λ` -/

/-- **The step `N(A₁²⁴) → Λ`** along `(−3, 1, …, 1)` with dual `2e₁`. -/
def golayStep : KneserData (halfDot 24) where
  L := latA golayLeech
  p := 2
  hp := Nat.prime_two
  v := toQ 24 (leechM 23)
  y := toQ 24 leechY
  hv := ⟨_, leechV_mem_constrA, rfl⟩
  hy := ⟨_, leechY_mem, rfl⟩
  hyv := by rw [halfDot_toQ, leechY_dot]; norm_num
  hvv := ⟨2, by rw [halfDot_toQ, leechV_dot]; norm_num⟩
  symm := halfDot_symm 24
  integral := latA_integral golayLeech_orth
  even := latA_even golay_dbl

theorem golayStep_L' : golayStep.L' = leechQ := leechQ_eq_neighbour.symm

theorem leechQ_integral : IsIntegral (halfDot 24) leechQ := golayStep_L' ▸ golayStep.integral_L'

theorem leechQ_even24 : IsEven (halfDot 24) leechQ := golayStep_L' ▸ golayStep.even_L'

/-- **The step `Λ → N(A₁²⁴)`**: the reverse of `golayStep`. -/
noncomputable def leechA1Step : KneserData (halfDot 24) := kneserReverse golayStep

theorem leechA1Step_L : leechA1Step.L = leechQ := golayStep_L'

theorem leechA1Step_L' : leechA1Step.L' = latA golayLeech := kneserReverse_L' golayStep

/-- `a = (4, 4, 0, …, 0)/2`, of norm `4`. -/
def xa : Fin 24 → ℤ := ![4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem xa_mem : xa ∈ leechInt := (mem_leechInt_iff xa).2 (by decide +kernel)

/-- The integer vector of `v = a + 2w`. -/
def xv : Fin 24 → ℤ := xa + (2 : ℤ) • leechM 23

/-- The integer vector of `y = w − 3a`. -/
def xy : Fin 24 → ℤ := leechM 23 - (3 : ℤ) • xa

theorem xv_mem : xv ∈ leechInt := leechInt.add_mem xa_mem (leechInt.zsmul_mem leechM_23_mem 2)

theorem xy_mem : xy ∈ leechInt := leechInt.sub_mem leechM_23_mem (leechInt.zsmul_mem xa_mem 3)

theorem xa_dot : xa ⬝ᵥ xa = 32 := by decide +kernel

theorem xy_xv : xy ⬝ᵥ xv = 8 := by decide +kernel

theorem xv_xv : xv ⬝ᵥ xv = 128 := by decide +kernel

/-- `½ toQ` of an integer vector. -/
noncomputable def hq (x : Fin 24 → ℤ) : Fin 24 → ℚ := (2 : ℚ)⁻¹ • toQ 24 x

theorem hq_mem {x : Fin 24 → ℤ} (hx : x ∈ leechInt) : hq x ∈ leechQ := mem_leechQ.2 ⟨x, hx, rfl⟩

/-- **The step `Λ → Λ`** along `v = a + 2w`, `a = (2, 2, 0, …, 0)`, `w = ½ (−3, 1, …, 1)`, with dual `w − 3a`. -/
noncomputable def leechSelfStep : KneserData (halfDot 24) where
  L := leechQ
  p := 2
  hp := Nat.prime_two
  v := hq xv
  y := hq xy
  hv := hq_mem xv_mem
  hy := hq_mem xy_mem
  hyv := by rw [hq, hq, halfDot_leechQ, xy_xv]; norm_num
  hvv := ⟨2, by rw [hq, halfDot_leechQ, xv_xv]; norm_num⟩
  symm := halfDot_symm 24
  integral := leechQ_integral
  even := leechQ_even24

theorem hq_v : hq xv = hq xa + (2 : ℚ) • hq (leechM 23) := by
  funext i
  simp only [hq, xv, Pi.add_apply, Pi.smul_apply, toQ_apply, smul_eq_mul]
  push_cast
  ring

/-- **The step `Λ → Λ` returns to `Λ`**: its neighbour is the reflection of `Λ` in `a`. -/
theorem leechSelf_isIsom : IsIsom leechQ leechSelfStep.L' :=
  isIsom_of_two_refl leechSelfStep rfl (hq_mem xa_mem) (hq_mem leechM_23_mem)
    (by rw [hq, halfDot_leechQ, xa_dot]; norm_num) hq_v

/-! ## 5. The class map -/

open Classical in
/-- The class in the table of a lattice of `ℚ²⁴`: `23` if it is the Leech lattice, `22` if it is `N(A₁²⁴)`; the other
classes are not lattices of the tree, and every other lattice goes to `0`. -/
noncomputable def cls24 (A : AddSubgroup (Fin 24 → ℚ)) : Fin 24 :=
  if IsIsom A leechQ then 23 else if IsIsom A (latA golayLeech) then 22 else 0

theorem cls24_of_isIsom {A A' : AddSubgroup (Fin 24 → ℚ)} (h : IsIsom A A') : cls24 A = cls24 A' := by
  classical
  have e1 : IsIsom A leechQ ↔ IsIsom A' leechQ :=
    ⟨fun h' => (isIsom_symm h).trans h', fun h' => h.trans h'⟩
  have e2 : IsIsom A (latA golayLeech) ↔ IsIsom A' (latA golayLeech) :=
    ⟨fun h' => (isIsom_symm h).trans h', fun h' => h.trans h'⟩
  unfold cls24
  simp only [e1, e2]

theorem cls24_leech : cls24 leechQ = 23 := by
  classical
  unfold cls24
  rw [if_pos (isIsom_refl' _)]

theorem cls24_golay : cls24 (latA golayLeech) = 22 := by
  classical
  unfold cls24
  rw [if_neg leech_not_isIsom, if_pos (isIsom_refl' _)]

/-! ## 6. The Leech row on steps -/

/-- **The three entries `98280`, `8292375`, `4096` each have a step from the lattices**, with that class pair and its map.
-/
theorem leech_row_steps :
    (cls24 leechSelfStep.L = 23 ∧ cls24 leechSelfStep.L' = 23 ∧ nbr24Two 23 23 = 98280 ∧
      (plusU leechSelfStep.L').map (nbrIso (halfDot 24) 2 leechSelfStep.v leechSelfStep.y).toAddMonoidHom =
        plusU leechQ) ∧
    (cls24 leechA1Step.L = 23 ∧ cls24 leechA1Step.L' = 22 ∧ nbr24Two 23 22 = 8292375 ∧
      (plusU (latA golayLeech)).map (nbrIso (halfDot 24) 2 leechA1Step.v leechA1Step.y).toAddMonoidHom =
        plusU leechQ) ∧
    (cls24 golayStep.L = 22 ∧ cls24 golayStep.L' = 23 ∧ nbr24Two 22 23 = 4096 ∧
      (plusU leechQ).map (nbrIso (halfDot 24) 2 golayStep.v golayStep.y).toAddMonoidHom =
        plusU (latA golayLeech)) := by
  have hS : cls24 leechSelfStep.L' = 23 := by
    rw [← cls24_of_isIsom leechSelf_isIsom, cls24_leech]
  have h1 := (kneser_plane leechSelfStep).1
  have h2 := (kneser_plane leechA1Step).1
  have h3 := (kneser_plane golayStep).1
  rw [leechA1Step_L', leechA1Step_L] at h2
  rw [golayStep_L'] at h3
  exact ⟨⟨cls24_leech, hS, by decide +kernel, h1⟩,
    ⟨by rw [leechA1Step_L, cls24_leech], by rw [leechA1Step_L', cls24_golay], by decide +kernel, h2⟩,
    ⟨cls24_golay, by rw [golayStep_L', cls24_leech], by decide +kernel, h3⟩⟩

/-! ## 7. The absolute shtukas -/

/-- **The absolute shtuka of a Kneser step of rank 24** with the table `rank24 nbrOdd` as moduli: the step's
modification, the class map `cls24`, the count, and the Frobenius equation. -/
noncomputable def absShtuka24 (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hG : GlobalHolonomy (rank24 nbrOdd))
    (K : KneserData (halfDot 24)) (hc : 0 < (rank24 nbrOdd).nbr K.p (cls24 K.L) (cls24 K.L')) :
    AbsShtuka (Fin 24 → ℚ) where
  toLegModification := K.toLegModification
  leg := K.p
  legs_eq := rfl
  balanced := K.down_eq.trans K.up_eq.symm
  moduli := ofGenus (rank24 nbrOdd)
  cls := cls24
  counted := hc
  frobenius := hG

/-- **The three steps of the Leech row are absolute shtukas, with their maps.** Given the Frobenius equation of the
rank-24 table, each of `Λ → Λ`, `Λ → N(A₁²⁴)`, `N(A₁²⁴) → Λ` is an `AbsShtuka` with moduli the table, leg `2`, and the
isometry `nbrIso` carrying `L' ⊕ U` onto `L ⊕ U`. -/
theorem leech_absShtukas (nbrOdd : ℕ → Fin 24 → Fin 24 → ℕ) (hG : GlobalHolonomy (rank24 nbrOdd)) :
    ∀ K ∈ ({leechSelfStep, leechA1Step, golayStep} : Set (KneserData (halfDot 24))),
      ∃ X : AbsShtuka (Fin 24 → ℚ), X.toLegModification = K.toLegModification ∧ X.leg = 2 ∧
        X.moduli = ofGenus (rank24 nbrOdd) ∧
        (plusU X.L').map (nbrIso (halfDot 24) 2 K.v K.y).toAddMonoidHom = plusU X.L := by
  obtain ⟨⟨a1, a2, -, -⟩, ⟨b1, b2, -, -⟩, ⟨c1, c2, -, -⟩⟩ := leech_row_steps
  have key : ∀ K : KneserData (halfDot 24), K.p = 2 → 0 < nbr24Two (cls24 K.L) (cls24 K.L') →
      ∃ X : AbsShtuka (Fin 24 → ℚ), X.toLegModification = K.toLegModification ∧ X.leg = 2 ∧
        X.moduli = ofGenus (rank24 nbrOdd) ∧
        (plusU X.L').map (nbrIso (halfDot 24) 2 K.v K.y).toAddMonoidHom = plusU X.L := by
    intro K hp hpos
    have hc : 0 < (rank24 nbrOdd).nbr K.p (cls24 K.L) (cls24 K.L') := by
      rw [hp, rank24_nbr_two]
      exact hpos
    refine ⟨absShtuka24 nbrOdd hG K hc, rfl, hp, rfl, ?_⟩
    have h := (kneser_plane K).1
    rw [hp] at h
    exact h
  rintro K (rfl | rfl | rfl)
  · exact key _ rfl (by rw [a1, a2]; decide +kernel)
  · exact key _ rfl (by rw [b1, b2]; decide +kernel)
  · exact key _ rfl (by rw [c1, c2]; decide +kernel)


/-! ## 8. Every norm-4 vector of the Leech lattice is a step back to the Leech lattice -/

section Dual

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

/-- **A vector of norm `4` in an even unimodular lattice pairs to `1` with a lattice vector.** -/
theorem exists_pair_one {L : AddSubgroup V} (hint : IsIntegral B L) (hev : IsEven B L)
    (hdual : ∀ q : V, (∀ x ∈ L, ∃ z : ℤ, B x q = z) → q ∈ L) {a : V} (ha : a ∈ L) (haa : B a a = 4) :
    ∃ y ∈ L, B y a = 1 := by
  let H : AddSubgroup ℤ :=
    { carrier := {t | ∃ x ∈ L, B x a = t}
      add_mem' := by
        rintro _ _ ⟨x, hx, hxt⟩ ⟨y, hy, hyt⟩
        exact ⟨x + y, L.add_mem hx hy, by rw [map_add, LinearMap.add_apply, hxt, hyt]; push_cast; ring⟩
      zero_mem' := ⟨0, L.zero_mem, by simp⟩
      neg_mem' := by
        rintro _ ⟨x, hx, hxt⟩
        exact ⟨-x, L.neg_mem hx, by rw [map_neg, LinearMap.neg_apply, hxt]; push_cast; ring⟩ }
  have hmemH : ∀ t, t ∈ H ↔ ∃ x ∈ L, B x a = t := fun _ => Iff.rfl
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic H
  rw [← AddSubgroup.zmultiples_eq_closure] at hd
  have hdH : ∀ t, t ∈ H ↔ ∃ k : ℤ, k * d = t := fun t => by
    rw [hd, AddSubgroup.mem_zmultiples_iff]
    simp only [smul_eq_mul]
  obtain ⟨k4, hk4⟩ := (hdH 4).1 ((hmemH 4).2 ⟨a, ha, by rw [haa]; norm_num⟩)
  have hd0 : d ≠ 0 := by rintro rfl; simp at hk4
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have had : (d : ℚ)⁻¹ • a ∈ L := hdual _ fun x hx => by
    obtain ⟨t, ht⟩ := hint x hx a ha
    obtain ⟨k, hk⟩ := (hdH t).1 ((hmemH t).2 ⟨x, hx, ht⟩)
    refine ⟨k, ?_⟩
    rw [map_smul, smul_eq_mul, ht, ← hk]
    push_cast
    field_simp
  obtain ⟨e, he⟩ := hev _ had
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, haa] at he
  have hed : e * (d * d) = 2 := by
    have h : ((e * (d * d) : ℤ) : ℚ) = 2 := by
      push_cast
      field_simp at he
      linarith
    exact_mod_cast h
  have hle : d * d ≤ 2 := Int.le_of_dvd (by norm_num) ⟨e, by rw [← hed]; ring⟩
  have h1 : d = 1 ∨ d = -1 := by
    have : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hdmem : d ∈ H := (hdH d).2 ⟨1, one_mul d⟩
  rcases h1 with rfl | rfl
  · obtain ⟨y, hy, hya⟩ := (hmemH 1).1 hdmem
    exact ⟨y, hy, by rw [hya]; norm_num⟩
  · obtain ⟨y, hy, hya⟩ := (hmemH _).1 hdmem
    exact ⟨-y, L.neg_mem hy, by rw [map_neg, LinearMap.neg_apply, hya]; norm_num⟩

/-- **Every vector of norm `4` in an even unimodular lattice gives a Kneser step at `2` back to the lattice**: the step
along `a + 2w`, whose neighbour is the reflection of `L` in `a`. -/
theorem step_of_norm4 (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hint : IsIntegral B L) (hev : IsEven B L)
    (hdual : ∀ q : V, (∀ x ∈ L, ∃ z : ℤ, B x q = z) → q ∈ L) {a : V} (ha : a ∈ L) (haa : B a a = 4) :
    ∃ K : KneserData B, K.L = L ∧ K.p = 2 ∧ (∃ w ∈ L, K.v = a + (2 : ℚ) • w) ∧
      K.L' = L.map (refl4 B a).toAddMonoidHom := by
  obtain ⟨y, hy, hya⟩ := exists_pair_one hint hev hdual ha haa
  let K : KneserData B := RH.HurwitzShtuka.kneserOfIsotropic L 2 Nat.prime_two a y ha hy hya 1
    (by rw [haa]; norm_num) hB hint hev
  have hKv : K.v = a + (2 : ℚ) • (-y) := by
    show a - (((2 : ℕ) : ℤ) * 1) • y = _
    rw [← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    module
  exact ⟨K, rfl, rfl, ⟨-y, L.neg_mem hy, hKv⟩, kneser_two_refl K rfl ha (L.neg_mem hy) haa hKv⟩

end Dual

/-- `Nᵀ N = 8 G⁻¹` for the Leech matrices. -/
theorem leechN_gram : leechNᵀ * leechN = (8 : ℤ) • leechGramInv := by decide +kernel

theorem leechM_row_mem (i : Fin 24) : leechM i ∈ leechInt :=
  mem_leechInt.2 ⟨Pi.single i 1, by funext j; simp [vecMul, dotProduct, Pi.single_apply]⟩

/-- **The Leech lattice `leechQ` is its own dual** for `½ x · y`. -/
theorem leechQ_dual (q : Fin 24 → ℚ) (hqd : ∀ x ∈ leechQ, ∃ z : ℤ, halfDot 24 x q = z) : q ∈ leechQ := by
  have hk : ∀ i, ∃ k : ℤ, (leechM.map (Int.cast : ℤ → ℚ) *ᵥ q) i = 4 * k := fun i => by
    obtain ⟨k, hk⟩ := hqd _ (hq_mem (leechM_row_mem i))
    refine ⟨k, ?_⟩
    rw [hq, halfDot_apply, smul_dotProduct, smul_eq_mul] at hk
    have e : (leechM.map (Int.cast : ℤ → ℚ) *ᵥ q) i = toQ 24 (leechM i) ⬝ᵥ q := by
      simp [mulVec, dotProduct, toQ_apply]
    rw [e]
    linarith
  choose k hk using hk
  have hNM : leechN.map (Int.cast : ℤ → ℚ) * leechM.map (Int.cast : ℤ → ℚ) = (8 : ℚ) • 1 := by
    ext i j
    have h := congrFun (congrFun leechN_mul_M i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
    by_cases hij : i = j <;> simp only [hij, if_true, if_false, mul_one, mul_zero] at h ⊢ <;> exact_mod_cast h
  have hMq : leechM.map (Int.cast : ℤ → ℚ) *ᵥ q = (4 : ℚ) • toQ 24 k := by
    funext i
    rw [hk i, Pi.smul_apply, toQ_apply, smul_eq_mul]
  have hq8 : (8 : ℚ) • q = (4 : ℚ) • (leechN.map (Int.cast : ℤ → ℚ) *ᵥ toQ 24 k) := by
    rw [← Matrix.mulVec_smul, ← hMq, Matrix.mulVec_mulVec, hNM, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hNk : leechN.map (Int.cast : ℤ → ℚ) *ᵥ toQ 24 k = toQ 24 (leechN *ᵥ k) := by
    funext i
    simp [mulVec, dotProduct, toQ_apply]
  have hxmem : leechN *ᵥ k ∈ leechInt := by
    rw [mem_leechInt_iff]
    intro j
    have h : (leechN *ᵥ k) ᵥ* leechN = (8 : ℤ) • (k ᵥ* leechGramInv) := by
      rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, leechN_gram, Matrix.vecMul_smul]
    rw [h]
    exact ⟨(k ᵥ* leechGramInv) j, by simp⟩
  refine mem_leechQ.2 ⟨_, hxmem, ?_⟩
  rw [← hNk]
  have h2 : q = (2 : ℚ)⁻¹ • (leechN.map (Int.cast : ℤ → ℚ) *ᵥ toQ 24 k) := by
    have := congrArg (fun x => (8 : ℚ)⁻¹ • x) hq8
    simp only [smul_smul] at this
    norm_num at this
    rw [this, one_div]
  exact h2.symm

/-- **Each of the `196560` vectors of norm `4` of the Leech lattice gives a 2-step from `Λ` back to its class**, with its
map: the neighbour is the reflection of `Λ` in the vector, in class `23` of the table, and `nbrIso` carries it plus the
plane onto `Λ ⊕ U`. The number of such vectors is `RH.PlaneJoins.leechQ_shell_two`. -/
theorem leech_norm4_steps :
    (∀ a ∈ leechQ, halfDot 24 a a = 4 →
      ∃ K : KneserData (halfDot 24), K.L = leechQ ∧ K.p = 2 ∧ (∃ w ∈ leechQ, K.v = a + (2 : ℚ) • w) ∧
        IsIsom leechQ K.L' ∧ cls24 K.L' = 23 ∧
        (plusU K.L').map (nbrIso (halfDot 24) 2 K.v K.y).toAddMonoidHom = plusU leechQ) ∧
    rL leechQ 2 = 196560 := by
  refine ⟨fun a ha haa => ?_, leechQ_shell_two⟩
  obtain ⟨K, hL, hp, ⟨w, hw, hv⟩, -⟩ := step_of_norm4 (halfDot_symm 24) leechQ_integral leechQ_even24
    (fun q hq => leechQ_dual q hq) ha haa
  have hiso : IsIsom leechQ K.L' := hL ▸ isIsom_of_two_refl K hp (hL ▸ ha) (hL ▸ hw) haa hv
  have h1 := (kneser_plane K).1
  rw [hL, hp] at h1
  exact ⟨K, hL, hp, ⟨w, hw, hv⟩, hiso, by rw [← cls24_of_isIsom hiso, cls24_leech], h1⟩

/-! ## 9. Tables matched along a bijection of classes: the supersingular genus and the quaternion genus -/

section Matching

open RH.ShtukaFamily (Connected)

/-- A reciprocal table has a positive entry `i → j` exactly when it has one `j → i`. -/
theorem nbr_pos_symm {G : GluedGenus} {p : ℕ} (hb : BalancedAt G p) {i j : G.ι} (h : 0 < G.nbr p i j) :
    0 < G.nbr p j i := by
  have h1 := hb i j
  have hj := G.aut_pos j
  have hi := G.aut_pos i
  by_contra h0
  push Not at h0
  have : G.nbr p j i = 0 := by omega
  rw [this, zero_mul] at h1
  exact (Nat.mul_ne_zero h.ne' hj.ne') h1

/-- **Connectivity moves along a matching of tables, transposed or not.** If `G'.nbr p (e i) (e j)` is
`G.nbr p j i` (the supersingular genus `RH.GluedGenus.ssGenus` reads the Brandt matrix transposed,
`RH.GluedGenus.hecke_eq_heckeAt_brandtGenus`) and `G` is reciprocal at `p`, then a connected `G` gives a connected `G'`. -/
theorem connected_of_transpose {G G' : GluedGenus} {p : ℕ} (e : G.ι ≃ G'.ι)
    (h : ∀ i j, G'.nbr p (e i) (e j) = G.nbr p j i) (hb : BalancedAt G p) (hc : Connected G p) :
    Connected G' p := by
  classical
  intro s hs hne
  have hs' : (s.preimage e e.injective.injOn).Nonempty := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨e.symm x, by simp [hx]⟩
  have hne' : s.preimage e e.injective.injOn ≠ Finset.univ := by
    intro hu
    apply hne
    ext x
    have := Finset.mem_univ (e.symm x)
    rw [← hu, Finset.mem_preimage, Equiv.apply_symm_apply] at this
    simp [this]
  obtain ⟨i, hi, j, hj, hij⟩ := hc _ hs' hne'
  rw [Finset.mem_preimage] at hi hj
  exact ⟨e i, hi, e j, hj, by rw [h]; exact nbr_pos_symm hb hij⟩

/-- The same without transposition. -/
theorem connected_of_matching {G G' : GluedGenus} {p : ℕ} (e : G.ι ≃ G'.ι)
    (h : ∀ i j, G'.nbr p (e i) (e j) = G.nbr p i j) (hc : Connected G p) : Connected G' p := by
  classical
  intro s hs hne
  have hs' : (s.preimage e e.injective.injOn).Nonempty := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨e.symm x, by simp [hx]⟩
  have hne' : s.preimage e e.injective.injOn ≠ Finset.univ := by
    intro hu
    apply hne
    ext x
    have := Finset.mem_univ (e.symm x)
    rw [← hu, Finset.mem_preimage, Equiv.apply_symm_apply] at this
    simp [this]
  obtain ⟨i, hi, j, hj, hij⟩ := hc _ hs' hne'
  rw [Finset.mem_preimage] at hi hj
  exact ⟨e i, hi, e j, hj, by rw [h]; exact hij⟩

/-- **A counted step moves along a transposed matching**: a positive entry `i → j` of a reciprocal `G` is a positive entry
`e i → e j` of `G'`, so the leg of an absolute shtuka counted in one table is counted in the other. -/
theorem counted_of_transpose {G G' : GluedGenus} {p : ℕ} (e : G.ι ≃ G'.ι)
    (h : ∀ i j, G'.nbr p (e i) (e j) = G.nbr p j i) (hb : BalancedAt G p) {i j : G.ι} (hij : 0 < G.nbr p i j) :
    0 < G'.nbr p (e i) (e j) := by
  rw [h]
  exact nbr_pos_symm hb hij

end Matching

end RH.PlaneJoins

#print axioms RH.PlaneJoins.refl4_isometry
#print axioms RH.PlaneJoins.refl4_refl4
#print axioms RH.PlaneJoins.kneser_two_refl
#print axioms RH.PlaneJoins.isIsom_symm
#print axioms RH.PlaneJoins.isIsom_of_two_refl
#print axioms RH.PlaneJoins.golay_kneser_on_line
#print axioms RH.PlaneJoins.golay_lift_of_step
#print axioms RH.PlaneJoins.e8cube_kneser_on_line
#print axioms RH.PlaneJoins.e8cube_lift_of_step
#print axioms RH.PlaneJoins.golayStep_L'
#print axioms RH.PlaneJoins.leechA1Step_L'
#print axioms RH.PlaneJoins.leechSelf_isIsom
#print axioms RH.PlaneJoins.cls24_of_isIsom
#print axioms RH.PlaneJoins.cls24_leech
#print axioms RH.PlaneJoins.cls24_golay
#print axioms RH.PlaneJoins.leech_row_steps
#print axioms RH.PlaneJoins.absShtuka24
#print axioms RH.PlaneJoins.leech_absShtukas
#print axioms RH.PlaneJoins.exists_pair_one
#print axioms RH.PlaneJoins.step_of_norm4
#print axioms RH.PlaneJoins.leechN_gram
#print axioms RH.PlaneJoins.leechQ_dual
#print axioms RH.PlaneJoins.leech_norm4_steps
#print axioms RH.PlaneJoins.nbr_pos_symm
#print axioms RH.PlaneJoins.connected_of_transpose
#print axioms RH.PlaneJoins.connected_of_matching
#print axioms RH.PlaneJoins.counted_of_transpose
