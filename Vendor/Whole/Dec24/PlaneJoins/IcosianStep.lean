import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.RingStep
import Vendor.Whole.Dec24.PlaneJoins.AE3Star

/-!
# The icosian step under the trace: a step of `ℚ⁸ ⊕ U ⊕ U`, and the steps of `E8` at the split primes

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"

`RH.PlaneJoins.RingStep.icosian_step` is the step at `2` on the icosians over `ℤ[φ]`, at the real place `φ`. Here the
icosians are written over the golden field itself, `GK = RH.GoldenResidue.K = ℚ(ω)`, `ω² = 1 + ω`, so that both places are
present, and the trace is taken.

**The trace.** `OK` is `ℤ[ω] ⊂ GK`; `icoK x y = 2 (x · y)` on `V = GK⁴`; `iotaQ : ℚ⁸ → V` the fold in simple-root
coordinates (`iotaQ_foldZ`, and `sigma_iota`: read at `φ` it is `RH.Connect.H4Fold.foldQ`); `kappa` its inverse
(`kappa_iota`, `iota_kappa`); `Lic` the image of `ℤ⁸`, the icosians.
* **`re_icoK`**: `(icoK (ι v) (ι w)).re = vᵀ E₈ w`. The trace form `Tr(B/(√5 φ))` of `RingStep.e8_trace_form` is the real part
  `re` (`trace_re`: `Tr((3 − ω)/5 · z) = re z`).
* `om_smul_iota`: `ω · ι v = ι (C v)`, the clock. **`ic_lattice`**, **`ic_integral`**, **`ic_even`**: `Lic` is an
  `OK`-lattice with `icoK` integral and even.
* **`trace_plane`**, **`plane_basis`**: `OK²` with `re ∘ hypB` is `U ⊕ U`, with the basis `(1, 0), (ω, 0), (0, 1), (0, ω)`.
* `PhiL`, `PsiL`, **`trace_Phi`**, **`Phi_Z12`**: `ℚ⁸ ⊕ ℚ² ⊕ ℚ² ≅ V ⊕ GK²` carries `E₈ ⊕ U ⊕ U` (`Q12`) to the trace form and
  `ℤ¹²` onto `Lic ⊕ OK²`.

**The step at `2`.** **`trace_step_two`**: `stepQ = Ψ ∘ stepK icoK 2 vI yI ∘ Φ` is a `ℚ`-linear isometry of `E₈ ⊕ U ⊕ U`
carrying `Ψ(neighbour ⊕ OK²)` onto `ℤ¹²`; `vI = ι (wV)`, `yI = ι (wY)` of `icosian_step`. **`trace_nbr_even`**: the
neighbour is even and integral for the trace form. **`mem_two_iff`**: its sublattice `{x ∈ Lic | icoK x vI ∈ 2 OK}` is cut
out by the two conditions `re (icoK x vI) ∈ 2ℤ`, `re (icoK x (ω vI)) ∈ 2ℤ`.

**The steps at the split primes.** **`mem_pi_iff`**: for `π ∈ OK` of norm a rational prime `p`, `z ∈ πOK` iff
`re (π̄ z) ∈ pℤ`. **`trace_kneser`**: the `OK`-neighbour at `π` along `v` is, under the trace, Kneser's `p`-neighbour
`RH.AbsoluteShtuka.kneserL'` of the trace lattice along `w = π̄ v`, with `w/p = v/π` and `re (icoK w w) ∈ 2p²ℤ`.
**`split_step_five`**: at `π = 2 + ω` (norm 5) along `vP = ι (−1, −1, −1, −1, 1, −1, 0, 0)`: the icosian step at `π`, and
its trace is the `5`-neighbour of `E8` (`Lic` with `re ∘ icoK` is `E8`, `re_icoK`).

`coxW_eq_coxAE3`: the Coxeter element of `RingStep` is `RH.PlaneJoins.coxAE3`, so `cox_clock` reads on `coxAE3`.

Why it is here: the golden field's steps and the rational Kneser steps of `E8` are one step: at `2` the step of `ℤ[φ]`
traces to a step of `ℚ⁸ ⊕ U ⊕ U`, and at a prime of norm `p` it traces to Kneser's `p`-neighbour.

Not here: that the traced neighbour is isometric to `E8`. The tree carries `E8`'s class number one as data
(`RH.GlobalShtuka`, "here it is data, as for `rank8`"), not as a theorem; so is its unimodularity. The index of the sublattice
at `2` is not counted.
-/

set_option autoImplicit false

namespace RH.PlaneJoins.IcosianStep

open RH.PlaneJoins.FieldPlane RH.PlaneJoins.RingStep Matrix

attribute [local instance 10000] instDecidableEqFin Fintype.decidablePiFintype Matrix.decidableEq

/-- The golden field `ℚ(ω)`, `ω² = 1 + ω`. -/
abbrev GK := RH.GoldenResidue.K

/-- `GK⁴`, the quaternions over the golden field in coordinates. -/
abbrev V := Fin 4 → GK

/-- `ω`. -/
def om : GK := ⟨0, 1⟩

@[simp] theorem gk_re_one : (1 : GK).re = 1 := rfl
@[simp] theorem gk_im_one : (1 : GK).im = 0 := rfl
@[simp] theorem gk_re_two : (2 : GK).re = 2 := rfl
@[simp] theorem gk_im_two : (2 : GK).im = 0 := rfl
@[simp] theorem gk_re_3 : (3 : GK).re = 3 := rfl
@[simp] theorem gk_im_3 : (3 : GK).im = 0 := rfl
@[simp] theorem gk_re_4 : (4 : GK).re = 4 := rfl
@[simp] theorem gk_im_4 : (4 : GK).im = 0 := rfl
@[simp] theorem gk_re_5 : (5 : GK).re = 5 := rfl
@[simp] theorem gk_im_5 : (5 : GK).im = 0 := rfl
@[simp] theorem gk_re_8 : (8 : GK).re = 8 := rfl
@[simp] theorem gk_im_8 : (8 : GK).im = 0 := rfl
@[simp] theorem gk_re_zero : (0 : GK).re = 0 := rfl
@[simp] theorem gk_im_zero : (0 : GK).im = 0 := rfl

@[simp] theorem om_re : om.re = 0 := rfl
@[simp] theorem om_im : om.im = 1 := rfl

/-! ## 1. `ℤ[ω]`, the form, the fold -/

/-- `ℤ[ω] ⊂ GK`. -/
def OK : Subring GK where
  carrier := {z | (∃ a : ℤ, z.re = a) ∧ ∃ b : ℤ, z.im = b}
  mul_mem' := by
    rintro x y ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩
    exact ⟨⟨a * c + b * d, by rw [QuadraticAlgebra.re_mul, ha, hb, hc, hd]; push_cast; ring⟩,
      a * d + b * c + b * d, by rw [QuadraticAlgebra.im_mul, ha, hb, hc, hd]; push_cast; ring⟩
  one_mem' := ⟨⟨1, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩
    exact ⟨⟨a + c, by rw [QuadraticAlgebra.re_add, ha, hc]; push_cast; ring⟩, b + d,
      by rw [QuadraticAlgebra.im_add, hb, hd]; push_cast; ring⟩
  zero_mem' := ⟨⟨0, by simp⟩, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨⟨-a, by rw [QuadraticAlgebra.re_neg, ha]; push_cast; ring⟩, -b, by rw [QuadraticAlgebra.im_neg, hb]; push_cast; ring⟩

theorem mem_OK {z : GK} : z ∈ OK ↔ (∃ a : ℤ, z.re = a) ∧ ∃ b : ℤ, z.im = b := Iff.rfl

theorem mk_mem (a b : ℤ) : (⟨a, b⟩ : GK) ∈ OK := ⟨⟨a, rfl⟩, b, rfl⟩

theorem om_mem : om ∈ OK := ⟨⟨0, by simp⟩, 1, by simp⟩

theorem eq_mk_of_mem {z : GK} (hz : z ∈ OK) : ∃ a b : ℤ, z = ⟨a, b⟩ := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hz
  exact ⟨a, b, QuadraticAlgebra.ext ha hb⟩

theorem star_mem {z : GK} (hz : z ∈ OK) : star z ∈ OK := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hz
  exact ⟨⟨a + b, by rw [QuadraticAlgebra.re_star, ha, hb]; push_cast; ring⟩, -b,
    by rw [QuadraticAlgebra.im_star, hb]; push_cast; ring⟩

/-- `icoK x y = 2 (x · y)`. -/
def icoK : LinearMap.BilinForm GK V :=
  LinearMap.mk₂ GK (fun x y => 2 * (x ⬝ᵥ y))
    (fun _ _ _ => by rw [add_dotProduct, mul_add])
    (fun _ _ _ => by rw [smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [dotProduct_add, mul_add])
    (fun _ _ _ => by rw [dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring)

theorem icoK_apply (x y : V) : icoK x y = 2 * (x ⬝ᵥ y) := rfl

theorem icoK_symm (x y : V) : icoK x y = icoK y x := by rw [icoK_apply, icoK_apply, dotProduct_comm]

/-- The fold in simple-root coordinates, over `ℚ`. -/
def iotaF (v : Fin 8 → ℚ) : V :=
  ![⟨(-v 3 + v 4 + v 7) / 2, (-v 0 + v 3 - v 4 + v 7) / 2⟩,
    ⟨(-v 1 - v 2 + v 3 + v 6 - v 7) / 2, (-v 0 - v 1 + v 2 + v 5 - v 6) / 2⟩,
    ⟨(v 4 - v 5) / 2, (-v 0 + v 1 + v 2 - v 3 + v 6 - v 7) / 2⟩,
    ⟨(v 1 - v 2 + v 5 - v 6) / 2, (-v 0 + v 4 - v 5) / 2⟩]

/-- The fold as a `ℚ`-linear map. -/
def iotaQ : (Fin 8 → ℚ) →ₗ[ℚ] V where
  toFun := iotaF
  map_add' a b := by
    funext i; fin_cases i <;> ext <;> simp [iotaF] <;> ring
  map_smul' c a := by
    funext i; fin_cases i <;> ext <;> simp [iotaF] <;> ring

theorem iotaQ_apply (v : Fin 8 → ℚ) : iotaQ v = iotaF v := rfl

/-- The inverse coordinates. -/
def kappa (x : V) : Fin 8 → ℚ :=
  ![2 * (x 2).re - 2 * (x 3).im,
    (x 0).im + 3 * (x 2).re + (x 2).im + (x 3).re - 2 * (x 3).im,
    (x 0).im + (x 1).im + 4 * (x 2).re + (x 2).im - 3 * (x 3).im,
    2 * (x 0).im + (x 1).re + (x 1).im + 6 * (x 2).re + (x 2).im + (x 3).re - 4 * (x 3).im,
    (x 0).re + (x 0).im + (x 1).re + (x 1).im + 5 * (x 2).re + (x 2).im + (x 3).re - 3 * (x 3).im,
    (x 0).re + (x 0).im + (x 1).re + (x 1).im + 3 * (x 2).re + (x 2).im + (x 3).re - 3 * (x 3).im,
    (x 0).re + (x 0).im + (x 1).re + 2 * (x 2).re + (x 2).im - 2 * (x 3).im,
    (x 0).re + (x 0).im + (x 2).re - (x 3).im]

theorem kappa_iota (v : Fin 8 → ℚ) : kappa (iotaQ v) = v := by
  funext i; fin_cases i <;> simp [kappa, iotaQ_apply, iotaF] <;> ring

theorem iota_kappa (x : V) : iotaQ (kappa x) = x := by
  funext i; fin_cases i <;> ext <;> simp [kappa, iotaQ_apply, iotaF] <;> ring

theorem kappa_add (x y : V) : kappa (x + y) = kappa x + kappa y := by
  funext i; fin_cases i <;> simp [kappa] <;> ring

theorem kappa_smul (c : ℚ) (x : V) : kappa (c • x) = c • kappa x := by
  funext i; fin_cases i <;> simp [kappa] <;> ring

/-- The fold of `ℤ⁸`. -/
def iotaZ : (Fin 8 → ℤ) →+ V where
  toFun v := iotaQ fun i => (v i : ℚ)
  map_zero' := by
    rw [show (fun i => (((0 : Fin 8 → ℤ) i : ℤ) : ℚ)) = 0 from funext fun i => by simp, map_zero]
  map_add' a b := by
    rw [← map_add]; congr 1; funext i; simp

theorem iotaZ_apply (v : Fin 8 → ℤ) : iotaZ v = iotaQ fun i => (v i : ℚ) := rfl

/-- The icosians in `GK⁴`. -/
def Lic : AddSubgroup V := iotaZ.range

theorem mem_Lic {x : V} : x ∈ Lic ↔ ∀ i, ∃ n : ℤ, kappa x i = n := by
  constructor
  · rintro ⟨v, rfl⟩ i
    exact ⟨v i, by rw [iotaZ_apply, kappa_iota]⟩
  · intro h
    choose n hn using h
    refine ⟨n, ?_⟩
    rw [iotaZ_apply, ← iota_kappa x]
    congr 1
    funext i
    exact (hn i).symm

/-- **The fold is the icosian ring's**: `iotaZ v` read in `ℚ(ω)` has coordinates the halved fold `foldZ (toSRE v) / 4`. -/
theorem iotaQ_foldZ (v : Fin 8 → ℤ) :
    iotaZ v = ![⟨((RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE v)).x0.1 : ℚ) / 4,
        ((RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE v)).x0.2 : ℚ) / 4⟩,
      ⟨((RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE v)).x1.1 : ℚ) / 4,
        ((RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE v)).x1.2 : ℚ) / 4⟩,
      ⟨((RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE v)).x2.1 : ℚ) / 4,
        ((RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE v)).x2.2 : ℚ) / 4⟩,
      ⟨((RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE v)).x3.1 : ℚ) / 4,
        ((RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE v)).x3.2 : ℚ) / 4⟩] := by
  funext i
  fin_cases i <;> ext <;>
    simp [iotaZ_apply, iotaQ_apply, iotaF, RH.Connect.H4Fold.foldZ, RH.Connect.H4Fold.toSRE, Fin.sum_univ_eight,
      RH.Connect.H4Fold.srm2, RH.Connect.H4Fold.nodeMap] <;> ring

/-! ## 2. The trace form is the real part, and on `Lic` it is `E8` -/

/-- `Tr ((3 − ω)/5 · z) = re z`: the weight `1/(√5 φ) = (3 − ω)/5` of `e8_trace_form` turns the trace into `re`. -/
theorem trace_re (z : GK) : Algebra.trace ℚ GK (⟨3 / 5, -1 / 5⟩ * z) = z.re := by
  rw [RH.GoldenResidue.trace_eq]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

/-- **`re (icoK (ι v) (ι w)) = vᵀ E₈ w`.** -/
theorem re_icoK (v w : Fin 8 → ℚ) :
    (icoK (iotaQ v) (iotaQ w)).re = v ⬝ᵥ (CartanMatrix.E₈.map (Int.cast : ℤ → ℚ) *ᵥ w) := by
  simp [icoK_apply, iotaQ_apply, iotaF, dotProduct, Fin.sum_univ_four, Fin.sum_univ_eight, mulVec, CartanMatrix.E₈]
  ring

theorem re_icoK_int (v w : Fin 8 → ℤ) :
    (icoK (iotaZ v) (iotaZ w)).re = ((v ⬝ᵥ (CartanMatrix.E₈ *ᵥ w) : ℤ) : ℚ) := by
  rw [iotaZ_apply, iotaZ_apply, re_icoK]
  simp [dotProduct, Fin.sum_univ_eight, mulVec, CartanMatrix.E₈]

/-- **The clock**: `ω · ι v = ι (C v)`. -/
theorem om_smul_iota (v : Fin 8 → ℤ) : om • iotaZ v = iotaZ (RH.Connect.H4Fold.clock *ᵥ v) := by
  funext i
  fin_cases i <;> ext <;>
    simp [iotaZ_apply, iotaQ_apply, iotaF, om, dotProduct, Fin.sum_univ_eight, RH.Connect.H4Fold.clock] <;> ring

theorem re_om_mul (z : GK) : (om * z).re = z.im := by simp [om]

theorem icoK_int_mem (v w : Fin 8 → ℤ) : icoK (iotaZ v) (iotaZ w) ∈ OK := by
  refine ⟨⟨v ⬝ᵥ (CartanMatrix.E₈ *ᵥ w), re_icoK_int v w⟩, (RH.Connect.H4Fold.clock *ᵥ v) ⬝ᵥ (CartanMatrix.E₈ *ᵥ w), ?_⟩
  rw [← re_om_mul, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, om_smul_iota, re_icoK_int]

/-- The two halves of `icoK (ι v) (ι v)`. -/
def P1 (v : Fin 8 → ℤ) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2
    - v 0 * v 2 - v 1 * v 3 - v 2 * v 3 - v 3 * v 4 - v 4 * v 5 - v 5 * v 6 - v 6 * v 7

def P2 (v : Fin 8 → ℤ) : ℤ :=
  v 0 ^ 2 - v 0 * v 4 + v 1 ^ 2 - v 1 * v 3 + v 1 * v 4 - 2 * v 1 * v 5 + v 1 * v 6 + v 2 * v 6 - v 2 * v 7
    + v 3 * v 5 - v 3 * v 6 + v 3 * v 7 - v 4 * v 7 + v 7 ^ 2

theorem icoK_self (v : Fin 8 → ℤ) : icoK (iotaZ v) (iotaZ v) = 2 * (⟨P1 v, P2 v⟩ : GK) := by
  ext
  · simp [icoK_apply, iotaZ_apply, iotaQ_apply, iotaF, dotProduct, Fin.sum_univ_four, P1]
    ring
  · simp [icoK_apply, iotaZ_apply, iotaQ_apply, iotaF, dotProduct, Fin.sum_univ_four, P2]
    ring

/-- **`Lic` is an `OK`-lattice.** -/
theorem ic_lattice : IsOLattice OK Lic := by
  rintro a ha _ ⟨v, rfl⟩
  obtain ⟨m, n, rfl⟩ := eq_mk_of_mem ha
  have e : (⟨(m : ℚ), (n : ℚ)⟩ : GK) = (m : GK) + (n : GK) * om := by
    ext <;> simp [om]
  rw [e, add_smul, mul_smul, om_smul_iota, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  exact add_mem (zsmul_mem (AddMonoidHom.mem_range.2 ⟨v, rfl⟩) m) (zsmul_mem (AddMonoidHom.mem_range.2 ⟨_, rfl⟩) n)

/-- **`icoK` is `OK`-valued on `Lic`.** -/
theorem ic_integral : IntegralO icoK OK Lic := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  exact icoK_int_mem v w

/-- **and even.** -/
theorem ic_even : EvenO icoK OK Lic := by
  rintro _ ⟨v, rfl⟩
  exact ⟨_, mk_mem _ _, icoK_self v⟩

/-- **Read at `φ`, the fold is `RH.Connect.H4Fold.foldQ`.** -/
theorem sigma_iota (v : Fin 8 → ℤ) :
    (⟨RH.GoldenResidue.σp (iotaZ v 0), RH.GoldenResidue.σp (iotaZ v 1), RH.GoldenResidue.σp (iotaZ v 2),
      RH.GoldenResidue.σp (iotaZ v 3)⟩ : Quaternion ℝ) = RH.Connect.H4Fold.foldQ v := by
  have h := RH.Connect.H4Fold.fold_even v
  obtain ⟨p, hp⟩ : ∃ p, p = (RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE v)).half := ⟨_, rfl⟩
  rw [← hp] at h
  rw [RH.Connect.H4Fold.foldQ, ← hp, iotaQ_foldZ]
  rw [← h]
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := p
  ext <;>
    simp [RH.GoldenResidue.σp_apply, GoldenIcosian.Q8.twice, GoldenIcosian.R, GoldenIcosian.cv] <;> ring

/-! ## 3. The plane `OK²` under the trace is `U ⊕ U` -/

/-- **The plane under the trace.** -/
theorem trace_plane (a1 a2 b1 b2 a1' a2' b1' b2' : ℚ) :
    (RH.ZQSwitch.hypB ((⟨a1, a2⟩ : GK), (⟨b1, b2⟩ : GK)) (⟨a1', a2'⟩, ⟨b1', b2'⟩)).re =
      (a1 * b1' + b1 * a1') + (a2 * b2' + b2 * a2') := by
  simp [RH.ZQSwitch.hypB]
  ring

/-- **The explicit basis of `U ⊕ U`**: `e₁ = (1, 0)`, `e₂ = (ω, 0)`, `f₁ = (0, 1)`, `f₂ = (0, ω)`. -/
theorem plane_basis :
    let e : Fin 2 → GK × GK := ![(1, 0), (om, 0)]
    let f : Fin 2 → GK × GK := ![(0, 1), (0, om)]
    (∀ i j, (RH.ZQSwitch.hypB (e i) (e j)).re = 0) ∧ (∀ i j, (RH.ZQSwitch.hypB (f i) (f j)).re = 0) ∧
      ∀ i j, (RH.ZQSwitch.hypB (e i) (f j)).re = if i = j then 1 else 0 := by
  intro e f
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [e, f, RH.ZQSwitch.hypB, om]

/-! ## 4. `ℚ⁸ ⊕ U ⊕ U` and `V ⊕ GK²` -/

/-- The form `E₈ ⊕ U ⊕ U` on `ℚ⁸ × ℚ² × ℚ²`. -/
def Q12 (X Y : (Fin 8 → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) : ℚ :=
  X.1 ⬝ᵥ (CartanMatrix.E₈.map (Int.cast : ℤ → ℚ) *ᵥ Y.1) + (X.2.1.1 * Y.2.1.2 + X.2.1.2 * Y.2.1.1) +
    (X.2.2.1 * Y.2.2.2 + X.2.2.2 * Y.2.2.1)

/-- The trace form on `V ⊕ GK²`. -/
def T (X Y : V × GK × GK) : ℚ := (formK icoK X Y).re

/-- `Φ : ℚ⁸ × ℚ² × ℚ² → V × GK × GK`. -/
def PhiL : ((Fin 8 → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] (V × GK × GK) where
  toFun X := (iotaQ X.1, ⟨X.2.1.1, X.2.2.1⟩, ⟨X.2.1.2, X.2.2.2⟩)
  map_add' X Y := by
    refine Prod.ext (map_add _ _ _) (Prod.ext ?_ ?_) <;> ext <;> simp
  map_smul' c X := by
    refine Prod.ext (map_smul _ _ _) (Prod.ext ?_ ?_) <;> ext <;> simp

/-- `Ψ = Φ⁻¹`. -/
def PsiL : (V × GK × GK) →ₗ[ℚ] ((Fin 8 → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) where
  toFun x := (kappa x.1, (x.2.1.re, x.2.2.re), (x.2.1.im, x.2.2.im))
  map_add' x y := by
    refine Prod.ext (kappa_add _ _) (Prod.ext ?_ ?_) <;> simp
  map_smul' c x := by
    refine Prod.ext (kappa_smul _ _) (Prod.ext ?_ ?_) <;> simp

theorem Psi_Phi (X : (Fin 8 → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) : PsiL (PhiL X) = X := by
  obtain ⟨v, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := X
  exact Prod.ext (kappa_iota v) rfl

theorem Phi_Psi (x : V × GK × GK) : PhiL (PsiL x) = x := by
  obtain ⟨x, α, β⟩ := x
  exact Prod.ext (iota_kappa x) (Prod.ext rfl rfl)

/-- **`Φ` carries `E₈ ⊕ U ⊕ U` to the trace form.** -/
theorem trace_Phi (X Y : (Fin 8 → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) : T (PhiL X) (PhiL Y) = Q12 X Y := by
  obtain ⟨v, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := X
  obtain ⟨w, ⟨a1', b1'⟩, ⟨a2', b2'⟩⟩ := Y
  show (icoK (iotaQ v) (iotaQ w) + RH.ZQSwitch.hypB ((⟨a1, a2⟩ : GK), (⟨b1, b2⟩ : GK)) (⟨a1', a2'⟩, ⟨b1', b2'⟩)).re = _
  rw [QuadraticAlgebra.re_add, re_icoK, trace_plane]
  simp only [Q12]
  ring

/-- The integral points `ℤ¹²`. -/
def Z12 : Set ((Fin 8 → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) :=
  {X | (∀ i, ∃ n : ℤ, X.1 i = n) ∧ ((∃ n : ℤ, X.2.1.1 = n) ∧ ∃ n : ℤ, X.2.1.2 = n) ∧
    (∃ n : ℤ, X.2.2.1 = n) ∧ ∃ n : ℤ, X.2.2.2 = n}

/-- **`Φ` carries `ℤ¹²` onto `Lic ⊕ OK²`.** -/
theorem Phi_Z12 : PhiL '' Z12 = plusO OK (Lic : Set V) := by
  ext x
  constructor
  · rintro ⟨⟨v, ⟨a1, b1⟩, ⟨a2, b2⟩⟩, ⟨hv, ⟨⟨n1, h1⟩, n2, h2⟩, ⟨n3, h3⟩, n4, h4⟩, rfl⟩
    refine ⟨mem_Lic.2 fun i => ?_, ⟨⟨n1, h1⟩, n3, h3⟩, ⟨n2, h2⟩, n4, h4⟩
    show ∃ n : ℤ, kappa (iotaQ v) i = n
    rw [kappa_iota]; exact hv i
  · rintro ⟨hx, ⟨⟨n1, h1⟩, n3, h3⟩, ⟨n2, h2⟩, n4, h4⟩
    refine ⟨PsiL x, ⟨mem_Lic.1 hx, ⟨⟨n1, h1⟩, n2, h2⟩, ⟨n3, h3⟩, n4, h4⟩, Phi_Psi x⟩

theorem Psi_image : PsiL '' plusO OK (Lic : Set V) = Z12 := by
  rw [← Phi_Z12, Set.image_image]
  simp [Psi_Phi]

/-! ## 5. Integral and even for the trace -/

theorem formK_mem {L : AddSubgroup V} (hint : IntegralO icoK OK L) {X Y : V × GK × GK}
    (hX : X ∈ plusO OK (L : Set V)) (hY : Y ∈ plusO OK (L : Set V)) : formK icoK X Y ∈ OK :=
  OK.add_mem (hint _ hX.1 _ hY.1)
    (OK.add_mem (OK.mul_mem hX.2.1 hY.2.2) (OK.mul_mem hX.2.2 hY.2.1))

theorem formK_self_even {L : AddSubgroup V} (hev : EvenO icoK OK L) {X : V × GK × GK}
    (hX : X ∈ plusO OK (L : Set V)) : ∃ k : ℤ, T X X = 2 * k := by
  obtain ⟨e, he, hee⟩ := hev _ hX.1
  obtain ⟨⟨k, hk⟩, -⟩ := OK.add_mem he (OK.mul_mem hX.2.1 hX.2.2)
  refine ⟨k, ?_⟩
  have h : formK icoK X X = 2 * (e + X.2.1 * X.2.2) := by
    show icoK X.1 X.1 + RH.ZQSwitch.hypB X.2 X.2 = _
    rw [hee, RH.ZQSwitch.hypB]; ring
  rw [T, h, ← hk]
  simp

instance : NeZero (2 : GK) := ⟨fun h => by have := congrArg QuadraticAlgebra.re h; norm_num at this⟩

/-! ## 6. The step under the trace -/

/-- **The step of `ℚ⁸ ⊕ U ⊕ U`** that comes from the step of `V ⊕ GK²` at `π` along `v`, `y`: `Ψ ∘ stepK ∘ Φ`. -/
noncomputable def stepQ (π : GK) (v y : V) :
    ((Fin 8 → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] ((Fin 8 → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) :=
  PsiL ∘ₗ ((stepK icoK π v y).restrictScalars ℚ) ∘ₗ PhiL

theorem Phi_stepQ (π : GK) (v y : V) (X : (Fin 8 → ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) :
    PhiL (stepQ π v y X) = stepK icoK π v y (PhiL X) := Phi_Psi _

/-- **The icosian step under the trace.** For `π ∈ OK`, `π ≠ 0`, `v, y ∈ Lic` with `icoK v v = 2π²z`,
`icoK y v = 1 + πt`: `stepQ` is a `ℚ`-linear isometry of `E₈ ⊕ U ⊕ U` and carries `Ψ(neighbour ⊕ OK²)` onto `ℤ¹²`. -/
theorem trace_step {π : GK} (hπ : π ∈ OK) (hπ0 : π ≠ 0) {v y : V} (hv : v ∈ Lic) (hy : y ∈ Lic) {z t : GK}
    (hz : z ∈ OK) (ht : t ∈ OK) (hyv : icoK y v = 1 + π * t) (hvv : icoK v v = 2 * π ^ 2 * z) :
    (∀ X Y, Q12 (stepQ π v y X) (stepQ π v y Y) = Q12 X Y) ∧
      stepQ π v y '' (PsiL '' plusO OK (nbrO icoK OK Lic π v)) = Z12 := by
  refine ⟨fun X Y => ?_, ?_⟩
  · rw [← trace_Phi, ← trace_Phi, Phi_stepQ, Phi_stepQ, T, T, formK_stepK icoK icoK_symm hπ0]
  · have e : (fun x => stepQ π v y (PsiL x)) = PsiL ∘ (stepK icoK π v y) := by
      funext x
      show PsiL (stepK icoK π v y (PhiL (PsiL x))) = _
      rw [Phi_Psi]; rfl
    rw [Set.image_image, e, Set.image_comp, image_stepK icoK_symm ic_lattice ic_integral ic_even hπ hπ0 hv hy hz ht
      hyv hvv, Psi_image]

/-- The vectors of `RingStep.icosian_step`, in `GK⁴`. -/
def vI : V := iotaZ wV
def yI : V := iotaZ wY

theorem icoK_vI : icoK vI vI = 2 * 2 ^ 2 * (⟨1, 1⟩ : GK) := by
  ext <;> simp [vI, icoK_apply, iotaZ_apply, iotaQ_apply, iotaF, dotProduct, Fin.sum_univ_four, wV] <;> norm_num

theorem icoK_yI : icoK yI vI = 1 + 2 * (⟨-2, -1⟩ : GK) := by
  ext <;> simp [vI, yI, icoK_apply, iotaZ_apply, iotaQ_apply, iotaF, dotProduct, Fin.sum_univ_four, wV, wY] <;>
    norm_num

theorem two_mem : (2 : GK) ∈ OK := ⟨⟨2, by simp⟩, 0, by simp⟩

/-- **The step at `2` under the trace**: an isometry of `E₈ ⊕ U ⊕ U` carrying (trace of the neighbour) `⊕ ℤ⁴` onto `ℤ¹²`. -/
theorem trace_step_two :
    (∀ X Y, Q12 (stepQ 2 vI yI X) (stepQ 2 vI yI Y) = Q12 X Y) ∧
      stepQ 2 vI yI '' (PsiL '' plusO OK (nbrO icoK OK Lic 2 vI)) = Z12 :=
  trace_step two_mem two_ne_zero ⟨wV, rfl⟩ ⟨wY, rfl⟩ ⟨⟨1, by simp⟩, 1, by simp⟩ ⟨⟨-2, by simp⟩, -1, by simp⟩
    icoK_yI icoK_vI

/-- **The neighbour is even and integral for the trace form.** -/
theorem trace_nbr_even {π : GK} (hπ : π ∈ OK) (hπ0 : π ≠ 0) {v y : V} (hv : v ∈ Lic) (hy : y ∈ Lic) {z t : GK}
    (hz : z ∈ OK) (ht : t ∈ OK) (hyv : icoK y v = 1 + π * t) (hvv : icoK v v = 2 * π ^ 2 * z)
    {x x' : V} (hx : x ∈ nbrO icoK OK Lic π v) (hx' : x' ∈ nbrO icoK OK Lic π v) :
    (∃ n : ℤ, (icoK x x').re = n) ∧ ∃ k : ℤ, (icoK x x).re = 2 * k := by
  have himg := image_stepK icoK_symm ic_lattice ic_integral ic_even hπ hπ0 hv hy hz ht hyv hvv
  have hX : ((x, 0, 0) : V × GK × GK) ∈ plusO OK (nbrO icoK OK Lic π v) := ⟨hx, OK.zero_mem, OK.zero_mem⟩
  have hX' : ((x', 0, 0) : V × GK × GK) ∈ plusO OK (nbrO icoK OK Lic π v) := ⟨hx', OK.zero_mem, OK.zero_mem⟩
  have hS : stepK icoK π v y (x, 0, 0) ∈ plusO OK (Lic : Set V) := himg ▸ Set.mem_image_of_mem _ hX
  have hS' : stepK icoK π v y (x', 0, 0) ∈ plusO OK (Lic : Set V) := himg ▸ Set.mem_image_of_mem _ hX'
  have e : ∀ a b : V, formK icoK (a, 0, 0) (b, 0, 0) = icoK a b := fun a b => by
    show icoK a b + RH.ZQSwitch.hypB (0, 0) (0, 0) = _
    simp [RH.ZQSwitch.hypB]
  have h1 := formK_mem ic_integral hS hS'
  rw [formK_stepK icoK icoK_symm hπ0, e] at h1
  obtain ⟨k, hk⟩ := formK_self_even ic_even hS
  rw [T, formK_stepK icoK icoK_symm hπ0, e] at hk
  exact ⟨h1.1, k, hk⟩

/-- **At `2`: two conditions.** For `z ∈ OK`: `z ∈ 2 OK` iff `re z ∈ 2ℤ` and `re (ω z) ∈ 2ℤ`. -/
theorem mem_two_iff {z : GK} (hz : z ∈ OK) :
    (∃ j ∈ OK, z = 2 * j) ↔ (∃ k : ℤ, z.re = 2 * k) ∧ ∃ k : ℤ, (om * z).re = 2 * k := by
  rw [re_om_mul]
  constructor
  · rintro ⟨j, ⟨⟨c, hc⟩, d, hd⟩, rfl⟩
    exact ⟨⟨c, by simp [hc]⟩, d, by simp [hd]⟩
  · rintro ⟨⟨k1, h1⟩, k2, h2⟩
    exact ⟨⟨k1, k2⟩, mk_mem k1 k2, by ext <;> simp [h1, h2]⟩

/-- **The neighbour at `2` in the trace**: `x` is in it iff `x = m + k (v/2)`, `k ∈ OK`, with `m ∈ Lic` satisfying the two
conditions `re (icoK m vI) ∈ 2ℤ`, `re (icoK m (ω vI)) ∈ 2ℤ`. -/
theorem nbr_two_eq (x : V) :
    x ∈ nbrO icoK OK Lic 2 vI ↔ ∃ m ∈ Lic, ((∃ k : ℤ, (icoK m vI).re = 2 * k) ∧
      ∃ k : ℤ, (icoK m (om • vI)).re = 2 * k) ∧ ∃ k ∈ OK, x = m + k • ((2 : GK)⁻¹ • vI) := by
  have hc : ∀ m ∈ Lic, (icoK m (om • vI)) = om * icoK m vI := fun m _ => by
    rw [map_smul, smul_eq_mul]
  constructor
  · rintro ⟨m, hm, hj, k, hk, rfl⟩
    refine ⟨m, hm, ?_, k, hk, rfl⟩
    rw [hc m hm]
    exact (mem_two_iff (ic_integral m hm vI ⟨wV, rfl⟩)).1 hj
  · rintro ⟨m, hm, hj, k, hk, rfl⟩
    rw [hc m hm] at hj
    exact ⟨m, hm, (mem_two_iff (ic_integral m hm vI ⟨wV, rfl⟩)).2 hj, k, hk, rfl⟩

/-! ## 7. The split primes: the step at `π` of norm `p` is Kneser's `p`-neighbour -/

/-- The norm `a² + ab − b²`. -/
def nrm (z : GK) : ℚ := z.re * z.re + z.re * z.im - z.im * z.im

theorem nrm_mul (x y : GK) : nrm (x * y) = nrm x * nrm y := by simp [nrm]; ring

theorem nrm_star (x : GK) : nrm (star x) = nrm x := by simp [nrm]; ring

theorem mul_star_self (z : GK) : z * star z = ⟨nrm z, 0⟩ := by ext <;> simp [nrm] <;> ring

theorem mk_nat (p : ℕ) : (⟨(p : ℚ), 0⟩ : GK) = (p : GK) := by ext <;> simp

theorem nrm_mem {z : GK} (hz : z ∈ OK) : ∃ N : ℤ, nrm z = N := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hz
  exact ⟨a * a + a * b - b * b, by rw [nrm, ha, hb]; push_cast; ring⟩

/-- **`z ∈ πOK` iff `re (π̄ z) ∈ pℤ`**, for `π ∈ OK` of norm a rational prime `p`. -/
theorem mem_pi_iff {π : GK} (hπ : π ∈ OK) {p : ℕ} (hp : p.Prime) (hn : nrm π = p) {z : GK} (hz : z ∈ OK) :
    (∃ b ∈ OK, z = π * b) ↔ ∃ k : ℤ, (star π * z).re = p * k := by
  have hps : star π * π = ⟨(p : ℚ), 0⟩ := by rw [mul_comm, mul_star_self, hn]
  constructor
  · rintro ⟨b, ⟨⟨c, hc⟩, -⟩, rfl⟩
    refine ⟨c, ?_⟩
    rw [← mul_assoc, hps]
    simp [hc]
  · rintro ⟨k, hk⟩
    obtain ⟨⟨u, hu⟩, s, hs⟩ := OK.mul_mem (star_mem hπ) hz
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hz
    have hu' : u = p * k := by exact_mod_cast hu.symm.trans hk
    have hnw : nrm (star π * z) = p * nrm z := by rw [nrm_mul, nrm_star, hn]
    rw [nrm, nrm, hu, hs, ha, hb] at hnw
    have hnwZ : u * u + u * s - s * s = p * (a * a + a * b - b * b) := by exact_mod_cast hnw
    have hdvd : (p : ℤ) ∣ s * s := ⟨p * k * k + k * s - (a * a + a * b - b * b), by
      rw [hu'] at hnwZ; linear_combination -hnwZ⟩
    obtain ⟨s1, rfl⟩ : (p : ℤ) ∣ s := by
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h | h <;> exact h
    refine ⟨⟨k, s1⟩, mk_mem k s1, ?_⟩
    have hπ0 : star π ≠ 0 := by
      intro h0
      have := nrm_star π
      rw [h0, hn] at this
      simp [nrm] at this
      exact hp.ne_zero (by exact_mod_cast this.symm)
    apply mul_left_cancel₀ hπ0
    rw [← mul_assoc, hps]
    ext
    · rw [hu, hu']; simp
    · rw [hs]; simp

/-- `re` of `p · y` is `p re y`. -/
theorem re_nat_mul (p : ℕ) (y : GK) : ((p : GK) * y).re = p * y.re := by simp

/-- The real part of `icoK`, a `ℚ`-bilinear form on `V`: the trace form. -/
noncomputable def TB : LinearMap.BilinForm ℚ V :=
  LinearMap.mk₂ ℚ (fun x y => (icoK x y).re)
    (fun _ _ _ => by rw [map_add, LinearMap.add_apply, QuadraticAlgebra.re_add])
    (fun c x y => by
      rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply, QuadraticAlgebra.re_smul, smul_eq_mul])
    (fun _ _ _ => by rw [map_add, QuadraticAlgebra.re_add])
    (fun c x y => by rw [LinearMap.map_smul_of_tower, QuadraticAlgebra.re_smul, smul_eq_mul])

theorem TB_apply (x y : V) : TB x y = (icoK x y).re := rfl

/-- **The step at `π` of norm `p` is Kneser's `p`-neighbour under the trace.** For an `OK`-lattice `L` with `icoK`
integral, `π ∈ OK` of norm a prime `p`, and `v ∈ L` with `icoK v v = 2π²z`: the `OK`-neighbour at `π` along `v` is
`kneserL' TB L p w` with `w = π̄ v`; `w/p = v/π`; and `TB w w ∈ 2p²ℤ`. -/
theorem trace_kneser {L : AddSubgroup V} (hO : IsOLattice OK L) (hint : IntegralO icoK OK L) {π : GK} (hπ : π ∈ OK)
    {p : ℕ} (hp : p.Prime) (hn : nrm π = p) {v : V} (hv : v ∈ L) {z : GK} (hz : z ∈ OK)
    (hvv : icoK v v = 2 * π ^ 2 * z) :
    (RH.AbsoluteShtuka.kneserL' TB L p (star π • v) : Set V) = nbrO icoK OK L π v ∧
      ((p : ℚ)⁻¹ • (star π • v) = π⁻¹ • v) ∧ ∃ k : ℤ, TB (star π • v) (star π • v) = 2 * p ^ 2 * k := by
  have hpp : π * star π = (p : GK) := by rw [mul_star_self, hn, mk_nat]
  have hp0 : (p : GK) ≠ 0 := by
    intro h; have := congrArg QuadraticAlgebra.re h; simp at this; exact hp.ne_zero this
  have hπ0 : π ≠ 0 := by rintro rfl; rw [zero_mul] at hpp; exact hp0 hpp.symm
  have hs : ((p : ℚ)⁻¹ : ℚ) • (star π • v) = π⁻¹ • v := by
    rw [← algebraMap_smul GK ((p : ℚ)⁻¹) (star π • v), smul_smul, map_inv₀, map_natCast]
    congr 1
    rw [← hpp]
    field_simp
    exact div_self (star_ne_zero.2 hπ0)
  -- the trace of `icoK m (π̄ v)`
  have htr : ∀ m : V, TB m (star π • v) = (star π * icoK m v).re := fun m => by
    rw [TB_apply, map_smul, smul_eq_mul]
  refine ⟨?_, hs, ?_⟩
  · ext x
    constructor
    · intro hx
      have hx' : x ∈ RH.AbsoluteShtuka.kneserM TB L p (star π • v) ⊔
          AddSubgroup.zmultiples ((p : ℚ)⁻¹ • (star π • v)) := hx
      obtain ⟨m, ⟨hmL, j, hj⟩, u, hu, rfl⟩ := AddSubgroup.mem_sup.1 hx'
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hu
      rw [htr] at hj
      obtain ⟨b, hb, hbe⟩ := (mem_pi_iff hπ hp hn (hint m hmL v hv)).2 ⟨j, hj⟩
      refine ⟨m, hmL, ⟨b, hb, hbe⟩, (k : GK), intCast_mem OK k, ?_⟩
      rw [hs, Int.cast_smul_eq_zsmul]
    · rintro ⟨m, hmL, ⟨j, hj, hmj⟩, k, hk, rfl⟩
      obtain ⟨⟨c, hcre⟩, -⟩ := star_mem hπ
      obtain ⟨⟨r, hr⟩, -⟩ := OK.mul_mem (star_mem hπ) hk
      -- `p` does not divide `re π̄`, else `π` would be a unit
      have hc : ¬ (p : ℤ) ∣ c := by
        rintro ⟨d, hd⟩
        obtain ⟨b, hb, h1⟩ := (mem_pi_iff hπ hp hn OK.one_mem).2 ⟨d, by rw [mul_one, hcre, hd]; push_cast; ring⟩
        have h2 := congrArg nrm h1
        rw [nrm_mul, hn] at h2
        obtain ⟨N, hN⟩ := nrm_mem hb
        rw [hN] at h2
        have h3 : (p : ℤ) * N = 1 := by
          have h4 : nrm (1 : GK) = 1 := by simp [nrm]
          rw [h4] at h2
          exact_mod_cast h2.symm
        have h5 := Int.eq_one_of_mul_eq_one_right (by positivity) h3
        have := hp.one_lt
        omega
      obtain ⟨α, β, hαβ⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).2 hc
      have hαβQ : (α : ℚ) * p + β * c = 1 := by exact_mod_cast hαβ
      -- `k ≡ k₀ mod π` with `k₀ ∈ ℤ`
      have e1 : (star π * (k - ((β * r : ℤ) : GK))).re = (star π * k).re - (star π).re * (β * r : ℤ) := by
        rw [mul_sub, QuadraticAlgebra.re_sub]; simp
      have e2 : (star π * (k - ((β * r : ℤ) : GK))).re = p * (α * r : ℤ) := by
        rw [e1, hr, hcre]; push_cast; linear_combination (-(r : ℚ)) * hαβQ
      obtain ⟨b, hb, hkb⟩ := (mem_pi_iff hπ hp hn (OK.sub_mem hk (intCast_mem OK _))).2 ⟨_, e2⟩
      have hm'L : m + b • v ∈ L := L.add_mem hmL (hO b hb v hv)
      obtain ⟨⟨n, hn'⟩, -⟩ := OK.add_mem hj (OK.mul_mem (OK.mul_mem (OK.mul_mem two_mem hπ) hb) hz)
      have hm'v : TB (m + b • v) (star π • v) = p * n := by
        rw [htr, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hmj, hvv]
        have e3 : star π * (π * j + b * (2 * π ^ 2 * z)) = (π * star π) * (j + 2 * π * b * z) := by ring
        rw [e3, hpp, re_nat_mul, hn']
      have hk' : k = ((β * r : ℤ) : GK) + π * b := by rw [← hkb]; ring
      rw [SetLike.mem_coe]
      show _ ∈ RH.AbsoluteShtuka.kneserM TB L p (star π • v) ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • (star π • v))
      refine AddSubgroup.mem_sup.2 ⟨m + b • v, ⟨hm'L, n, hm'v⟩, (β * r) • ((p : ℚ)⁻¹ • (star π • v)),
        AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) _, ?_⟩
      have e4 : (π * b) • π⁻¹ • v = b • v := by
        rw [smul_smul, show π * b * π⁻¹ = b by field_simp]
      rw [hs, ← Int.cast_smul_eq_zsmul GK, hk', add_smul, e4]
      abel
  · obtain ⟨⟨k, hk⟩, -⟩ := hz
    refine ⟨k, ?_⟩
    rw [TB_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hvv]
    have e : star π * (star π * (2 * π ^ 2 * z)) = ((2 * p ^ 2 : ℕ) : GK) * z := by
      rw [show ((2 * p ^ 2 : ℕ) : GK) = 2 * (π * star π) ^ 2 by rw [hpp]; push_cast; ring]; ring
    rw [e, re_nat_mul, hk]
    push_cast
    ring

/-! ### At `π = 2 + ω`, norm `5` -/

/-- `π = 2 + ω`, of norm `5` (`√5 φ`). -/
def piP : GK := ⟨2, 1⟩

def wP : Fin 8 → ℤ := ![-1, -1, -1, -1, 1, -1, 0, 0]
def wQ : Fin 8 → ℤ := ![1, 0, 0, -1, 0, 0, 0, 0]
def vP : V := iotaZ wP
def yP : V := iotaZ wQ

theorem piP_mem : piP ∈ OK := ⟨⟨2, by simp [piP]⟩, 1, by simp [piP]⟩

theorem nrm_piP : nrm piP = (5 : ℕ) := by simp [nrm, piP]; norm_num

theorem icoK_vP : icoK vP vP = 2 * piP ^ 2 * (⟨2, -1⟩ : GK) := by
  rw [sq]
  ext <;> simp [vP, piP, icoK_apply, iotaZ_apply, iotaQ_apply, iotaF, dotProduct, Fin.sum_univ_four, wP] <;> norm_num

theorem icoK_yP : icoK yP vP = 1 + piP * (⟨0, -1⟩ : GK) := by
  ext <;> simp [vP, yP, piP, icoK_apply, iotaZ_apply, iotaQ_apply, iotaF, dotProduct, Fin.sum_univ_four, wP, wQ] <;>
    norm_num

theorem piP_ne : piP ≠ 0 := by
  intro h; have := congrArg QuadraticAlgebra.re h; simp [piP] at this

theorem inv_piP_not_mem : piP⁻¹ ∉ OK := by
  intro h
  obtain ⟨N, hN⟩ := nrm_mem h
  have h1 := nrm_mul piP piP⁻¹
  rw [mul_inv_cancel₀ piP_ne, nrm_piP, hN] at h1
  have h2 : nrm (1 : GK) = 1 := by simp [nrm]
  rw [h2] at h1
  have h3 : ((5 : ℕ) : ℤ) * N = 1 := by exact_mod_cast h1.symm
  omega

/-- **The step at the split prime `π = 2 + ω` of norm 5.** On the icosians: the step at `π` carries the neighbour plus
`OK²` onto the icosians plus `OK²` and keeps the form; `π` is not a unit. Under the trace: an isometry of `E₈ ⊕ U ⊕ U`
onto `ℤ¹²`; and the neighbour is Kneser's `5`-neighbour `kneserL' TB Lic 5 (π̄ vP)` of `E8` (`Lic` with `TB` is `E8`). -/
theorem split_step_five :
    stepK icoK piP vP yP '' plusO OK (nbrO icoK OK Lic piP vP) = plusO OK (Lic : Set V) ∧
      piP⁻¹ ∉ OK ∧
      (∀ X Y, Q12 (stepQ piP vP yP X) (stepQ piP vP yP Y) = Q12 X Y) ∧
      stepQ piP vP yP '' (PsiL '' plusO OK (nbrO icoK OK Lic piP vP)) = Z12 ∧
      (RH.AbsoluteShtuka.kneserL' TB Lic 5 (star piP • vP) : Set V) = nbrO icoK OK Lic piP vP ∧
      (∀ v w : Fin 8 → ℤ, TB (iotaZ v) (iotaZ w) = ((v ⬝ᵥ (CartanMatrix.E₈ *ᵥ w) : ℤ) : ℚ)) := by
  have hz : (⟨2, -1⟩ : GK) ∈ OK := ⟨⟨2, by simp⟩, -1, by simp⟩
  have ht : (⟨0, -1⟩ : GK) ∈ OK := ⟨⟨0, by simp⟩, -1, by simp⟩
  have hts := trace_step piP_mem piP_ne ⟨wP, rfl⟩ ⟨wQ, rfl⟩ hz ht icoK_yP icoK_vP
  refine ⟨image_stepK icoK_symm ic_lattice ic_integral ic_even piP_mem piP_ne ⟨wP, rfl⟩ ⟨wQ, rfl⟩ hz ht icoK_yP
    icoK_vP, inv_piP_not_mem, hts.1, hts.2, ?_, fun v w => re_icoK_int v w⟩
  exact (trace_kneser ic_lattice ic_integral piP_mem (by norm_num) nrm_piP ⟨wP, rfl⟩ hz icoK_vP).1

/-- **The Coxeter element of `RingStep` is `coxAE3`.** -/
theorem coxW_eq_coxAE3 : coxW = RH.PlaneJoins.coxAE3 := by rw [coxW_eq, RH.PlaneJoins.coxAE3_eq]

/-- **`cox_clock` on `coxAE3`**: the billiard's Coxeter element is the clock on the plane of `foldPlane`. -/
theorem coxAE3_clock : RH.PlaneJoins.coxAE3 * foldPlane = foldPlane * goldenClassZ := by
  rw [← coxW_eq_coxAE3]; exact cox_clock

end RH.PlaneJoins.IcosianStep

#print axioms RH.PlaneJoins.IcosianStep.iotaQ_foldZ
#print axioms RH.PlaneJoins.IcosianStep.sigma_iota
#print axioms RH.PlaneJoins.IcosianStep.trace_re
#print axioms RH.PlaneJoins.IcosianStep.re_icoK
#print axioms RH.PlaneJoins.IcosianStep.re_icoK_int
#print axioms RH.PlaneJoins.IcosianStep.om_smul_iota
#print axioms RH.PlaneJoins.IcosianStep.ic_lattice
#print axioms RH.PlaneJoins.IcosianStep.ic_integral
#print axioms RH.PlaneJoins.IcosianStep.ic_even
#print axioms RH.PlaneJoins.IcosianStep.trace_plane
#print axioms RH.PlaneJoins.IcosianStep.plane_basis
#print axioms RH.PlaneJoins.IcosianStep.trace_Phi
#print axioms RH.PlaneJoins.IcosianStep.Phi_Z12
#print axioms RH.PlaneJoins.IcosianStep.trace_step
#print axioms RH.PlaneJoins.IcosianStep.trace_step_two
#print axioms RH.PlaneJoins.IcosianStep.trace_nbr_even
#print axioms RH.PlaneJoins.IcosianStep.mem_two_iff
#print axioms RH.PlaneJoins.IcosianStep.nbr_two_eq
#print axioms RH.PlaneJoins.IcosianStep.mem_pi_iff
#print axioms RH.PlaneJoins.IcosianStep.trace_kneser
#print axioms RH.PlaneJoins.IcosianStep.split_step_five
#print axioms RH.PlaneJoins.IcosianStep.coxW_eq_coxAE3
#print axioms RH.PlaneJoins.IcosianStep.coxAE3_clock
