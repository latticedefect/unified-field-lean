import Vendor.Whole.Dec27.ColourClimb.ChargedSector
import Vendor.Whole.Dec25.ToricCode.OddSheetsQ
import Vendor.Whole.Dec25.ToricCode.PublicDeletion
import Vendor.Whole.Dec25.ToricCode.TwistArea
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The sheets of the whole centre of `SU(N)`, on the lattice where every side grows

Tom, 2026-12-27: "go for it make sure you use what we have".

`RH.ToricCode.centre_deficit_area` (Dec25) has the cost of a twist by a centre element of prime order on `(ℤ/L)⁴`, by two steps in which the volume cancels: deletion (`deletion_deficit_le`) and the count of the odd sheets (`sum_oddSheetsQ_plane_le`). The charged states of `SU(N)` are those that the whole centre turns, of order `N`. The primes enter only where a linear form separates a word from the words that link fields make. Here a character of `ℤ/N` does it.

* `char_zmod`: a character of `ℤ/q` is `x ↦ e(c x)`. **`exists_codeword`**: for every `q ≥ 1`, if no link field undoes a word on a set of faces, a codeword in the set has nonzero pairing with it.
* `hol_turnAll`: a power of the centre on each link turns a face by the signed sum round it. **`turned_deficit`**: what a word of centre elements takes from the partition function is carried by its odd sheets modulo `N`.
* `twZ_eq_turned`: the twisted trace over `L` steps on the slice `(ℤ/L)³` is the partition function with the centre on one seam.
* **`charged_sheets`**: for every `N`, every side `L` and `576 (1 - e^{-2β}) ≤ ½`, the share of the charged states in the box `L⁴` is at most `L² (576 (1 - e^{-2β}))^(L²)`.

**Triviality check.** New is the duality for a centre whose order is not a prime. The rest joins theorems of Dec25 to the charged sector.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourClimb

open MeasureTheory StatementsV3 RH.TransferOperator RH.OneBox RH.CentreFlux RH.CubeGlue
open RH.ToricCode (UndoesQ planeSeamQ oddSheetsQ sheetBase sigZ sigAct deletion_deficit_le exists_oddSheetQ_of_codeword sum_oddSheetsQ_plane_le eps_nonneg)
open RH.ColourGlue (centre centre_comm centre_pow centre_zpow_comm)

/-! ### Duality for every order -/

section duality

variable {q : ℕ} [NeZero q]

/-- A character of `ℤ/q` is `x ↦ e(c x)`. -/
theorem char_zmod (χ : AddChar (ZMod q) ℂ) : ∃ c : ZMod q, ∀ x, χ x = ZMod.stdAddChar (x * c) := by
  have hz : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod q)) q := by
    have h := ZMod.stdAddChar_coe (N := q) 1
    rw [Int.cast_one] at h
    rw [h]
    have := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
    simpa using this
  have h1 : χ 1 ^ q = 1 := by rw [← AddChar.map_nsmul_eq_pow]; simp
  obtain ⟨k, -, hk⟩ := hz.eq_pow_of_pow_eq_one h1
  refine ⟨k, fun x => ?_⟩
  have ex : ∀ y : ZMod q, y = y.val • (1 : ZMod q) := fun y => by simp
  calc χ x = χ (x.val • (1 : ZMod q)) := by rw [← ex]
    _ = χ 1 ^ x.val := AddChar.map_nsmul_eq_pow _ _ _
    _ = ZMod.stdAddChar (1 : ZMod q) ^ (k * x.val) := by rw [← hk, pow_mul]
    _ = ZMod.stdAddChar ((k * x.val) • (1 : ZMod q)) := (AddChar.map_nsmul_eq_pow _ _ _).symm
    _ = _ := by congr 1; simp [mul_comm]

variable {L : ℕ} [NeZero L]

/-- **If no link field undoes `w` on `S`, a codeword supported in `S` has a nonzero pairing with `w`**, for every `q ≥ 1`: a character separates `w` from the words the link fields reach. -/
theorem exists_codeword (w : Face L → ZMod q) (S : Finset (Face L)) (h : ¬∃ z : Link L → ZMod q, UndoesQ w z S) :
    ∃ c ∈ faceCode (ZMod q) L, (∀ p, c p ≠ 0 → p ∈ S) ∧ ∑ p, w p * c p ≠ 0 := by
  classical
  let C : AddSubgroup (Face L → ZMod q) :=
    { carrier := {x | ∃ z : Link L → ZMod q, ∀ p ∈ S, x p = ∑ l, ((RH.ColourGlue.turn p l : ℤ) : ZMod q) * z l}
      zero_mem' := ⟨0, fun p _ => by simp⟩
      add_mem' := by
        rintro x y ⟨z, hz⟩ ⟨t, ht⟩
        exact ⟨z + t, fun p hp => by simp [hz p hp, ht p hp, mul_add, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro x ⟨z, hz⟩
        exact ⟨-z, fun p hp => by simp [hz p hp]⟩ }
  have hC : w ∉ C := by
    rintro ⟨z, hz⟩
    exact h ⟨z, fun p hp => (hz p hp).symm⟩
  have h0 : (QuotientAddGroup.mk w : (Face L → ZMod q) ⧸ C) ≠ 0 := by rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2 h0
  let Ψ : AddChar (Face L → ZMod q) ℂ := ψ.compAddMonoidHom (QuotientAddGroup.mk' C)
  have hΨ : ∀ x, Ψ x = ψ (QuotientAddGroup.mk x) := fun _ => rfl
  choose c hc using fun p => char_zmod (Ψ.compAddMonoidHom (AddMonoidHom.single (fun _ : Face L => ZMod q) p))
  have sums : ∀ {A : Type} [AddCommMonoid A] (χ : AddChar A ℂ) (f : Face L → A), χ (∑ p, f p) = ∏ p, χ (f p) := fun χ f =>
    map_prod χ.toMonoidHom (fun p => Multiplicative.ofAdd (f p)) Finset.univ
  have key : ∀ x, Ψ x = ZMod.stdAddChar (∑ p, x p * c p) := fun x => by
    rw [sums]
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [sums]
    exact Finset.prod_congr rfl fun p _ => hc p (x p)
  have hon : ∀ x ∈ C, ∑ p, x p * c p = 0 := fun x hx => by
    refine ZMod.injective_stdAddChar ?_
    rw [← key, hΨ, (QuotientAddGroup.eq_zero_iff x).2 hx, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
  refine ⟨c, ?_, fun p hp => ?_, fun hw => hψ ?_⟩
  · rw [mem_faceCode]
    intro l
    exact hon (fun p => ((RH.ColourGlue.turn p l : ℤ) : ZMod q)) ⟨Pi.single l 1, fun p _ => by simp [Pi.single_apply]⟩
  · by_contra hn
    refine hp ?_
    have h1 := hon (Pi.single p 1) ⟨0, fun p' hp' => by
      have : p' ≠ p := fun e => hn (e ▸ hp')
      simp [Pi.single_apply, this]⟩
    simpa [Pi.single_apply] using h1
  · rw [← hΨ, key, hw, AddChar.map_zero_eq_one]

/-- A set of faces on which no link field undoes `w` contains an odd sheet of `w`, for every `q ≥ 1`. -/
theorem exists_sheet (w : Face L → ZMod q) (S : Finset (Face L)) (h : ¬∃ z : Link L → ZMod q, UndoesQ w z S) : ∃ A ∈ oddSheetsQ w, A ⊆ S :=
  exists_oddSheetQ_of_codeword w S (exists_codeword w S h)

end duality

/-! ### The centre on the links -/

section turns

variable {N L : ℕ} [NeZero N] [NeZero L] {β : ℝ}

/-- A power of the centre on each link. -/
def turnAll (k : Link L → ℕ) (U : LatticeConfig N L) : LatticeConfig N L := fun x μ => centre N ^ k (x, μ) * U x μ

theorem mp_turnAll (k : Link L → ℕ) : MeasurePreserving (turnAll (N := N) k) (latticeHaar N L) (latticeHaar N L) :=
  measurePreserving_pi _ _ fun x => measurePreserving_pi _ _ fun μ => measurePreserving_mul_left (sunHaar N) (centre N ^ k (x, μ))

theorem sum_turn (k : Link L → ℤ) (p : Face L) : ∑ l, RH.ColourGlue.turn p l * k l =
    k (p.1, p.2.1.1) + k (latticeShift p.1 p.2.1.1, p.2.1.2) - k (latticeShift p.1 p.2.1.2, p.2.1.1) - k (p.1, p.2.1.2) := by
  simp only [RH.ColourGlue.turn, sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **Powers of the centre on the links turn a face by their signed sum round it.** -/
theorem hol_turnAll (k : Link L → ℕ) (U : LatticeConfig N L) (p : Face L) :
    hol (turnAll k U) p = centre N ^ (∑ l, RH.ColourGlue.turn p l * (k l : ℤ)) * hol U p := by
  rw [sum_turn (fun l => (k l : ℤ))]
  simp only [hol, plaquetteHolonomy, turnAll, ← zpow_natCast]
  generalize ((k (p.1, p.2.1.1) : ℕ) : ℤ) = a
  generalize ((k (latticeShift p.1 p.2.1.1, p.2.1.2) : ℕ) : ℤ) = b
  generalize ((k (latticeShift p.1 p.2.1.2, p.2.1.1) : ℕ) : ℤ) = c
  generalize ((k (p.1, p.2.1.2) : ℕ) : ℤ) = d
  generalize U p.1 p.2.1.1 = A
  generalize U (latticeShift p.1 p.2.1.1) p.2.1.2 = B
  generalize U (latticeShift p.1 p.2.1.2) p.2.1.1 = C
  generalize U p.1 p.2.1.2 = D
  calc centre N ^ a * A * (centre N ^ b * B) * (centre N ^ c * C)⁻¹ * (centre N ^ d * D)⁻¹
      = centre N ^ a * (A * centre N ^ b) * B * (C⁻¹ * centre N ^ (-c)) * (D⁻¹ * centre N ^ (-d)) := by group
    _ = centre N ^ a * centre N ^ b * (A * B * C⁻¹ * centre N ^ (-c)) * (D⁻¹ * centre N ^ (-d)) := by rw [centre_zpow_comm A b]; group
    _ = centre N ^ a * centre N ^ b * centre N ^ (-c) * (A * B * C⁻¹ * D⁻¹ * centre N ^ (-d)) := by rw [centre_zpow_comm (A * B * C⁻¹) (-c)]; group
    _ = _ := by rw [centre_zpow_comm (A * B * C⁻¹ * D⁻¹) (-d)]; group

/-- A power of the centre depends on its exponent modulo `N`. -/
theorem centre_zpow_congr {a b : ℤ} (h : (a : ZMod N) = b) : centre N ^ a = centre N ^ b := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).1 h
  rw [show b = a + N * c by linarith, zpow_add, zpow_mul, zpow_natCast, centre_pow, one_zpow, mul_one]

/-- The partition function with the power `n p` of the centre on each face. -/
def turnedZ (N L : ℕ) [NeZero N] [NeZero L] (β : ℝ) (n : Face L → ℕ) : ℝ :=
  ∫ U, ∏ p, Real.exp (-(β * plaq N (centre N ^ n p * hol U p))) ∂latticeHaar N L

/-- **What a word of centre elements takes from the partition function is carried by its odd sheets modulo `N`**, for every `N`. -/
theorem turned_deficit (hβ : 0 ≤ β) (n : Face L → ℕ) :
    turnedZ N L β 0 - turnedZ N L β n ≤ turnedZ N L β 0 * ∑ A ∈ oddSheetsQ (q := N) (fun p => (n p : ZMod N)), (1 - Real.exp (-(2 * β))) ^ A.card := by
  have c1 : ∀ (m : ℕ) (p : Face L), Continuous fun U : LatticeConfig N L => Real.exp (-(β * plaq N (centre N ^ m * hol U p))) := fun m p =>
    Real.continuous_exp.comp (continuous_const.mul ((continuous_plaq N).comp (continuous_const.mul (continuous_face p)))).neg
  have lo : ∀ g : SUN N, Real.exp (-(2 * β)) ≤ Real.exp (-(β * plaq N g)) := fun g => Real.exp_le_exp.2 (by nlinarith [plaq_le_two N g])
  have hi : ∀ g : SUN N, Real.exp (-(β * plaq N g)) ≤ 1 := fun g => Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (plaq_nonneg N g)))
  refine deletion_deficit_le (latticeHaar N L) (Real.exp_pos _).le (w := fun p U => Real.exp (-(β * plaq N (centre N ^ (0 : Face L → ℕ) p * hol U p))))
    (w' := fun p U => Real.exp (-(β * plaq N (centre N ^ n p * hol U p)))) (fun p => (c1 _ p).measurable) (fun p => (c1 _ p).measurable)
    (fun p U => lo _) (fun p U => lo _) (fun p U => hi _) (fun p U => hi _) _ fun S hS => ?_
  obtain ⟨z, hz⟩ := not_not.1 fun hno => hS (exists_sheet _ S hno)
  have hc : Continuous fun U : LatticeConfig N L => ∏ p ∈ S, (Real.exp (-(β * plaq N (centre N ^ (0 : Face L → ℕ) p * hol U p))) - Real.exp (-(2 * β))) :=
    continuous_finsetProd _ fun p _ => (c1 _ p).sub continuous_const
  have hmap := integral_map (μ := latticeHaar N L) (mp_turnAll (N := N) fun l => (z l).val).measurable.aemeasurable hc.aestronglyMeasurable
  rw [(mp_turnAll (N := N) fun l => (z l).val).map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => Finset.prod_congr rfl fun p hp => ?_)
  simp only [Pi.zero_apply, pow_zero, one_mul]
  rw [hol_turnAll]
  have e : centre N ^ (∑ l, RH.ColourGlue.turn p l * (((z l).val : ℕ) : ℤ)) = centre N ^ n p := by
    rw [← zpow_natCast]
    refine centre_zpow_congr ?_
    rw [Int.cast_sum, Int.cast_natCast]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (hz p hp)
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e]

/-! ### The seam -/

/-- The faces of the plane `(0, 1)` at the place `(0, 0)`, with the power `j`. -/
def seamPow (L : ℕ) [NeZero L] (j : ℕ) : Face L → ℕ := fun p => if p.2 = (⟨(0, 1), by decide⟩ : Pair) ∧ p.1 0 = 0 ∧ p.1 1 = 0 then j else 0

theorem seamPow_cast (j : ℕ) : (fun p : Face L => ((seamPow L j p : ℕ) : ZMod N)) = planeSeamQ (⟨(0, 1), by decide⟩ : Pair) 0 0 (j : ZMod N) := by
  funext p
  unfold seamPow planeSeamQ
  split_ifs <;> simp

/-- The sites of the box `L⁴` as those of `(ℤ/L)⁴`. -/
def cubeAll (l : ℕ) : ZMod (l + 1) × Fin (l + 1) × Fin (l + 1) × Fin (l + 1) ≃ LatticeSite (l + 1) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

theorem cubeAll_shift (l : ℕ) (μ : Fin 4) (x : ZMod (l + 1) × Fin (l + 1) × Fin (l + 1) × Fin (l + 1)) :
    cubeAll l (timeSh (l + 1) (sliceSh (l + 1) (l + 1) (l + 1)) μ x) = latticeShift (cubeAll l x) μ := by
  have hr : ∀ y : Fin (l + 1), finRotate (l + 1) y = y + 1 := fun y => finRotate_apply y
  funext i
  show _ = cubeAll l x i + (Pi.single μ 1 : LatticeSite (l + 1)) i
  fin_cases μ <;> fin_cases i <;> first
    | (rw [Pi.single_eq_same]; first | rfl | exact hr _)
    | (rw [Pi.single_eq_of_ne (by decide), add_zero]; rfl)

/-- `z` on the faces of the plane `(0, 1)` over the place `(0, 0)` of `(ℤ/L)⁴`. -/
def latticeSeam (z : SUN N) (x : LatticeSite L) (μ ν : Fin 4) : SUN N :=
  if x 0 = 0 ∧ x 1 = 0 then (if μ = 0 ∧ ν = 1 then z else if μ = 1 ∧ ν = 0 then z⁻¹ else 1) else 1

theorem faceTurn_latticeSeam {z : SUN N} (hz : ∀ g, z * g = g * z) : FaceTurn (latticeSeam (L := L) z) where
  turn x μ ν := by
    unfold latticeSeam
    by_cases h : x 0 = 0 ∧ x 1 = 0
    · simp only [if_pos h]
      fin_cases μ <;> fin_cases ν <;> simp
    · simp only [if_neg h, inv_one]
  central x μ ν g := by
    have h2 : z⁻¹ * g = g * z⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_inv_cancel_right]
    unfold latticeSeam; split_ifs <;> simp [hz, h2]

/-- With the centre on the seam the partition function of `(ℤ/L)⁴`, face by face. -/
theorem sigZ_seam (j : ℕ) : sigZ (fun μ (x : LatticeSite L) => latticeShift x μ) (latticeSeam (centre N ^ j)) β = turnedZ N L β (seamPow L j) := by
  unfold sigZ turnedZ
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 3
  unfold sigAct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) (p := fun p => p.1 < p.2) (by simp)
    fun p => plaq N (latticeSeam (centre N ^ j) x p.1 p.2 * plaq4 (fun μ (x : LatticeSite L) => latticeShift x μ) U x p.1 p.2)
  rw [Finset.sum_filter, Fintype.sum_prod_type] at h2
  simp only [Finset.sum_filter]
  refine h2.trans (Finset.sum_congr rfl fun p _ => ?_)
  obtain ⟨⟨μ, ν⟩, hμ⟩ := p
  have hμ' : μ < ν := hμ
  have e : latticeSeam (centre N ^ j) x μ ν = centre N ^ seamPow L j (x, ⟨(μ, ν), hμ⟩) := by
    have h10 : ¬(μ = 1 ∧ ν = 0) := fun h => by rw [h.1, h.2] at hμ'; exact absurd hμ' (by decide)
    have h3 : (⟨(μ, ν), hμ⟩ : Pair) = ⟨(0, 1), by decide⟩ ↔ μ = 0 ∧ ν = 1 := by rw [Subtype.mk.injEq, Prod.mk.injEq]
    unfold latticeSeam seamPow
    simp only [h3, if_neg h10]
    by_cases h4 : x 0 = 0 ∧ x 1 = 0 <;> by_cases h5 : μ = 0 ∧ ν = 1 <;> simp [h4, h5]
  show plaq N (latticeSeam (centre N ^ j) x μ ν * _) = plaq N (centre N ^ seamPow L j (x, ⟨(μ, ν), hμ⟩) * _)
  rw [e]; rfl

/-- **The twisted trace of `L` steps on `(ℤ/L)³` is the partition function of `(ℤ/L)⁴` with the centre on a seam.** -/
theorem twZ_eq_turned (j : ℕ) : twZ N β (centre N ^ j) L L L L = turnedZ N L β (seamPow L j) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [← sigZ_seam]
  refine (twZ_eq_seam (centre_pow_comm j) β l l (l + 1) (l + 1) 0 0).trans ?_
  exact sigZ_turn _ _ (faceTurn_latticeSeam (centre_pow_comm j)) (cubeAll l) (Equiv.refl _) (fun μ x => cubeAll_shift l μ x) (fun x μ ν => rfl) β

theorem boxZ_eq_turned : boxZ N β L L L L = turnedZ N L β 0 := by
  have h1 : seamPow L 0 = 0 := by funext p; unfold seamPow; split_ifs <;> rfl
  rw [← h1, ← sigZ_seam, boxZ_wilson, ← siteZ_wilson, ← RH.ToricCode.sigZ_one]
  congr 1
  funext x μ ν
  unfold latticeSeam
  split_ifs <;> simp

/-- **The charged states of `SU(N)` cost area on the lattice where every side grows**, for every `N` and with the volume cancelled. -/
theorem charged_sheets (hβ : 0 ≤ β) (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) :
    chargedZ N β L L L L ≤ (L : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) ^ (L ^ 2) * boxZ N β L L L L := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hZ : 0 < boxZ N β L L L L := siteZ_pos _ β
  set x := (L : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) ^ (L ^ 2)
  have key : ∀ j : ℕ, boxZ N β L L L L - twZ N β (centre N ^ j) L L L L ≤ x * boxZ N β L L L L := fun j => by
    have h1 := turned_deficit (N := N) (L := L) hβ (seamPow L j)
    rw [seamPow_cast, ← twZ_eq_turned, ← boxZ_eq_turned] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sum_oddSheetsQ_plane_le _ 0 0 _ (eps_nonneg hβ) h) hZ.le
  have e : chargedZ N β L L L L = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (boxZ N β L L L L - twZ N β (centre N ^ j) L L L L) := by
    unfold chargedZ
    rw [neutralZ_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  rw [e, inv_mul_le_iff₀ hN]
  calc _ ≤ ∑ _j ∈ Finset.range N, x * boxZ N β L L L L := Finset.sum_le_sum fun j _ => key j
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end turns

end RH.ColourClimb

end
