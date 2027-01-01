import Vendor.Whole.Jan01.EichlerTrace.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_EichlerMass
import Vendor.Whole.Jan01.EichlerTrace.PartB
import Vendor.Whole.Jan01.EichlerTrace.PartD3
import Vendor.Whole.Jan01.EichlerTrace.PartD4
import Vendor.Whole.Jan01.EichlerTrace.PartE
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
import Vendor.FLT.Theorems.Thm_ModularCurve_card_eq_ssCountFormula_of_ssPlaces
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_finite
import Vendor.Whole.Dec27.PastExtremal.TraceBound

/-!
# Part C: Eichler's mass formula, `Σ_i 1/|O_i^×| = (p − 1)/24`

The identity term of the trace formula (the two scalars `s = ±2√m`, each `H_p(0) = (p − 1)/24`).

Proof (no new analysis): `Tr B(1) = h` (the norm-one elements of `O_i` are its units), and Parts B and D at `m = 1`:
`h = 2 Σ_i 1/|O_i^×| + 2 H_p(3) + H_p(4)`, with `H_p(3) = (1 − (−3/p))/6`, `H_p(4) = (1 − (−4/p))/4`. The class number is
the FLT tree's count of supersingular `j`: `h = #ssPlaces p 1 κ` (Čerednik–Drinfeld, `RH.FltInputs.cerednikDrinfeld_exists_
classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`, with `RH.FltInputs.weierstrassCurve_exists_supersingular_
rationalEndSubring_range_eq_of_isMaximalOrder` for `X₀`) `= ssCountFormula 1 p = (p − 1)/12 + (1 − (−4/p))/4 + (1 − (−3/p))/3`
(`ModularCurve.card_eq_ssCountFormula_of_ssPlaces`, with FLT's `nuTwo`, `nuThree`). Subtracting: `Σ 1/|O_i^×| = (p − 1)/24`.
Equivalently `Σ_i 1/classWeight i = ModularCurve.eichlerMass 1 p`, the tree's `RH.GluedGenus.mass (brandtGenus Λ)`
(`mass_brandtGenus_vendored`), which until now was cited (`RH.CMCorners` §2).

Rests on Part D at `(s, m, f) = (0, 1, 1), (±1, 1, 1)`; its statement is fixed, so this part can be written alongside.

**In Lean.** `κ = AlgebraicClosure (ZMod p)`. The two FLT statements are used as `WeierstrassCurve.exists_supersingular_
rationalEndSubring_range_eq_of_isMaximalOrder` and `CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_
rationalEndSubring`, the terms `RH.FltInputs.*` name. `nuTwo p = 1 + (−4/p)`, `nuThree p = 1 + (−3/p)` by counting square
roots (`quadraticChar_card_sqrts`, with `x ↦ 2x`, `x ↦ 2x + 1`) and `eulerSym_eq_legendreSym` (E1); `nuTwo 1 = nuThree 1 = 1`
are `RH.PastExtremal.TraceBound.nuTwo_one`, `nuThree_one`. Part D is D3 + D4, derived here as in `Assembly.lean`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

namespace RH.EichlerTrace

variable {a b : ℚ}

namespace PartC

/-! ## Part D, from D3 and D4 (the derivation of `Assembly.lean`) -/

theorem sum_condEmbeddingCount (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hdef : IsDefiniteRamifiedExactlyAt a b p) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (s : ℤ) (m : ℕ) (hs : s ^ 2 < 4 * (m : ℤ)) (f : ℕ) (hf : f ∈ conductorsOf (4 * (m : ℤ) - s ^ 2).toNat) :
    ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
        (condEmbeddingCount (Submodule.conjByFiniteIdele Λ i.out) s (m : ℤ) f : ℚ) =
      (1 - eichlerSym p ((4 * (m : ℤ) - s ^ 2).toNat / (f * f))) *
        primClassNumber ((4 * (m : ℤ) - s ^ 2).toNat / (f * f)) := by
  rw [sum_condEmbeddingCount_eq_classGroup p hp hdef Λ hΛ s m hs f hf]
  have hmem := (List.mem_filter.1 hf).2
  simp only [decide_eq_true_eq] at hmem
  obtain ⟨hf0, hdvd, h4⟩ := hmem
  have hN : 0 < (4 * (m : ℤ) - s ^ 2).toNat := by omega
  have he : 0 < (4 * (m : ℤ) - s ^ 2).toNat / (f * f) :=
    Nat.div_pos (Nat.le_of_dvd hN hdvd) (Nat.mul_pos hf0 hf0)
  rw [card_classGroup_quadOrder _ he h4]

theorem sum_list_map {ι α : Type*} [Fintype ι] (L : List α) (g : ι → α → ℚ) :
    ∑ i, (L.map (g i)).sum = (L.map fun x => ∑ i, g i x).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [Finset.sum_add_distrib, ih]

theorem list_sum_div {α : Type*} (L : List α) (g : α → ℚ) (c : ℚ) :
    (L.map g).sum / c = (L.map fun x => g x / c).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [add_div, ih]

/-! ## The quaternion side at `m = 1`: `h = 2 Σ 1/|O_i^×| + 2 H_p(3) + H_p(4)` -/

/-- One non-scalar trace `s`, summed over the classes: B3 and D. -/
theorem sum_nonscalar (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (s : ℤ) (m : ℕ) (hs : s ^ 2 < 4 * (m : ℤ)) :
    ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
        (Nat.card (EmbeddingDatum (Submodule.conjByFiniteIdele Λ i.out) s (m : ℤ)) : ℚ) /
          unitCount (Submodule.conjByFiniteIdele Λ i.out) =
      ((conductorsOf (4 * (m : ℤ) - s ^ 2).toNat).map fun f =>
        ((1 : ℚ) - eichlerSym p ((4 * (m : ℤ) - s ^ 2).toNat / (f * f))) *
          primClassNumber ((4 * (m : ℤ) - s ^ 2).toNat / (f * f)) /
          (2 * RH.CMCorners.unitIndex ((4 * (m : ℤ) - s ^ 2).toNat / (f * f)))).sum := by
  have ha := hdef.neg_left
  have hb := hdef.neg_right
  have hO := fun i : ClassSet (Submodule.finiteIdeleStabilizer Λ) =>
    isOrder_conjByFiniteIdele Λ hΛ.isOrder i.out
  simp_rw [card_embeddingDatum_div_units ha hb _ (hO _) s m hs]
  rw [sum_list_map]
  refine congrArg List.sum (List.map_congr_left fun f hf => ?_)
  rw [← Finset.sum_div, sum_condEmbeddingCount p hp hdef Λ hΛ s m hs f hf]

/-- The non-scalar traces at `m = 1` have one conductor: `Σ_i = (1 − {O_N/p}) h(−N) / 2u(N)`. -/
theorem sum_nonscalar_one (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (s : ℤ) (N : ℕ) (hs : s ^ 2 < 4 * ((1 : ℕ) : ℤ)) (hN : (4 * ((1 : ℕ) : ℤ) - s ^ 2).toNat = N)
    (hc : conductorsOf N = [1]) :
    ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
        (Nat.card (EmbeddingDatum (Submodule.conjByFiniteIdele Λ i.out) s ((1 : ℕ) : ℤ)) : ℚ) /
          unitCount (Submodule.conjByFiniteIdele Λ i.out) =
      ((1 : ℚ) - eichlerSym p N) * primClassNumber N / (2 * RH.CMCorners.unitIndex N) := by
  rw [sum_nonscalar p hp hdef Λ hΛ s 1 hs, hN, hc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one, Nat.div_one]

/-- A scalar trace `s = ±2`: the one datum `s/2` (B2). -/
theorem sum_scalar {p' : ℕ} (hdef : IsDefiniteRamifiedExactlyAt a b p') (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] (s : ℤ) (hs : s ^ 2 = 4 * ((1 : ℕ) : ℤ)) :
    ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
        (Nat.card (EmbeddingDatum (Submodule.conjByFiniteIdele Λ i.out) s ((1 : ℕ) : ℤ)) : ℚ) /
          unitCount (Submodule.conjByFiniteIdele Λ i.out) =
      ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ), (1 : ℚ) / unitCount (Submodule.conjByFiniteIdele Λ i.out) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [card_embeddingDatum_scalar hdef.neg_left hdef.neg_right _
    (isOrder_conjByFiniteIdele Λ hΛ.isOrder i.out) s 1 hs, Nat.cast_one]

theorem traceRange_one : RH.CMCorners.traceRange 1 = [-2, -1, 0, 1, 2] := by decide

theorem conductorsOf_three : conductorsOf 3 = [1] := by decide

theorem conductorsOf_four : conductorsOf 4 = [1] := by decide

theorem primClassNumber_three : primClassNumber 3 = 1 := by decide +kernel

theorem primClassNumber_four : primClassNumber 4 = 1 := by decide +kernel

theorem not_sq_dvd {p n : ℕ} (hp : 5 ≤ p) (hn : 0 < n) (hn4 : n ≤ 4) : ¬ p ^ 2 ∣ n := by
  intro h
  have h1 := Nat.le_of_dvd hn h
  have h2 : 5 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  omega

theorem eichlerSym_three {p : ℕ} (hp : 5 ≤ p) : eichlerSym p 3 = eulerSym p (-3) := by
  unfold eichlerSym
  rw [if_neg (not_sq_dvd hp (by norm_num) (by norm_num))]
  rfl

theorem eichlerSym_four {p : ℕ} (hp : 5 ≤ p) : eichlerSym p 4 = eulerSym p (-4) := by
  unfold eichlerSym
  rw [if_neg (not_sq_dvd hp (by norm_num) (by norm_num))]
  rfl

/-- **`Tr B(1) = h`, sorted by trace**: `h = 2 Σ_i 1/|O_i^×| + (1 − (−3/p))/3 + (1 − (−4/p))/4`. -/
theorem card_classSet_eq_mass_add (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    (Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) : ℚ) =
      2 * ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ), (1 : ℚ) / unitCount (Submodule.conjByFiniteIdele Λ i.out)
        + (1 - (eulerSym p (-3) : ℚ)) / 3 + (1 - (eulerSym p (-4) : ℚ)) / 4 := by
  have ha := hdef.neg_left
  have hb := hdef.neg_right
  have hu : ∀ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
      (unitCount (Submodule.conjByFiniteIdele Λ i.out) : ℚ) ≠ 0 := by
    intro i
    exact_mod_cast (unitCount_pos ha hb _ (isOrder_conjByFiniteIdele Λ hΛ.isOrder i.out)).ne'
  have h1 : (Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) : ℚ) =
      ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
        (normCount Λ i.out 1 : ℚ) / unitCount (Submodule.conjByFiniteIdele Λ i.out) := by
    simp_rw [normCount_one ha hb Λ hΛ.isOrder]
    simp [div_self (hu _)]
  rw [h1]
  unfold normCount
  simp_rw [normCount_eq_sum_trace ha hb _ (isOrder_conjByFiniteIdele Λ hΛ.isOrder _) 1 one_pos, Nat.cast_list_sum,
    List.map_map, list_sum_div]
  rw [sum_list_map, traceRange_one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_apply]
  rw [sum_scalar hdef Λ hΛ (-2) (by norm_num), sum_scalar hdef Λ hΛ 2 (by norm_num),
    sum_nonscalar_one p hp hdef Λ hΛ (-1) 3 (by norm_num) (by decide) conductorsOf_three,
    sum_nonscalar_one p hp hdef Λ hΛ 1 3 (by norm_num) (by decide) conductorsOf_three,
    sum_nonscalar_one p hp hdef Λ hΛ 0 4 (by norm_num) (by decide) conductorsOf_four,
    eichlerSym_three hp, eichlerSym_four hp, primClassNumber_three, primClassNumber_four]
  have h3 : RH.CMCorners.unitIndex 3 = 3 := rfl
  have h4 : RH.CMCorners.unitIndex 4 = 2 := rfl
  rw [h3, h4]
  push_cast
  ring

/-! ## The modular side: `h = #ssPlaces p 1 κ = ssCountFormula 1 p` -/

/-- **The class number is the supersingular count** (Čerednik–Drinfeld's `Φ₁` and FLT's count), at `κ = \bar 𝔽_p`. -/
theorem card_classSet_eq_ssCountFormula (p : ℕ) [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    (Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) : ℚ) = ModularCurve.ssCountFormula 1 p := by
  classical
  obtain ⟨X₀, hX₀, hss, θ, hθ, hθΛ⟩ :=
    WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
      (κ := AlgebraicClosure (ZMod p)) p a b hdef Λ hΛ
  have := hX₀
  have hfin := ModularCurve.ssPlaces_finite p 1 (AlgebraicClosure (ZMod p))
  haveI : Fintype ↥(ModularCurve.ssPlaces p 1 (AlgebraicClosure (ZMod p))) := hfin.fintype
  obtain ⟨Φ₁, -, -⟩ :=
    CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
      (κ := AlgebraicClosure (ZMod p)) p X₀ hss a b hdef Λ hΛ θ hθ hθΛ
  have h := ModularCurve.card_eq_ssCountFormula_of_ssPlaces p 1 (Fact.out : p.Prime).not_dvd_one
    (AlgebraicClosure (ZMod p)) hfin.toFinset (fun w => Set.Finite.mem_toFinset _)
  rw [← h, Set.Finite.card_toFinset, Fintype.card_congr Φ₁]

theorem two_mul_inv_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) * 2⁻¹ = 1 :=
  mul_inv_cancel₀ (Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2))

/-- `#{y ∈ 𝔽_p : y² = d} = 1 + (d/p)`, with Euler's criterion (E1) and `quadraticChar_card_sqrts`. -/
theorem card_sq_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℤ) :
    (Nat.card {y : ZMod p // y ^ 2 = (d : ZMod p)} : ℤ) = eulerSym p d + 1 := by
  have key := quadraticChar_card_sqrts (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2) (d : ZMod p)
  rw [eulerSym_eq_legendreSym p hp2 d]
  unfold legendreSym
  convert key
  rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.refl _)

/-- `ν₂(p) = 1 + (−4/p)`: `x² + 1 = 0` iff `(2x)² = −4`. -/
theorem nuTwo_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (ModularCurve.nuTwo p : ℤ) = eulerSym p (-4) + 1 := by
  rw [← card_sq_eq p hp2]
  have h := two_mul_inv_two p hp2
  unfold ModularCurve.nuTwo
  congr 1
  refine Nat.card_congr
    { toFun := fun x => ⟨2 * x.1, by have hx := x.2; push_cast; linear_combination 4 * hx⟩
      invFun := fun y => ⟨y.1 * 2⁻¹, by
        have hy := y.2; push_cast at hy; linear_combination (2⁻¹ : ZMod p) ^ 2 * hy - (2 * 2⁻¹ + 1) * h⟩
      left_inv := fun x => Subtype.ext (by linear_combination x.1 * h)
      right_inv := fun y => Subtype.ext (by linear_combination y.1 * h) }

/-- `ν₃(p) = 1 + (−3/p)`: `x² + x + 1 = 0` iff `(2x + 1)² = −3`. -/
theorem nuThree_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (ModularCurve.nuThree p : ℤ) = eulerSym p (-3) + 1 := by
  rw [← card_sq_eq p hp2]
  have h := two_mul_inv_two p hp2
  unfold ModularCurve.nuThree
  congr 1
  refine Nat.card_congr
    { toFun := fun x => ⟨2 * x.1 + 1, by have hx := x.2; push_cast; linear_combination 4 * hx⟩
      invFun := fun y => ⟨(y.1 - 1) * 2⁻¹, by
        have hy := y.2; push_cast at hy
        linear_combination (2⁻¹ : ZMod p) ^ 2 * hy - (y.1 * 2⁻¹ + 1 + 2⁻¹) * h⟩
      left_inv := fun x => Subtype.ext (by linear_combination x.1 * h)
      right_inv := fun y => Subtype.ext (by linear_combination (y.1 - 1) * h) }

end PartC

open PartC in
/-- **Part C. Eichler's mass formula** at the maximal order of the definite algebra ramified exactly at `p ≥ 5`. -/
theorem mass_formula (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
      (1 : ℚ) / unitCount (Submodule.conjByFiniteIdele Λ i.out) = ((p : ℚ) - 1) / 24 := by
  have hp2 : p ≠ 2 := by omega
  have hQ := card_classSet_eq_mass_add p hp hdef Λ hΛ
  have hF := card_classSet_eq_ssCountFormula p hdef Λ hΛ
  unfold ModularCurve.ssCountFormula ModularCurve.eichlerMass at hF
  rw [ModularCurve.dedekindPsi_one, RH.PastExtremal.TraceBound.nuTwo_one,
    RH.PastExtremal.TraceBound.nuThree_one] at hF
  have h4 : (ModularCurve.nuTwo p : ℚ) = eulerSym p (-4) + 1 := by exact_mod_cast nuTwo_eq p hp2
  have h3 : (ModularCurve.nuThree p : ℚ) = eulerSym p (-3) + 1 := by exact_mod_cast nuThree_eq p hp2
  rw [h4, h3] at hF
  push_cast at hF
  linarith

/-- **Part C, in the tree's weights**: `Σ_i 1/classWeight i = eichlerMass 1 p = (p − 1)/12`. From `mass_formula` and
`two_mul_classWeight` (Part B4). -/
theorem mass_formula_classWeight (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
      (1 : ℚ) / (classWeight (Submodule.finiteIdeleStabilizer Λ) Λ i : ℕ) = ModularCurve.eichlerMass 1 p := by
  have hw : ∀ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
      (1 : ℚ) / (classWeight (Submodule.finiteIdeleStabilizer Λ) Λ i : ℕ) =
        2 * ((1 : ℚ) / unitCount (Submodule.conjByFiniteIdele Λ i.out)) := by
    intro i
    rw [← two_mul_classWeight hdef.neg_left hdef.neg_right Λ hΛ.isOrder i, Nat.cast_mul, Nat.cast_two, one_div,
      one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [Finset.sum_congr rfl fun i _ => hw i, ← Finset.mul_sum, mass_formula p hp hdef Λ hΛ]
  unfold ModularCurve.eichlerMass
  rw [ModularCurve.dedekindPsi_one]
  push_cast
  ring

end RH.EichlerTrace
