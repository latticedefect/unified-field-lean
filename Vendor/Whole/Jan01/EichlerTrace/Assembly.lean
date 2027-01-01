import Vendor.Whole.Jan01.EichlerTrace.PartA
import Vendor.Whole.Jan01.EichlerTrace.PartB
import Vendor.Whole.Jan01.EichlerTrace.PartC
import Vendor.Whole.Jan01.EichlerTrace.PartD3
import Vendor.Whole.Jan01.EichlerTrace.PartD4
import Vendor.Whole.Jan01.EichlerTrace.PartE
import Vendor.Whole.Jan01.EichlerTrace.PartF

/-!
# Eichler's trace formula for the Brandt matrices at prime level, assembled from the parts

For `p ≥ 5` prime, `B = ℍ[ℚ, a, b]` definite and ramified exactly at `p`, `Λ` a maximal order, and every `m ≥ 1`:

  `grossTrace Λ m = Σ_{[x]} #{γ ∈ O_x : nrd γ = m}/|O_x^×| = Σ_{s² ≤ 4m} H_p(4m − s²)`   (`eichler_trace_formula`)

and for every prime `ℓ ≠ p`, with the FLT tree's Brandt matrix `B(ℓ) = classSetHeckeMatrix (Λ̂^×) (primeHeckeSet Λ ℓ)`
(which is the supersingular Hecke matrix `ssHeckeMatrixC` under Čerednik–Drinfeld's `Φ₁`):

  `Tr B(ℓ) = Σ_{s² ≤ 4ℓ} H_p(4ℓ − s²)` (`brandt_trace`),  `Tr B(ℓ)² = Σ_{s² ≤ 4ℓ²} H_p(4ℓ² − s²) + ℓ h` (`brandt_trace_sq`).

The proof here uses only the parts' statements: B1 sorts the norm-`m` elements by trace; the two scalar traces give the
mass (B2, C); every other trace is sorted by conductor (B3), summed over the classes by Eichler's embedding theorem
(D = D3 + D4), and regrouped into `H_p` (E2).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

namespace RH.EichlerTrace

variable {a b : ℚ}

/-- **Part D. Eichler's embedding theorem with the class numbers of forms** (D3 and D4). -/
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

/-- `Σ_i` of a list sum is the list sum of `Σ_i`. -/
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

/-- **One trace `s`**: `Σ_i #{γ ∈ O_i : trd γ = s, nrd γ = m}/|O_i^×| = H_p(4m − s²)`. -/
theorem sum_trace_term (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (m : ℕ) (s : ℤ) (hs : s ^ 2 ≤ 4 * (m : ℤ)) :
    ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
        (Nat.card (EmbeddingDatum (Submodule.conjByFiniteIdele Λ i.out) s (m : ℤ)) : ℚ) /
          unitCount (Submodule.conjByFiniteIdele Λ i.out) =
      hurwitzP p (4 * (m : ℤ) - s ^ 2).toNat := by
  have ha := hdef.neg_left
  have hb := hdef.neg_right
  have hO := fun i : ClassSet (Submodule.finiteIdeleStabilizer Λ) =>
    isOrder_conjByFiniteIdele Λ hΛ.isOrder i.out
  rcases hs.lt_or_eq with hlt | heq
  · -- the traces with `s² < 4m`: conductors, Eichler's embedding theorem, regrouping
    have hN : (4 * (m : ℤ) - s ^ 2).toNat ≠ 0 := by omega
    simp_rw [card_embeddingDatum_div_units ha hb _ (hO _) s m hlt]
    rw [sum_list_map, hurwitzP_eq_sum_orders p _ hN, ordersOf_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun f hf => ?_)
    simp only [Function.comp_apply]
    rw [← Finset.sum_div, sum_condEmbeddingCount p hp hdef Λ hΛ s m hlt f hf]
    ring
  · -- the two scalar traces `s = ±2√m`: the mass
    have h0 : (4 * (m : ℤ) - s ^ 2).toNat = 0 := by omega
    have h1 : ∀ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
        (Nat.card (EmbeddingDatum (Submodule.conjByFiniteIdele Λ i.out) s (m : ℤ)) : ℚ) /
          unitCount (Submodule.conjByFiniteIdele Λ i.out) =
        1 / unitCount (Submodule.conjByFiniteIdele Λ i.out) := fun i => by
      rw [card_embeddingDatum_scalar ha hb _ (hO i) s m heq, Nat.cast_one]
    rw [Finset.sum_congr rfl fun i _ => h1 i, h0, hurwitzP, if_pos rfl]
    exact mass_formula p hp hdef Λ hΛ

/-- **Eichler's trace formula at prime level** (Gross, *Heights and the special values of L-series*, Prop. 1.9):
`Σ_{[x]} #{γ ∈ O_x : nrd γ = m}/|O_x^×| = Σ_{s² ≤ 4m} H_p(4m − s²)` for every `m ≥ 1`. -/
theorem eichler_trace_formula (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (m : ℕ) (hm : 0 < m) :
    grossTrace Λ m = eichlerSumP p m := by
  have ha := hdef.neg_left
  have hb := hdef.neg_right
  unfold grossTrace eichlerSumP normCount
  simp_rw [normCount_eq_sum_trace ha hb _ (isOrder_conjByFiniteIdele Λ hΛ.isOrder _) m hm, Nat.cast_list_sum,
    List.map_map, list_sum_div]
  rw [sum_list_map]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  simp only [Function.comp_apply]
  exact sum_trace_term p hp hdef Λ hΛ m s (RH.CMCorners.mem_traceRange.1 hs)

/-- **The trace of the Brandt matrix**: for every prime `ℓ ≠ p`, `Tr B(ℓ) = Σ_{s² ≤ 4ℓ} H_p(4ℓ − s²)`, on the FLT tree's
`classSetHeckeMatrix`. -/
theorem brandt_trace (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ ℓ)).trace : ℤ) : ℚ) =
      eichlerSumP p ℓ := by
  rw [trace_classSetHeckeMatrix hdef.neg_left hdef.neg_right Λ hΛ.isOrder ℓ hℓ,
    eichler_trace_formula p hp hdef Λ hΛ ℓ hℓ.pos]

/-- `h = Tr B(1) = Σ_{s² ≤ 4} H_p(4 − s²)`: the class number formula. -/
theorem card_classSet (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    (Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) : ℚ) = eichlerSumP p 1 := by
  rw [← eichler_trace_formula p hp hdef Λ hΛ 1 one_pos, grossTrace]
  have hu : ∀ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
      (unitCount (Submodule.conjByFiniteIdele Λ i.out) : ℚ) ≠ 0 := by
    intro i
    exact_mod_cast (unitCount_pos hdef.neg_left hdef.neg_right _
      (isOrder_conjByFiniteIdele Λ hΛ.isOrder i.out)).ne'
  simp_rw [normCount_one hdef.neg_left hdef.neg_right Λ hΛ.isOrder]
  simp [div_self (hu _)]

/-- **The trace of the square**: `Tr B(ℓ)² = Σ_{s² ≤ 4ℓ²} H_p(4ℓ² − s²) + ℓ h` for every prime `ℓ ≠ p`. At `p = 167`,
`ℓ = 5`: `Tr B₅² = 61 + 75 = 136`. -/
theorem brandt_trace_sq (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ ℓ) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ ℓ)).trace : ℤ) : ℚ) =
      eichlerSumP p (ℓ ^ 2) + ℓ * eichlerSumP p 1 := by
  rw [trace_sq_classSetHeckeMatrix p hdef Λ hΛ ℓ hℓ hℓp,
    eichler_trace_formula p hp hdef Λ hΛ (ℓ ^ 2) (pow_pos hℓ.pos 2), card_classSet p hp hdef Λ hΛ]

end RH.EichlerTrace
