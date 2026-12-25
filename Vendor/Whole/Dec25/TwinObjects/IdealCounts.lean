import Vendor.Whole.Nov08.GoldenResidue
import Vendor.Whole.Dec12.VonKoch.NFZeta
import Vendor.Whole.Dec12.VonKoch.NFConv
import Vendor.Whole.Dec24.ColourLattice.Eisenstein
import Vendor.Whole.Dec25.TwinObjects.HexColour

/-!
# The number of ideals of norm `n`: the golden field, von Koch's bound, and the hexagonal shells

Defined twice, and no file named both:
* `RH.GoldenResidue.c` (`Vendor/Whole/Nov08/GoldenResidue.lean`; also `.lake/ym_gap/GoldenResidue.lean`): the ideals of `ℚ(√5)` by norm;
  the residue of its zeta function is `2 log φ/√5`.
* `RH.NFIdeals.idealCount K` (`Vendor/Whole/Dec12/VonKoch/NFIdealsDefs.lean`): the same count for every number field; its mean value is
  the residue (`tendsto_sum_idealCount_div`), `a(n) log n = Σ Λ_K(d) a(n/d)` (`idealCount_mul_log`).

**The same object**: `c_eq_idealCount` (`rfl`).

**From both.**
* **`golden_mean`**: the number of ideals of `ℤ[φ]` of norm at most `n`, divided by `n`, tends to `2 log φ/√5`.
* `golden_log`: von Koch's recursion for the golden counts.
* With the hexagonal shells of `HexColour`: `hex_eq_ideals`: the shell of norm `n` has six points for each ideal of `ℤ[ω]` of norm `n`;
  `residue_three`: `Res ζ_{ℚ(ω)} = π/(3√3)`; **`hex_mean`**: the mean number of points on the hexagonal shells is `2π/√3`, which is
  four times `π/(2√3)`, the density of the hexagonal packing of discs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinObjects

open Filter Topology NumberField Finset

theorem c_eq_idealCount : RH.GoldenResidue.c = RH.NFIdeals.idealCount RH.GoldenResidue.K := rfl

/-- **The mean number of ideals of `ℤ[φ]` of a given norm is `2 log φ/√5`.** -/
theorem golden_mean : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, (RH.GoldenResidue.c k : ℝ)) / n) atTop
    (𝓝 (2 * Real.log Real.goldenRatio / Real.sqrt 5)) := by
  rw [← RH.GoldenResidue.residue]
  exact RH.NFZeta.tendsto_sum_idealCount_div RH.GoldenResidue.K

/-- Von Koch's recursion for the golden counts. -/
theorem golden_log (n : ℕ) : (RH.GoldenResidue.c n : ℝ) * Real.log n =
    ∑ d ∈ n.divisors, RH.NFIdeals.vonMangoldtK RH.GoldenResidue.K d * RH.GoldenResidue.c (n / d) :=
  RH.NFIdeals.idealCount_mul_log RH.GoldenResidue.K n

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- **Six points of the hexagonal shell for each ideal of `ℤ[ω]`.** -/
theorem hex_eq_ideals {n : ℕ} (hn : 1 ≤ n) : (hex n).card = 6 * RH.NFIdeals.idealCount K n := by
  rw [RH.NFIdeals.idealCount, ← RH.ColourLattice.card_norm_eq K n hn, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun z => ⟨RH.EisensteinCount.pt K z.1.1 z.1.2, ?_⟩) ⟨fun z w h => ?_, fun x => ?_⟩)
  · rw [← RH.ColourLattice.quad_eq_norm]; exact mem_hex.1 z.2
  · obtain ⟨h1, h2⟩ := RH.EisensteinCount.pt_inj (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext h1 h2)
  · obtain ⟨m, k, hx⟩ := RH.EisensteinCount.exists_pt x.1
    refine ⟨⟨(m, k), mem_hex.2 ?_⟩, Subtype.ext hx.symm⟩
    rw [RH.ColourLattice.quad_eq_norm K, ← hx]; exact x.2

/-- **The residue of `ζ_{ℚ(ω)}` at `1` is `π/(3√3)`.** -/
theorem residue_three : dedekindZeta_residue K = Real.pi / (3 * Real.sqrt 3) := by
  have hpid := IsCyclotomicExtension.Rat.three_pid K
  have hc : classNumber K = 1 := classNumber_eq_one_iff.2 hpid
  have hr : InfinitePlace.nrRealPlaces K = 0 := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K (n := 3) (by norm_num)
  have hz : InfinitePlace.nrComplexPlaces K = 1 := by
    rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 3 K]; decide
  have ht : Units.torsionOrder K = 6 := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 3) (K := K)]; decide
  have hd : |((discr K : ℤ) : ℝ)| = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [IsCyclotomicExtension.Rat.discr_prime 3 K]; norm_num
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hz]
  have hreg : Units.regulator K = 1 := by
    obtain ⟨w', hw'⟩ := Fintype.card_eq_one_iff.1 hcard
    have hrank : Units.rank K = 0 := by rw [Units.rank, hcard]
    have : IsEmpty {w : InfinitePlace K // w ≠ w'} := ⟨fun w => w.2 (hw' w.1)⟩
    have : IsEmpty (Fin (Units.rank K)) := by rw [hrank]; infer_instance
    have key : ∀ (D : DecidableEq {w : InfinitePlace K // w ≠ w'}) (F : Fintype {w : InfinitePlace K // w ≠ w'})
        (M : Matrix {w : InfinitePlace K // w ≠ w'} {w : InfinitePlace K // w ≠ w'} ℝ), @Matrix.det _ D F ℝ _ M = 1 :=
      fun D F M => @Matrix.det_isEmpty _ D F ℝ _ _ M
    rw [Units.regulator_eq_det K w' (Equiv.equivOfIsEmpty _ _), key, abs_one]
  rw [dedekindZeta_residue_def, hr, hz, hreg, hc, ht, hd]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  push_cast
  field_simp
  norm_num

/-- **The mean number of points on the hexagonal shells is `2π/√3`.** -/
theorem hex_mean : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, ((hex k).card : ℝ)) / n) atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := by
  have := RH.EisensteinCount.isCyclotomicExtension_three
  have h := (RH.NFZeta.tendsto_sum_idealCount_div (CyclotomicField 3 ℚ)).const_mul 6
  rw [residue_three] at h
  have e : 6 * (Real.pi / (3 * Real.sqrt 3)) = 2 * Real.pi / Real.sqrt 3 := by
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp; norm_num
  rw [e] at h
  refine h.congr fun n => ?_
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [hex_eq_ideals (CyclotomicField 3 ℚ) (mem_Icc.1 hk).1, RH.NFIdeals.idealCount]
  push_cast; rfl

end RH.TwinObjects

#print axioms RH.TwinObjects.c_eq_idealCount
#print axioms RH.TwinObjects.golden_mean
#print axioms RH.TwinObjects.golden_log
#print axioms RH.TwinObjects.hex_eq_ideals
#print axioms RH.TwinObjects.residue_three
#print axioms RH.TwinObjects.hex_mean
