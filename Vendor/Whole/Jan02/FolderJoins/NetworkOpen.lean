import Vendor.Nov17.LatticeClasses
import Vendor.Whole.Jan01.Bottleneck.Cheeger

/-!
# A network with Ramanujan's bound has no bottleneck, in the words of the lattice

Tom, 2027-01-02: "compare folders and lean and see where there are missing joins".

**What the tree had, not joined.** The lattice mass gap is that the vacuum has no bottleneck (`RH.Bottleneck.uniformGap_iff_noBottleneck`, join
987), through Cheeger's inequality on any measurable space. The same `NoBottleneck` was never read on the networks, where the gap is proved: the
loss of any network with Ramanujan's bound is at least `(√q − 1)²/(q + 1)` times the variance (`YangMills.HalfStepFamily.poincare`, 17 November).

* `flow`, `weight`: the walk of a network as a measure on pairs and on places.
* **`walk_noBottleneck`**: a reversible walk with Poincaré's inequality of share `c` has no bottleneck below `c/2`.
* **`network_noBottleneck`**: a network with Ramanujan's bound has none below `(√q − 1)²/(2(q + 1))`: a set of places with at most half the mass
  sends out at least that share of it in one step. The number depends on `q` alone, not on the number of places.
* `network_sends_out`: the same as a sum over the places.

So one statement, no bottleneck with one constant for every size, is proved on the networks and is open on the lattice at weak coupling.

**Triviality check.** That a Ramanujan graph is an expander is classical (Alon and Milman, Tanner). New is that it is the lattice's own statement.
It gives nothing for the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FolderJoins

open MeasureTheory YangMills Finset
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The walk's flow in one step, on pairs of places. -/
def flow (w : Walk ι) : Measure (ι × ι) := ∑ p : ι × ι, ENNReal.ofReal (w.c p.1 p.2) • Measure.dirac p

/-- The weight of the places. -/
def weight (w : Walk ι) : Measure ι := ∑ i, ENNReal.ofReal (w.π i) • Measure.dirac i

theorem c_nonneg' (w : Walk ι) (i j : ι) : 0 ≤ w.c i j := mul_nonneg (w.π_pos i).le (w.P_nonneg i j)

instance (w : Walk ι) : IsFiniteMeasure (flow w) := by
  unfold flow
  refine ⟨?_⟩
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

instance (w : Walk ι) : IsFiniteMeasure (weight w) := by
  unfold weight
  refine ⟨?_⟩
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

theorem flow_singleton (w : Walk ι) (p : ι × ι) : flow w {p} = ENNReal.ofReal (w.c p.1 p.2) := by
  classical
  simp only [flow, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [Finset.sum_eq_single p] <;> simp +contextual [Set.indicator]

theorem weight_singleton (w : Walk ι) (i : ι) : weight w {i} = ENNReal.ofReal (w.π i) := by
  classical
  simp only [weight, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [Finset.sum_eq_single i] <;> simp +contextual [Set.indicator]

theorem integral_flow (w : Walk ι) (f : ι × ι → ℝ) : ∫ p, f p ∂(flow w) = ∑ i, ∑ j, w.c i j * f (i, j) := by
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [measureReal_def, flow_singleton, ENNReal.toReal_ofReal (c_nonneg' w _ _), smul_eq_mul]

theorem integral_weight (w : Walk ι) (f : ι → ℝ) : ∫ i, f i ∂(weight w) = ∑ i, w.π i * f i := by
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [measureReal_def, weight_singleton, ENNReal.toReal_ofReal (w.π_pos i).le, smul_eq_mul]

theorem flow_fst (w : Walk ι) : (flow w).map Prod.fst = weight w := by
  classical
  refine Measure.ext_of_singleton fun i => ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton i), weight_singleton]
  have h : (Prod.fst ⁻¹' {i} : Set (ι × ι)) = ⋃ j ∈ (Finset.univ : Finset ι), {(i, j)} := by
    ext ⟨a, b⟩; simp [Prod.ext_iff, eq_comm]
  rw [h, measure_biUnion_finset (fun a _ b _ hab => by simp [hab]) (fun _ _ => measurableSet_singleton _)]
  simp only [flow_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => c_nonneg' w i j]
  congr 1
  simp only [Walk.c, ← Finset.mul_sum, w.ward i, mul_one]

theorem flow_swap (w : Walk ι) : (flow w).map Prod.swap = flow w := by
  refine Measure.ext_of_singleton fun p => ?_
  rw [Measure.map_apply measurable_swap (measurableSet_singleton p)]
  have h : (Prod.swap ⁻¹' {p} : Set (ι × ι)) = {p.swap} := by
    ext q; simp [Prod.ext_iff, and_comm]
  rw [h, flow_singleton, flow_singleton]
  exact congrArg ENNReal.ofReal (w.balance p.2 p.1)

/-- **A reversible walk with Poincaré's inequality has no bottleneck.** -/
theorem walk_noBottleneck (w : Walk ι) {c : ℝ} (hc : 0 ≤ c)
    (hP : ∀ u : ι → ℝ, ∑ i, w.π i * u i = 0 → c * ∑ i, w.π i * u i ^ 2 ≤ w.loss u) :
    RH.Bottleneck.NoBottleneck (flow w) (weight w) (c / 2) := by
  refine RH.Bottleneck.noBottleneck_of_gap (flow_fst w) (flow_swap w) hc fun f _ _ h0 => ?_
  rw [integral_weight] at h0 ⊢
  rw [integral_flow]
  exact hP f h0

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The loss of a network with Ramanujan's bound, on a pattern of mean zero. -/
theorem ramanujan_loss (F : HalfStepFamily ι) (h : F.Ramanujan) (u : ι → ℝ) (h0 : ∑ i, F.walk.π i * u i = 0) :
    (√F.q - 1) ^ 2 / ((F.q : ℝ) + 1) * ∑ i, F.walk.π i * u i ^ 2 ≤ F.walk.loss u := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Walk.loss]
  · have h1 := F.poincare_vendored h u
    have h2 : F.walk.var u = ∑ i, F.walk.π i * u i ^ 2 := by
      have h3 : F.walk.wsum u = 0 := h0
      rw [Walk.var, h3]
      simp [Walk.ip, sq]
    rwa [h2] at h1

/-- **A network with Ramanujan's bound has no bottleneck**, with a constant that depends on `q` alone. -/
theorem network_noBottleneck (F : HalfStepFamily ι) (h : F.Ramanujan) :
    RH.Bottleneck.NoBottleneck (flow F.walk) (weight F.walk) ((√F.q - 1) ^ 2 / ((F.q : ℝ) + 1) / 2) :=
  walk_noBottleneck F.walk (by positivity) (ramanujan_loss F h)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- **The same in sums**: places with at most half the mass send out, of their `q + 1` steps each, at least `(√q − 1)²/2` times their mass. -/
theorem network_sends_out [DecidableEq ι] (F : HalfStepFamily ι) (h : F.Ramanujan) (A : Finset ι)
    (hA : 2 * ∑ i ∈ A, F.mass i ≤ ∑ i, F.mass i) :
    (√F.q - 1) ^ 2 / 2 * ∑ i ∈ A, F.mass i ≤ ∑ i ∈ A, ∑ j ∈ Aᶜ, F.mass i * (F.count i j : ℝ) := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hw : ∀ B : Finset ι, (weight F.walk).real (B : Set ι) = ∑ i ∈ B, F.mass i := fun B => by
    rw [← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [measureReal_def, weight_singleton, ENNReal.toReal_ofReal (F.walk.π_pos i).le]
    rfl
  have hf : (flow F.walk).real ((A : Set ι) ×ˢ (A : Set ι)ᶜ) = ∑ i ∈ A, ∑ j ∈ Aᶜ, F.mass i * (F.count i j : ℝ) / ((F.q : ℝ) + 1) := by
    have e : ((A : Set ι) ×ˢ (A : Set ι)ᶜ : Set (ι × ι)) = ((A ×ˢ Aᶜ : Finset (ι × ι)) : Set (ι × ι)) := by simp
    rw [e, ← sum_measureReal_singleton, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [measureReal_def, flow_singleton, ENNReal.toReal_ofReal (c_nonneg' F.walk _ _)]
    exact mul_div_assoc' _ _ _
  have key := network_noBottleneck F h (A : Set ι) trivial (by
    rw [hw, show (Set.univ : Set ι) = ((Finset.univ : Finset ι) : Set ι) by simp, hw]; exact hA)
  rw [hw, hf] at key
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  simp only [← Finset.sum_div] at key
  rw [le_div_iff₀ hq] at key
  refine le_of_eq_of_le ?_ key
  field_simp

end RH.FolderJoins

#print axioms RH.FolderJoins.walk_noBottleneck
#print axioms RH.FolderJoins.network_noBottleneck
#print axioms RH.FolderJoins.network_sends_out
