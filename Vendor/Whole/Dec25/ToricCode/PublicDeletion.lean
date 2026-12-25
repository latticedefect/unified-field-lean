import Vendor.Whole.Dec25.ToricCode.TwistDeletion
import Vendor.Whole.Nov17.YmGapNewer.VortexChain

/-!
# The deletion bound on the public lattice, for every gauge group and every centre element

`TwistDeletion.lean` bounds what a twist by `-1` takes from the partition function of the `SU(2)` lattice. Here is the same
on OpenAI's public lattice, for any gauge group `g` and any scalar element `z` of it with scalar `ω`, `ω ^ q = 1`. The
partition function is `YangMills.wilsonZ` and the one with the twist `ω ^ n p` on each face `p` is
`YangMills.twistedPartition`. For `β ≥ 0`:

* **`twisted_deficit_le`**: if every set of faces on which no link field undoes the twist modulo `q` contains a member of
  the family `𝒲`, then `Z - Z_n ≤ Z * ∑ A ∈ 𝒲, (1 - e^{-2β}) ^ |A|`. `twisted_deficit_coreHaar_le` is this for the Haar
  measure of the group.
* `deletion_deficit_le`: the step with no lattice in it. For two families of weights between `c` and `1` whose products
  over a set `S` of indices have the same integral above `c` unless `S` contains a member of `𝒲`, the integrals of the
  whole products differ by at most `∑ A ∈ 𝒲, (1 - c) ^ |A|` of the first.
* `twistedPartition_congr`: the twisted partition function depends on the twist only modulo `q`. `twistedPartition_pos`:
  it is positive.

On which theorems of the tree: `RH.ToricCode.sum_superset_prod_le` (deletion), `YangMills.wilsonLoop_linkTwist` and
`YangMills.measurePreserving_linkTwist` (a link field multiplies a face by its coboundary and preserves the product
measure), `YangMills.norm_wilsonLoop_le_one`, `YangMills.IsScalar.norm_eq_one`, `YangMills.VortexMerge.zpow_congr_of_dvd`,
`YangMills.twistedPartition_ratio_bounds`.

Why it is here: it is the weight half of the area law at strong coupling for every group with a scalar centre element of
finite order, every `SU(N)` among them, on the lattice where the Tomboulis–Yaffe inequality is proved
(`YangMills.KanazawaEndgame.tomboulis_yaffe`). What is left is to choose `𝒲` and count its members by size.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory
open YangMills (GaugeGroup Site Axis Directions Configuration IsScalar wilsonLoop square wilsonZ twistedPartition
  twistedEnergy twistedEnergy_zero plaqCoboundary linkTwist)
open YangMills.WilsonDoubling (coreHaar)

/-! ## Deletion under an integral -/

/-- **Deletion for two families of weights.** Let `w` and `w'` lie between `c ≥ 0` and `1`. If for every set `S` that
contains no member of `𝒲` the products over `S` of `w' - c` and of `w - c` have the same integral, the integral of
`∏ w` exceeds that of `∏ w'` by at most `∑ A ∈ 𝒲, (1 - c) ^ |A|` of itself. -/
theorem deletion_deficit_le {P X : Type*} [Fintype P] [DecidableEq P] [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c) {w w' : P → X → ℝ} (hm : ∀ p, Measurable (w p))
    (hm' : ∀ p, Measurable (w' p)) (hl : ∀ p x, c ≤ w p x) (hl' : ∀ p x, c ≤ w' p x) (hu : ∀ p x, w p x ≤ 1)
    (hu' : ∀ p x, w' p x ≤ 1) (𝒲 : Finset (Finset P))
    (h : ∀ S : Finset P, (¬∃ A ∈ 𝒲, A ⊆ S) → ∫ x, ∏ p ∈ S, (w' p x - c) ∂μ = ∫ x, ∏ p ∈ S, (w p x - c) ∂μ) :
    ∫ x, ∏ p, w p x ∂μ - ∫ x, ∏ p, w' p x ∂μ ≤ (∫ x, ∏ p, w p x ∂μ) * ∑ A ∈ 𝒲, (1 - c) ^ A.card := by
  have hexp : ∀ v : P → X → ℝ, ∀ x, ∏ p, v p x =
      ∑ S ∈ (Finset.univ : Finset P).powerset, (∏ p ∈ S, (v p x - c)) * c ^ (Finset.univ \ S).card := fun v x => by
    simp only [← Finset.prod_const]
    rw [← Finset.prod_add]
    exact Finset.prod_congr rfl fun p _ => (sub_add_cancel _ _).symm
  have hint : ∀ v : P → X → ℝ, (∀ p, Measurable (v p)) → (∀ p x, c ≤ v p x) → (∀ p x, v p x ≤ 1) →
      ∀ S : Finset P, Integrable (fun x => ∏ p ∈ S, (v p x - c)) μ := fun v h1 h2 h3 S =>
    Integrable.of_bound (Finset.measurable_fun_prod _ fun p _ => (h1 p).sub_const c).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun p _ => sub_nonneg.2 (h2 p x))]
        exact Finset.prod_le_one (fun p _ => sub_nonneg.2 (h2 p x)) fun p _ => by linarith [h3 p x])
  have hsum : ∀ v : P → X → ℝ, (∀ p, Measurable (v p)) → (∀ p x, c ≤ v p x) → (∀ p x, v p x ≤ 1) →
      ∫ x, ∏ p, v p x ∂μ = ∑ S ∈ (Finset.univ : Finset P).powerset,
        (∫ x, ∏ p ∈ S, (v p x - c) ∂μ) * c ^ (Finset.univ \ S).card := fun v h1 h2 h3 => by
    simp only [hexp v]
    rw [integral_finsetSum _ fun S _ => (hint v h1 h2 h3 S).mul_const _]
    exact Finset.sum_congr rfl fun S _ => integral_mul_const _ _
  have hn : ∀ v : P → X → ℝ, (∀ p x, c ≤ v p x) → ∀ S : Finset P,
      0 ≤ (∫ x, ∏ p ∈ S, (v p x - c) ∂μ) * c ^ (Finset.univ \ S).card := fun v h2 S =>
    mul_nonneg (integral_nonneg fun x => Finset.prod_nonneg fun p _ => sub_nonneg.2 (h2 p x)) (pow_nonneg hc _)
  have hdel : ∀ A : Finset P, ∑ S ∈ (Finset.univ : Finset P).powerset,
      (if A ⊆ S then (∫ x, ∏ p ∈ S, (w p x - c) ∂μ) * c ^ (Finset.univ \ S).card else 0) ≤
        (1 - c) ^ A.card * ∫ x, ∏ p, w p x ∂μ := fun A => by
    have hi : ∀ S : Finset P, Integrable
        (fun x => if A ⊆ S then (∏ p ∈ S, (w p x - c)) * c ^ (Finset.univ \ S).card else 0) μ := fun S => by
      split_ifs
      · exact (hint w hm hl hu S).mul_const _
      · exact integrable_zero _ _ _
    have e : ∀ S : Finset P, (if A ⊆ S then (∫ x, ∏ p ∈ S, (w p x - c) ∂μ) * c ^ (Finset.univ \ S).card else 0) =
        ∫ x, (if A ⊆ S then (∏ p ∈ S, (w p x - c)) * c ^ (Finset.univ \ S).card else 0) ∂μ := fun S => by
      split_ifs
      · exact (integral_mul_const _ _).symm
      · exact (integral_zero _ _).symm
    have hw : Integrable (fun x => ∏ p, w p x) μ := by
      simp only [hexp w]
      exact integrable_finsetSum _ fun S _ => (hint w hm hl hu S).mul_const _
    simp only [e]
    rw [← integral_finsetSum _ fun S _ => hi S, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun S _ => hi S) (hw.const_mul _) fun x => ?_
    have h1 := sum_superset_prod_le (r := fun p => w p x - c) (q := 1 - c) hc (fun p => sub_nonneg.2 (hl p x))
      (fun p => by nlinarith [hu p x]) A
    simpa only [sub_add_cancel] using h1
  calc _ = ∑ S ∈ (Finset.univ : Finset P).powerset, ((∫ x, ∏ p ∈ S, (w p x - c) ∂μ) * c ^ (Finset.univ \ S).card -
        (∫ x, ∏ p ∈ S, (w' p x - c) ∂μ) * c ^ (Finset.univ \ S).card) := by
        rw [hsum w hm hl hu, hsum w' hm' hl' hu', Finset.sum_sub_distrib]
    _ ≤ ∑ S ∈ (Finset.univ : Finset P).powerset, ∑ A ∈ 𝒲,
        (if A ⊆ S then (∫ x, ∏ p ∈ S, (w p x - c) ∂μ) * c ^ (Finset.univ \ S).card else 0) := by
        refine Finset.sum_le_sum fun S _ => ?_
        have h0 : ∀ A ∈ 𝒲,
            0 ≤ (if A ⊆ S then (∫ x, ∏ p ∈ S, (w p x - c) ∂μ) * c ^ (Finset.univ \ S).card else 0) := fun A _ => by
          split_ifs
          · exact hn w hl S
          · exact le_rfl
        by_cases hS : ∃ A ∈ 𝒲, A ⊆ S
        · obtain ⟨A, hA, hAS⟩ := hS
          refine (sub_le_self _ (hn w' hl' S)).trans ?_
          exact (if_pos hAS).symm.le.trans (Finset.single_le_sum h0 hA)
        · rw [h S hS, sub_self]
          exact Finset.sum_nonneg h0
    _ ≤ ∑ A ∈ 𝒲, (1 - c) ^ A.card * ∫ x, ∏ p, w p x ∂μ := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun A _ => hdel A
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-! ## The weight of a face -/

variable {g : GaugeGroup} {l : ℕ+}

/-- The Wilson weight of the face `p` with its loop multiplied by `ω ^ k`. -/
def faceWeight (β : ℝ) (ω : ℂ) (k : ℤ) (p : Site l × Directions) (U : Configuration g l) : ℝ :=
  Real.exp (-β * (1 - (ω ^ k * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re))

theorem measurable_faceWeight (β : ℝ) (ω : ℂ) (k : ℤ) (p : Site l × Directions) :
    Measurable (faceWeight (g := g) β ω k p) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp
    (continuous_const.mul (YangMills.continuous_wilsonLoop _)))))).measurable

theorem abs_re_face_le {ω : ℂ} (hω : ‖ω‖ = 1) (k : ℤ) (p : Site l × Directions) (U : Configuration g l) :
    |(ω ^ k * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_zpow, hω, one_zpow, one_mul]
  exact YangMills.norm_wilsonLoop_le_one U _

/-- The weight of a face is at least `e^{-2β}`. -/
theorem exp_le_faceWeight {β : ℝ} (hβ : 0 ≤ β) {ω : ℂ} (hω : ‖ω‖ = 1) (k : ℤ) (p : Site l × Directions)
    (U : Configuration g l) : Real.exp (-(2 * β)) ≤ faceWeight β ω k p U := by
  have h := (abs_le.1 (abs_re_face_le hω k p U)).1
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The weight of a face is at most `1`. -/
theorem faceWeight_le_one {β : ℝ} (hβ : 0 ≤ β) {ω : ℂ} (hω : ‖ω‖ = 1) (k : ℤ) (p : Site l × Directions)
    (U : Configuration g l) : faceWeight β ω k p U ≤ 1 := by
  have h := (abs_le.1 (abs_re_face_le hω k p U)).2
  exact Real.exp_le_one_iff.2 (by nlinarith)

/-- The twisted partition function as the integral of the product of the face weights. -/
theorem twistedPartition_eq_prod (β : ℝ) (haar : Measure g.image) (ω : ℂ) (n : Site l × Directions → ℤ) :
    twistedPartition β haar ω n =
      ∫ U, ∏ p, faceWeight β ω (n p) p U ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  unfold twistedPartition twistedEnergy faceWeight
  simp only [Finset.mul_sum, Real.exp_sum]

/-- With no twist it is the partition function. -/
theorem wilsonZ_eq_twistedPartition (β : ℝ) (haar : Measure g.image) (ω : ℂ) :
    wilsonZ l β haar = twistedPartition (l := l) β haar ω 0 := by
  unfold wilsonZ twistedPartition
  simp only [twistedEnergy_zero]

/-- A link field multiplies the loop of a face by `ω` to its coboundary. -/
theorem faceWeight_linkTwist (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (m : ℤ) (k : Site l × Axis → ℤ)
    (p : Site l × Directions) (U : Configuration g l) :
    faceWeight β ω m p (linkTwist z k U) = faceWeight β ω (m + plaqCoboundary k p) p U := by
  unfold faceWeight
  rw [YangMills.wilsonLoop_linkTwist hz, zpow_add₀ hz.ne_zero, mul_assoc]
  rfl

/-- The weight of a face depends on its twist only modulo `q`. -/
theorem faceWeight_congr (β : ℝ) {ω : ℂ} (hω : ω ≠ 0) {q : ℕ} (hωq : ω ^ q = 1) {a b : ℤ} (h : (q : ℤ) ∣ a - b)
    (p : Site l × Directions) (U : Configuration g l) : faceWeight β ω a p U = faceWeight β ω b p U := by
  unfold faceWeight
  rw [YangMills.VortexMerge.zpow_congr_of_dvd hω hωq h]

/-! ## The bound -/

/-- **The deficit of a twist is carried by the sets of faces on which no link field undoes it modulo `q`**, for every
gauge group, every scalar element with `ω ^ q = 1` and every twist. -/
theorem twisted_deficit_le {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} (hωq : ω ^ q = 1)
    (n : Site l × Directions → ℤ) (𝒲 : Finset (Finset (Site l × Directions)))
    (h𝒲 : ∀ S : Finset (Site l × Directions),
      (¬∃ k : Site l × Axis → ℤ, ∀ p ∈ S, (q : ℤ) ∣ n p + plaqCoboundary k p) → ∃ A ∈ 𝒲, A ⊆ S) :
    wilsonZ l β haar - twistedPartition β haar ω n
      ≤ wilsonZ l β haar * ∑ A ∈ 𝒲, (1 - Real.exp (-(2 * β))) ^ A.card := by
  have hω := hz.norm_eq_one
  rw [wilsonZ_eq_twistedPartition β haar ω, twistedPartition_eq_prod, twistedPartition_eq_prod]
  refine deletion_deficit_le _ (Real.exp_pos _).le (fun p => measurable_faceWeight β ω _ p)
    (fun p => measurable_faceWeight β ω _ p) (fun p U => exp_le_faceWeight hβ hω _ p U)
    (fun p U => exp_le_faceWeight hβ hω _ p U) (fun p U => faceWeight_le_one hβ hω _ p U)
    (fun p U => faceWeight_le_one hβ hω _ p U) 𝒲 fun S hS => ?_
  obtain ⟨k, hk⟩ := not_not.1 fun hno => hS (h𝒲 S hno)
  have hT := YangMills.measurePreserving_linkTwist (l := l) haar z k
  have hF : Measurable fun U : Configuration g l =>
      ∏ p ∈ S, (faceWeight β ω (n p) p U - Real.exp (-(2 * β))) :=
    Finset.measurable_fun_prod _ fun p _ => (measurable_faceWeight β ω _ p).sub_const _
  have hmap := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar) hT.measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun U => Finset.prod_congr rfl fun p hp => ?_)
  show faceWeight β ω (n p) p (linkTwist z k U) - _ = faceWeight β ω 0 p U - _
  rw [faceWeight_linkTwist β hz, faceWeight_congr β hz.ne_zero hωq (b := 0) (by rw [sub_zero]; exact hk p hp)]

/-- **The bound for the Haar measure of the gauge group.** -/
theorem twisted_deficit_coreHaar_le {β : ℝ} (hβ : 0 ≤ β) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ}
    (hωq : ω ^ q = 1) (n : Site l × Directions → ℤ) (𝒲 : Finset (Finset (Site l × Directions)))
    (h𝒲 : ∀ S : Finset (Site l × Directions),
      (¬∃ k : Site l × Axis → ℤ, ∀ p ∈ S, (q : ℤ) ∣ n p + plaqCoboundary k p) → ∃ A ∈ 𝒲, A ⊆ S) :
    wilsonZ l β (coreHaar g) - twistedPartition β (coreHaar g) ω n
      ≤ wilsonZ l β (coreHaar g) * ∑ A ∈ 𝒲, (1 - Real.exp (-(2 * β))) ^ A.card :=
  twisted_deficit_le hβ (coreHaar g) hz hωq n 𝒲 h𝒲

/-! ## The twist modulo `q`, and positivity -/

/-- **The twisted partition function depends on the twist only modulo `q`**, when `ω ^ q = 1`. -/
theorem twistedPartition_congr (β : ℝ) (haar : Measure g.image) {ω : ℂ} (hω : ω ≠ 0) {q : ℕ} (hωq : ω ^ q = 1)
    {n n' : Site l × Directions → ℤ} (h : ∀ p, (q : ℤ) ∣ n p - n' p) :
    twistedPartition β haar ω n = twistedPartition β haar ω n' := by
  rw [twistedPartition_eq_prod, twistedPartition_eq_prod]
  exact integral_congr_ae (ae_of_all _ fun U => Finset.prod_congr rfl fun p _ => faceWeight_congr β hω hωq (h p) p U)

/-- The twisted partition function is positive, at every `β` and for every twist. -/
theorem twistedPartition_pos (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] {ω : ℂ} (hω : ‖ω‖ = 1)
    (n : Site l × Directions → ℤ) : 0 < twistedPartition β haar ω n := by
  refine lt_of_lt_of_le (mul_pos (Real.exp_pos _) ?_) (YangMills.twistedPartition_ratio_bounds β haar hω n).1
  rw [← wilsonZ_eq_twistedPartition]
  exact integral_exp_pos (YangMills.integrable_wilsonWeight (l := l) β haar)

end RH.ToricCode
