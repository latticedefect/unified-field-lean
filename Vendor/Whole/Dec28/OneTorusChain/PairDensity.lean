import Vendor.Whole.Dec27.OwnTorus.OwnTorus
import Vendor.Whole.Dec27.OwnTorus.Converse
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Two opposite slices of one Wilson torus: independence is exactly a small `dep`

Tom, 2026-12-28: "restate ChainOpen for SU(3) on the single input".

`RH.OwnTorus.dep_le` reads `Mixed (pairLaw N L β m) ε`, the slices at the times `0` and `L/2` within `ε` of independent on every
measurable test function, as `dep ≤ ε`, the `L¹` distance of their joint density from the product. Here is the way back, so that the
two are one statement.

* **`pairLaw_density`**: the law of the two slices has the density `jointD` against the product of the Haar measures (`pairLaw_mean`
  has it for continuous functions; two finite measures on a compact metrisable space with the same continuous means are equal).
* **`mixed_of_dep`**, **`mixed_iff_dep`**.
* **`mixed_of_purity`**: `SU(N)`, every `β ≥ 0`, every even `L = 2m`: the slices are within `2 √(2 (1 − Z(2L, L³)/Z(L⁴)²))` of independent
  (`RH.OwnTorus.dep_le_purity`, on the boxes).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneTorusChain

open MeasureTheory Filter StatementsV3 RH.TransferOperator RH.OneBox RH.OwnTorus

variable {N L : ℕ} [NeZero L] (β : ℝ)

theorem jointD_nonneg {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {K : C(X × X, ℝ)} [μ.IsOpenPosMeasure] [Nonempty X] (hK0 : ∀ x y, 0 < K (x, y)) (m : ℕ) (x z : X) :
    0 ≤ jointD μ K m x z :=
  div_nonneg (sq_nonneg _) (trZ_pos' μ hK0 _).le

/-- **The law of the two slices has the density `jointD`.** -/
theorem pairLaw_density {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) :
    pairLaw N L β m = ((sliceHaar N L).prod (sliceHaar N L)).withDensity
      fun p => ENNReal.ofReal (jointD (sliceHaar N L) (transferKernel N L β) m p.1 p.2) := by
  set μ := sliceHaar N L
  set K := transferKernel N L β
  have cj := cont_jointD μ K m
  have hfin : IsFiniteMeasure ((μ.prod μ).withDensity fun p => ENNReal.ofReal (jointD μ K m p.1 p.2)) :=
    isFiniteMeasure_withDensity_ofReal (cint (μ.prod μ) cj).2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  have hc : Continuous fun p : SliceConfig N L × SliceConfig N L => F p * jointD μ K m p.1 p.2 := F.continuous.mul cj
  refine ((pairLaw_mean β hL hm F.continuous).trans (integral_prod _ (cint (μ.prod μ) hc)).symm).trans (Eq.symm ?_)
  refine (integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp cj.measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F).trans ?_
  refine Eq.symm (integral_congr_ae (Eventually.of_forall fun p => ?_))
  show F p * jointD μ K m p.1 p.2 = (ENNReal.ofReal (jointD μ K m p.1 p.2)).toReal • F p
  rw [ENNReal.toReal_ofReal (jointD_nonneg μ (transferKernel_pos β) m _ _), smul_eq_mul, mul_comm]

/-- **From the density back to the test functions.** -/
theorem mixed_of_dep {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) {ε : ℝ}
    (h : dep (sliceHaar N L) (transferKernel N L β) m ≤ ε) : Mixed (pairLaw N L β m) ε := by
  intro f hf h1
  have hden := pairLaw_density (N := N) β hL hm
  set μ := sliceHaar N L
  set K := transferKernel N L β
  have hK0 : ∀ x y, 0 < K (x, y) := transferKernel_pos β
  have hK : ∀ x y, K (x, y) = K (y, x) := transferKernel_symm β
  have cj := cont_jointD μ K m
  have cρ := cont_margD μ K m
  have cρρ : Continuous fun p : SliceConfig N L × SliceConfig N L => margD μ K m p.1 * margD μ K m p.2 :=
    (cρ.comp continuous_fst).mul (cρ.comp continuous_snd)
  -- a bounded test function against a continuous density
  have hi : ∀ {g d : SliceConfig N L × SliceConfig N L → ℝ}, Measurable g → (∀ p, |g p| ≤ 1) → Continuous d →
      Integrable (fun p => g p * d p) (μ.prod μ) := fun {g d} hg hb hd =>
    (cint (μ.prod μ) hd).bdd_mul (c := 1) hg.aestronglyMeasurable (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb p)
  -- the mean of a test function
  have e0 : ∀ g : SliceConfig N L × SliceConfig N L → ℝ, Measurable g →
      ∫ p, g p ∂(pairLaw N L β m) = ∫ p, g p * jointD μ K m p.1 p.2 ∂(μ.prod μ) := fun g hg => by
    rw [hden]
    refine (integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp cj.measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show (ENNReal.ofReal (jointD μ K m p.1 p.2)).toReal • g p = g p * jointD μ K m p.1 p.2
    rw [ENNReal.toReal_ofReal (jointD_nonneg μ hK0 m _ _), smul_eq_mul, mul_comm]
  -- the means of functions of one slice
  have e1 : ∀ g : SliceConfig N L → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      ∫ x, g x ∂((pairLaw N L β m).map Prod.fst) = ∫ x, g x * margD μ K m x ∂μ := fun g hg hb => by
    rw [integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, e0 (fun p => g p.1) (hg.comp measurable_fst),
      integral_prod _ (hi (g := fun p => g p.1) (hg.comp measurable_fst) (fun p => hb p.1) cj)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ∫ z, g x * jointD μ K m x z ∂μ = _
    rw [integral_const_mul, jointD_int μ hK m hm]
  have e2 : ∀ g : SliceConfig N L → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      ∫ z, g z ∂((pairLaw N L β m).map Prod.snd) = ∫ z, g z * margD μ K m z ∂μ := fun g hg hb => by
    rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable, e0 (fun p => g p.2) (hg.comp measurable_snd),
      integral_prod_symm _ (hi (g := fun p => g p.2) (hg.comp measurable_snd) (fun p => hb p.2) cj)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show ∫ x, g z * jointD μ K m x z ∂μ = _
    rw [integral_const_mul]
    simp only [jointD_symm μ hK m _ z]
    rw [jointD_int μ hK m hm]
  have hsnd : IsProbabilityMeasure ((pairLaw N L β m).map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  -- the product of the marginals
  have e3 : ∫ x, ∫ z, f (x, z) ∂((pairLaw N L β m).map Prod.snd) ∂((pairLaw N L β m).map Prod.fst) =
      ∫ p, f p * (margD μ K m p.1 * margD μ K m p.2) ∂(μ.prod μ) := by
    have hm1 : Measurable fun x => ∫ z, f (x, z) ∂((pairLaw N L β m).map Prod.snd) := (hf.stronglyMeasurable.integral_prod_right').measurable
    rw [e1 _ hm1 fun x => abs_integral_le_one _ fun z => h1 (x, z), integral_prod _ (hi hf h1 cρρ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (∫ z, f (x, z) ∂((pairLaw N L β m).map Prod.snd)) * margD μ K m x = ∫ z, f (x, z) * (margD μ K m x * margD μ K m z) ∂μ
    rw [e2 (fun z => f (x, z)) (hf.comp measurable_prodMk_left) fun z => h1 (x, z), ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun z => by show f (x, z) * _ * _ = _; ring)
  rw [e0 f hf, e3, ← integral_sub (hi hf h1 cj) (hi hf h1 cρρ)]
  have hd : dep μ K m = ∫ p : SliceConfig N L × SliceConfig N L, |jointD μ K m p.1 p.2 - margD μ K m p.1 * margD μ K m p.2| ∂(μ.prod μ) :=
    (integral_prod _ (cint (μ.prod μ) (cont_gap μ K m))).symm
  have hle : ‖∫ p, (f p * jointD μ K m p.1 p.2 - f p * (margD μ K m p.1 * margD μ K m p.2)) ∂(μ.prod μ)‖ ≤
      ∫ p : SliceConfig N L × SliceConfig N L, |jointD μ K m p.1 p.2 - margD μ K m p.1 * margD μ K m p.2| ∂(μ.prod μ) := by
    refine norm_integral_le_of_norm_le (cint (μ.prod μ) (cont_gap μ K m)) (Eventually.of_forall fun p => ?_)
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h1 p)
  rw [← Real.norm_eq_abs]
  exact hle.trans (hd.symm.le.trans h)

/-- **Independence of the two slices up to `ε` is `dep ≤ ε`.** -/
theorem mixed_iff_dep {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) {ε : ℝ} :
    Mixed (pairLaw N L β m) ε ↔ dep (sliceHaar N L) (transferKernel N L β) m ≤ ε :=
  ⟨dep_le β hL hm, mixed_of_dep β hL hm⟩

/-- The powers of a positive symmetric operator are positive. -/
theorem pow_form_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hp : ∀ f, 0 ≤ inner ℝ f (T f)) (n : ℕ) : ∀ f, 0 ≤ inner ℝ f ((T ^ n) f) := by
  induction n using Nat.twoStepInduction with
  | zero => intro f; simp
  | one => intro f; simpa using hp f
  | more n ih _ =>
    intro f
    have e : (T ^ (n + 2)) f = T ((T ^ n) (T f)) := by rw [show n + 2 = n + 1 + 1 by ring, pow_succ, pow_succ']; rfl
    rw [e]
    have h1 : inner ℝ f (T ((T ^ n) (T f))) = inner ℝ (T f) ((T ^ n) (T f)) := (hs f ((T ^ n) (T f))).symm
    rw [h1]; exact ih (T f)

/-- **The purity of the torus at its own period makes its opposite slices nearly independent.** -/
theorem mixed_of_purity {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) :
    Mixed (pairLaw N L β m) (2 * Real.sqrt (2 * (1 - boxZ N β (2 * L) L L L / boxZ N β L L L L ^ 2))) := by
  have : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  refine mixed_of_dep β hL hm ?_
  have h := dep_le_purity (sliceHaar N L) (transferKernel_pos β) (transferKernel_symm β) m hm fun f => by
    rw [kerOp_iter]
    exact pow_form_nonneg (kerOp_symm _ (transferKernel_symm β)) (fun f => transfer_nonneg N L hβ f) _ f
  rwa [← hL, trZ_eq_cyclic, trZ_eq_cyclic, boxZ_cube, boxZ_cube] at h

end RH.OneTorusChain

end

#print axioms RH.OneTorusChain.pairLaw_density
#print axioms RH.OneTorusChain.mixed_iff_dep
#print axioms RH.OneTorusChain.mixed_of_purity
