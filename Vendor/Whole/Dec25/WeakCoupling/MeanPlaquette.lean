import Vendor.Whole.Dec25.WeakCoupling.StarMoments
import Vendor.Whole.Dec25.WeakCoupling.RowDoubling
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.AxisPerm
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTProducts

/-!
# The mean plaquette of the four-dimensional SU(2) lattice, on every size of lattice

Wilson's weight with every plaquette, on `(ℤ/L)⁴`.

* **`meanPlaquette_ge`**: for `β > 0` and every `L`, the mean of `½tr` over any plaquette is at least `1 - 8/√β`. `half_le_meanPlaquette`: at least `1/2` for
  `β ≥ 256`.

The proof compares Wilson's state with independent links, each with the weight `e^{α ½tr}`, `α = 6√β` (Jensen twice), and uses
`1 - ½tr P ≤ 4 ∑ (1 - ½tr u)` over the four links `u` of a plaquette (`dist_plaquette_le`). The constant is not sharp.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.Compactified (halfReTr)

/-! ### A plaquette is close to one when its links are -/

lemma dist_mul_le (A B : SUN 2) : 1 - c0 (A * B) ≤ 2 * (1 - c0 A) + 2 * (1 - c0 B) := by
  have hA := sum_sq A
  have hB := sum_sq B
  rw [c0_mul]
  nlinarith [sq_nonneg (c0 A + c0 B - 2), sq_nonneg (c1 B - c1 A), sq_nonneg (c2 B - c2 A), sq_nonneg (c3 B - c3 A)]

lemma c0_le_one (A : SUN 2) : c0 A ≤ 1 := by
  nlinarith [sum_sq A, sq_nonneg (c0 A - 1), sq_nonneg (c1 A), sq_nonneg (c2 A), sq_nonneg (c3 A)]

lemma abs_c0_le (A : SUN 2) : |c0 A| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; nlinarith [sum_sq A, sq_nonneg (c1 A), sq_nonneg (c2 A), sq_nonneg (c3 A)]

lemma abs_c1_le (A : SUN 2) : |c1 A| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; nlinarith [sum_sq A, sq_nonneg (c0 A), sq_nonneg (c2 A), sq_nonneg (c3 A)]

/-- `1 - ½tr P ≤ 4 ∑ (1 - ½tr u)` over the four links of a plaquette. -/
lemma dist_plaquette_le (A B C D : SUN 2) :
    1 - c0 (A * B * C⁻¹ * D⁻¹) ≤ 4 * ((1 - c0 A) + (1 - c0 B) + (1 - c0 C) + (1 - c0 D)) := by
  have h1 := dist_mul_le (A * B) (C⁻¹ * D⁻¹)
  have h2 := dist_mul_le A B
  have h3 := dist_mul_le C⁻¹ D⁻¹
  rw [c0_inv, c0_inv] at h3
  rw [mul_assoc (A * B)]
  linarith

section Lattice

variable {L : ℕ} [NeZero L]

/-- The sum of `½tr` over all plaquettes. -/
def plaqSum (U : LatticeConfig 2 L) : ℝ := ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), c0 (plaquetteHolonomy U x μ ν)

/-- The sum of `½tr` over all links. -/
def linkSum (U : LatticeConfig 2 L) : ℝ := ∑ x : LatticeSite L, ∑ μ : Fin 4, c0 (U x μ)

/-- The number of sites. -/
def sites (L : ℕ) [NeZero L] : ℝ := (Fintype.card (LatticeSite L) : ℝ)

lemma sites_pos : 0 < sites L := by unfold sites; exact_mod_cast Fintype.card_pos

lemma pairs_const (c : ℝ) : ∑ μ : Fin 4, ∑ _ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), c = 6 * c := by
  have h := YMCentre.Twist.ElectricRP.sum_lt_two_mul (fun _ _ => c) fun _ _ => rfl
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h ⊢
  push_cast at h ⊢
  linarith

lemma action_eq (β : ℝ) (U : LatticeConfig 2 L) : wilsonAction 2 L β U = β * (6 * sites L - plaqSum U) := by
  have e : ∀ x : LatticeSite L, localWilsonDensity 2 L U x =
      6 * 1 - ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), c0 (plaquetteHolonomy U x μ ν) := fun x => by
    rw [← pairs_const, localWilsonDensity, ← sum_sub_distrib]
    refine sum_congr rfl fun μ _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ν _ => ?_
    rw [← halfReTr_eq, halfReTr]; norm_num
  unfold wilsonAction plaqSum
  simp only [e, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sites]
  ring

lemma continuous_link (x : LatticeSite L) (μ : Fin 4) : Continuous fun U : LatticeConfig 2 L => U x μ := (continuous_apply μ).comp (continuous_apply x)

lemma continuous_plaqSum : Continuous (plaqSum (L := L)) := by
  unfold plaqSum
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
    continuous_c0.comp (plaquetteHolonomy_continuous x μ ν)

lemma continuous_linkSum : Continuous (linkSum (L := L)) := by
  unfold linkSum
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_c0.comp (continuous_link x μ)

lemma sum_shift (f : LatticeSite L → ℝ) (μ : Fin 4) : ∑ x, f (latticeShift x μ) = ∑ x, f x := by
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single μ (1 : ZMod L) : LatticeSite L)) f
  exact h

/-- All plaquettes together are close to one when all links are. -/
lemma plaqSum_ge (U : LatticeConfig 2 L) : 6 * sites L - plaqSum U ≤ 24 * (4 * sites L - linkSum U) := by
  set g : LatticeSite L → Fin 4 → ℝ := fun x μ => 1 - c0 (U x μ) with hg
  have h1 : 6 * sites L - plaqSum U ≤ ∑ x, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν),
      4 * (g x μ + g (latticeShift x μ) ν + g (latticeShift x ν) μ + g x ν) := by
    have e : 6 * sites L - plaqSum U = ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), (1 - c0 (plaquetteHolonomy U x μ ν)) := by
      have ex : ∀ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), (1 - c0 (plaquetteHolonomy U x μ ν)) =
          6 * 1 - ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), c0 (plaquetteHolonomy U x μ ν) := fun x => by
        rw [← pairs_const, ← sum_sub_distrib]
        exact sum_congr rfl fun μ _ => by rw [← sum_sub_distrib]
      calc _ = ∑ x : LatticeSite L, (6 * 1 - ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), c0 (plaquetteHolonomy U x μ ν)) := by
            rw [sum_sub_distrib, plaqSum, sum_const, card_univ, nsmul_eq_mul, sites]; ring
        _ = _ := sum_congr rfl fun x _ => (ex x).symm
    rw [e]
    exact sum_le_sum fun x _ => sum_le_sum fun μ _ => sum_le_sum fun ν _ => dist_plaquette_le _ _ _ _
  have hS : ∀ μ, ∑ x, g x μ = ∑ x, g x μ := fun _ => rfl
  set G : Fin 4 → ℝ := fun μ => ∑ x, g x μ with hG
  have h2 : ∑ x, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), 4 * (g x μ + g (latticeShift x μ) ν + g (latticeShift x ν) μ + g x ν) =
      ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), 8 * (G μ + G ν) := by
    rw [sum_comm]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_shift (fun x => g x ν) μ, sum_shift (fun x => g x μ) ν]
    simp only [hG]; ring
  have h3 : ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), 8 * (G μ + G ν) = 24 * ∑ μ, G μ := by
    have h := YMCentre.Twist.ElectricRP.sum_lt_two_mul (fun μ ν => 8 * (G μ + G ν)) fun a b => by ring
    simp only [Fin.sum_univ_four] at h ⊢
    linarith
  have h4 : ∑ μ, G μ = 4 * sites L - linkSum U := by
    simp only [hG, hg, linkSum]
    rw [sum_comm]
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sites]
    push_cast; ring
  rw [h2, h3, h4] at h1
  exact h1

/-! ### Independent links -/

lemma cfg_integrable {F : LatticeConfig 2 L → ℝ} (hF : Continuous F) (μ : Measure (LatticeConfig 2 L)) [IsProbabilityMeasure μ] : Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Independent links, each with the weight `e^{α ½tr}`. -/
def freeLaw (L : ℕ) [NeZero L] (α : ℝ) : Measure (LatticeConfig 2 L) := (latticeHaar 2 L).tilted fun U => α * linkSum U

lemma freeLaw_eq (α : ℝ) : freeLaw L α = Measure.pi fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => plaqLaw α := by
  have h1 := pi_tilted_fintype (ι := Fin 4) (sunHaar 2) (f := fun U => α * halfReTr U) (integrable_sunHaar (continuous_plaqWeight α))
  have hc : Continuous fun v : Fin 4 → SUN 2 => Real.exp (∑ μ, α * halfReTr (v μ)) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun μ _ => continuous_const.mul (continuous_halfReTr.comp (continuous_apply μ)))
  have h2 := pi_tilted_fintype (ι := LatticeSite L) (Measure.pi fun _ : Fin 4 => sunHaar 2) (f := fun v => ∑ μ, α * halfReTr (v μ))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [h1] at h2
  rw [freeLaw, latticeHaar]
  have e : (fun U : LatticeConfig 2 L => α * linkSum U) = fun U => ∑ x, ∑ μ, α * halfReTr (U x μ) := by
    ext U; simp only [linkSum, mul_sum, halfReTr_eq]
  rw [e]; exact h2

lemma freeLaw_prob (α : ℝ) : IsProbabilityMeasure (freeLaw L α) := by
  have := plaq_prob α
  rw [freeLaw_eq]; infer_instance

lemma freeLaw_linkSum (α : ℝ) : ∫ U, linkSum U ∂(freeLaw L α) = 4 * sites L * meanPlaq α := by
  have := plaq_prob α
  have := freeLaw_prob (L := L) α
  have h : ∀ (x : LatticeSite L) (μ : Fin 4), ∫ U, c0 (U x μ) ∂(freeLaw L α) = meanPlaq α := fun x μ => by
    have hx := measurePreserving_eval (fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => plaqLaw α) x
    have hμ := measurePreserving_eval (fun _ : Fin 4 => plaqLaw α) μ
    have hc := hμ.comp hx
    have h0 : ∫ V, c0 V ∂(plaqLaw α) = meanPlaq α := plaq_mean α C0
    have hi := integral_map (μ := Measure.pi fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => plaqLaw α) (f := c0) hc.measurable.aemeasurable continuous_c0.aestronglyMeasurable
    rw [hc.map_eq] at hi
    rw [freeLaw_eq, ← h0, hi]; rfl
  unfold linkSum
  have i1 : ∀ (x : LatticeSite L) (μ : Fin 4), Integrable (fun U : LatticeConfig 2 L => c0 (U x μ)) (freeLaw L α) := fun x μ =>
    cfg_integrable (continuous_c0.comp (continuous_link x μ)) _
  have i2 : ∀ x : LatticeSite L, Integrable (fun U : LatticeConfig 2 L => ∑ μ, c0 (U x μ)) (freeLaw L α) := fun x => integrable_finsetSum _ fun μ _ => i1 x μ
  have h2 : ∀ x : LatticeSite L, ∫ U, ∑ μ, c0 (U x μ) ∂(freeLaw L α) = 4 * meanPlaq α := fun x => by
    rw [integral_finsetSum _ fun μ _ => i1 x μ]; simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [integral_finsetSum _ fun x _ => i2 x]
  simp only [h2, sum_const, card_univ, nsmul_eq_mul, sites]
  ring

omit [NeZero L] in
/-- Jensen's inequality for the exponential. -/
lemma exp_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf' : Integrable (fun ω => Real.exp (f ω)) μ) : Real.exp (∫ ω, f ω ∂μ) ≤ ∫ ω, Real.exp (f ω) ∂μ := by
  set c := ∫ ω, f ω ∂μ with hc
  have h : ∫ ω, Real.exp c * (1 + (f ω - c)) ∂μ ≤ ∫ ω, Real.exp (f ω) ∂μ := by
    refine integral_mono (((integrable_const _).add (hf.sub (integrable_const _))).const_mul _) hf' fun ω => ?_
    have h1 := Real.add_one_le_exp (f ω - c)
    calc Real.exp c * (1 + (f ω - c)) ≤ Real.exp c * Real.exp (f ω - c) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos c).le
      _ = Real.exp (f ω) := by rw [← Real.exp_add]; ring_nf
  have e : ∫ ω, Real.exp c * (1 + (f ω - c)) ∂μ = Real.exp c := by
    have i : Integrable (fun ω => f ω - c) μ := hf.sub (integrable_const _)
    rw [integral_const_mul, integral_add (integrable_const _) i, integral_sub hf (integrable_const _), ← hc]
    simp
  rwa [e] at h

/-! ### Wilson's state -/

/-- Wilson's state on the lattice, every plaquette in the weight. -/
def wilsonLaw (L : ℕ) [NeZero L] (β : ℝ) : Measure (LatticeConfig 2 L) := (latticeHaar 2 L).tilted fun U => -wilsonAction 2 L β U

lemma wilsonLaw_prob (β : ℝ) : IsProbabilityMeasure (wilsonLaw L β) :=
  isProbabilityMeasure_tilted (cfg_integrable (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg) _)

lemma wilsonLaw_mean (β : ℝ) (F : LatticeConfig 2 L → ℝ) : ∫ U, F U ∂(wilsonLaw L β) = wilsonExpectation 2 L β F := by
  rw [wilsonLaw, integral_tilted, wilsonExpectation, wilsonPartitionFunction, ← integral_div]
  congr 1; ext U; rw [smul_eq_mul]; ring

/-- Jensen, twice: Wilson's state against independent links. -/
theorem plaqSum_mean_ge {β α : ℝ} (hβ : 0 < β) (hα : 0 < α) :
    6 * sites L - 144 * sites L / α - 4 * α * sites L / β ≤ ∫ U, plaqSum U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  have := freeLaw_prob (L := L) α
  set M := 6 * sites L with hM
  have hs := sites_pos (L := L)
  set ZW := ∫ U, Real.exp (-wilsonAction 2 L β U) ∂(latticeHaar 2 L) with hZW
  have hZWp : 0 < ZW := integral_exp_pos (cfg_integrable (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg) _)
  set ZA := ∫ U, Real.exp (α * linkSum U) ∂(latticeHaar 2 L) with hZA
  have cA : Continuous fun U : LatticeConfig 2 L => α * linkSum U := continuous_const.mul continuous_linkSum
  have hZAp : 0 < ZA := integral_exp_pos (cfg_integrable (Real.continuous_exp.comp cA) _)
  -- the first: `1/ZW ≥ exp(mean action)`
  have j1 : Real.exp (∫ U, wilsonAction 2 L β U ∂(wilsonLaw L β)) ≤ 1 / ZW := by
    have h := exp_mean_le (μ := wilsonLaw L β) (cfg_integrable (wilsonAction_continuous 2 L β) _)
      (cfg_integrable (Real.continuous_exp.comp (wilsonAction_continuous 2 L β)) _)
    refine h.trans (le_of_eq ?_)
    rw [wilsonLaw, integral_tilted]
    calc _ = ∫ _U, 1 / ZW ∂(latticeHaar 2 L) := by
          congr 1; ext U; rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]; simp [hZW]
      _ = _ := by simp
  -- the second: `ZW/ZA ≥ exp(-(mean action) - α (mean link sum))` among independent links
  have j2 : Real.exp (∫ U, (-wilsonAction 2 L β U - α * linkSum U) ∂(freeLaw L α)) ≤ ZW / ZA := by
    have cB : Continuous fun U : LatticeConfig 2 L => -wilsonAction 2 L β U - α * linkSum U := (wilsonAction_continuous 2 L β).neg.sub cA
    have h := exp_mean_le (μ := freeLaw L α) (cfg_integrable cB _) (cfg_integrable (Real.continuous_exp.comp cB) _)
    refine h.trans (le_of_eq ?_)
    rw [freeLaw, integral_tilted, ← hZA, hZW, ← integral_div]
    congr 1; ext U; rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  -- `ZA ≥ 1`
  have j3 : 1 ≤ ZA := by
    have h := exp_mean_le (μ := latticeHaar 2 L) (cfg_integrable cA _) (cfg_integrable (Real.continuous_exp.comp cA) _)
    have e : ∫ U, α * linkSum U ∂(latticeHaar 2 L) = 0 := by
      have h0 := freeLaw_linkSum (L := L) 0
      have hf : freeLaw L 0 = latticeHaar 2 L := by unfold freeLaw; simp
      have hm : meanPlaq 0 = 0 := by rw [meanPlaq, ← beta_N]; simp
      rw [hf, hm, mul_zero] at h0
      rw [integral_const_mul, h0, mul_zero]
    rwa [e, Real.exp_zero] at h
  have k1 : ∫ U, wilsonAction 2 L β U ∂(wilsonLaw L β) = β * (M - ∫ U, plaqSum U ∂(wilsonLaw L β)) := by
    simp only [action_eq]
    rw [integral_const_mul, integral_sub (integrable_const _) (cfg_integrable continuous_plaqSum _)]; simp [hM]
  have k2 : -(β * (24 * (4 * sites L * (1 - meanPlaq α)))) - α * (4 * sites L * meanPlaq α) ≤
      ∫ U, (-wilsonAction 2 L β U - α * linkSum U) ∂(freeLaw L α) := by
    have e : ∫ U, (-(β * (24 * (4 * sites L - linkSum U))) - α * linkSum U) ∂(freeLaw L α) =
        -(β * (24 * (4 * sites L * (1 - meanPlaq α)))) - α * (4 * sites L * meanPlaq α) := by
      have i := cfg_integrable (continuous_linkSum (L := L)) (freeLaw L α)
      calc _ = ∫ U, (-(β * 24 * (4 * sites L)) + (β * 24 - α) * linkSum U) ∂(freeLaw L α) := by congr 1; ext U; ring
        _ = _ := by rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul, freeLaw_linkSum]; simp; ring
    rw [← e]
    refine integral_mono (cfg_integrable (by have := continuous_linkSum (L := L); fun_prop) _)
      (cfg_integrable ((wilsonAction_continuous 2 L β).neg.sub cA) _) fun U => ?_
    have h := mul_le_mul_of_nonneg_left (plaqSum_ge U) hβ.le
    simp only [action_eq]
    linarith
  -- together
  have hlog : (∫ U, wilsonAction 2 L β U ∂(wilsonLaw L β)) + ∫ U, (-wilsonAction 2 L β U - α * linkSum U) ∂(freeLaw L α) ≤ 0 := by
    have h : Real.exp ((∫ U, wilsonAction 2 L β U ∂(wilsonLaw L β)) + ∫ U, (-wilsonAction 2 L β U - α * linkSum U) ∂(freeLaw L α)) ≤ Real.exp 0 := by
      rw [Real.exp_add, Real.exp_zero]
      calc _ ≤ 1 / ZW * (ZW / ZA) := mul_le_mul j1 j2 (Real.exp_pos _).le (by positivity)
        _ = 1 / ZA := by field_simp
        _ ≤ 1 := by rw [div_le_one hZAp]; exact j3
    exact Real.exp_le_exp.mp h
  rw [k1] at hlog
  have hg : 1 - meanPlaq α ≤ 3 / (2 * α) := by linarith [meanPlaq_ge hα]
  have h5 : β * (24 * (4 * sites L * (1 - meanPlaq α))) ≤ β * (144 * sites L / α) := by
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    calc 24 * (4 * sites L * (1 - meanPlaq α)) ≤ 24 * (4 * sites L * (3 / (2 * α))) := by gcongr
      _ = _ := by field_simp; ring
  have h6 : α * (4 * sites L * meanPlaq α) ≤ β * (4 * α * sites L / β) := by
    have : β * (4 * α * sites L / β) = α * (4 * sites L * 1) := by field_simp
    rw [this]; gcongr; exact meanPlaq_le_one α
  have h7 : β * (M - ∫ U, plaqSum U ∂(wilsonLaw L β)) ≤ β * (144 * sites L / α + 4 * α * sites L / β) := by rw [mul_add]; linarith
  have h8 := le_of_mul_le_mul_left h7 hβ
  linarith

/-! ### Every plaquette has the same mean -/

/-- The mean of `½tr` over one plaquette of the full lattice. -/
def meanFull (L : ℕ) [NeZero L] (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) : ℝ := ∫ U, c0 (plaquetteHolonomy U x μ ν) ∂(wilsonLaw L β)

lemma meanFull_shift (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) : meanFull L β x μ ν = meanFull L β 0 μ ν := by
  have h := R35.Block.Reflected.wilsonExpectation_configShift 2 L β x (fun U => c0 (plaquetteHolonomy U 0 μ ν))
  rw [meanFull, meanFull, wilsonLaw_mean, wilsonLaw_mean, ← h]
  congr 1; ext U; congr 1
  simp only [plaquetteHolonomy, configShift, latticeShift, zero_add, add_comm x]

lemma c0_swap (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) : c0 (plaquetteHolonomy U x ν μ) = c0 (plaquetteHolonomy U x μ ν) := by
  rw [YMCentre.Twist.ElectricRP.plaquetteHolonomy_swap, c0_inv]

lemma plaqSum_axis (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig 2 L) : plaqSum (YMCentre.Twist.ElectricRP.axisConfig σ U) = plaqSum U := by
  unfold plaqSum
  simp only [YMCentre.Twist.ElectricRP.plaquetteHolonomy_axisConfig]
  rw [Equiv.sum_comp (YMCentre.Twist.ElectricRP.axisSite σ) fun x => ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), c0 (plaquetteHolonomy U x (σ μ) (σ ν))]
  exact sum_congr rfl fun x _ => YMCentre.Twist.ElectricRP.sum_lt_perm σ (fun a b => c0 (plaquetteHolonomy U x a b)) fun a b => c0_swap U x b a

lemma meanFull_axis (β : ℝ) (σ : Equiv.Perm (Fin 4)) (μ ν : Fin 4) : meanFull L β 0 (σ μ) (σ ν) = meanFull L β 0 μ ν := by
  have hc : Continuous fun U : LatticeConfig 2 L => c0 (plaquetteHolonomy U 0 μ ν) * Real.exp (-wilsonAction 2 L β U) :=
    (continuous_c0.comp (plaquetteHolonomy_continuous 0 μ ν)).mul (Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg)
  have h := YMCentre.Twist.ElectricRP.integral_axisConfig 2 L σ _ hc
  simp only [YMCentre.Twist.ElectricRP.plaquetteHolonomy_axisConfig, action_eq, plaqSum_axis] at h
  have h0 : YMCentre.Twist.ElectricRP.axisSite σ (0 : LatticeSite L) = 0 := by ext ρ; simp [YMCentre.Twist.ElectricRP.axisSite_apply]
  rw [h0] at h
  rw [meanFull, meanFull, wilsonLaw_mean, wilsonLaw_mean, wilsonExpectation, wilsonExpectation]
  simp only [action_eq]
  rw [h]

lemma meanFull_eq (β : ℝ) (x : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) : meanFull L β x μ ν = meanFull L β 0 0 1 := by
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = μ ∧ σ 1 = ν := by revert μ ν; decide
  rw [meanFull_shift, ← h0, ← h1, meanFull_axis]

/-- **On every size of lattice, the mean of `½tr` over any plaquette is at least `1 - 8/√β`.** -/
theorem meanPlaquette_ge {β : ℝ} (hβ : 0 < β) (x : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) : 1 - 8 / Real.sqrt β ≤ meanFull L β x μ ν := by
  have := wilsonLaw_prob (L := L) β
  have hq : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs := sites_pos (L := L)
  have h1 := plaqSum_mean_ge (L := L) hβ (α := 6 * Real.sqrt β) (by positivity)
  have e : ∫ U, plaqSum U ∂(wilsonLaw L β) = 6 * sites L * meanFull L β x μ ν := by
    unfold plaqSum
    have i1 : ∀ (y : LatticeSite L) (a b : Fin 4), Integrable (fun U : LatticeConfig 2 L => c0 (plaquetteHolonomy U y a b)) (wilsonLaw L β) := fun y a b =>
      cfg_integrable (continuous_c0.comp (plaquetteHolonomy_continuous y a b)) _
    have i2 : ∀ (y : LatticeSite L) (a : Fin 4), Integrable (fun U : LatticeConfig 2 L => ∑ b ∈ univ.filter (fun b : Fin 4 => a < b),
        c0 (plaquetteHolonomy U y a b)) (wilsonLaw L β) := fun y a => integrable_finsetSum _ fun b _ => i1 y a b
    have i3 : ∀ y : LatticeSite L, Integrable (fun U : LatticeConfig 2 L => ∑ a : Fin 4, ∑ b ∈ univ.filter (fun b : Fin 4 => a < b),
        c0 (plaquetteHolonomy U y a b)) (wilsonLaw L β) := fun y => integrable_finsetSum _ fun a _ => i2 y a
    have h2 : ∀ y : LatticeSite L, ∫ U, ∑ a : Fin 4, ∑ b ∈ univ.filter (fun b : Fin 4 => a < b), c0 (plaquetteHolonomy U y a b) ∂(wilsonLaw L β) =
        6 * meanFull L β x μ ν := fun y => by
      rw [integral_finsetSum _ fun a _ => i2 y a, ← pairs_const]
      refine sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => i1 y a b]
      refine sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := (mem_filter.mp hb).2.ne
      rw [meanFull_eq β x h, ← meanFull_eq β y hab]; rfl
    rw [integral_finsetSum _ fun y _ => i3 y]
    simp only [h2, sum_const, card_univ, nsmul_eq_mul, sites]; ring
  rw [e] at h1
  have hb2 : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
  have e2 : 6 * sites L - 144 * sites L / (6 * Real.sqrt β) - 4 * (6 * Real.sqrt β) * sites L / β = 6 * sites L * (1 - 8 / Real.sqrt β) := by
    nth_rewrite 3 [← hb2]; field_simp; ring
  rw [e2] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- At `β ≥ 256` the mean plaquette is at least `1/2`, on every size of lattice. -/
theorem half_le_meanPlaquette {β : ℝ} (hβ : 256 ≤ β) (x : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) : 1 / 2 ≤ meanFull L β x μ ν := by
  have h1 := meanPlaquette_ge (L := L) (by linarith) x h
  have h16 : (16 : ℝ) ≤ Real.sqrt β := by rw [show (16 : ℝ) = Real.sqrt 256 by rw [show (256 : ℝ) = 16 ^ 2 by norm_num]; simp]; exact Real.sqrt_le_sqrt hβ
  have h2 : 8 / Real.sqrt β ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

end Lattice

end RH.SharedLink

end
