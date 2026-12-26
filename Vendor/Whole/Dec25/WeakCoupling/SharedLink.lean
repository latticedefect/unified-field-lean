import Vendor.Whole.Dec25.WeakCoupling.ScaleSplit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.WeylClass
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.SU2QuaternionLinear

/-!
# A move of the fine field bounds the drop of one block step; the moments of one SU(2) plaquette

* `move_le_condVar` (any measure): a move that keeps the measure and the coarse field bounds the drop of `RH.ScaleSplit` from below,
  `∫ (X - X ∘ move)² ≤ 4 · E[Var(X | coarse)]`. `condVar_le_of_fit`: any function of the coarse field bounds it from above.
* `tilted_preserving`: a move that keeps a measure and the energy keeps the Gibbs state.
* One SU(2) plaquette with Wilson's weight `e^{β ½tr}`: the coordinates `c0 … c3` of the unit quaternion, their second moments by symmetry (`I_quad`),
  `β E[tw²] = E[½tr]` (`beta_N`), and `1 - 3/(2β) ≤ meanPlaq β ≤ 1` (`meanPlaq_ge`, `meanPlaq_le_one`).

The gluing of two plaquettes is `Vendor/Whole/Dec25/WeakCoupling/TwoPlaquettes.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ScaleSplit

open MeasureTheory ProbabilityTheory

/-! ### A move of the fine field, and a fit by the coarse field -/

section Move

variable {Ω S : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace S] {μ : Measure Ω}

lemma eq_of_measurable_comap {c : Ω → S} {f : Ω → ℝ} (hf : Measurable[MeasurableSpace.comap c inferInstance] f) {x y : Ω}
    (h : c x = c y) : f x = f y := by
  obtain ⟨s, -, hs⟩ := hf (measurableSet_singleton (f y))
  have hy : y ∈ c ⁻¹' s := by rw [hs]; rfl
  have hx : x ∈ c ⁻¹' s := by rw [Set.mem_preimage, h]; exact hy
  rw [hs] at hx
  exact hx

/-- A weight and a measure kept by a move give a Gibbs state kept by it. -/
theorem tilted_preserving {b : Ω → Ω} (hb : MeasurePreserving b μ μ) {E : Ω → ℝ} (hE : Measurable E)
    (hEb : ∀ ω, E (b ω) = E ω) : MeasurePreserving b (μ.tilted E) (μ.tilted E) := by
  refine ⟨hb.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hb.measurable hs, tilted_apply' _ _ (hb.measurable hs), tilted_apply' _ _ hs,
    ← hb.setLIntegral_comp_preimage hs ((hE.exp.div_const _).ennreal_ofReal)]
  simp only [hEb]

variable [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- **A move that keeps the measure and the coarse field bounds the drop from below.** -/
theorem move_le_condVar {c : Ω → S} (hc : Measurable c) {b : Ω → Ω} (hb : MeasurePreserving b μ μ) (hcb : ∀ ω, c (b ω) = c ω)
    (hX : MemLp X 2 μ) :
    ∫ ω, (X ω - X (b ω)) ^ 2 ∂μ ≤ 4 * ∫ ω, (Var[X; μ | MeasurableSpace.comap c inferInstance]) ω ∂μ := by
  have hm : MeasurableSpace.comap c inferInstance ≤ m₀ := hc.comap_le
  set M : Ω → ℝ := μ[X | MeasurableSpace.comap c inferInstance] with hM
  have hMb : ∀ ω, M (b ω) = M ω := fun ω => eq_of_measurable_comap stronglyMeasurable_condExp.measurable (hcb ω)
  have hZ : MemLp (X - M) 2 μ := hX.sub (hX.condExp one_le_two)
  have hZb : MemLp ((X - M) ∘ b) 2 μ := hZ.comp_measurePreserving hb
  have hXb : MemLp (X ∘ b) 2 μ := hX.comp_measurePreserving hb
  have i1 : Integrable (fun ω => (X ω - M ω) ^ 2) μ := hZ.integrable_sq
  have i2 : Integrable (fun ω => (X (b ω) - M (b ω)) ^ 2) μ := hZb.integrable_sq
  have e : ∫ ω, (X (b ω) - M (b ω)) ^ 2 ∂μ = ∫ ω, (X ω - M ω) ^ 2 ∂μ := by
    have h := hb.map_eq
    conv_rhs => rw [← h]
    rw [integral_map hb.measurable.aemeasurable]
    rw [h]; exact i1.aestronglyMeasurable
  rw [integral_condVar_eq hm]
  calc ∫ ω, (X ω - X (b ω)) ^ 2 ∂μ
      ≤ ∫ ω, (2 * (X ω - M ω) ^ 2 + 2 * (X (b ω) - M (b ω)) ^ 2) ∂μ := by
        refine integral_mono (hX.sub hXb).integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) fun ω => ?_
        simp only [hMb ω]
        nlinarith [sq_nonneg ((X ω - M ω) + (X (b ω) - M ω))]
    _ = 4 * ∫ ω, (X ω - M ω) ^ 2 ∂μ := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul, e]; ring

/-- **Any function of the coarse field bounds the drop from above.** -/
theorem condVar_le_of_fit {m : MeasurableSpace Ω} (hm : m ≤ m₀) (hX : MemLp X 2 μ) {g : Ω → ℝ} (hg : MemLp g 2 μ)
    (hgm : StronglyMeasurable[m] g) : ∫ ω, (Var[X; μ | m]) ω ∂μ ≤ ∫ ω, (X ω - g ω) ^ 2 ∂μ := by
  have hM : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have hge : μ[g | m] = g := condExp_of_stronglyMeasurable hm hgm (hg.integrable one_le_two)
  have h1 := integral_mul_sub_condExp_zero hm hX hX
  have h2 := integral_mul_sub_condExp_zero hm hg hX
  rw [hge] at h2
  have hZ : MemLp (X - μ[X | m]) 2 μ := hX.sub hM
  have hD : MemLp (μ[X | m] - g) 2 μ := hM.sub hg
  have i1 : Integrable (fun ω => (X ω - (μ[X | m]) ω) ^ 2) μ := hZ.integrable_sq
  have i2 : Integrable (fun ω => ((μ[X | m]) ω - g ω) ^ 2) μ := hD.integrable_sq
  have j1 : Integrable (fun ω => (μ[X | m]) ω * (X ω - (μ[X | m]) ω)) μ := hM.integrable_mul hZ
  have j2 : Integrable (fun ω => g ω * (X ω - (μ[X | m]) ω)) μ := hg.integrable_mul hZ
  have k1 : Integrable (fun ω => 2 * ((μ[X | m]) ω * (X ω - (μ[X | m]) ω) - g ω * (X ω - (μ[X | m]) ω))) μ :=
    (j1.sub j2).const_mul 2
  have k2 : Integrable (fun ω => (X ω - (μ[X | m]) ω) ^ 2 + ((μ[X | m]) ω - g ω) ^ 2) μ := i1.add i2
  have e : ∫ ω, (X ω - g ω) ^ 2 ∂μ = (∫ ω, (X ω - (μ[X | m]) ω) ^ 2 ∂μ) + ∫ ω, ((μ[X | m]) ω - g ω) ^ 2 ∂μ := by
    calc ∫ ω, (X ω - g ω) ^ 2 ∂μ
        = ∫ ω, (((X ω - (μ[X | m]) ω) ^ 2 + ((μ[X | m]) ω - g ω) ^ 2) +
            2 * ((μ[X | m]) ω * (X ω - (μ[X | m]) ω) - g ω * (X ω - (μ[X | m]) ω))) ∂μ := by
          congr 1; ext ω; ring
      _ = _ := by rw [integral_add k2 k1, integral_const_mul, integral_sub j1 j2, h1, h2, integral_add i1 i2]; ring
  rw [integral_condVar_eq hm, e]
  have : 0 ≤ ∫ ω, ((μ[X | m]) ω - g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  linarith

/-- **A trial function seen at `m'` that averages to zero at `m` bounds the drop from `m'` to `m`.** (`trial_le_drop` for two σ-algebras.) -/
theorem trial_le {m m' : MeasurableSpace Ω} (h : m ≤ m') (hm' : m' ≤ m₀) {Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hYm : AEStronglyMeasurable[m'] Y μ) (hY0 : μ[Y | m] =ᵐ[μ] 0) :
    (∫ ω, X ω * Y ω ∂μ) ^ 2 ≤ (∫ ω, (Var[μ[X | m']; μ | m]) ω ∂μ) * ∫ ω, Y ω ^ 2 ∂μ := by
  have e1 : ∫ ω, X ω * Y ω ∂μ = ∫ ω, X ω * (Y ω - (μ[Y | m]) ω) ∂μ := integral_congr_ae (by
    filter_upwards [hY0] with ω hω; rw [hω]; simp)
  have e2 : ∫ ω, ((μ[X | m']) ω - (μ[X | m]) ω) * (Y ω - (μ[Y | m]) ω) ∂μ = ∫ ω, ((μ[X | m']) ω - (μ[X | m]) ω) * Y ω ∂μ :=
    integral_congr_ae (by filter_upwards [hY0] with ω hω; rw [hω]; simp)
  rw [e1, integral_mul_centred h hm' hX hY hYm, e2, integral_condVar_condExp h hm']
  exact sq_integral_mul_le ((hX.condExp one_le_two).sub (hX.condExp one_le_two)) hY

/-- The drop from `m'` to `m` is part of the variance that `m` does not see. -/
theorem drop_le_condVar {m m' : MeasurableSpace Ω} (h : m ≤ m') (hm' : m' ≤ m₀) (hX : MemLp X 2 μ) :
    ∫ ω, (Var[μ[X | m']; μ | m]) ω ∂μ ≤ ∫ ω, (Var[X; μ | m]) ω ∂μ := by
  have h1 := integral_condVar_add_variance_condExp hm' hX
  have h2 := integral_condVar_add_variance_condExp (h.trans hm') hX
  have h3 := variance_step h hm' hX
  have h4 := condVar_integral_nonneg (μ := μ) (m := m') X
  linarith

end Move

end RH.ScaleSplit

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology
open YMCentre.Compactified (halfReTr)

/-! ### Quaternion coordinates on SU(2) -/

def c0 (U : SUN 2) : ℝ := ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
def c1 (U : SUN 2) : ℝ := ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im
def c2 (U : SUN 2) : ℝ := ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re
def c3 (U : SUN 2) : ℝ := ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im

/-- The component of a plaquette along the axis of the twist. -/
abbrev tw : SUN 2 → ℝ := c1

lemma continuous_c0 : Continuous c0 := Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0)
lemma continuous_c1 : Continuous c1 := Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 0 0)
lemma continuous_c2 : Continuous c2 := Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 1 0)
lemma continuous_c3 : Continuous c3 := Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 1 0)

lemma halfReTr_eq (U : SUN 2) : halfReTr U = c0 U := by
  rw [halfReTr, Matrix.trace_fin_two, YMIRBasin.ConcreteHaar.entry_one_one, c0]
  simp

lemma sum_sq (U : SUN 2) : c0 U ^ 2 + c1 U ^ 2 + c2 U ^ 2 + c3 U ^ 2 = 1 := by
  have h := YMIRBasin.ConcreteHaar.normSq_col U
  simp only [Complex.normSq_apply] at h
  simp only [c0, c1, c2, c3]
  linarith

lemma mul_00 (A B : SUN 2) : ((A * B : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
    (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0 -
      star ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
  have h : ((A * B : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = (A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [h, Matrix.mul_apply, Fin.sum_univ_two, YMIRBasin.ConcreteHaar.entry_zero_one A]
  simp only [Complex.star_def]; ring

lemma mul_10 (A B : SUN 2) : ((A * B : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
    (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * (B : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
  have h : ((A * B : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = (A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [h, Matrix.mul_apply, Fin.sum_univ_two, YMIRBasin.ConcreteHaar.entry_one_one A]
  rfl

lemma c0_mul (A B : SUN 2) : c0 (A * B) = c0 A * c0 B - c1 A * c1 B - c2 A * c2 B - c3 A * c3 B := by
  simp only [c0, c1, c2, c3, mul_00, Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
lemma c1_mul (A B : SUN 2) : c1 (A * B) = c0 A * c1 B + c1 A * c0 B - c2 A * c3 B + c3 A * c2 B := by
  simp only [c0, c1, c2, c3, mul_00, Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
lemma c2_mul (A B : SUN 2) : c2 (A * B) = c2 A * c0 B - c3 A * c1 B + c0 A * c2 B + c1 A * c3 B := by
  simp only [c0, c1, c2, c3, mul_10, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
lemma c3_mul (A B : SUN 2) : c3 (A * B) = c2 A * c1 B + c3 A * c0 B + c0 A * c3 B - c1 A * c2 B := by
  simp only [c0, c1, c2, c3, mul_10, Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

lemma inv_00 (U : SUN 2) : ((U⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := rfl
lemma inv_10 (U : SUN 2) : ((U⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have h : ((U⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := rfl
  rw [h, YMIRBasin.ConcreteHaar.entry_zero_one]
  simp

lemma c0_inv (U : SUN 2) : c0 U⁻¹ = c0 U := by simp [c0, inv_00]
lemma c1_inv (U : SUN 2) : c1 U⁻¹ = -c1 U := by simp [c1, inv_00]
lemma c2_inv (U : SUN 2) : c2 U⁻¹ = -c2 U := by simp [c2, inv_10]
lemma c3_inv (U : SUN 2) : c3 U⁻¹ = -c3 U := by simp [c3, inv_10]

/-- The unit quaternion with given coordinates. -/
def su2 (x0 x1 x2 x3 : ℝ) (h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1) : SUN 2 :=
  ⟨YMCentre.StrongCoupling.quatMat ⟨x0, x1⟩ ⟨x2, x3⟩, YMCentre.StrongCoupling.quatMat_mem (by
    simp only [Complex.normSq_apply]; linarith)⟩

section
variable (x0 x1 x2 x3 : ℝ) (h : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1)
lemma c0_su2 : c0 (su2 x0 x1 x2 x3 h) = x0 := rfl
lemma c1_su2 : c1 (su2 x0 x1 x2 x3 h) = x1 := rfl
lemma c2_su2 : c2 (su2 x0 x1 x2 x3 h) = x2 := rfl
lemma c3_su2 : c3 (su2 x0 x1 x2 x3 h) = x3 := rfl
end

/-! ### Means over one plaquette -/

/-- The integral of a continuous function against one plaquette's weight, as a linear map. -/
def I (β : ℝ) : C(SUN 2, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ U, f U * plaqWeight β U ∂(sunHaar 2)
  map_add' f g := by
    have hf : Integrable (fun U => f U * plaqWeight β U) (sunHaar 2) := integrable_sunHaar (f.continuous.mul (continuous_plaqWeight β))
    have hg : Integrable (fun U => g U * plaqWeight β U) (sunHaar 2) := integrable_sunHaar (g.continuous.mul (continuous_plaqWeight β))
    rw [← integral_add hf hg]
    congr 1; ext U; simp [add_mul]
  map_smul' r f := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; ext U; simp [mul_assoc]

lemma I_apply (β : ℝ) (f : C(SUN 2, ℝ)) : I β f = ∫ U, f U * plaqWeight β U ∂(sunHaar 2) := rfl

lemma I_congr (β : ℝ) {f g : C(SUN 2, ℝ)} (h : ∀ U, f U = g U) : I β f = I β g := by rw [ContinuousMap.ext h]

lemma I_nonneg (β : ℝ) {f : C(SUN 2, ℝ)} (h : ∀ U, 0 ≤ f U) : 0 ≤ I β f :=
  integral_nonneg fun U => mul_nonneg (h U) (plaqWeight_pos β U).le

/-- Conjugation does not change a mean. -/
lemma I_conj (β : ℝ) (g : SUN 2) {f f' : C(SUN 2, ℝ)} (h : ∀ U, f' U = f (g * U * g⁻¹)) : I β f' = I β f := by
  rw [I_apply, I_apply, ← integral_conj_invariant (fun U => f U * plaqWeight β U) g]
  congr 1; ext U; rw [h, plaqWeight_conj]

/-- Neither does reversing the plaquette. -/
lemma I_inv (β : ℝ) {f f' : C(SUN 2, ℝ)} (h : ∀ U, f' U = f U⁻¹) : I β f' = I β f := by
  rw [I_apply, I_apply, ← integral_inv_eq_self (fun U => f U * plaqWeight β U) (sunHaar 2)]
  congr 1; ext U; rw [h, plaqWeight_inv]

def C0 : C(SUN 2, ℝ) := ⟨c0, continuous_c0⟩
def C1 : C(SUN 2, ℝ) := ⟨c1, continuous_c1⟩
def C2 : C(SUN 2, ℝ) := ⟨c2, continuous_c2⟩
def C3 : C(SUN 2, ℝ) := ⟨c3, continuous_c3⟩

lemma C0_apply (U : SUN 2) : C0 U = c0 U := rfl
lemma C1_apply (U : SUN 2) : C1 U = c1 U := rfl
lemma C2_apply (U : SUN 2) : C2 U = c2 U := rfl
lemma C3_apply (U : SUN 2) : C3 U = c3 U := rfl

lemma I_one (β : ℝ) : I β 1 = Zβ β := by rw [I_apply, Zβ]; simp

/-- The second moment of one imaginary coordinate. -/
def N (β : ℝ) : ℝ := I β (C1 * C1)
/-- The integral of the real part. -/
def K (β : ℝ) : ℝ := I β C0

lemma I_12 (β : ℝ) : I β (C1 * C2) = 0 := by
  have h : I β (-(C1 * C2)) = I β (C1 * C2) := I_conj β (su2 0 1 0 0 (by norm_num)) fun U => by
    simp only [ContinuousMap.neg_apply, ContinuousMap.mul_apply, C1_apply, C2_apply, c1_mul, c2_mul, c0_mul, c3_mul, c0_inv, c1_inv, c2_inv,
      c3_inv, c0_su2, c1_su2, c2_su2, c3_su2]; ring
  rw [map_neg] at h; linarith

lemma I_13 (β : ℝ) : I β (C1 * C3) = 0 := by
  have h : I β (-(C1 * C3)) = I β (C1 * C3) := I_conj β (su2 0 1 0 0 (by norm_num)) fun U => by
    simp only [ContinuousMap.neg_apply, ContinuousMap.mul_apply, C1_apply, C3_apply, c1_mul, c2_mul, c0_mul, c3_mul, c0_inv, c1_inv, c2_inv,
      c3_inv, c0_su2, c1_su2, c2_su2, c3_su2]; ring
  rw [map_neg] at h; linarith

lemma I_23 (β : ℝ) : I β (C2 * C3) = 0 := by
  have h : I β (-(C2 * C3)) = I β (C2 * C3) := I_conj β (su2 0 0 1 0 (by norm_num)) fun U => by
    simp only [ContinuousMap.neg_apply, ContinuousMap.mul_apply, C2_apply, C3_apply, c1_mul, c2_mul, c0_mul, c3_mul, c0_inv, c1_inv, c2_inv,
      c3_inv, c0_su2, c1_su2, c2_su2, c3_su2]; ring
  rw [map_neg] at h; linarith

/-- The cyclic turn of the three axes. -/
def turn : SUN 2 := su2 (1 / 2) (1 / 2) (1 / 2) (1 / 2) (by norm_num)

lemma I_22 (β : ℝ) : I β (C2 * C2) = N β := I_conj β turn fun U => by
  simp only [ContinuousMap.mul_apply, C1_apply, C2_apply, turn, c1_mul, c2_mul, c0_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, c0_su2,
    c1_su2, c2_su2, c3_su2]; ring

lemma I_33 (β : ℝ) : I β (C3 * C3) = N β := by
  rw [← I_22]
  exact I_conj β turn fun U => by
    simp only [ContinuousMap.mul_apply, C3_apply, C2_apply, turn, c1_mul, c2_mul, c0_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, c0_su2,
      c1_su2, c2_su2, c3_su2]; ring

lemma I_odd (β : ℝ) {f : C(SUN 2, ℝ)} (h : ∀ U, f U⁻¹ = -f U) : I β f = 0 := by
  have h1 : I β (-f) = I β f := I_inv β fun U => by rw [h]; rfl
  rw [map_neg] at h1; linarith

/-- The second moment of `1 - ½tr`. -/
def H (β : ℝ) : ℝ := I β ((1 - C0) * (1 - C0))

/-- The mean of the square of a linear form in the coordinates. -/
lemma I_quad (β s r1 r2 r3 : ℝ) :
    I β ((s • (1 - C0) + r1 • C1 + r2 • C2 + r3 • C3) * (s • (1 - C0) + r1 • C1 + r2 • C2 + r3 • C3)) =
      s ^ 2 * H β + (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * N β := by
  have e : (s • (1 - C0) + r1 • C1 + r2 • C2 + r3 • C3) * (s • (1 - C0) + r1 • C1 + r2 • C2 + r3 • C3) =
      (s ^ 2) • ((1 - C0) * (1 - C0)) + (r1 ^ 2) • (C1 * C1) + (r2 ^ 2) • (C2 * C2) + (r3 ^ 2) • (C3 * C3) +
        (2 * r1 * r2) • (C1 * C2) + (2 * r1 * r3) • (C1 * C3) + (2 * r2 * r3) • (C2 * C3) +
        ((1 - C0) * ((2 * s * r1) • C1 + (2 * s * r2) • C2 + (2 * s * r3) • C3)) := by
    ext U
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      smul_eq_mul]
    ring
  have h0 : I β ((1 - C0) * ((2 * s * r1) • C1 + (2 * s * r2) • C2 + (2 * s * r3) • C3)) = 0 := I_odd β fun U => by
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      smul_eq_mul, C0_apply, C1_apply, C2_apply, C3_apply, c0_inv, c1_inv, c2_inv, c3_inv]
    ring
  rw [e]
  simp only [map_add, map_smul, smul_eq_mul, h0, I_12, I_13, I_23, I_22, I_33, H]
  rw [show I β (C1 * C1) = N β from rfl]
  ring

/-! ### The mean plaquette -/

lemma I_class (β : ℝ) (f : C(SUN 2, ℝ)) (p : ℝ → ℝ) (hp : Continuous p) (h : ∀ U, f U = p (c0 U)) :
    I β f = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, p (Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 := by
  have hc : Continuous fun x => p x * Real.exp (β * x) := hp.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  rw [← weyl_class_native (fun x => p x * Real.exp (β * x)) hc, I_apply]
  congr 1; ext U; simp only [h, plaqWeight, halfReTr_eq]

lemma three_N (β : ℝ) : 3 * N β = I β (1 - C0 * C0) := by
  have e : I β (1 - C0 * C0) = I β (C1 * C1 + C2 * C2 + C3 * C3) := I_congr β fun U => by
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply, C0_apply, C1_apply, C2_apply,
      C3_apply]
    linarith [sum_sq U]
  rw [e, map_add, map_add, I_22, I_33, show I β (C1 * C1) = N β from rfl]; ring

/-- One integration by parts: `β E[tw²] = E[½tr]`. -/
theorem beta_N (β : ℝ) : β * N β = K β := by
  have h1 := I_class β (1 - C0 * C0) (fun x => 1 - x * x) (by fun_prop) (fun U => by simp [C0_apply])
  have h2 := I_class β C0 (fun x => x) continuous_id (fun U => rfl)
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt (fun θ => Real.exp (β * Real.cos θ) * Real.sin θ ^ 3)
      (3 * (Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) -
        β * ((1 - Real.cos θ * Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2)) θ := fun θ _ => by
    have ha := ((Real.hasDerivAt_cos θ).const_mul β).exp.mul ((Real.hasDerivAt_sin θ).pow 3)
    refine ha.congr_deriv ?_
    have : 1 - Real.cos θ * Real.cos θ = Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [this]; simp only [Pi.pow_apply]; push_cast; ring
  have i1 : IntervalIntegrable (fun θ => Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => (1 - Real.cos θ * Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((i1.const_mul 3).sub (i2.const_mul β))
  rw [intervalIntegral.integral_sub (i1.const_mul 3) (i2.const_mul β), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [Real.sin_pi, Real.sin_zero] at h
  have h3 := three_N β
  rw [h1] at h3
  rw [K, h2]
  have h4 : 3 * (β * N β) = β * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ * Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) := by
    rw [← h3]; ring
  have h5 : β * (∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ * Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) =
      3 * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 := by
    have : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [this] at h; linarith
  have h6 : 3 * (β * N β) = 3 * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) := by
    rw [h4, mul_left_comm, h5]; ring
  linarith

/-- A second one: `β E[1 - ½tr] ≤ 3/2`. -/
theorem beta_gap (β : ℝ) : β * (Zβ β - K β) ≤ 3 / 2 * Zβ β := by
  have h1 := I_class β (1 - C0) (fun x => 1 - x) (by fun_prop) (fun U => by simp [C0_apply])
  have h2 := I_class β 1 (fun _ => 1) continuous_const (fun U => rfl)
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt (fun θ => Real.exp (β * Real.cos θ) * (Real.sin θ * (1 - Real.cos θ)))
      (((1 - Real.cos θ) * (1 + 2 * Real.cos θ)) * Real.exp (β * Real.cos θ) -
        β * ((1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2)) θ := fun θ _ => by
    have ha := ((Real.hasDerivAt_cos θ).const_mul β).exp.mul ((Real.hasDerivAt_sin θ).mul ((Real.hasDerivAt_cos θ).const_sub 1))
    refine ha.congr_deriv ?_
    have : Real.sin θ * Real.sin θ = 1 - Real.cos θ * Real.cos θ := by nlinarith [Real.sin_sq_add_cos_sq θ]
    simp only [neg_neg, Pi.mul_apply]
    linear_combination Real.exp (β * Real.cos θ) * this
  have i1 : IntervalIntegrable (fun θ => ((1 - Real.cos θ) * (1 + 2 * Real.cos θ)) * Real.exp (β * Real.cos θ)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => 1 * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub (i2.const_mul β))
  rw [intervalIntegral.integral_sub i1 (i2.const_mul β), intervalIntegral.integral_const_mul] at h
  simp only [Real.sin_pi, Real.sin_zero, zero_mul, mul_zero, sub_zero] at h
  have h3 : (∫ θ in (0 : ℝ)..Real.pi, ((1 - Real.cos θ) * (1 + 2 * Real.cos θ)) * Real.exp (β * Real.cos θ)) ≤
      3 / 2 * ∫ θ in (0 : ℝ)..Real.pi, 1 * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le i1 (i3.const_mul _) fun θ _ => ?_
    have he := Real.exp_pos (β * Real.cos θ)
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hs]
    nlinarith [mul_nonneg he.le (sq_nonneg (1 - Real.cos θ))]
  have hp : 0 < 2 / Real.pi := by positivity
  rw [map_sub, I_one] at h1
  rw [I_one] at h2
  rw [show K β = I β C0 from rfl, h1, h2]
  calc β * (2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2)
      = 2 / Real.pi * (β * ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) := by ring
    _ ≤ 2 / Real.pi * (3 / 2 * ∫ θ in (0 : ℝ)..Real.pi, 1 * Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
    _ = _ := by ring

lemma H_eq (β : ℝ) : H β = 2 * (Zβ β - K β) - 3 * N β := by
  have e : (1 - C0) * (1 - C0) = (2 : ℝ) • (1 - C0) - (1 - C0 * C0) := by
    ext U
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply, smul_eq_mul]; ring
  rw [H, e, map_sub, map_smul, smul_eq_mul, ← three_N, map_sub, I_one]; rfl

lemma N_nonneg (β : ℝ) : 0 ≤ N β := I_nonneg β fun _ => mul_self_nonneg _

/-- The mean of `½tr` over one plaquette with Wilson's weight. -/
def meanPlaq (β : ℝ) : ℝ := K β / Zβ β

theorem meanPlaq_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ meanPlaq β := by
  rw [meanPlaq, ← beta_N]; exact div_nonneg (mul_nonneg hβ (N_nonneg β)) (Zβ_pos β).le

theorem meanPlaq_le_one (β : ℝ) : meanPlaq β ≤ 1 := by
  rw [meanPlaq, div_le_one (Zβ_pos β)]
  have h : 0 ≤ I β (1 - C0) := I_nonneg β fun U => by
    have := sum_sq U
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, C0_apply]
    nlinarith [sq_nonneg (c0 U - 1), sq_nonneg (c1 U), sq_nonneg (c2 U), sq_nonneg (c3 U)]
  rw [map_sub, I_one] at h
  exact sub_nonneg.mp h

theorem meanPlaq_ge {β : ℝ} (hβ : 0 < β) : 1 - 3 / (2 * β) ≤ meanPlaq β := by
  have hZ := Zβ_pos β
  have h := beta_gap β
  rw [meanPlaq, le_div_iff₀ hZ]
  have e : (1 - 3 / (2 * β)) * Zβ β = (β * Zβ β - 3 / 2 * Zβ β) / β := by field_simp
  rw [e, div_le_iff₀ hβ]
  nlinarith

/-- The mean plaquette tends to `1` at weak coupling. -/
theorem tendsto_meanPlaq : Tendsto meanPlaq atTop (𝓝 1) := by
  have h0 : Tendsto (fun β : ℝ => 1 - 3 / (2 * β)) atTop (𝓝 1) := by
    have : Tendsto (fun β : ℝ => 3 / (2 * β)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ (Eventually.of_forall meanPlaq_le_one)
  filter_upwards [eventually_gt_atTop 0] with β hβ using meanPlaq_ge hβ

end RH.SharedLink

end
