import Vendor.Whole.Dec21.BilliardBound.Hecke
import Vendor.Whole.Dec21.BilliardBound.Existence

/-!
# The Hecke operators on the square-integrable functions of the table

`Hop p f` is `T_p` of the odd extension of `f`, on the tile.

* `eLpNorm_gen_le`: composing with `(az + b)/d` multiplies the norm by at most `(ad)²` (`lintegral_comp_le`).
* `Hop`: so `T_p` is a bounded operator, of norm at most `(p + 1)p²`; `E_Hop`: its values are odd, `T_p E f`.
* `kernel_hecke`: a point-pair kernel commutes with `T_p`: substitute `w ↦ (aw + b)/d`, which keeps the area and `uu`.
* `Kop_Hop`, `Lop_Hop`, `Hop_comm`: `T_p` commutes with the smoothing operator, with the Laplacian and with `T_q`.

On the proof path: these make the Hecke operators act on the eigenspaces of the smoothing operator, together with the
Laplacian; used in `RH.BilliardBound.exists_hecke_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Filter

open scoped ENNReal

/-! ## 1. One map -/

theorem measurePreserving_gen (a d : ℕ+) (b : ℤ) : MeasurePreserving (gen a d b) volume volume :=
  measurePreserving_smul (agl a d b) volume

theorem measurableEmbedding_gen (a d : ℕ+) (b : ℤ) : MeasurableEmbedding (gen a d b) :=
  (MeasurableEquiv.smul (agl a d b)).measurableEmbedding

theorem sq_gen_le (a d : ℕ+) (b : ℤ) (f : H) :
    ∫⁻ z in tile, ‖E f (gen a d b z)‖ₑ ^ 2 ≤ ((((a * d : ℕ+) : ℕ) ^ 4 : ℕ) : ℝ≥0∞) * ‖f‖ₑ ^ 2 := by
  rw [← sq_E f]
  exact lintegral_comp_le (amat a d b) (a * d).pos (amat_det a d b) (agl a d b) (agl_val a d b)
    (G := fun z => ‖E f z‖ₑ ^ 2) ((measurable_E f).enorm.pow_const 2) fun g z => by rw [(odd_E f).enorm]

theorem eLpNorm_gen_le (a d : ℕ+) (b : ℤ) (f : H) :
    eLpNorm (fun z => E f (gen a d b z)) 2 (volume.restrict tile) ≤ ((((a * d : ℕ+) : ℕ) ^ 2 : ℕ) : ℝ≥0∞) * ‖f‖ₑ := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [eLpNorm_sq, mul_pow]
  refine (sq_gen_le a d b f).trans (le_of_eq ?_)
  push_cast
  ring

theorem memLp_gen (a d : ℕ+) (b : ℤ) (f : H) :
    MemLp (fun z => E f (gen a d b z)) 2 ((volume : Measure ℍ).restrict tile) :=
  ⟨((measurable_E f).comp (continuous_gen a d b).measurable).aestronglyMeasurable,
    (eLpNorm_gen_le a d b f).trans_lt (by finiteness)⟩

theorem locInt_gen {F : ℍ → ℂ} (hF : LocInt F) (a d : ℕ+) (b : ℤ) : LocInt fun z => F (gen a d b z) := by
  intro K hK
  have h := hF _ (hK.image (continuous_gen a d b))
  have h2 := ((measurePreserving_gen a d b).integrableOn_comp_preimage (measurableEmbedding_gen a d b)).2 h
  rwa [Set.preimage_image_eq _ (measurableEmbedding_gen a d b).injective] at h2

/-! ## 2. The operator -/

variable (p : ℕ) [Fact p.Prime]

theorem heckeOp_ae {F G : ℍ → ℂ} (h : F =ᵐ[volume] G) : heckeOp p F =ᵐ[volume] heckeOp p G := by
  have h1 : ∀ a d b, (fun z => F (gen a d b z)) =ᵐ[volume] fun z => G (gen a d b z) := fun a d b =>
    (measurePreserving_gen a d b).quasiMeasurePreserving.ae_eq_comp h
  have hall : ∀ᵐ z ∂(volume : Measure ℍ), ∀ j : ℕ, F (gen 1 (pp p) j z) = G (gen 1 (pp p) j z) :=
    ae_all_iff.2 fun j => h1 _ _ _
  filter_upwards [h1 (pp p) 1 0, hall] with z h0 hj
  rw [heckeOp_eq, heckeOp_eq, h0]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => hj j)

theorem heckeOp_E (f : H) : heckeOp p (E f) =
    fun z => E f (gen (pp p) 1 0 z) + ∑ j ∈ Finset.range p, E f (gen 1 (pp p) j z) := funext (heckeOp_eq p (E f))

theorem memLp_hecke (f : H) : MemLp (heckeOp p (E f)) 2 ((volume : Measure ℍ).restrict tile) := by
  rw [heckeOp_E]
  exact (memLp_gen _ _ _ f).add (memLp_finset_sum _ fun j _ => memLp_gen _ _ _ f)

theorem eLpNorm_hecke_le (f : H) :
    eLpNorm (heckeOp p (E f)) 2 ((volume : Measure ℍ).restrict tile) ≤ (((p + 1) * p ^ 2 : ℕ) : ℝ≥0∞) * ‖f‖ₑ := by
  rw [heckeOp_E]
  have hsum : (fun z => ∑ j ∈ Finset.range p, E f (gen 1 (pp p) j z)) =
      ∑ j ∈ Finset.range p, fun z => E f (gen 1 (pp p) (j : ℤ) z) := (Finset.sum_fn _ _).symm
  have h1 := eLpNorm_gen_le (pp p) 1 0 f
  have h2 : eLpNorm (fun z => ∑ j ∈ Finset.range p, E f (gen 1 (pp p) j z)) 2 ((volume : Measure ℍ).restrict tile) ≤
      ∑ j ∈ Finset.range p, ((p ^ 2 : ℕ) : ℝ≥0∞) * ‖f‖ₑ := by
    rw [hsum]
    refine (eLpNorm_sum_le (fun j _ => (memLp_gen _ _ _ f).1) one_le_two).trans (Finset.sum_le_sum fun j _ => ?_)
    have := eLpNorm_gen_le 1 (pp p) j f
    rwa [one_mul, coe_pp] at this
  rw [mul_one, coe_pp] at h1
  refine (eLpNorm_add_le (memLp_gen _ _ _ f).1 (memLp_finset_sum _ fun j _ => memLp_gen _ _ _ f).1 one_le_two).trans ?_
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **The Hecke operator on the table.** -/
noncomputable def Hop : H →L[ℂ] H :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (memLp_hecke p f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_of_ae (heckeOp_ae p (E_add f g))] with z hz
        rw [hz, heckeOp_add]
        rfl
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_of_ae (heckeOp_ae p (E_smul c f))] with z hz
        rw [hz, heckeOp_smul]
        rfl } (by
    refine ⟨(((p + 1) * p ^ 2 : ℕ) : ℝ), fun f => ?_⟩
    show ‖(memLp_hecke p f).toLp _‖ ≤ _
    have h1 : ‖(memLp_hecke p f).toLp _‖ₑ ≤ (((p + 1) * p ^ 2 : ℕ) : ℝ≥0∞) * ‖f‖ₑ := by
      rw [Lp.enorm_toLp]; exact eLpNorm_hecke_le p f
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_natCast] at h2)

theorem Hop_ae (f : H) : (Hop p f : ℍ → ℂ) =ᵐ[volume.restrict tile] heckeOp p (E f) :=
  (memLp_hecke p f).coeFn_toLp

theorem E_Hop (f : H) : E (Hop p f) =ᵐ[volume] heckeOp p (E f) := E_ae (heckeOp_odd (odd_E f)) (Hop_ae p f)

/-! ## 3. Point-pair kernels commute with `T_p` -/

/-- A point-pair kernel and one map: substitute `w ↦ (aw + b)/d`. -/
theorem kernel_gen (F : ℍ → ℂ) (k : ℝ → ℂ) (a d : ℕ+) (b : ℤ) (z : ℍ) :
    ∫ w : ℍ, F (gen a d b w) * k (uu z w) = ∫ w : ℍ, F w * k (uu (gen a d b z) w) := by
  rw [← integral_smul_eq_self (μ := volume) (fun w : ℍ => F w * k (uu (gen a d b z) w)) (g := agl a d b)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show F (gen a d b w) * k (uu z w) = F (gen a d b w) * k (uu (gen a d b z) (gen a d b w))
  rw [uu_gen]

theorem cut_integrable {b : ℝ → ℝ} (hb : Cut b) {F : ℍ → ℂ} (hF : LocInt F) (z : ℍ) :
    Integrable (fun w : ℍ => F w * ((b (uu z w) : ℝ) : ℂ)) volume := by
  have hK : IsCompact (Metric.closedBall z 2) := isCompact_closedBall z 2
  have hc : Continuous fun w : ℍ => ((b (uu z w) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hb.1.comp (continuous_uu.comp (continuous_const.prodMk continuous_id)))
  have h1 : IntegrableOn (fun w : ℍ => F w * ((b (uu z w) : ℝ) : ℂ)) (Metric.closedBall z 2) volume :=
    (hF _ hK).mul_continuousOn hc.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).1 h1
  by_contra hn
  refine hw ?_
  simp only
  rw [kernel_support hb (by rw [dist_self]; exact one_pos) hn]
  simp

/-- **A point-pair kernel commutes with `T_p`.** -/
theorem kernel_hecke {k : ℝ → ℂ}
    (hk : ∀ G : ℍ → ℂ, LocInt G → ∀ z : ℍ, Integrable (fun w : ℍ => G w * k (uu z w)) volume)
    {F : ℍ → ℂ} (hF : LocInt F) (z : ℍ) :
    ∫ w : ℍ, heckeOp p F w * k (uu z w) = heckeOp p (fun z' : ℍ => ∫ w : ℍ, F w * k (uu z' w)) z := by
  have hi : ∀ a d b, Integrable (fun w : ℍ => F (gen a d b w) * k (uu z w)) volume := fun a d b =>
    hk _ (locInt_gen hF a d b) z
  simp_rw [heckeOp_eq, add_mul, Finset.sum_mul]
  rw [integral_add (hi _ _ _) (integrable_finset_sum _ fun j _ => hi _ _ _),
    integral_finset_sum _ fun j _ => hi _ _ _]
  simp only [kernel_gen]

theorem op_hecke {F : ℍ → ℂ} (hF : LocInt F) (z : ℍ) :
    op Phi0 (heckeOp p F) z = heckeOp p (fun w : ℍ => op Phi0 F w) z := by
  have h := kernel_hecke p (k := fun u => ((hb u : ℝ) : ℂ)) (fun G hG z => cut_integrable hb_cut hG z) hF z
  simpa only [op, Phi0, smul_eq_mul] using h

theorem op2_hecke {F : ℍ → ℂ} (hF : LocInt F) (z : ℍ) : op2 (heckeOp p F) z = heckeOp p (op2 F) z := by
  have h := kernel_hecke p (k := fun u => -((b2 u : ℝ) : ℂ))
    (fun G hG z => by simpa only [mul_neg, Pi.neg_def] using (cut_integrable b2_cut hG z).neg) hF z
  exact h

/-! ## 4. The commutation laws -/

/-- **`T_p` commutes with the smoothing operator.** -/
theorem Kop_Hop (f : H) : Kop (Hop p f) = Hop p (Kop f) := by
  refine Lp.ext ?_
  have h1 : ∀ z : ℍ, psi (Hop p f) z = heckeOp p (fun w : ℍ => psi f w) z := by
    intro z
    rw [psi, op_congr (E_Hop p f), op_hecke p (locInt_E f)]
    rfl
  filter_upwards [Kop_ae (Hop p f), Hop_ae p (Kop f), ae_restrict_of_ae (heckeOp_ae p (E_Kop f))] with z a b c
  rw [a, b, c, h1]

/-- **`T_p` commutes with the Laplacian.** -/
theorem Lop_Hop (f : H) : Lop (Hop p f) = Hop p (Lop f) := by
  refine Lp.ext ?_
  have hEL : E (Lop f) =ᵐ[volume] op2 (E f) := E_ae (op2_odd (odd_E f)) (Lop_ae f)
  have h1 : ∀ z : ℍ, op2 (E (Hop p f)) z = heckeOp p (op2 (E f)) z := by
    intro z
    rw [op2_congr (E_Hop p f), op2_hecke p (locInt_E f)]
  filter_upwards [Lop_ae (Hop p f), Hop_ae p (Lop f), ae_restrict_of_ae (heckeOp_ae p hEL)] with z a b c
  rw [a, b, c, h1]

/-- **`T_p` and `T_q` commute.** -/
theorem Hop_comm (q : ℕ) [Fact q.Prime] (f : H) : Hop p (Hop q f) = Hop q (Hop p f) := by
  refine Lp.ext ?_
  filter_upwards [Hop_ae p (Hop q f), Hop_ae q (Hop p f), ae_restrict_of_ae (heckeOp_ae p (E_Hop q f)),
    ae_restrict_of_ae (heckeOp_ae q (E_Hop p f))] with z a b c d
  rw [a, b, c, d, heckeOp_comm (odd_E f).per]

end RH.BilliardBound
