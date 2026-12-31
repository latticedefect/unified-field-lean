import Vendor.Whole.Dec30.EinsteinLimit.VacBond

/-!
# The momentum of a state on the form domain

For section 0 of `VACUUM.md`. `momQ` is continuous on the form domain (`continuous_momQ`), and on a function of the core it is `Im ∫ F̄ DF(S)`, `S_j` the step from the point `j` to the next (`momQ_toQ`). `exists_core_near`: a function of the core near a vector of the form domain in norm, energy and momentum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction


/-! ## Assembly 1: the momentum on the form domain -/

section mom

variable {N : ℕ}

theorem abs_dB_self_le (j : Fin N) (v : ℂ) (hv : v = 1 ∨ v = Complex.I) (z : Fin N → ℍ) : |dB j j v z| ≤ 2 * ManyPoints.gap j z := by
  have hg : 0 ≤ ManyPoints.gap j z := dist_nonneg
  by_cases hj : finRotate N j = j
  · have h0 : ∀ u : Fin N → ℂ, fderiv ℝ (sB j) (cz z) u = 0 := fun u => by
      have : sB j = fun _ : Fin N → ℂ => (0 : ℝ) := funext fun ζ => by
        rw [sB, hj]
        simp only [sqd]
        have : cc (ζ j, ζ j) = 1 := by simp [cc]
        rw [this]; simp
      rw [this]; simp
    rw [dB, h0, mul_zero, abs_zero]; positivity
  · have h := dB_near hj (Or.inl rfl) z
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rcases hv with rfl | rfl
    · nlinarith [sq_nonneg (dB j j Complex.I z)]
    · nlinarith [sq_nonneg (dB j j 1 z)]

/-- The derivative of the bond times a vector of the form domain is a state. -/
theorem memLp_step (j : Fin N) (v : ℂ) (hv : v = 1 ∨ v = Complex.I) (q : QN N) : MemLp (fun z => (dB j j v z : ℂ) * (q : GS N) none z) 2 (muN N) := by
  refine MemLp.of_le_mul (g := fun z => ((ManyPoints.gap j z : ℝ) : ℂ) * (q : GS N) none z) (c := 2) (memLp_couple q j) ((Complex.continuous_ofReal.comp (continuous_dB j j v)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (ae_of_all _ fun z => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ ManyPoints.gap j z from dist_nonneg), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_dB_self_le j v hv z) (norm_nonneg _)

/-- The step as an operator from the form domain. -/
def stepL (j : Fin N) (v : ℂ) (hv : v = 1 ∨ v = Complex.I) : QN N →L[ℂ] HN N :=
  LinearMap.mkContinuous
    { toFun := fun q => (memLp_step j v hv q).toLp _
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add ((p : GS N) none) ((q : GS N) none)] with z h
        rw [show ((p + q : QN N) : GS N) none = (p : GS N) none + (q : GS N) none from rfl, h, Pi.add_apply, Pi.add_apply]; ring
      map_smul' := fun a q => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a ((q : GS N) none)] with z h
        rw [show ((a • q : QN N) : GS N) none = a • (q : GS N) none from rfl, h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring } 2 fun q => by
    have h1 : ‖(memLp_step j v hv q).toLp _‖ ≤ 2 * ‖couple j q‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_step j v hv q).coeFn_toLp, (memLp_couple q j).coeFn_toLp] with z a b
      rw [a, show couple j q z = ((ManyPoints.gap j z : ℝ) : ℂ) * (q : GS N) none z from b, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ ManyPoints.gap j z from dist_nonneg), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_dB_self_le j v hv z) (norm_nonneg _)
    have h2 : ‖couple j q‖ ≤ 1 * ‖q‖ := (couple j).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) q
    exact h1.trans (by linarith)

theorem momQ_eq (q : QN N) : momQ q = -(1 / 2) * ∑ j, (⟪stepL j 1 (Or.inl rfl) q, (q : GS N) (some (j, true))⟫_ℂ + ⟪stepL j Complex.I (Or.inr rfl) q, (q : GS N) (some (j, false))⟫_ℂ).im := by
  rw [momQ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have e : ∀ (v : ℂ) (hv : v = 1 ∨ v = Complex.I) (c : Comp N), ⟪stepL j v hv q, (q : GS N) c⟫_ℂ = ∫ z, conj ((q : GS N) none z) * ((dB j j v z : ℂ) * (q : GS N) c z) ∂muN N ∧ Integrable (fun z => conj ((q : GS N) none z) * ((dB j j v z : ℂ) * (q : GS N) c z)) (muN N) := fun v hv c => by
    have h1 : ∀ᵐ z ∂muN N, conj (stepL j v hv q z) * (q : GS N) c z = conj ((q : GS N) none z) * ((dB j j v z : ℂ) * (q : GS N) c z) := by
      filter_upwards [(memLp_step j v hv q).coeFn_toLp] with z a
      rw [show stepL j v hv q z = _ from a, map_mul, Complex.conj_ofReal]; ring
    refine ⟨(Current.inner_ae (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)).trans (integral_congr_ae h1), ?_⟩
    exact ((Lp.memLp (stepL j v hv q)).star.integrable_mul (Lp.memLp ((q : GS N) c))).congr h1
  rw [(e 1 (Or.inl rfl) _).1, (e Complex.I (Or.inr rfl) _).1, ← integral_add (e 1 (Or.inl rfl) _).2 (e Complex.I (Or.inr rfl) _).2]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)

theorem continuous_momQ : Continuous (momQ (N := N)) := by
  rw [show momQ (N := N) = _ from funext momQ_eq]
  have hc : ∀ c : Comp N, Continuous fun q : QN N => (q : GS N) c := fun c => (gradC c).continuous
  exact continuous_const.mul (continuous_finsetSum _ fun j _ => Complex.continuous_im.comp (((stepL j 1 (Or.inl rfl)).continuous.inner (hc _)).add ((stepL j Complex.I (Or.inr rfl)).continuous.inner (hc _))))

theorem continuous_energyN (ε : ℝ) : Continuous (energyN N ε) := by
  have h : energyN N ε = fun q => (⟪q, formM N ε q⟫_ℂ).re - ‖embN N q‖ ^ 2 := funext fun q => (re_inner_formM N ε q).symm
  rw [h]
  exact (Complex.continuous_re.comp (continuous_id.inner (formM N ε).continuous)).sub ((embN N).continuous.norm.pow 2)

/-- **A function of the core near a vector of the form domain**, in norm, energy and momentum. -/
theorem exists_core_near (q : QN N) (ε A B : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ F : Core N, ‖cv none F - embN N q‖ ≤ δ ∧ |A * energyN N ε (toQ F) - A * energyN N ε q| ≤ δ ∧ |B * momQ (toQ F) - B * momQ q| ≤ δ := by
  have hd : q ∈ closure (range (toQ (N := N))) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    have h1 : (q : GS N) ∈ closure (range (gr (N := N))) := q.2
    obtain ⟨_, ⟨F, rfl⟩, h2⟩ := Metric.mem_closure_iff.1 h1 r hr
    exact ⟨toQ F, ⟨F, rfl⟩, h2⟩
  have c1 : ContinuousAt (fun p : QN N => ‖embN N p - embN N q‖) q := (((embN N).continuous.sub continuous_const).norm).continuousAt
  have c2 : ContinuousAt (fun p : QN N => |A * energyN N ε p - A * energyN N ε q|) q := (((continuous_const.mul (continuous_energyN ε)).sub continuous_const).abs).continuousAt
  have c3 : ContinuousAt (fun p : QN N => |B * momQ p - B * momQ q|) q := (((continuous_const.mul continuous_momQ).sub continuous_const).abs).continuousAt
  have e1 : ∀ᶠ p in 𝓝 q, ‖embN N p - embN N q‖ < δ := c1.eventually (gt_mem_nhds (by simpa using hδ))
  have e2 : ∀ᶠ p in 𝓝 q, |A * energyN N ε p - A * energyN N ε q| < δ := c2.eventually (gt_mem_nhds (by simpa using hδ))
  have e3 : ∀ᶠ p in 𝓝 q, |B * momQ p - B * momQ q| < δ := c3.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨p, ⟨h1, h2, h3⟩, F, rfl⟩ := mem_closure_iff_nhds.1 hd _ (e1.and (e2.and e3))
  exact ⟨F, h1.le, h2.le, h3.le⟩

/-- The step from each point to the next. -/
def stepF (z : Fin N → ℍ) (j : Fin N) : ℂ := lf (z j) ((z (finRotate N j) : ℂ) - z j)

/-- **The momentum of a function of the core**: its current along the steps. -/
theorem momQ_toQ (hN : ∀ j : Fin N, finRotate N j ≠ j) (F : Core N) : Integrable (fun z => conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (stepF z)) (muN N) ∧ momQ (toQ F) = (∫ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (stepF z) ∂muN N).im := by
  have cF := IsCore.c1 F.2
  have e1 : ∀ j, ∀ᵐ z ∂muN N, conj ((toQ F : GS N) none z) * ((dB j j 1 z : ℂ) * (toQ F : GS N) (some (j, true)) z + (dB j j Complex.I z : ℂ) * (toQ F : GS N) (some (j, false)) z) =
      -2 * (conj (F.1 (cz z)) * ((stepF z j).re • fderiv ℝ F.1 (cz z) (Pi.single j 1) + (stepF z j).im • fderiv ℝ F.1 (cz z) (Pi.single j Complex.I))) := fun j => by
    filter_upwards [cv_ae none F, cv_ae (some (j, true)) F, cv_ae (some (j, false)) F] with z a b c
    have hy : ((z j).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (z j).im_pos.ne'
    rw [show (toQ F : GS N) none z = F.1 (cz z) from a, show (toQ F : GS N) (some (j, true)) z = Dx j F.1 z from b, show (toQ F : GS N) (some (j, false)) z = Dy j F.1 z from c, Dx_eq cF, Dy_eq cF, (dB_lf (hN j) z).1, (dB_lf (hN j) z).2,
      show lf (z j) ((z (finRotate N j) : ℂ) - z j) = stepF z j from rfl, Complex.real_smul, Complex.real_smul]
    push_cast
    field_simp
    ring
  have i1 : ∀ j, Integrable (fun z => conj ((toQ F : GS N) none z) * ((dB j j 1 z : ℂ) * (toQ F : GS N) (some (j, true)) z + (dB j j Complex.I z : ℂ) * (toQ F : GS N) (some (j, false)) z)) (muN N) := fun j => by
    have e : ∀ (v : ℂ) (hv : v = 1 ∨ v = Complex.I) (c : Comp N), Integrable (fun z => conj ((toQ F : GS N) none z) * ((dB j j v z : ℂ) * (toQ F : GS N) c z)) (muN N) := fun v hv c => by
      refine ((Lp.memLp (stepL j v hv (toQ F))).star.integrable_mul (Lp.memLp ((toQ F : GS N) c))).congr ?_
      filter_upwards [(memLp_step j v hv (toQ F)).coeFn_toLp] with z a
      show conj (stepL j v hv (toQ F) z) * _ = _
      rw [show stepL j v hv (toQ F) z = _ from a, map_mul, Complex.conj_ofReal]; ring
    exact ((e 1 (Or.inl rfl) _).add (e Complex.I (Or.inr rfl) _)).congr (ae_of_all _ fun z => (mul_add _ _ _).symm)
  have i2 : ∀ j, Integrable (fun z => conj (F.1 (cz z)) * ((stepF z j).re • fderiv ℝ F.1 (cz z) (Pi.single j 1) + (stepF z j).im • fderiv ℝ F.1 (cz z) (Pi.single j Complex.I))) (muN N) := fun j => by
    refine (((i1 j).congr (e1 j)).const_mul (-(1 / 2))).congr (ae_of_all _ fun z => ?_)
    simp only; ring
  have e2 : ∀ z, conj (F.1 (cz z)) * fderiv ℝ F.1 (cz z) (stepF z) = ∑ j, conj (F.1 (cz z)) * ((stepF z j).re • fderiv ℝ F.1 (cz z) (Pi.single j 1) + (stepF z j).im • fderiv ℝ F.1 (cz z) (Pi.single j Complex.I)) := fun z => by
    rw [Fac.fderiv_split, Finset.mul_sum]
  simp only [e2]
  refine ⟨integrable_finsetSum _ fun j _ => i2 j, ?_⟩
  rw [integral_finsetSum _ fun j _ => i2 j, Complex.im_sum, momQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_congr_ae (e1 j), integral_const_mul]
  have : ((-2 : ℂ) * ∫ z, conj (F.1 (cz z)) * ((stepF z j).re • fderiv ℝ F.1 (cz z) (Pi.single j 1) + (stepF z j).im • fderiv ℝ F.1 (cz z) (Pi.single j Complex.I)) ∂muN N).im = -2 * (∫ z, conj (F.1 (cz z)) * ((stepF z j).re • fderiv ℝ F.1 (cz z) (Pi.single j 1) + (stepF z j).im • fderiv ℝ F.1 (cz z) (Pi.single j Complex.I)) ∂muN N).im := by
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]
  rw [this]; ring

end mom

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_core_near
#print axioms RH.GravityLaw.EinsteinLimit.momQ_toQ
