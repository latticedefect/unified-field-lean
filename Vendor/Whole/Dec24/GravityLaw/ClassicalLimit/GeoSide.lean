import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.CuspTerm
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.OrbitSum

/-!
# The trace formula for a point-pair kernel

`trace_kernel`: for a continuous `k` of compact support whose transform is summable over the waves,

`∑_j hsel k s_j = (π/6) k(0) + rotations + ∑_{O, r} (−1)^{(r+1)n} ℓ(O) abel k(ℓ)/(e^{ℓ/2} − δ e^{−ℓ/2}) + cuspT k`.

The left side is the trace over the odd waves; the right side is the integral of the folded kernel along the diagonal, class by
class.

On the proof path: this is the trace formula of the table before the terms are written in the test function `h`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real ENNReal ComplexConjugate
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis

variable {k : ℝ → ℝ} {R : ℝ}

/-! ## A sum of integrable functions -/

theorem integrable_tsum' {ι X : Type} [Countable ι] [MeasurableSpace X] {μ : Measure X} {f : ι → X → ℂ} (hm : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (f i) μ) (hs : Summable fun i => ∫ x, ‖f i x‖ ∂μ) :
    Integrable (fun x => ∑' i, f i x) μ ∧ ∫ x, ∑' i, f i x ∂μ = ∑' i, ∫ x, f i x ∂μ := by
  refine ⟨⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩, (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq.symm⟩
  have h1 : ∑' i, ∫⁻ x, ‖f i x‖ₑ ∂μ ≠ ⊤ := by
    have h2 : ∀ i, ∫⁻ x, ‖f i x‖ₑ ∂μ = ENNReal.ofReal (∫ x, ‖f i x‖ ∂μ) := fun i => by
      rw [ofReal_integral_norm_eq_lintegral_enorm (hi i)]
    simp_rw [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  rw [← lintegral_tsum fun i => (hm i).enorm.aemeasurable] at h1
  exact lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) h1.lt_top

/-- The term of `γ`. -/
def fk (k : ℝ → ℝ) (z : ℍ) (γ : BilliardBound.W) : ℂ := (chi γ : ℂ) * (k (uu z (γ • z : ℍ)) : ℂ)

/-- The term of `γ` below `Y`. -/
def fkY (k : ℝ → ℝ) (Y : ℝ) (z : ℍ) (γ : BilliardBound.W) : ℂ := (chi γ : ℂ) * fYk k Y z γ

theorem chi_conj (g γ : BilliardBound.W) : chi (g * γ * g⁻¹) = chi γ := by
  have h1 : chi g * chi g⁻¹ = 1 := by rw [← chi_mul, mul_inv_cancel, chi_one]
  rw [chi_mul, chi_mul]; linear_combination chi γ * h1

theorem fk_inv (g : BilliardBound.W) (z : ℍ) (γ : BilliardBound.W) : fk k (g • z) (g * γ * g⁻¹) = fk k z γ := by
  rw [fk, fk, chi_conj]
  have e : (g * γ * g⁻¹) • g • z = g • γ • z := by rw [smul_smul, smul_smul]; congr 1; group
  rw [e, uu_smul]

theorem fkY_inv (Y : ℝ) (g : BilliardBound.W) (z : ℍ) (γ : BilliardBound.W) : fkY k Y (g • z) (g * γ * g⁻¹) = fkY k Y z γ := by
  rw [fkY, fkY, chi_conj, fYk, fYk]
  congr 1
  have e : (g * γ * g⁻¹) • g • z = g • γ • z := by rw [smul_smul, smul_smul]; congr 1; group
  by_cases h : z ∈ VY Y
  · rw [indicator_of_mem h, indicator_of_mem ((VY_inv Y g z).2 h), e, uu_smul]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((VY_inv Y g z).1 h')]

theorem Prf.continuous_fk (hk : Prf k R) (γ : BilliardBound.W) : Continuous fun z => fk k z γ :=
  continuous_const.mul (Complex.continuous_ofReal.comp (hk.cont.comp (continuous_uu.comp (continuous_id.prodMk (continuous_const_smul γ)))))

theorem Prf.measurable_fkY (hk : Prf k R) (Y : ℝ) (γ : BilliardBound.W) : Measurable fun z => fkY k Y z γ := by
  refine measurable_const.mul (Measurable.indicator ?_ (measurableSet_VY Y))
  exact (Complex.continuous_ofReal.comp (hk.cont.comp (continuous_uu.comp (continuous_id.prodMk (continuous_const_smul γ))))).measurable

/-- The sum over a set of classes. -/
def KS (S : InvSet) (f : ℍ → BilliardBound.W → ℂ) (z : ℍ) : ℂ := ∑' σ : Cls S, f z σ.val

/-- **A family of classes over the table.** -/
theorem family {S : InvSet} {ι : Type} [Countable ι] {rep : ι → Cls S} {D : ι → Set ℍ} (h : ClassData rep D) {f : ℍ → BilliardBound.W → ℂ}
    (hm : ∀ γ, Measurable fun z => f z γ)
    (hf : ∀ (g : BilliardBound.W) z γ, f (g • z) (g * γ * g⁻¹) = f z γ) (hi : ∀ i, IntegrableOn (fun z => f z (rep i).val) (D i))
    (hs : Summable fun i => ∫ z in D i, ‖f z (rep i).val‖) :
    IntegrableOn (KS S f) tile ∧ ∫ z in tile, KS S f z = ∑' i, ∫ z in D i, f z (rep i).val := by
  obtain ⟨h1, h2, h3⟩ := unfold_classes h hf hi hs
  obtain ⟨h4, h5⟩ := integrable_tsum' (fun σ : Cls S => hm σ.val) h1 h2
  exact ⟨h4, h5.trans h3⟩

/-! ## The five families -/

theorem Prf.abs (hk : Prf k R) : Prf (fun u => |k u|) R := ⟨hk.cont.abs, fun u hu => by rw [hk.zero u hu, abs_zero]⟩

theorem chi_repH (p : OrbT × ℕ) : (chi (repH p).val : ℝ) = sgnT p.1 (p.2 + 1) := by
  show chi (wr (CG (xO p.1) ^ (p.2 + 1))) = _
  rw [chi_wr, sgnT_eq, epsT, Units.val_pow_eq_pow_val, Matrix.det_pow]; push_cast; rfl

theorem norm_chi_mul (γ : BilliardBound.W) (x : ℂ) : ‖(chi γ : ℂ) * x‖ = ‖x‖ := by rw [norm_mul, norm_chi, one_mul]

theorem fam_hyp (hk : Prf k R) : IntegrableOn (KS (mkInv pHyp) (fk k)) tile ∧
    ∫ z in tile, KS (mkInv pHyp) (fk k) z = ((∑' p : OrbT × ℕ, sgnT p.1 (p.2 + 1) * orbW p * abel k (ellO p) : ℝ) : ℂ) := by
  have h1 : ∀ p : OrbT × ℕ, ∫ z in DO p, ‖fk k z (repH p).val‖ = orbW p * abel (fun u => |k u|) (ellO p) := fun p => by
    have h := (orb_int hk.abs p).2
    have e : ∀ z : ℍ, ‖fk k z (repH p).val‖ = |k (uu z ((repH p).val • z : ℍ))| := fun z => by
      rw [fk, norm_chi_mul, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [e]
    rw [integral_complex_ofReal, Complex.ofReal_inj] at h
    rw [h, orbW]; unfold ellO; ring
  -- finitely many are not zero, and in any case the sum converges
  obtain ⟨M, hM⟩ := (hk.abs.abel_compact.isCompact_range (hk.abs.continuous_abel)).isBounded.exists_norm_le
  have hdom : ∀ t : ℝ, |abel (fun u => |k u|) t| ≤ M * Real.exp (|R| + 1) * Real.exp (-((1 / 2 + 1 / 2) * |t|)) := fun t => by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ ⟨t, rfl⟩)
    rcases le_or_gt |t| (|R| + 1) with ht | ht
    · refine (hM _ ⟨t, rfl⟩).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hM0 (Real.one_le_exp (by linarith))
    · rw [hk.abs.abel_zero (by linarith) (by linarith [abs_nonneg R]), abs_zero]; positivity
  have hs : Summable fun p : OrbT × ℕ => ∫ z in DO p, ‖fk k z (repH p).val‖ := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) (fun p => ?_)
      ((summable_orbW (by norm_num : (0 : ℝ) < 1 / 2)).mul_left (M * Real.exp (|R| + 1)))
    rw [h1]
    have h2 := (le_abs_self _).trans (hdom (ellO p))
    rw [abs_of_pos (ellO_pos p)] at h2
    calc _ ≤ orbW p * (M * Real.exp (|R| + 1) * Real.exp (-((1 / 2 + 1 / 2) * ellO p))) := mul_le_mul_of_nonneg_left h2 (orbW_pos p).le
      _ = _ := by ring
  obtain ⟨f1, f2⟩ := family cd_hyp (fun γ => (hk.continuous_fk γ).measurable) fk_inv
    (fun p => (orb_int hk p).1.const_mul _) hs
  refine ⟨f1, f2.trans ?_⟩
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  unfold fk
  rw [integral_const_mul, (orb_int hk p).2, chi_repH, orbW]
  unfold ellO
  push_cast; ring

theorem fam_ell2 (hk : Prf k R) : IntegrableOn (KS (mkInv pE2) (fk k)) tile ∧
    ∫ z in tile, KS (mkInv pE2) (fk k) z = ((∫ u : ℝ, abel k u / (16 * Real.cosh (u / 2)) : ℝ) : ℂ) := by
  have hc : chi (repE2 ()).val = 1 := by
    show chi (wr S0) = 1
    rw [chi_wr]; simp [S0, Matrix.det_fin_two]
  obtain ⟨f1, f2⟩ := family cd_ell2 (fun γ => (hk.continuous_fk γ).measurable) fk_inv
    (fun _ => (ell2_int hk).1.const_mul _) (Summable.of_finite)
  refine ⟨f1, f2.trans ?_⟩
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  unfold fk
  rw [integral_const_mul, hc]
  have := (ell2_int hk).2
  show ((1 : ℝ) : ℂ) * ∫ z in DQ, (k (uu z (wr S0 • z : ℍ)) : ℂ) = _
  rw [this]; simp

theorem fam_ell3 (hk : Prf k R) : IntegrableOn (KS (mkInv pE3) (fk k)) tile ∧
    ∫ z in tile, KS (mkInv pE3) (fk k) z = ((1 / 3 * ∫ u : ℝ, abel k u * Real.cosh (u / 2) / (3 + 4 * Real.sinh (u / 2) ^ 2) : ℝ) : ℂ) := by
  have hc : chi (repE3 ()).val = 1 := by
    show chi (wr U0) = 1
    rw [chi_wr]; simp [U0, Matrix.det_fin_two]
  obtain ⟨f1, f2⟩ := family cd_ell3 (fun γ => (hk.continuous_fk γ).measurable) fk_inv
    (fun _ => (ell3_int hk).1.const_mul _) (Summable.of_finite)
  refine ⟨f1, f2.trans ?_⟩
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  unfold fk
  rw [integral_const_mul, hc]
  have := (ell3_int hk).2
  show ((1 : ℝ) : ℂ) * ∫ z in DT, (k (uu z (wr U0 • z : ℍ)) : ℂ) = _
  rw [this]; simp

theorem fam_par (hk : Prf k R) {Y : ℝ} (hY : Big R Y) : IntegrableOn (KS (mkInv pPar) (fkY k Y)) tile ∧
    ∫ z in tile, KS (mkInv pPar) (fkY k Y) z = ((cuspY k Y : ℝ) : ℂ) := by
  have hc : ∀ n, chi (repPar n).val = 1 := fun n => by
    show chi (wr (Tm (n + 1))) = 1
    rw [chi_wr]; simp [Tm, Matrix.det_fin_two]
  have hs : Summable fun n : ℕ => ∫ z in DP, ‖fkY k Y z (repPar n).val‖ := by
    refine (cuspY_eq hk hY).2.1.congr fun n => ?_
    have h := (par_int hk.abs hY n).2
    have e : ∀ z : ℍ, (fYk (fun u => |k u|) Y z (repPar n).val) = ((‖fkY k Y z (repPar n).val‖ : ℝ) : ℂ) := fun z => by
      rw [fkY, norm_chi_mul, fYk, fYk]
      by_cases hz : z ∈ VY Y
      · rw [indicator_of_mem hz, indicator_of_mem hz, Complex.norm_real, Real.norm_eq_abs]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
    simp_rw [e] at h
    rw [integral_complex_ofReal, Complex.ofReal_inj] at h
    exact h.symm
  obtain ⟨f1, f2⟩ := family cd_par (fun γ => hk.measurable_fkY Y γ) (fkY_inv Y) (fun n => (par_int hk hY n).1.const_mul _) hs
  refine ⟨f1, f2.trans ?_⟩
  rw [cuspY, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  unfold fkY
  rw [integral_const_mul, (par_int hk hY n).2, hc]; simp

theorem fam_ref (hk : Prf k R) {Y : ℝ} (hY : Big R Y) : IntegrableOn (KS (mkInv pRef) (fkY k Y)) tile ∧
    ∫ z in tile, KS (mkInv pRef) (fkY k Y) z = -((∫ t, Fw k t * ((Real.log Y + hl t : ℝ) : ℂ)) +
      ∫ t, Fw k t * ((Real.log Y + Real.log 2 + hl t : ℝ) : ℂ)) := by
  have hc : ∀ i, chi (repRef i).val = -1 := fun i => by
    cases i
    · show chi (wr JZ) = -1
      rw [chi_wr]; simp [JZ, Matrix.det_fin_two]
    · show chi (wr J1) = -1
      rw [chi_wr]; simp [J1, Matrix.det_fin_two]
  have hi : ∀ i, IntegrableOn (fun z => fkY k Y z (repRef i).val) (cond i DH DQ) := fun i => by
    cases i
    · exact (ref0_int hk hY).1.const_mul _
    · exact (ref1_int hk hY).1.const_mul _
  obtain ⟨f1, f2⟩ := family cd_ref (fun γ => hk.measurable_fkY Y γ) (fkY_inv Y) hi (Summable.of_finite)
  refine ⟨f1, f2.trans ?_⟩
  rw [tsum_fintype, Fintype.sum_bool]
  unfold fkY
  rw [integral_const_mul, integral_const_mul, hc, hc]
  show ((-1 : ℝ) : ℂ) * (∫ z in DH, fYk k Y z (repRef true).val) + ((-1 : ℝ) : ℂ) * (∫ z in DQ, fYk k Y z (repRef false).val) = _
  rw [(ref1_int hk hY).2, (ref0_int hk hY).2]
  push_cast; ring

/-! ## Every element is in one family -/

theorem mem_mkInv {p : ℤ → ℤ → Prop} (hp : ∀ t d, p (-t) d → p t d) (A : G2) :
    wr A ∈ (mkInv p).car ↔ p A.val.trace A.val.det ∧ wr A ≠ 1 := by
  constructor
  · rintro ⟨B, hB, h, h1⟩
    refine ⟨?_, h1⟩
    rcases wr_eq hB with e | e
    · rw [← e]; exact h
    · rw [e, Units.val_neg, Matrix.trace_neg, Matrix.det_neg] at h
      exact hp _ _ (by simpa using h)
  · rintro ⟨h, h1⟩; exact ⟨A, rfl, h, h1⟩

/-- **The six families.** -/
theorem partition (F : BilliardBound.W → ℂ) (g : BilliardBound.W) : F g = ({1} : Set BilliardBound.W).indicator F g +
    ((mkInv pHyp).car.indicator F g + ((mkInv pE2).car.indicator F g + ((mkInv pE3).car.indicator F g +
      ((mkInv pPar).car.indicator F g + (mkInv pRef).car.indicator F g)))) := by
  obtain ⟨A, rfl⟩ := wr_surj g
  have m1 := mem_mkInv (p := pHyp) (fun t d h => by simpa [pHyp] using h) A
  have m2 := mem_mkInv (p := pE2) (fun t d h => by simpa [pE2] using h) A
  have m3 := mem_mkInv (p := pE3) (fun t d h => by simpa [pE3] using h) A
  have m4 := mem_mkInv (p := pPar) (fun t d h => by simpa [pPar] using h) A
  have m5 := mem_mkInv (p := pRef) (fun t d h => by simpa [pRef] using h) A
  by_cases h1 : wr A = 1
  · rw [indicator_of_mem (show wr A ∈ ({1} : Set BilliardBound.W) from h1), indicator_of_notMem fun h => (m1.1 h).2 h1,
      indicator_of_notMem fun h => (m2.1 h).2 h1, indicator_of_notMem fun h => (m3.1 h).2 h1, indicator_of_notMem fun h => (m4.1 h).2 h1,
      indicator_of_notMem fun h => (m5.1 h).2 h1]
    simp
  rw [indicator_of_notMem (show wr A ∉ ({1} : Set BilliardBound.W) from h1), zero_add]
  simp only [h1, not_false_eq_true, and_true, ne_eq] at m1 m2 m3 m4 m5
  generalize A.val.trace = t at *
  rcases det_cases A with hd | hd <;> rw [hd] at m1 m2 m3 m4 m5 <;> simp only [pHyp, pE2, pE3, pPar, pRef] at m1 m2 m3 m4 m5
  · have ht : t = 0 ∨ t ^ 2 = 1 ∨ t ^ 2 = 4 ∨ 4 < t ^ 2 := by
      have h2 := abs_nonneg t
      have h3 := sq_abs t
      rcases lt_or_ge |t| 3 with h | h
      · have : |t| = 0 ∨ |t| = 1 ∨ |t| = 2 := by omega
        rcases this with h | h | h
        · left; exact abs_eq_zero.1 h
        · right; left; rw [← h3, h]; norm_num
        · right; right; left; rw [← h3, h]; norm_num
      · right; right; right; nlinarith
    rcases ht with h | h | h | h
    · rw [indicator_of_notMem fun h' => by have := m1.1 h'; rw [h] at this; norm_num at this,
        indicator_of_mem (m2.2 ⟨h, trivial⟩), indicator_of_notMem fun h' => by have := m3.1 h'; rw [h] at this; norm_num at this,
        indicator_of_notMem fun h' => by have := m4.1 h'; rw [h] at this; norm_num at this,
        indicator_of_notMem fun h' => by have := m5.1 h'; norm_num at this]
      simp
    · have h0 : t ≠ 0 := fun h' => by rw [h'] at h; norm_num at h
      rw [indicator_of_notMem fun h' => by have := m1.1 h'; rw [h] at this; norm_num at this,
        indicator_of_notMem fun h' => h0 (m2.1 h').1, indicator_of_mem (m3.2 ⟨h, trivial⟩),
        indicator_of_notMem fun h' => by have := m4.1 h'; rw [h] at this; norm_num at this,
        indicator_of_notMem fun h' => by have := m5.1 h'; norm_num at this]
      simp
    · have h0 : t ≠ 0 := fun h' => by rw [h'] at h; norm_num at h
      rw [indicator_of_notMem fun h' => by have := m1.1 h'; rw [h] at this; norm_num at this,
        indicator_of_notMem fun h' => h0 (m2.1 h').1, indicator_of_notMem fun h' => by have := m3.1 h'; rw [h] at this; norm_num at this,
        indicator_of_mem (m4.2 ⟨h, trivial⟩), indicator_of_notMem fun h' => by have := m5.1 h'; norm_num at this]
      simp
    · have h0 : t ≠ 0 := fun h' => by rw [h'] at h; norm_num at h
      rw [indicator_of_mem (m1.2 (Or.inl ⟨trivial, h⟩)),
        indicator_of_notMem fun h' => h0 (m2.1 h').1, indicator_of_notMem fun h' => by have := (m3.1 h').1; omega,
        indicator_of_notMem fun h' => by have := (m4.1 h').1; omega, indicator_of_notMem fun h' => by have := m5.1 h'; norm_num at this]
      simp
  · by_cases h : t = 0
    · rw [indicator_of_notMem fun h' => by have := m1.1 h'; rw [h] at this; norm_num at this,
        indicator_of_notMem fun h' => by have := m2.1 h'; norm_num at this, indicator_of_notMem fun h' => by have := m3.1 h'; norm_num at this,
        indicator_of_notMem fun h' => by have := m4.1 h'; norm_num at this, indicator_of_mem (m5.2 ⟨h, trivial⟩)]
      simp
    · rw [indicator_of_mem (m1.2 (Or.inr ⟨trivial, h⟩)),
        indicator_of_notMem fun h' => by have := m2.1 h'; norm_num at this, indicator_of_notMem fun h' => by have := m3.1 h'; norm_num at this,
        indicator_of_notMem fun h' => by have := m4.1 h'; norm_num at this, indicator_of_notMem fun h' => h (m5.1 h').1]
      simp

theorem KS_eq (S : InvSet) (f : ℍ → BilliardBound.W → ℂ) (z : ℍ) : KS S f z = ∑' g, S.car.indicator (f z) g := by
  let e : Cls S ≃ S.car := ⟨fun σ => ⟨σ.val, σ.mem⟩, fun g => ⟨g.1, g.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← tsum_subtype, ← e.tsum_eq]; rfl

theorem KS_fkY (S : InvSet) (k : ℝ → ℝ) (Y : ℝ) (z : ℍ) : KS S (fkY k Y) z = (VY Y).indicator (KS S (fk k)) z := by
  unfold KS fkY fYk
  by_cases h : z ∈ VY Y
  · rw [indicator_of_mem h]; exact tsum_congr fun σ => by rw [indicator_of_mem h]; rfl
  · rw [indicator_of_notMem h]
    simp [indicator_of_notMem h]

/-- The folded kernel on the diagonal, family by family. -/
theorem Kd_split (hk : Prf k R) {z : ℍ} (hz : z ∈ tile) : Kd k z = (k 0 : ℂ) + (KS (mkInv pHyp) (fk k) z +
    (KS (mkInv pE2) (fk k) z + (KS (mkInv pE3) (fk k) z + (KS (mkInv pPar) (fk k) z + KS (mkInv pRef) (fk k) z)))) := by
  obtain ⟨S, hS⟩ := exists_fin (isCompact_closedBall z (rad R))
  have h0 : ∀ g ∉ S, fk k z g = 0 := fun g hg => by
    rw [fk, hk.supp z (g • z) fun h => hg (hS z hz g h), mul_zero]
  have hs : ∀ A : Set BilliardBound.W, Summable fun g => A.indicator (fk k z) g := fun A =>
    (hasSum_sum_of_ne_finset_zero (s := S) fun g hg => by
      by_cases h : g ∈ A
      · rw [indicator_of_mem h, h0 g hg]
      · rw [indicator_of_notMem h]).summable
  have h1 : Kd k z = ∑' g, fk k z g := rfl
  have h2 : ∑' g, ({1} : Set BilliardBound.W).indicator (fk k z) g = (k 0 : ℂ) := by
    rw [tsum_eq_single 1 fun g hg => indicator_of_notMem (by simpa using hg) _, indicator_of_mem (mem_singleton _), fk, chi_one, one_smul,
      uu_self]
    simp
  rw [h1, tsum_congr (partition (fk k z)), (hs _).tsum_add ((hs _).add ((hs _).add ((hs _).add ((hs _).add (hs _))))),
    (hs _).tsum_add ((hs _).add ((hs _).add ((hs _).add (hs _)))), (hs _).tsum_add ((hs _).add ((hs _).add (hs _))),
    (hs _).tsum_add ((hs _).add (hs _)), (hs _).tsum_add (hs _), h2]
  simp only [KS_eq]

/-- The two rotation terms, the orbit term and the cusp term of a profile. -/
def geoK (k : ℝ → ℝ) : ℝ := π / 6 * k 0 + (∫ u : ℝ, abel k u / (16 * Real.cosh (u / 2))) +
  (1 / 3 * ∫ u : ℝ, abel k u * Real.cosh (u / 2) / (3 + 4 * Real.sinh (u / 2) ^ 2)) +
  (∑' p : OrbT × ℕ, sgnT p.1 (p.2 + 1) * orbW p * abel k (ellO p)) + cuspT k

/-- **The integral of the folded kernel along the diagonal.** -/
theorem integral_Kd (hk : Prf k R) (hK : IntegrableOn (Kd k) tile) : ∫ z in tile, Kd k z = ((geoK k : ℝ) : ℂ) := by
  obtain ⟨a1, a2⟩ := fam_hyp hk
  obtain ⟨b1, b2⟩ := fam_ell2 hk
  obtain ⟨c1, c2⟩ := fam_ell3 hk
  have d1 : IntegrableOn (fun _ : ℍ => (k 0 : ℂ)) tile := integrable_const _
  have d2 : ∫ _ in tile, (k 0 : ℂ) = ((π / 6 * k 0 : ℝ) : ℂ) := by
    rw [setIntegral_const, WeylLaw.area_tile_real, Complex.real_smul]; push_cast; ring
  -- the cusp part
  set g0 : ℍ → ℂ := fun z => KS (mkInv pPar) (fk k) z + KS (mkInv pRef) (fk k) z with hg0
  have hsplit : ∀ z ∈ tile, g0 z = Kd k z - ((k 0 : ℂ) + (KS (mkInv pHyp) (fk k) z + (KS (mkInv pE2) (fk k) z + KS (mkInv pE3) (fk k) z))) :=
    fun z hz => by rw [Kd_split hk hz, hg0]; ring
  have e1 : IntegrableOn (fun z => (k 0 : ℂ) + (KS (mkInv pHyp) (fk k) z + (KS (mkInv pE2) (fk k) z + KS (mkInv pE3) (fk k) z))) tile :=
    d1.add (a1.add (b1.add c1))
  have hgi : IntegrableOn g0 tile := (hK.sub e1).congr_fun (fun z hz => (hsplit z hz).symm) measurableSet_tile
  have hlim : Tendsto (fun n : ℕ => ∫ z in tile, (VY (n : ℝ)).indicator g0 z) atTop (𝓝 (∫ z in tile, g0 z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖g0 z‖) (fun n => ?_) hgi.norm (fun n => ?_) ?_
    · exact hgi.aestronglyMeasurable.indicator (measurableSet_VY _)
    · exact ae_of_all _ fun z => norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_tile] with z hz
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (max 2 z.im)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [indicator_of_mem ((tile_VY ((le_max_left _ _).trans (hN.trans h1)) hz).2 ((le_max_right _ _).trans (hN.trans h1)))]
  have hval : ∀ᶠ n : ℕ in atTop, ((cuspY k n : ℝ) : ℂ) - ((∫ t, Fw k t * ((Real.log n + hl t : ℝ) : ℂ)) +
      ∫ t, Fw k t * ((Real.log n + Real.log 2 + hl t : ℝ) : ℂ)) = ∫ z in tile, (VY (n : ℝ)).indicator g0 z := by
    obtain ⟨N, hN⟩ := exists_nat_ge (|R| + 4)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h3 := abs_nonneg R
    have hB : Big R (n : ℝ) := ⟨by linarith, by nlinarith⟩
    obtain ⟨p1, p2⟩ := fam_par hk hB
    obtain ⟨r1, r2⟩ := fam_ref hk hB
    have h4 : ∀ z, (VY (n : ℝ)).indicator g0 z = KS (mkInv pPar) (fkY k n) z + KS (mkInv pRef) (fkY k n) z := fun z => by
      rw [KS_fkY, KS_fkY]
      by_cases h : z ∈ VY (n : ℝ)
      · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h, add_zero]
    simp_rw [h4]
    rw [integral_add p1 r1, p2, r2]; ring
  have hg0v := tendsto_nhds_unique hlim ((cusp_limit hk).congr' hval)
  have h5 : ∫ z in tile, Kd k z = ∫ z in tile, (((k 0 : ℂ) + (KS (mkInv pHyp) (fk k) z + (KS (mkInv pE2) (fk k) z + KS (mkInv pE3) (fk k) z))) + g0 z) :=
    setIntegral_congr_fun measurableSet_tile fun z hz => by simp only [hsplit z hz]; ring
  have b3 : IntegrableOn (fun z => KS (mkInv pE2) (fk k) z + KS (mkInv pE3) (fk k) z) tile := b1.add c1
  have b4 : IntegrableOn (fun z => KS (mkInv pHyp) (fk k) z + (KS (mkInv pE2) (fk k) z + KS (mkInv pE3) (fk k) z)) tile := a1.add b3
  have i1 := integral_add b1 c1
  have i2 := integral_add a1 b3
  have i3 := integral_add d1 b4
  rw [h5, integral_add e1 hgi, i3, i2, i1, d2, a2, b2, c2, hg0v, geoK]
  push_cast; ring

/-- **The trace formula for a point-pair kernel.** -/
theorem trace_kernel {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ} (hb : IsWaveBasis b ψ s lam)
    (hk : Prf k R) (hsum : Summable fun j => ‖hsel k (s j)‖) : ∑' j, hsel k (s j) = ((geoK k : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := pretrace hb hk hsum
  rw [integral_Kd hk h1] at h2
  have h3 := congrArg conj h2
  rw [Complex.conj_ofReal, Complex.conj_tsum] at h3
  rw [h3]
  exact tsum_congr fun j => (Complex.conj_conj _).symm

end RH.GravityLaw.ClassicalLimit
