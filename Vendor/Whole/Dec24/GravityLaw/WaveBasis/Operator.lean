import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Kernel

/-!
# The point-pair operators on `L²` of the table

For a profile `k`, `psi k f = ∫ E f(w) k(uu z w) dμ(w)` with `E f` the odd automorphic extension of `f`, and `Kop k f` is
`psi k f` on the tile.

* `Kop_symm`: it is symmetric. `norm_Kop_le`: its norm is at most the mass `∫ |k(uu z w)| dμ(w)` of its kernel.
* `Kop_Hop`: it commutes with every Hecke operator.
* `Kop_comm`: any two of them commute. `exists_swap`: a determinant-positive trace-zero matrix exchanges two given points of
  the half plane, so the convolution of two point-pair kernels is symmetric in the two kernels.
* `Lh_op`, `Lh_comm`: `y²(∂²/∂x² + ∂²/∂y²)` of `psi k f` is `psi (D k) f`, and it passes through the kernel onto a `C²`
  function.

On the proof path: a commuting family of symmetric operators whose common eigenvectors are the Hecke waves; used in
`RH.GravityLaw.WaveBasis.exists_good`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveBasis

open MeasureTheory Set UpperHalfPlane Topology Filter RH.BilliardBound

open scoped ENNReal ContDiff ComplexConjugate MatrixGroups

variable (k : Prof)

/-- The odd extension of `f`, smoothed by the kernel of profile `k`. -/
noncomputable def psi (k : Prof) (f : H) : ℂ → ℂ := op (Phi k) (E f)

theorem psi_smooth (f : H) (n : ℕ) : ContDiffOn ℝ n (psi k f) upper := op_contDiffOn (locInt_E f) n (good_Phi k)

theorem psi_add (f g : H) (z : ℍ) : psi k (f + g) z = psi k f z + psi k g z := by
  have hz := coe_mem_upper z
  rw [psi, op_congr (E_add f g), op, psi, psi, op, op,
    ← integral_add ((good_Phi k).integrable (locInt_E f) hz) ((good_Phi k).integrable (locInt_E g) hz)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [add_smul]

theorem psi_smul (c : ℂ) (f : H) (z : ℂ) : psi k (c • f) z = c * psi k f z := by
  rw [psi, op_congr (E_smul c f), op, psi, op, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul]
  ring

theorem Phi_inv (g : W) (z w : ℍ) : Phi k ((g • z : ℍ), (g • w : ℍ)) = Phi k (z, w) := by
  simp only [Phi, uu_smul]

/-- An odd function stays odd. -/
theorem op_odd {F : ℍ → ℂ} (hF : BilliardBound.Odd F) : BilliardBound.Odd fun z : ℍ => op (Phi k) F z := by
  intro g z
  simp only [op]
  rw [← integral_smul_eq_self (μ := volume) (fun w : ℍ => F w • Phi k ((g • z : ℍ), w)) (g := g),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hF g w, Phi_inv k, smul_eq_mul]
  ring

theorem psi_odd (f : H) : BilliardBound.Odd fun z : ℍ => psi k f z := op_odd k (odd_E f)

theorem psi_continuous (f : H) : Continuous fun z : ℍ => psi k f z := by
  rw [← continuousOn_univ]
  exact (psi_smooth k f 0).continuousOn.comp continuous_coe.continuousOn fun z _ => coe_mem_upper z

theorem psi_walls (f : H) : Walls (psi k f) := odd_walls (psi_odd k f)

theorem enorm_op_le (F : ℍ → ℂ) (z : ℂ) :
    ‖op (Phi k) F z‖ₑ ≤ ∫⁻ w : ℍ, ENNReal.ofReal |k.f (uu z w)| * ‖F w‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun w => ?_))
  rw [enorm_smul, mul_comm]
  congr 1
  rw [Phi, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

theorem psi_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, ∫⁻ z in tile, ‖psi k f z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := bound_tile k.cut
  refine ⟨C, hC, fun f => ?_⟩
  rw [← sq_E f]
  refine le_trans (lintegral_mono fun z => ?_) (h (E f) (measurable_E f) (odd_E f))
  gcongr
  exact enorm_op_le k _ _

theorem memLp_psi (f : H) : MemLp (fun z : ℍ => psi k f z) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨C, hC, h⟩ := psi_sq k
  exact memLp_of_sq (psi_continuous k f) (ne_top_of_le_ne_top (by finiteness) (h f))

/-! ## 3. The operator -/

/-- The point-pair operator of profile `k` on `H = L²(tile)`. -/
noncomputable def Kop (k : Prof) : H →L[ℂ] H :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (memLp_psi k f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => psi_add k f g z)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => psi_smul k c f z) } (by
    obtain ⟨C, hC, h⟩ := psi_sq k
    refine ⟨C.toReal, fun f => ?_⟩
    show ‖(memLp_psi k f).toLp _‖ ≤ _
    have h1 : ‖(memLp_psi k f).toLp _‖ₑ ≤ C * ‖f‖ₑ := by
      rw [Lp.enorm_toLp]
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [eLpNorm_sq, mul_pow]
      exact h f
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm] at h2)

theorem Kop_ae (f : H) : (Kop k f : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => psi k f z := (memLp_psi k f).coeFn_toLp

theorem E_Kop (f : H) : E (Kop k f) =ᵐ[volume] fun z => psi k f z := E_ae (psi_odd k f) (Kop_ae k f)

/-- The pairing of `psi k f` with `g` as a double integral, which folding makes symmetric. -/
theorem pair_symm (f g : H) :
    ∫ z in tile, E g z * conj (psi k f z) = ∫ z in tile, psi k g z * conj (E f z) := by
  let Φ : ℍ × ℍ → ℂ := fun p => E g p.1 * (conj (E f p.2) * Phi k (p.1, p.2))
  have hP : Measurable fun p : ℍ × ℍ => Phi k (p.1, p.2) :=
    (Complex.continuous_ofReal.comp (k.cut.1.comp continuous_uu)).measurable
  have hm : Measurable Φ := ((measurable_E g).comp measurable_fst).mul
    ((Complex.continuous_conj.measurable.comp ((measurable_E f).comp measurable_snd)).mul hP)
  have hconj : ∀ z w : ℂ, conj (Phi k (z, w)) = Phi k (z, w) := fun z w => Complex.conj_ofReal _
  have hi : ∀ (a : W) p, Φ (a • p) = Φ p := by
    intro a p
    show E g (a • p.1) * (conj (E f (a • p.2)) * Phi k ((a • p.1 : ℍ), (a • p.2 : ℍ))) = _
    rw [odd_E g, odd_E f, Phi_inv k, map_mul, Complex.conj_ofReal]
    linear_combination (E g p.1 * (conj (E f p.2) * Phi k (p.1, p.2))) * chi_sq' a
  have hint : IntegrableOn Φ (tile ×ˢ (univ : Set ℍ)) (volume.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hm.enorm.aemeasurable]
    obtain ⟨C, hC, h⟩ := bound_tile k.cut
    have h1 := h (E f) (measurable_E f) (odd_E f)
    rw [sq_E] at h1
    calc ∫⁻ z in tile, ∫⁻ w, ‖Φ (z, w)‖ₑ
        = ∫⁻ z in tile, ‖E g z‖ₑ * ∫⁻ w : ℍ, ENNReal.ofReal |k.f (uu z w)| * ‖E f w‖ₑ := by
          refine lintegral_congr fun z => ?_
          rw [← lintegral_const_mul]
          · refine lintegral_congr fun w => ?_
            simp only [Φ, enorm_mul]
            congr 1
            rw [mul_comm]
            congr 1
            · rw [Phi, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
            · rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
          · exact ((measurable_B k.cut).comp measurable_prodMk_left).mul (measurable_E f).enorm
      _ ≤ ∫⁻ z in tile, (‖E g z‖ₑ ^ 2 + (∫⁻ w : ℍ, ENNReal.ofReal |k.f (uu z w)| * ‖E f w‖ₑ) ^ 2) :=
          lintegral_mono fun z => mul_le_sq_add _ _
      _ = ‖g‖ₑ ^ 2 + ∫⁻ z in tile, (∫⁻ w : ℍ, ENNReal.ofReal |k.f (uu z w)| * ‖E f w‖ₑ) ^ 2 := by
          rw [lintegral_add_left ((measurable_E g).enorm.pow_const 2), sq_E]
      _ ≤ ‖g‖ₑ ^ 2 + C ^ 2 * ‖f‖ₑ ^ 2 := by gcongr
      _ < ⊤ := by finiteness
  have h := fold_integral hi hint
  have e1 : ∀ z : ℍ, ∫ w, Φ (z, w) = E g z * conj (psi k f z) := by
    intro z
    rw [psi, op, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Φ, smul_eq_mul, map_mul, hconj]
  have e2 : ∀ z : ℍ, ∫ w, Φ (w, z) = psi k g z * conj (E f z) := by
    intro z
    rw [psi, op, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Φ, smul_eq_mul, Phi_symm k (w : ℂ) z]
    ring
  simpa only [e1, e2] using h

/-- **The operator is symmetric.** -/
theorem Kop_symm (f g : H) : inner ℂ (Kop k f) g = inner ℂ f (Kop k g) := by
  rw [inner_eq _ _ (Kop_ae k f) (coe_ae_E g), inner_eq _ _ (coe_ae_E f) (Kop_ae k g)]
  exact pair_symm k f g


/-! ## The norm -/

/-- The operator's norm is at most the mass of its kernel. -/
theorem norm_Kop_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z : ℍ, ∫⁻ w : ℍ, ENNReal.ofReal |k.f (uu z w)| ≤ ENNReal.ofReal C)
    (f : H) : ‖Kop k f‖ ≤ C * ‖f‖ := by
  have h0 := schur (B := fun p => ENNReal.ofReal |k.f (uu p.1 p.2)|) (measurable_B k.cut)
    (fun g p => by show ENNReal.ofReal |k.f (uu (g • p.1 : ℍ) (g • p.2 : ℍ))| = _; rw [uu_smul])
    (fun z w => by simp only [uu_symm (z : ℂ) w]) hC (measurable_E f).enorm fun g z => (odd_E f).enorm g z
  rw [sq_E] at h0
  have h1 : ‖(memLp_psi k f).toLp _‖ₑ ≤ ENNReal.ofReal C * ‖f‖ₑ := by
    rw [Lp.enorm_toLp]
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [eLpNorm_sq, mul_pow]
    refine le_trans (lintegral_mono fun z => ?_) h0
    gcongr
    exact enorm_op_le k _ _
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [toReal_enorm, ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal hC0] at h2
  exact h2

/-! ## The Hecke operators -/

/-- **`T_p` commutes with every point-pair operator.** -/
theorem Kop_Hop (p : ℕ) [Fact p.Prime] (f : H) : Kop k (Hop p f) = Hop p (Kop k f) := by
  refine Lp.ext ?_
  have h1 : ∀ z : ℍ, psi k (Hop p f) z = heckeOp p (fun w : ℍ => psi k f w) z := by
    intro z
    have h := kernel_hecke p (k := fun u => ((k.f u : ℝ) : ℂ)) (fun G hG z => cut_integrable k.cut hG z) (locInt_E f) z
    rw [psi, op_congr (E_Hop p f)]
    simpa only [psi, op, Phi, smul_eq_mul] using h
  filter_upwards [Kop_ae k (Hop p f), Hop_ae p (Kop k f), ae_restrict_of_ae (heckeOp_ae p (E_Kop k f))] with z a b c
  rw [a, b, c, h1]

/-! ## The Laplacian -/

theorem Lh_op {F : ℍ → ℂ} (hF : LocInt F) (z : ℍ) : Lh (op (Phi k) F) z = op (Phi (D k)) F z := by
  rw [Lh, lapE_op (good_Phi k) hF (p := (z.re, z.im)) z.im_pos, ← integral_const_mul, op]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have h := lapE_Phi k w (p := (z.re, z.im)) z.im_pos
  rw [BilliardBound.coe_eq] at h
  simp only [Phi, smul_eq_mul] at h ⊢
  rw [← h]
  ring

theorem Lh_slice (z w : ℍ) : (w.im : ℂ) ^ 2 * lapE (fun ζ => Phi k (ζ, z)) (w.re, w.im) = Phi (D k) (z, w) := by
  have h := lapE_Phi k z (p := (w.re, w.im)) w.im_pos
  rw [BilliardBound.coe_eq, uu_symm] at h
  exact h

/-- **The Laplacian passes through a point-pair kernel.** -/
theorem Lh_comm {ψ : ℂ → ℂ} (hψ : ContDiffOn ℝ 2 ψ upper) (z : ℍ) :
    op (Phi (D k)) (fun w : ℍ => ψ w) z = op (Phi k) (Lh ψ) z := by
  have hK : IsCompact (Metric.closedBall z 2) := isCompact_closedBall z 2
  have h0 : ∀ w : ℍ, w ∉ Metric.closedBall z 2 → (fun ζ : ℂ => Phi k (ζ, z)) w = 0 := by
    intro w hw
    simp only [Phi]
    rw [uu_symm, kernel_support k.cut (by rw [dist_self]; exact one_pos) hw, Complex.ofReal_zero]
  have h := lapE_parts (A := fun ζ : ℂ => Phi k (ζ, z)) (F := ψ) ((good_Phi k).slice z) hψ hK h0
  rw [op, op]
  calc ∫ w : ℍ, ψ w • Phi (D k) (z, w)
      = ∫ w : ℍ, ((w.im : ℂ) ^ 2 * lapE (fun ζ : ℂ => Phi k (ζ, z)) (w.re, w.im)) * ψ w := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [Lh_slice, smul_eq_mul]
        ring
    _ = ∫ w : ℍ, Phi k (w, z) * ((w.im : ℂ) ^ 2 * lapE ψ (w.re, w.im)) := h
    _ = ∫ w : ℍ, Lh ψ w • Phi k (z, w) := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [Lh, Phi_symm k (w : ℂ) z, smul_eq_mul]
        ring

/-! ## Two point-pair operators commute -/

/-- **Two points of the half plane are exchanged by an element of `GL₂(ℝ)` of positive determinant**: the trace-zero matrix
`(a, b; c, −a)` with `a (z + v) + b = c z v`. -/
theorem exists_swap (z v : ℍ) : ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧ g • z = v ∧ g • v = z := by
  have hy1 := z.im_pos
  have hy2 := v.im_pos
  set x1 := z.re with hx1
  set x2 := v.re with hx2
  set y1 := z.im with hy1'
  set y2 := v.im with hy2'
  set c := y1 + y2 with hc
  set a := x1 * y2 + x2 * y1 with ha
  set b := c * (x1 * x2 - y1 * y2) - a * (x1 + x2) with hb
  have hdet : (!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) ℝ).det = y1 * y2 * ((x1 - x2) ^ 2 + (y1 + y2) ^ 2) := by
    rw [Matrix.det_fin_two_of, hb, ha, hc]; ring
  have hpos : 0 < (!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [hdet]; positivity
  let g : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, -a] hpos.ne'
  have hgd : 0 < g.det.val := hpos
  have hz : (z : ℂ) = x1 + y1 * Complex.I := (Complex.re_add_im (z : ℂ)).symm
  have hv : (v : ℂ) = x2 + y2 * Complex.I := (Complex.re_add_im (v : ℂ)).symm
  have hrel : (a : ℂ) * (z + v) + b = c * z * v := by
    rw [hz, hv, hb, ha, hc]
    push_cast
    linear_combination (-(y1 : ℂ) * y2 * (y1 + y2)) * Complex.I_sq
  have key : ∀ s t : ℍ, (a : ℂ) * (s + t) + b = c * s * t → g • s = t := by
    intro s t h
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos hgd]
    have hd : denom g s ≠ 0 := denom_ne_zero g s
    rw [div_eq_iff hd]
    have e1 : num g s = (a : ℂ) * s + b := rfl
    have e2 : denom g s = (c : ℂ) * s + ((-a : ℝ) : ℂ) := rfl
    rw [e1, e2]
    push_cast
    linear_combination h
  exact ⟨g, hgd, key z v hrel, key v z (by linear_combination hrel)⟩

theorem uu_gl {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z w : ℍ) : uu (g • z : ℍ) (g • w : ℍ) = uu z w := by
  have h1 := denom_ne_zero g z
  have h2 := denom_ne_zero g w
  have e : ((g • z : ℍ) : ℂ) - (g • w : ℍ) = ((g.det.val : ℝ) : ℂ) * (z - w) / (denom g z * denom g w) := by
    rw [coe_smul_of_det_pos hg, coe_smul_of_det_pos hg, div_sub_div _ _ h1 h2]
    congr 1
    have hd : g.det.val = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two _
    rw [hd]
    simp only [num, denom]
    push_cast
    ring
  unfold uu
  rw [e, coe_im, coe_im, coe_im, coe_im, im_smul_eq_div_normSq, im_smul_eq_div_normSq, map_div₀, map_mul, map_mul,
    Complex.normSq_ofReal, abs_of_pos hg]
  have h3 := z.im_pos
  have h4 := w.im_pos
  have h5 := (Complex.normSq_pos.2 h1).ne'
  have h6 := (Complex.normSq_pos.2 h2).ne'
  have h7 := hg.ne'
  field_simp

/-- The convolution of two point-pair kernels is symmetric in the kernels. -/
theorem conv_symm (k' : Prof) (z v : ℍ) :
    ∫ w : ℍ, Phi k (z, w) * Phi k' (w, v) = ∫ w : ℍ, Phi k' (z, w) * Phi k (w, v) := by
  obtain ⟨g, hg, h1, h2⟩ := exists_swap z v
  rw [← integral_smul_eq_self (μ := volume) (fun w : ℍ => Phi k (z, w) * Phi k' (w, v)) (g := g)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have e1 : uu z (g • w : ℍ) = uu v w := by rw [← h2, uu_gl hg]
  have e2 : uu (g • w : ℍ) v = uu w z := by
    conv_lhs => rw [← h1]
    exact uu_gl hg w z
  simp only [Phi]
  rw [e1, e2, uu_symm v w, uu_symm w z]
  ring

/-- `psi k (Kop k' f)` as an integral against the convolution of the kernels. -/
theorem psi_Kop (k' : Prof) (f : H) (z : ℍ) :
    psi k (Kop k' f) z = ∫ v : ℍ, E f v * ∫ w : ℍ, Phi k (z, w) * Phi k' (w, v) := by
  have e1 : psi k (Kop k' f) z = ∫ w : ℍ, ∫ v : ℍ, E f v * (Phi k (z, w) * Phi k' (w, v)) := by
    rw [psi, op_congr (E_Kop k' f), op]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [psi, op, smul_eq_mul]
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    ring
  have hB : IsCompact (Metric.closedBall z 2) := isCompact_closedBall z 2
  have hB' : IsCompact (Metric.closedBall z 4) := isCompact_closedBall z 4
  have hc : Continuous fun p : ℍ × ℍ => Phi k (z, p.1) * Phi k' (p.1, p.2) :=
    ((continuous_Phi k).comp (continuous_const.prodMk continuous_fst)).mul (continuous_Phi k')
  have hEi : IntegrableOn (fun p : ℍ × ℍ => E f p.2) (Metric.closedBall z 2 ×ˢ Metric.closedBall z 4)
      ((volume : Measure ℍ).prod volume) := by
    have hfin : IsFiniteMeasure ((volume : Measure ℍ).restrict (Metric.closedBall z 2)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
    unfold IntegrableOn
    rw [← Measure.prod_restrict]
    exact (locInt_E f _ hB').comp_snd _
  have hi : Integrable (fun p : ℍ × ℍ => E f p.2 * (Phi k (z, p.1) * Phi k' (p.1, p.2)))
      ((volume : Measure ℍ).prod volume) := by
    refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1
      (hEi.mul_continuousOn hc.continuousOn (hB.prod hB'))
    by_contra hn
    refine hp ?_
    simp only
    by_cases h1 : p.1 ∈ Metric.closedBall z 1
    · have h2 : 1 < dist p.1 p.2 := by
        by_contra hle
        push Not at hle
        rw [Metric.mem_closedBall] at h1
        refine hn ⟨Metric.mem_closedBall.2 (by linarith), Metric.mem_closedBall.2 ?_⟩
        have := dist_triangle p.2 p.1 z
        rw [dist_comm p.2 p.1] at this
        linarith
      have : Phi k' (p.1, p.2) = 0 := by simp only [Phi, k'.cut.zero_of_dist h2, Complex.ofReal_zero]
      rw [this]; ring
    · have h2 : 1 < dist z p.1 := by rwa [Metric.mem_closedBall, not_le, dist_comm] at h1
      have : Phi k (z, p.1) = 0 := by simp only [Phi, k.cut.zero_of_dist h2, Complex.ofReal_zero]
      rw [this]; ring
  rw [e1, integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [integral_const_mul]

/-- **Two point-pair operators commute.** -/
theorem Kop_comm (k' : Prof) (f : H) : Kop k (Kop k' f) = Kop k' (Kop k f) := by
  refine Lp.ext ?_
  filter_upwards [Kop_ae k (Kop k' f), Kop_ae k' (Kop k f)] with z a b
  rw [a, b, psi_Kop, psi_Kop]
  simp only [conv_symm k k' z]

end RH.GravityLaw.WaveBasis
