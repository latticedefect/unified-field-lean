import Vendor.Whole.Dec21.BilliardBound.Fold
import Vendor.Whole.Dec21.BilliardBound.KernelCalculus

/-!
# The smoothing operator on the square-integrable functions of the table

`H = L²(tile)` for the hyperbolic area. `E f` is the odd automorphic extension of `f`, `psi f = ∫ E f(w) hb(uu z w) dμ(w)` and
`Kop f` is `psi f` on the tile.

* `bound_tile`: an odd function pushed through a point-pair kernel is bounded on the tile by its own `L²` norm.
* `Kop`, `Kop_symm`: the operator is bounded and symmetric.
* `psi_odd`, `psi_walls`: `psi f` is odd, so it vanishes on the three walls. `psi_smooth`: it is smooth.

On the proof path: the operator whose eigenfunctions are the waves; used in `RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Topology Filter

open scoped ENNReal ContDiff ComplexConjugate MatrixGroups

/-- The square-integrable functions on the tile. -/
abbrev H : Type := Lp ℂ 2 ((volume : Measure ℍ).restrict tile)

theorem eLpNorm_sq {X : Type} [MeasurableSpace X] (Ψ : X → ℂ) (m : Measure X) :
    eLpNorm Ψ 2 m ^ 2 = ∫⁻ z, ‖Ψ z‖ₑ ^ 2 ∂m := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := Ψ) (μ := m) (p := 2) two_ne_zero
  simpa using h

/-- The odd automorphic extension of an element of `H`. -/
noncomputable def E (f : H) : ℍ → ℂ := ext f

theorem measurable_E (f : H) : Measurable (E f) := measurable_ext (Lp.stronglyMeasurable f).measurable

theorem odd_E (f : H) : Odd (E f) := ext_odd _

theorem E_tile (f : H) {z : ℍ} (hz : z ∈ tile) : E f z = f z := ext_of_mem_tile hz

theorem sq_E (f : H) : ∫⁻ z in tile, ‖E f z‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_sq]
  exact setLIntegral_congr_fun measurableSet_tile fun z hz => by simp only [E_tile f hz]

theorem E_ae {f : H} {G : ℍ → ℂ} (hG : Odd G) (h : (f : ℍ → ℂ) =ᵐ[volume.restrict tile] G) : E f =ᵐ[volume] G := by
  refine (odd_E f).ae_eq hG ?_
  filter_upwards [h, ae_restrict_mem measurableSet_tile] with z h1 h2
  rw [E_tile f h2, h1]

theorem E_add (f g : H) : E (f + g) =ᵐ[volume] fun z => E f z + E g z := by
  refine E_ae (fun a z => by rw [odd_E f, odd_E g]; ring) ?_
  filter_upwards [Lp.coeFn_add f g, ae_restrict_mem measurableSet_tile] with z h1 h2
  rw [h1, E_tile f h2, E_tile g h2]; rfl

theorem E_smul (c : ℂ) (f : H) : E (c • f) =ᵐ[volume] fun z => c * E f z := by
  refine E_ae (fun a z => by rw [odd_E f]; ring) ?_
  filter_upwards [Lp.coeFn_smul c f, ae_restrict_mem measurableSet_tile] with z h1 h2
  rw [h1, E_tile f h2]; rfl

/-- On a compact set the integral of `|E f|` is at most a constant times the norm of `f`. -/
theorem local_L1 {K : Set ℍ} (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, IntegrableOn (E f) K volume ∧ ∫ w in K, ‖E f w‖ ≤ c * ‖f‖ := by
  obtain ⟨N, hN⟩ := local_sq hK
  have hfin : volume K < ⊤ := hK.measure_lt_top
  set C : ℝ≥0∞ := (N : ℝ≥0∞) + volume K with hC
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top N, hfin.ne⟩
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun f => ?_⟩
  have h1 : ∫⁻ w in K, ‖E f w‖ₑ ^ 2 ≤ N * ‖f‖ₑ ^ 2 := by
    rw [← sq_E f]
    exact hN _ ((measurable_E f).enorm.pow_const 2) fun g z => by rw [(odd_E f).enorm]
  have h2 : (∫⁻ w in K, ‖E f w‖ₑ) ≤ C * ‖f‖ₑ := by
    have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) (p := 1) (q := 2)
      (by norm_num) (measurable_E f).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ] at hcs
    have hs : (∫⁻ w in K, ‖E f w‖ₑ) ^ 2 ≤ (C * ‖f‖ₑ) ^ 2 := by
      calc (∫⁻ w in K, ‖E f w‖ₑ) ^ 2
          ≤ (eLpNorm (E f) 2 (volume.restrict K) * volume K ^ (1 / 2 : ℝ)) ^ 2 := by
            gcongr
            simpa [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using hcs
        _ = (∫⁻ w in K, ‖E f w‖ₑ ^ 2) * volume K := by
            rw [mul_pow, eLpNorm_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
        _ ≤ (N * ‖f‖ₑ ^ 2) * volume K := by gcongr
        _ ≤ (C * ‖f‖ₑ) ^ 2 := by
            rw [mul_pow, sq C]
            calc (N * ‖f‖ₑ ^ 2) * volume K = (N * volume K) * ‖f‖ₑ ^ 2 := by ring
              _ ≤ (C * C) * ‖f‖ₑ ^ 2 := by
                gcongr
                · exact le_self_add
                · exact le_add_self
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hs
  have hfinite : C * ‖f‖ₑ ≠ ⊤ := ENNReal.mul_ne_top hCt enorm_ne_top
  have hi : IntegrableOn (E f) K volume := ⟨(measurable_E f).aestronglyMeasurable, h2.trans_lt hfinite.lt_top⟩
  refine ⟨hi, ?_⟩
  rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
  refine (ENNReal.toReal_mono hfinite h2).trans ?_
  rw [ENNReal.toReal_mul, toReal_enorm]

theorem locInt_E (f : H) : LocInt (E f) := fun _ hK => ((local_L1 hK).choose_spec.2 f).1

/-! ## 1. The function `psi f` -/

/-- The odd extension of `f`, smoothed by the kernel. -/
noncomputable def psi (f : H) : ℂ → ℂ := op Phi0 (E f)

theorem psi_smooth (f : H) (n : ℕ) : ContDiffOn ℝ n (psi f) upper := op_contDiffOn (locInt_E f) n good_Phi0

theorem op_congr {Φ : ℂ × ℂ → ℂ} {F G : ℍ → ℂ} (h : F =ᵐ[volume] G) (z : ℂ) : op Φ F z = op Φ G z := by
  refine integral_congr_ae ?_
  filter_upwards [h] with w hw
  rw [hw]

theorem psi_add (f g : H) (z : ℍ) : psi (f + g) z = psi f z + psi g z := by
  have hz := coe_mem_upper z
  rw [psi, op_congr (E_add f g), op, psi, psi, op, op,
    ← integral_add (good_Phi0.integrable (locInt_E f) hz) (good_Phi0.integrable (locInt_E g) hz)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [add_smul]

theorem psi_smul (c : ℂ) (f : H) (z : ℂ) : psi (c • f) z = c * psi f z := by
  rw [psi, op_congr (E_smul c f), op, psi, op, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul]
  ring

theorem Phi0_inv (g : W) (z w : ℍ) : Phi0 ((g • z : ℍ), (g • w : ℍ)) = Phi0 (z, w) := by
  simp only [Phi0, uu_smul]

/-- An odd function stays odd. -/
theorem op_odd {F : ℍ → ℂ} (hF : Odd F) : Odd fun z : ℍ => op Phi0 F z := by
  intro g z
  simp only [op]
  rw [← integral_smul_eq_self (μ := volume) (fun w : ℍ => F w • Phi0 ((g • z : ℍ), w)) (g := g),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hF g w, Phi0_inv, smul_eq_mul]
  ring

theorem psi_odd (f : H) : Odd fun z : ℍ => psi f z := op_odd (odd_E f)

theorem psi_continuous (f : H) : Continuous fun z : ℍ => psi f z := by
  rw [← continuousOn_univ]
  exact (psi_smooth f 0).continuousOn.comp continuous_coe.continuousOn fun z _ => coe_mem_upper z

/-- An odd function is `0` at a point fixed by an element of sign `−1`. -/
theorem Odd.zero_of_fixed {F : ℍ → ℂ} (hF : Odd F) {g : W} (hg : chi g = -1) {z : ℍ} (hz : g • z = z) : F z = 0 := by
  have h := hF g z
  rw [hz, hg] at h
  push_cast at h
  have h2 : (2 : ℂ) * F z = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **An odd function vanishes on the three walls.** -/
theorem odd_walls {ψ : ℂ → ℂ} (h : Odd fun z : ℍ => ψ z) : Walls ψ := by
  intro x y _ _ hy _ hwall
  let z : ℍ := ⟨x + y * Complex.I, mem_upper hy⟩
  have hcz : (z : ℂ) = x + y * Complex.I := rfl
  obtain ⟨j, hj1, hj2⟩ := exists_W_J
  have hJ : ((J • z : ℍ) : ℂ) = -x + y * Complex.I := by
    rw [coe_J_smul, hcz]
    simp
    ring
  suffices ∃ g : W, chi g = -1 ∧ g • z = z by
    obtain ⟨g, h1, h2⟩ := this
    exact h.zero_of_fixed h1 h2
  rcases hwall with hx | hx | hx
  · refine ⟨j, hj1, ?_⟩
    rw [hj2]
    apply UpperHalfPlane.ext
    rw [hJ, hcz, hx]; simp
  · obtain ⟨t, ht1, ht2⟩ := exists_W_SL ModularGroup.T
    refine ⟨t * j, by rw [chi_mul, ht1, hj1]; norm_num, ?_⟩
    rw [mul_smul, hj2, ht2]
    apply UpperHalfPlane.ext
    rw [modular_T_smul, coe_vadd, hJ, hcz, hx]
    push_cast
    ring
  · obtain ⟨t, ht1, ht2⟩ := exists_W_SL ModularGroup.S
    refine ⟨t * j, by rw [chi_mul, ht1, hj1]; norm_num, ?_⟩
    rw [mul_smul, hj2, ht2]
    apply UpperHalfPlane.ext
    rw [modular_S_smul]
    show (-((J • z : ℍ) : ℂ))⁻¹ = z
    rw [hJ, hcz]
    refine inv_eq_of_mul_eq_one_left ?_
    have hxc : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hx
    linear_combination hxc - (y : ℂ) ^ 2 * Complex.I_sq

theorem psi_walls (f : H) : Walls (psi f) := odd_walls (psi_odd f)

/-! ## 2. Bounds on the tile -/

theorem measurable_B {b : ℝ → ℝ} (hb : Cut b) :
    Measurable fun p : ℍ × ℍ => ENNReal.ofReal |b (uu p.1 p.2)| :=
  ENNReal.measurable_ofReal.comp ((hb.1.comp continuous_uu).abs.measurable)

/-- **An odd function pushed through a point-pair kernel is bounded on the tile by its own norm.** -/
theorem bound_tile {b : ℝ → ℝ} (hb : Cut b) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : ℍ → ℂ, Measurable F → Odd F →
    ∫⁻ z in tile, (∫⁻ w : ℍ, ENNReal.ofReal |b (uu z w)| * ‖F w‖ₑ) ^ 2 ≤ C ^ 2 * ∫⁻ z in tile, ‖F z‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := kernel_mass hb
  refine ⟨C, hC, fun F hF hodd => ?_⟩
  exact schur (B := fun p => ENNReal.ofReal |b (uu p.1 p.2)|) (measurable_B hb)
    (fun g p => by show ENNReal.ofReal |b (uu (g • p.1 : ℍ) (g • p.2 : ℍ))| = _; rw [uu_smul])
    (fun z w => by simp only [uu_symm (z : ℂ) w]) h hF.enorm fun g z => hodd.enorm g z

theorem enorm_op_le (F : ℍ → ℂ) (z : ℂ) :
    ‖op Phi0 F z‖ₑ ≤ ∫⁻ w : ℍ, ENNReal.ofReal |hb (uu z w)| * ‖F w‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun w => ?_))
  rw [enorm_smul, mul_comm]
  congr 1
  rw [Phi0, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

theorem psi_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, ∫⁻ z in tile, ‖psi f z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := bound_tile hb_cut
  refine ⟨C, hC, fun f => ?_⟩
  rw [← sq_E f]
  refine le_trans (lintegral_mono fun z => ?_) (h (E f) (measurable_E f) (odd_E f))
  gcongr
  exact enorm_op_le _ _

theorem memLp_of_sq {Ψ : ℍ → ℂ} (hm : Continuous Ψ) (h : ∫⁻ z in tile, ‖Ψ z‖ₑ ^ 2 ≠ ⊤) :
    MemLp Ψ 2 ((volume : Measure ℍ).restrict tile) := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [← eLpNorm_sq] at h
  rw [lt_top_iff_ne_top]
  intro ht
  rw [ht] at h
  simp at h

theorem memLp_psi (f : H) : MemLp (fun z : ℍ => psi f z) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨C, hC, h⟩ := psi_sq
  exact memLp_of_sq (psi_continuous f) (ne_top_of_le_ne_top (by finiteness) (h f))

/-! ## 3. The operator -/

/-- The smoothing operator on `H`. -/
noncomputable def Kop : H →L[ℂ] H :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (memLp_psi f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => psi_add f g z)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => psi_smul c f z) } (by
    obtain ⟨C, hC, h⟩ := psi_sq
    refine ⟨C.toReal, fun f => ?_⟩
    show ‖(memLp_psi f).toLp _‖ ≤ _
    have h1 : ‖(memLp_psi f).toLp _‖ₑ ≤ C * ‖f‖ₑ := by
      rw [Lp.enorm_toLp]
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [eLpNorm_sq, mul_pow]
      exact h f
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm] at h2)

theorem Kop_ae (f : H) : (Kop f : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => psi f z := (memLp_psi f).coeFn_toLp

theorem E_Kop (f : H) : E (Kop f) =ᵐ[volume] fun z => psi f z := E_ae (psi_odd f) (Kop_ae f)

theorem mul_le_sq_add (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ _ := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ _ := le_self_add

/-- The pairing of `psi f` with `g` as a double integral, which folding makes symmetric. -/
theorem pair_symm (f g : H) :
    ∫ z in tile, E g z * conj (psi f z) = ∫ z in tile, psi g z * conj (E f z) := by
  let Φ : ℍ × ℍ → ℂ := fun p => E g p.1 * (conj (E f p.2) * Phi0 (p.1, p.2))
  have hP : Measurable fun p : ℍ × ℍ => Phi0 (p.1, p.2) :=
    (Complex.continuous_ofReal.comp (hb_cut.1.comp continuous_uu)).measurable
  have hm : Measurable Φ := ((measurable_E g).comp measurable_fst).mul
    ((Complex.continuous_conj.measurable.comp ((measurable_E f).comp measurable_snd)).mul hP)
  have hconj : ∀ z w : ℂ, conj (Phi0 (z, w)) = Phi0 (z, w) := fun z w => Complex.conj_ofReal _
  have hi : ∀ (a : W) p, Φ (a • p) = Φ p := by
    intro a p
    show E g (a • p.1) * (conj (E f (a • p.2)) * Phi0 ((a • p.1 : ℍ), (a • p.2 : ℍ))) = _
    rw [odd_E g, odd_E f, Phi0_inv, map_mul, Complex.conj_ofReal]
    linear_combination (E g p.1 * (conj (E f p.2) * Phi0 (p.1, p.2))) * chi_sq' a
  have hint : IntegrableOn Φ (tile ×ˢ (univ : Set ℍ)) (volume.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hm.enorm.aemeasurable]
    obtain ⟨C, hC, h⟩ := bound_tile hb_cut
    have h1 := h (E f) (measurable_E f) (odd_E f)
    rw [sq_E] at h1
    calc ∫⁻ z in tile, ∫⁻ w, ‖Φ (z, w)‖ₑ
        = ∫⁻ z in tile, ‖E g z‖ₑ * ∫⁻ w : ℍ, ENNReal.ofReal |hb (uu z w)| * ‖E f w‖ₑ := by
          refine lintegral_congr fun z => ?_
          rw [← lintegral_const_mul]
          · refine lintegral_congr fun w => ?_
            simp only [Φ, enorm_mul]
            congr 1
            rw [mul_comm]
            congr 1
            · rw [Phi0, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
            · rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
          · exact ((measurable_B hb_cut).comp measurable_prodMk_left).mul (measurable_E f).enorm
      _ ≤ ∫⁻ z in tile, (‖E g z‖ₑ ^ 2 + (∫⁻ w : ℍ, ENNReal.ofReal |hb (uu z w)| * ‖E f w‖ₑ) ^ 2) :=
          lintegral_mono fun z => mul_le_sq_add _ _
      _ = ‖g‖ₑ ^ 2 + ∫⁻ z in tile, (∫⁻ w : ℍ, ENNReal.ofReal |hb (uu z w)| * ‖E f w‖ₑ) ^ 2 := by
          rw [lintegral_add_left ((measurable_E g).enorm.pow_const 2), sq_E]
      _ ≤ ‖g‖ₑ ^ 2 + C ^ 2 * ‖f‖ₑ ^ 2 := by gcongr
      _ < ⊤ := by finiteness
  have h := fold_integral hi hint
  have e1 : ∀ z : ℍ, ∫ w, Φ (z, w) = E g z * conj (psi f z) := by
    intro z
    rw [psi, op, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Φ, smul_eq_mul, map_mul, hconj]
  have e2 : ∀ z : ℍ, ∫ w, Φ (w, z) = psi g z * conj (E f z) := by
    intro z
    rw [psi, op, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Φ, smul_eq_mul, Phi0_symm (w : ℂ) z]
    ring
  simpa only [e1, e2] using h

theorem inner_eq (f g : H) {F G : ℍ → ℂ} (hF : (f : ℍ → ℂ) =ᵐ[volume.restrict tile] F)
    (hG : (g : ℍ → ℂ) =ᵐ[volume.restrict tile] G) : inner ℂ f g = ∫ z in tile, G z * conj (F z) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with z h1 h2
  rw [h1, h2]
  rfl

theorem coe_ae_E (f : H) : (f : ℍ → ℂ) =ᵐ[volume.restrict tile] E f := by
  filter_upwards [ae_restrict_mem measurableSet_tile] with z hz
  rw [E_tile f hz]

/-- **The operator is symmetric.** -/
theorem Kop_symm (f g : H) : inner ℂ (Kop f) g = inner ℂ f (Kop g) := by
  rw [inner_eq _ _ (Kop_ae f) (coe_ae_E g), inner_eq _ _ (coe_ae_E f) (Kop_ae g)]
  exact pair_symm f g

end RH.BilliardBound
