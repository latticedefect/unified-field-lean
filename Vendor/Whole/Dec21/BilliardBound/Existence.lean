import Vendor.Whole.Dec21.BilliardBound.Compact
import Vendor.Whole.Dec21.BilliardBound.Laplace
import Vendor.Whole.Dec21.BilliardBound.WaveDoor

/-!
# Waves on Hartnoll–Yang's table exist

* `Kop_ne_zero`: the smoothing operator is not zero.
* `Lop`, `Kop_Lop`: the Laplacian of the smoothed function, as an operator that commutes with the smoothing.
* `exists_eigenfunction`: some eigenspace of the squared smoothing operator is nonzero and finite-dimensional, and the
  Laplacian acts on it, so it contains an eigenfunction of the Laplacian.
* `eigen_of_vector`, `wave_of_eigen`: a vector of such an eigenspace that the Laplacian scales is a wave.
* `exists_wave`: there is a nonzero smooth function on the upper half plane, invariant under `SL₂(ℤ)` and odd under
  `z ↦ −z̄`, zero on the three walls and of finite energy on the table, with `−y²Δψ = s(1 − s)ψ`, `Re s = ½` and
  `(Im s)² ≥ 4π² − ¼`.

On the proof path: it gives `RH.BilliardBound.wave_on_half_line` a wave to apply to: Hartnoll–Yang's Wheeler–DeWitt
operator on the table has an eigenfunction.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Topology Filter

open scoped ENNReal ComplexConjugate MatrixGroups

theorem eq_of_ae {F G : ℍ → ℂ} (hF : Continuous F) (hG : Continuous G) (h : F =ᵐ[volume] G) : F = G :=
  (hF.ae_eq_iff_eq volume hG).1 h

/-! ## 1. The operator is not zero -/

/-- The point `¼ + 2i` of the tile. -/
noncomputable def zc : ℍ := ⟨((1 / 4 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I, mem_upper two_pos⟩

/-- The kernel at `¼ + 2i` lives inside the tile. -/
theorem mem_tile_of_kernel {w : ℍ} (h : uu zc w < 1 / 100) : w ∈ tile := by
  have hb := w.im_pos
  have e : uu zc w = ((1 / 4 - w.re) ^ 2 + (2 - w.im) ^ 2) / (2 * w.im) := uu_xy (1 / 4) 2 w
  rw [e, div_lt_iff₀ (by positivity)] at h
  have h1 : w.im < 3 := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (1 / 4 - w.re)]
  have h2 : (1 / 4 - w.re) ^ 2 < 1 / 16 := by nlinarith [sq_nonneg (2 - w.im)]
  have h3 : (2 - w.im) ^ 2 < 1 / 16 := by nlinarith [sq_nonneg (1 / 4 - w.re)]
  have h4 := abs_lt_of_sq_lt_sq (show (1 / 4 - w.re) ^ 2 < (1 / 4) ^ 2 by linarith) (by norm_num)
  have h5 := abs_lt_of_sq_lt_sq (show (2 - w.im) ^ 2 < (1 / 4) ^ 2 by linarith) (by norm_num)
  rw [abs_lt] at h4 h5
  refine ⟨by linarith [h4.2], by linarith [h4.1], ?_⟩
  rw [Complex.normSq_apply]
  show 1 < w.re * w.re + w.im * w.im
  nlinarith [h5.2, sq_nonneg w.re]

theorem kernel_c_continuous : Continuous fun w : ℍ => hb (uu zc w) :=
  hb_cut.1.comp (continuous_uu.comp (continuous_const.prodMk continuous_id))

theorem kernel_c_support : HasCompactSupport fun w : ℍ => hb (uu zc w) :=
  HasCompactSupport.intro (isCompact_closedBall zc 2) fun _ hw =>
    kernel_support hb_cut (by rw [dist_self]; exact one_pos) hw

theorem Kop_ne_zero : ∃ f : H, Kop f ≠ 0 := by
  have hc : Continuous fun w : ℍ => ((hb (uu zc w) : ℝ) : ℂ) := Complex.continuous_ofReal.comp kernel_c_continuous
  have hs : HasCompactSupport fun w : ℍ => ((hb (uu zc w) : ℝ) : ℂ) :=
    kernel_c_support.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have hm : MemLp (fun w : ℍ => ((hb (uu zc w) : ℝ) : ℂ)) 2 ((volume : Measure ℍ).restrict tile) :=
    (hc.memLp_of_hasCompactSupport hs).restrict tile
  refine ⟨hm.toLp _, fun h0 => ?_⟩
  have h1 : (fun z : ℍ => psi (hm.toLp _) z) = fun _ => 0 := by
    refine eq_of_ae (psi_continuous _) continuous_const ?_
    have h2 := E_Kop (hm.toLp _)
    rw [h0] at h2
    have h3 : E (0 : H) =ᵐ[volume] fun _ => 0 :=
      E_ae (fun g z => by rw [mul_zero]) (Lp.coeFn_zero ℂ 2 _)
    exact h2.symm.trans h3
  have h4 : psi (hm.toLp _) zc = 0 := congrFun h1 zc
  have h5 : psi (hm.toLp _) zc = ((∫ w : ℍ, hb (uu zc w) * hb (uu zc w) : ℝ) : ℂ) := by
    rw [psi, op, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    have h6 := (ae_restrict_iff' measurableSet_tile).1 hm.coeFn_toLp
    filter_upwards [h6] with w hw
    by_cases hz : uu zc w < 1 / 100
    · have ht := mem_tile_of_kernel hz
      rw [E_tile _ ht, hw ht]
      simp only [Phi0, smul_eq_mul]
      push_cast
      rfl
    · have : hb (uu zc w) = 0 := hb_cut.2 _ (not_lt.1 hz)
      simp only [Phi0, this]
      simp
  have h7 : 0 < ∫ w : ℍ, hb (uu zc w) * hb (uu zc w) := by
    refine (kernel_c_continuous.mul kernel_c_continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      kernel_c_support.mul_left (fun w => mul_self_nonneg _) (x := zc) ?_
    have : 0 < hb (uu zc zc) := hb_pos (by rw [uu_self]; norm_num)
    exact (mul_pos this this).ne'
  rw [h4] at h5
  exact h7.ne' (by exact_mod_cast h5.symm)

theorem Pop_ne_zero : Pop ≠ 0 := by
  obtain ⟨f, hf⟩ := Kop_ne_zero
  intro h
  refine hf ?_
  have h1 : inner ℂ (Kop f) (Kop f) = 0 := by
    rw [Kop_symm]
    show inner ℂ f (Pop f) = 0
    rw [h]
    simp
  exact inner_self_eq_zero.1 h1

/-! ## 2. The Laplacian as an operator -/

theorem op2_eq (f : H) : op2 (E f) = Lh (psi f) := funext fun z => (Lh_op (locInt_E f) z).symm

theorem psi_smooth2 (f : H) : ContDiffOn ℝ 2 (psi f) upper := by exact_mod_cast psi_smooth f 2

theorem op2_continuous (f : H) : Continuous (op2 (E f)) := by
  rw [op2_eq]; exact Lh_continuous (psi_smooth2 f)

theorem memLp_op2 (f : H) : MemLp (op2 (E f)) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨C, hC, h⟩ := op2_sq
  exact memLp_of_sq (op2_continuous f) (ne_top_of_le_ne_top (by finiteness) (h f))

/-- The Laplacian of the smoothed function. -/
noncomputable def Lop : H →ₗ[ℂ] H where
  toFun f := (memLp_op2 f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => op2_add f g z)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => op2_smul c f z)

theorem Lop_ae (f : H) : (Lop f : ℍ → ℂ) =ᵐ[volume.restrict tile] op2 (E f) := (memLp_op2 f).coeFn_toLp

/-- **The two operators commute.** -/
theorem Kop_Lop (f : H) : Kop (Lop f) = Lop (Kop f) := by
  refine Lp.ext ?_
  have h1 : E (Lop f) =ᵐ[volume] op2 (E f) := E_ae (op2_odd (odd_E f)) (Lop_ae f)
  have h2 : ∀ z : ℍ, psi (Lop f) z = op2 (E (Kop f)) z := by
    intro z
    rw [psi, op_congr h1, op2_eq, ← Lh_comm (psi_smooth2 f), op2_congr (E_Kop f),
      Lh_op (locInt_of_continuous (psi_continuous f))]
  filter_upwards [Kop_ae (Lop f), Lop_ae (Kop f)] with z h3 h4
  rw [h3, h4, h2]

/-! ## 3. An eigenfunction -/

/-- A vector of an eigenspace of the squared smoothing operator, for an eigenvalue `μ ≠ 0`, on which the Laplacian
acts by `ν`, is a smooth function on the half plane, not zero on the tile, with `Lh ψ = ν ψ`. -/
theorem eigen_of_vector {μ ν : ℂ} (hμ0 : μ ≠ 0) {v : H} (hv0 : v ≠ 0) (hKv : Kop (Kop v) = μ • v)
    (hLv : μ⁻¹ • Lop (Kop v) = ν • v) :
    Kop (Kop (μ⁻¹ • v)) = v ∧ (v : ℍ → ℂ) =ᵐ[volume.restrict tile] (fun z => psi (Kop (μ⁻¹ • v)) z) ∧
      (∃ z ∈ tile, psi (Kop (μ⁻¹ • v)) z ≠ 0) ∧
      ∀ z : ℍ, Lh (psi (Kop (μ⁻¹ • v))) z = ν * psi (Kop (μ⁻¹ • v)) z := by
  set g : H := Kop (μ⁻¹ • v) with hg
  have hKg : Kop g = v := by
    rw [hg, map_smul, map_smul, hKv, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
  have hrep : (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => psi g z := by
    have := Kop_ae g
    rwa [hKg] at this
  refine ⟨hKg, hrep, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    refine hv0 (Lp.ext ?_)
    filter_upwards [hrep, ae_restrict_mem measurableSet_tile, Lp.coeFn_zero ℂ 2 (volume.restrict tile)] with z h1 h2 h3
    rw [h1, hc z h2, h3]
    rfl
  · have hodd : Odd fun z : ℍ => ν * psi g z := fun a z => by
      have h := psi_odd g a z
      simp only at h
      show ν * psi g (a • z : ℍ) = chi a * (ν * psi g z)
      rw [h]; ring
    have h1 : op2 (E g) =ᵐ[volume] fun z : ℍ => ν * psi g z := by
      refine (op2_odd (odd_E g)).ae_eq hodd ?_
      have h2 := Lop_ae g
      have h3 : Lop g = ν • v := by rw [hg, map_smul, map_smul]; exact hLv
      rw [h3] at h2
      filter_upwards [h2, Lp.coeFn_smul ν v, hrep] with z h4 h5 h6
      rw [← h4, h5, Pi.smul_apply, h6, smul_eq_mul]
    rw [op2_eq] at h1
    exact fun z => congrFun
      (eq_of_ae (Lh_continuous (psi_smooth2 g)) (continuous_const.mul (psi_continuous g)) h1) z

/-- A nonzero smoothed function that is an eigenfunction of the Laplacian on `ℍ`. -/
theorem exists_eigenfunction : ∃ (g : H) (ν : ℂ), (∃ z ∈ tile, psi g z ≠ 0) ∧ ∀ z : ℍ, Lh (psi g) z = ν * psi g z := by
  -- a nonzero eigenvalue of the squared smoothing operator
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ : ℂ, Module.End.HasEigenvalue (Pop : Module.End ℂ H) μ ∧ μ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact Pop_ne_zero ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero Pop_compact Pop_symm).1 hc)
  let V := Module.End.eigenspace (Pop : Module.End ℂ H) μ
  have hfd : FiniteDimensional ℂ V := ContinuousLinearMap.finite_dimensional_eigenspace Pop_compact μ hμ0
  have hnt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hμ
  have hV : ∀ v : H, v ∈ V ↔ Kop (Kop v) = μ • v := fun v => Module.End.mem_eigenspace_iff
  -- the Laplacian on the eigenspace
  let T : H →ₗ[ℂ] H := μ⁻¹ • (Lop ∘ₗ (Kop : H →ₗ[ℂ] H))
  have hTv : ∀ v : H, T v = Lop (Kop (μ⁻¹ • v)) := fun v => by
    show μ⁻¹ • Lop (Kop v) = _
    rw [map_smul, map_smul]
  have hT : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    rw [hV] at hv ⊢
    show Kop (Kop (μ⁻¹ • Lop (Kop v))) = μ • (μ⁻¹ • Lop (Kop v))
    rw [map_smul, map_smul, Kop_Lop, Kop_Lop, hv, map_smul, map_smul, smul_comm]
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue (T.restrict hT)
  obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  have hv0 : (v : H) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hTev : T v = ν • (v : H) := congrArg Subtype.val hv.apply_eq_smul
  have hKv : Kop (Kop (v : H)) = μ • (v : H) := (hV v).1 v.2
  have hLv : μ⁻¹ • Lop (Kop (v : H)) = ν • (v : H) := hTev
  obtain ⟨-, -, hne, hL⟩ := eigen_of_vector hμ0 hv0 hKv hLv
  exact ⟨_, ν, hne, hL⟩

/-! ## 4. The wave -/

theorem energy_psi (f : H) : IntegrableOn (energy (psi f)) table := by
  obtain ⟨C, hC, h⟩ := grad_sq
  have hs : ContDiffOn ℝ 1 (psi f) upper := by exact_mod_cast psi_smooth f 1
  have key : ∀ d : ℝ × ℝ → ℂ, ContinuousOn d {p | 0 < p.2} →
      ∫⁻ p in table, ENNReal.ofReal (‖d p‖ ^ 2) ≤ C ^ 2 * ‖f‖ₑ ^ 2 → IntegrableOn (fun p => ‖d p‖ ^ 2) table := by
    intro d hd hle
    refine (lintegral_ofReal_ne_top_iff_integrable ?_ (ae_of_all _ fun p => by positivity)).1
      (ne_top_of_le_ne_top (by finiteness) hle)
    exact ((hd.norm.pow 2).mono table_subset_upper).aestronglyMeasurable measurableSet_table
  exact (key _ (continuousOn_px hs) (h f).1).add (key _ (continuousOn_py hs) (h f).2)

/-- The properties of a smoothed function that the Laplacian scales and that is not zero on the tile. -/
theorem wave_of_eigen (g : H) (ν : ℂ) (hne : ∃ z ∈ tile, psi g z ≠ 0) (hL : ∀ z : ℍ, Lh (psi g) z = ν * psi g z) :
    ∃ s : ℂ, (∀ n : ℕ, ContDiffOn ℝ n (psi g) upper) ∧ Walls (psi g) ∧ IntegrableOn (energy (psi g)) table ∧
    (∃ p ∈ table, psi g (p.1 + p.2 * Complex.I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : ℍ), psi g (γ • z : ℍ) = psi g z) ∧ (∀ z : ℍ, psi g (-conj (z : ℂ)) = -psi g z) ∧
    (∀ z : ℍ, RH.Paths.Scattering.hypLap (psi g) z = RH.SelbergHalf.lap 2 s * psi g z) ∧
    s.re = 1 / 2 ∧ 4 * Real.pi ^ 2 - 1 / 4 ≤ s.im ^ 2 := by
  obtain ⟨z, hz, hne⟩ := hne
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 4 + ν : ℂ) two_pos
  have hlap : RH.SelbergHalf.lap 2 (1 / 2 + r) = -ν := by
    unfold RH.SelbergHalf.lap
    push_cast
    linear_combination -hr
  have hcoe : ∀ w : ℍ, (((w.re, w.im) : ℝ × ℝ).1 + ((w.re, w.im) : ℝ × ℝ).2 * Complex.I : ℂ) = w := coe_eq
  have hyp : ∀ w : ℍ, RH.Paths.Scattering.hypLap (psi g) w = RH.SelbergHalf.lap 2 (1 / 2 + r) * psi g w := by
    intro w
    have h1 := hypLap_eq (psi g) (w.re, w.im)
    rw [hcoe] at h1
    have h2 := hL w
    unfold Lh lapE at h2
    rw [h1, hlap]
    linear_combination -h2
  have hnz : ∃ p ∈ table, psi g (p.1 + p.2 * Complex.I) ≠ 0 := by
    refine ⟨(z.re, z.im), ⟨hz.1, hz.2.1, z.im_pos, ?_⟩, by rw [hcoe]; exact hne⟩
    have h3 := hz.2.2
    rw [Complex.normSq_apply] at h3
    have h4 : 1 < z.re * z.re + z.im * z.im := h3
    show 1 < z.re ^ 2 + z.im ^ 2
    nlinarith
  have hw := wave_on_half_line (psi_smooth2 g) (psi_walls g) (energy_psi g) hnz (s := 1 / 2 + r) (fun p hp => by
    have := hyp ⟨p.1 + p.2 * Complex.I, mem_upper (table_subset_upper hp)⟩
    exact this)
  refine ⟨1 / 2 + r, psi_smooth g, psi_walls g, energy_psi g, hnz, fun γ w => ?_, fun w => ?_, hyp, hw.1, hw.2.2⟩
  · obtain ⟨a, ha1, ha2⟩ := exists_W_SL γ
    have := psi_odd g a w
    simp only [ha2, ha1] at this
    rw [this]; simp
  · obtain ⟨a, ha1, ha2⟩ := exists_W_J
    have := psi_odd g a w
    simp only [ha2, ha1, coe_J_smul] at this
    rw [this]; simp


/-- **A wave exists.** There is a nonzero smooth function `ψ` on the upper half plane, invariant under `SL₂(ℤ)` and odd
under `z ↦ −z̄`, that vanishes on the three walls of Hartnoll–Yang's table, has finite energy on it, and satisfies
`−y²Δψ = s(1 − s)ψ` with `Re s = ½` and `(Im s)² ≥ 4π² − ¼`. -/
theorem exists_wave : ∃ (ψ : ℂ → ℂ) (s : ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ Walls ψ ∧ IntegrableOn (energy ψ) table ∧
    (∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z) ∧ (∀ z : ℍ, ψ (-conj (z : ℂ)) = -ψ z) ∧
    (∀ z : ℍ, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧
    s.re = 1 / 2 ∧ 4 * Real.pi ^ 2 - 1 / 4 ≤ s.im ^ 2 := by
  obtain ⟨g, ν, hne, hL⟩ := exists_eigenfunction
  obtain ⟨s, h⟩ := wave_of_eigen g ν hne hL
  exact ⟨psi g, s, h⟩

end RH.BilliardBound
