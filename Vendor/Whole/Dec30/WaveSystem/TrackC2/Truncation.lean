import Vendor.Whole.Dec30.WaveSystem.TrackC2.CuspTerms

/-!
# The truncation operator `Λ^T` on the table

Track C2 of the wave system, layer L2b.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec21/BilliardBound/Table.lean` | `table`, `table_height`, `table_subset_upper`, `measurableSet_table` | the table `0 < x < ½`, `x² + y² > 1` |
| `Vendor/Whole/Dec21/BilliardBound/Green.lean` | `trunc`, `trunc_subset_box`, `integral_trunc_x`, `integrableOn_trunc`, `measurableSet_trunc` | the table below height `Y` |
| `TrackC2/CuspTerms.lean` | `Wave`, `integral_fv_half`, `integral_ab` | constant terms, decay |

Searched first: no truncation operator, no `Λ^T`, anywhere in the tree (survey and `rg -i "trunc"` over `Vendor`, `Theorems`,
`Definitions`: only `BilliardBound.trunc`, the set below height `Y`, which is used here).

**Here.**
* `lamT T F a`: `F(x + iy) − a(y)·1_{y > T}`, Arthur's truncation `Λ^T F` on the table for `T ≥ 1` (above height `1` the
  table is the half strip, so `Λ^T` removes the constant term exactly there).
* `bounded_lamT`: `Λ^T F` is bounded on the table; `integrableOn_dens`: `y⁻² Λ^T F · conj Λ^T G` is integrable on it.
* **`trunc_split`**: `∫_{y < Y} y⁻² Λ^T F Λ^T Ḡ = ∫_{y < Y} y⁻² F Ḡ − ½ ∫_T^Y y⁻² a b̄ dy` (the cross terms vanish because the
  remainders have zero mean on every horizontal slice).

**What is not here.** Green's identity and the limit (`MSAbstract.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC2

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate Real
open RH.BilliardBound (px py pxx pyy upper table trunc table_height table_subset_upper measurableSet_table
  trunc_subset_box integral_trunc_x integrableOn_trunc measurableSet_trunc mem_table_x)

variable {F G : ℂ → ℂ} {lam mu : ℂ} {a a' b b' : ℝ → ℂ}

/-- The set above height `T`. -/
def above (T : ℝ) : Set (ℝ × ℝ) := {q | T < q.2}

theorem measurableSet_above (T : ℝ) : MeasurableSet (above T) := measurableSet_lt measurable_const measurable_snd

/-- **The truncated function** `Λ^T F = F − a(y) 1_{y > T}` on the table. -/
def lamT (T : ℝ) (F : ℂ → ℂ) (a : ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fv F p - (above T).indicator (fun q => a q.2) p

theorem lamT_of_le {T : ℝ} {p : ℝ × ℝ} (h : p.2 ≤ T) : lamT T F a p = fv F p := by
  rw [lamT, indicator_of_notMem (show p ∉ above T from not_lt.2 h), sub_zero]

theorem lamT_of_lt {T : ℝ} {p : ℝ × ℝ} (h : T < p.2) : lamT T F a p = fv F p - a p.2 := by
  rw [lamT, indicator_of_mem (show p ∈ above T from h)]

/-- The density `y⁻² Λ^T F conj(Λ^T G)` of the inner product on the table. -/
def dens (T : ℝ) (F G : ℂ → ℂ) (a b : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((p.2 ^ 2)⁻¹ : ℝ) • (lamT T F a p * conj (lamT T G b p))

/-! ## 1. Bounds -/

theorem sqrt_mul_exp_le_one {y : ℝ} (hy : 1 ≤ y) : Real.sqrt y * Real.exp (-(2 * π) * y) ≤ 1 := by
  have h1 : Real.sqrt y ≤ y + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h2 : y + 1 ≤ Real.exp (2 * π * y) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [Real.pi_gt_three]
  calc Real.sqrt y * Real.exp (-(2 * π) * y) ≤ Real.exp (2 * π * y) * Real.exp (-(2 * π) * y) := by
        gcongr; linarith
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

/-- **`Λ^T F` is bounded on the table.** -/
theorem bounded_lamT (hF : Wave F lam a a') {T : ℝ} (hT : 1 ≤ T) : ∃ M : ℝ, ∀ p ∈ table, ‖lamT T F a p‖ ≤ M := by
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 / 2 : ℝ) T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKpos : K ⊆ {p | 0 < p.2} := fun p hp => by
    have := hp.2.1
    show 0 < p.2
    linarith
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn ((continuousOn_fv hF.cont).mono hKpos)
  obtain ⟨C, hC⟩ := hF.decay
  refine ⟨max M₁ |C|, fun p hp => ?_⟩
  rcases le_or_gt p.2 T with h | h
  · rw [lamT_of_le h]
    have hb := trunc_subset_box (T + 1) ⟨hp, (show p.2 < T + 1 by linarith)⟩
    exact (hM₁ p ⟨hb.1, hb.2.1, h⟩).trans (le_max_left _ _)
  · rw [lamT_of_lt h]
    have hy : 1 ≤ p.2 := by linarith
    have := hC p.1 p.2 hy
    refine le_trans ?_ (le_max_right _ _)
    calc ‖fv F p - a p.2‖ ≤ C * Real.sqrt p.2 * Real.exp (-(2 * π) * p.2) := this
      _ ≤ |C| * (Real.sqrt p.2 * Real.exp (-(2 * π) * p.2)) := by rw [mul_assoc]; gcongr; exact le_abs_self _
      _ ≤ |C| * 1 := by gcongr; exact sqrt_mul_exp_le_one hy
      _ = |C| := mul_one _

theorem aestronglyMeasurable_lamT (hF : Wave F lam a a') (T : ℝ) :
    AEStronglyMeasurable (lamT T F a) (volume.restrict table) := by
  refine ((continuousOn_fv hF.cont).mono table_subset_upper |>.aestronglyMeasurable measurableSet_table).sub ?_
  exact ((hF.meas.comp measurable_snd).indicator (measurableSet_above T)).aestronglyMeasurable

theorem integrableOn_inv_sq : IntegrableOn (fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ)) table := by
  have hsub : table ⊆ Icc (0 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ) := by
    intro p hp
    have hh := table_height hp
    obtain ⟨h1, h2, h3, -⟩ := hp
    exact ⟨⟨h1.le, h2.le⟩, by show (1 / 2 : ℝ) < p.2; nlinarith⟩
  refine IntegrableOn.mono_set ?_ hsub
  have hg : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi (1 / 2 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
      (fun y (hy : 1 / 2 < y) => ?_) measurableSet_Ioi
    show y ^ (-2 : ℝ) = (y ^ 2)⁻¹
    rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hf : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Icc (0 : ℝ) (1 / 2))) := integrable_const _
  have := hf.mul_prod hg
  unfold IntegrableOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa using this

/-- **The density of the inner product is integrable on the table.** -/
theorem integrableOn_dens (hF : Wave F lam a a') (hG : Wave G mu b b') {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (dens T F G a b) table := by
  obtain ⟨M, hM⟩ := bounded_lamT hF hT
  obtain ⟨N, hN⟩ := bounded_lamT hG hT
  refine Integrable.mono' (integrableOn_inv_sq.const_mul (|M| * |N|)) ?_ ?_
  · unfold dens
    refine AEStronglyMeasurable.smul (f := fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ)) ?_
      ((aestronglyMeasurable_lamT hF T).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (aestronglyMeasurable_lamT hG T)))
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_table] with p hp
    unfold dens
    rw [norm_smul, norm_mul, RCLike.norm_conj, Real.norm_of_nonneg (by positivity)]
    have h1 := (hM p hp).trans (le_abs_self M)
    have h2 := (hN p hp).trans (le_abs_self N)
    calc (p.2 ^ 2)⁻¹ * (‖lamT T F a p‖ * ‖lamT T G b p‖) ≤ (p.2 ^ 2)⁻¹ * (|M| * |N|) := by
          gcongr
      _ = |M| * |N| * (p.2 ^ 2)⁻¹ := by ring

/-! ## 2. Removing the constant terms below height `Y` -/

theorem integral_rem_half (hF : Wave F lam a a') {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioo (0 : ℝ) (1 / 2), (fv F (x, y) - a y) = 0 := by
  rw [integral_sub (integrableOn_top (continuousOn_fv hF.cont) hy) (integrable_const _), integral_fv_half hF hy,
    setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), Complex.real_smul]
  push_cast
  ring

/-- The correction `y⁻² (a(Ḡ − b̄) + (F − a) b̄ + a b̄)` above `T`. -/
def corr (T : ℝ) (F G : ℂ → ℂ) (a b : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (above T).indicator (fun q : ℝ × ℝ => ((q.2 ^ 2)⁻¹ : ℝ) •
    (a q.2 * conj (fv G q - b q.2) + (fv F q - a q.2) * conj (b q.2) + a q.2 * conj (b q.2))) p

theorem dens_eq (T : ℝ) (p : ℝ × ℝ) :
    dens T F G a b p = ((p.2 ^ 2)⁻¹ : ℝ) • (fv F p * conj (fv G p)) - corr T F G a b p := by
  unfold dens corr
  by_cases h : p ∈ above T
  · rw [indicator_of_mem h, lamT_of_lt h, lamT_of_lt h, ← smul_sub]
    congr 1
    simp only [map_sub]
    ring
  · rw [indicator_of_notMem h, lamT_of_le (not_lt.1 h), lamT_of_le (not_lt.1 h), sub_zero]

theorem integrableOn_corr (hF : Wave F lam a a') (hG : Wave G mu b b') (T Y : ℝ) :
    IntegrableOn (corr T F G a b) (trunc Y) := by
  refine (integrableOn_trunc ?_ Y).indicator (measurableSet_above T)
  have ha : ContinuousOn (fun q : ℝ × ℝ => a q.2) {p | 0 < p.2} :=
    hF.continuousOn_a.comp continuous_snd.continuousOn fun p hp => hp
  have hb : ContinuousOn (fun q : ℝ × ℝ => conj (b q.2)) {p | 0 < p.2} :=
    Complex.continuous_conj.comp_continuousOn (hG.continuousOn_a.comp continuous_snd.continuousOn fun p hp => hp)
  refine ContinuousOn.smul (f := fun q : ℝ × ℝ => ((q.2 ^ 2)⁻¹ : ℝ)) ?_ (((ha.mul (Complex.continuous_conj.comp_continuousOn
    ((continuousOn_fv hG.cont).sub (hG.continuousOn_a.comp continuous_snd.continuousOn fun p hp => hp)))).add
    (((continuousOn_fv hF.cont).sub ha).mul hb)).add (ha.mul hb))
  exact ContinuousOn.inv₀ (f := fun p : ℝ × ℝ => p.2 ^ 2) (by fun_prop) fun p (hp : 0 < p.2) => pow_ne_zero 2 hp.ne'

theorem integral_corr (hF : Wave F lam a a') (hG : Wave G mu b b') {T Y : ℝ} (hT : 1 ≤ T) (hTY : T ≤ Y) :
    ∫ p in trunc Y, corr T F G a b p = (1 / 2) * ∫ y in Ioo T Y, ((y ^ 2)⁻¹ : ℝ) • (a y * conj (b y)) := by
  rw [integral_trunc_x (integrableOn_corr hF hG T Y)]
  have key : ∀ y ∈ Ioo (0 : ℝ) Y, ∫ x in Ioo (Real.sqrt (1 - y ^ 2)) (1 / 2), corr T F G a b (x, y) =
      (Ioi T).indicator (fun y => (1 / 2 : ℂ) * (((y ^ 2)⁻¹ : ℝ) • (a y * conj (b y)))) y := by
    intro y hy
    by_cases h : T < y
    · have hy1 : 1 - y ^ 2 ≤ 0 := by nlinarith
      rw [indicator_of_mem (show y ∈ Ioi T from h), Real.sqrt_eq_zero_of_nonpos hy1]
      have e : ∀ x : ℝ, corr T F G a b (x, y) = ((y ^ 2)⁻¹ : ℝ) •
          (a y * conj (fv G (x, y) - b y) + (fv F (x, y) - a y) * conj (b y) + a y * conj (b y)) := fun x => by
        unfold corr; rw [indicator_of_mem (show (x, y) ∈ above T from h)]
      simp_rw [e]
      have hy0 : 0 < y := by linarith
      have iG : Integrable (fun x : ℝ => fv G (x, y) - b y) (volume.restrict (Ioo 0 (1 / 2))) :=
        (integrableOn_top (continuousOn_fv hG.cont) hy0).sub (integrable_const _)
      have iF : Integrable (fun x : ℝ => fv F (x, y) - a y) (volume.restrict (Ioo 0 (1 / 2))) :=
        (integrableOn_top (continuousOn_fv hF.cont) hy0).sub (integrable_const _)
      have i1 : Integrable (fun x : ℝ => a y * conj (fv G (x, y) - b y)) (volume.restrict (Ioo 0 (1 / 2))) :=
        integrable_top (V := fun p => a y * conj (fv G p - b y)) (continuousOn_const.mul
          (Complex.continuous_conj.comp_continuousOn ((continuousOn_fv hG.cont).sub continuousOn_const))) hy0
      have i2 : Integrable (fun x : ℝ => (fv F (x, y) - a y) * conj (b y)) (volume.restrict (Ioo 0 (1 / 2))) :=
        iF.mul_const _
      have i12 : Integrable (fun x : ℝ => a y * conj (fv G (x, y) - b y) + (fv F (x, y) - a y) * conj (b y))
          (volume.restrict (Ioo 0 (1 / 2))) := i1.add i2
      rw [integral_smul, integral_add i12 (integrable_const _), integral_add i1 i2, integral_const_mul,
        integral_mul_const, integral_conj, integral_rem_half hG hy0, integral_rem_half hF hy0, setIntegral_const,
        Real.volume_real_Ioo_of_le (by norm_num), Complex.real_smul, Complex.real_smul, Complex.real_smul]
      simp only [map_zero, mul_zero, zero_mul, zero_add, add_zero]
      push_cast
      ring
    · rw [indicator_of_notMem (show y ∉ Ioi T from h)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
      unfold corr
      exact indicator_of_notMem (show (x, y) ∉ above T from h) _
  rw [setIntegral_congr_fun measurableSet_Ioo key, setIntegral_indicator measurableSet_Ioi,
    show Ioo (0 : ℝ) Y ∩ Ioi T = Ioo T Y from by
      ext y; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; constructor
      · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩, integral_const_mul]

/-- **Removing the constant terms below height `Y`.** -/
theorem trunc_split (hF : Wave F lam a a') (hG : Wave G mu b b') {T Y : ℝ} (hT : 1 ≤ T) (hTY : T ≤ Y) :
    ∫ p in trunc Y, dens T F G a b p = (∫ p in trunc Y, ((p.2 ^ 2)⁻¹ : ℝ) • (fv F p * conj (fv G p))) -
      (1 / 2) * ∫ y in Ioo T Y, ((y ^ 2)⁻¹ : ℝ) • (a y * conj (b y)) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ) • (fv F p * conj (fv G p))) {p | 0 < p.2} :=
    ContinuousOn.smul (f := fun p : ℝ × ℝ => ((p.2 ^ 2)⁻¹ : ℝ))
      (ContinuousOn.inv₀ (f := fun p : ℝ × ℝ => p.2 ^ 2) (by fun_prop) fun p (hp : 0 < p.2) => pow_ne_zero 2 hp.ne')
      ((continuousOn_fv hF.cont).mul (continuousOn_cfv hG.cont))
  rw [← integral_corr hF hG hT hTY, ← integral_sub (integrableOn_trunc hc Y) (integrableOn_corr hF hG T Y)]
  exact setIntegral_congr_fun (measurableSet_trunc Y) fun p _ => dens_eq T p

end RH.WaveSystem.TrackC2
