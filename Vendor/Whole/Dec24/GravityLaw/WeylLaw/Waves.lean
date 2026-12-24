import Vendor.Whole.Dec22.HartnollAdelic.WaveCount

/-!
# Energy and mass of a finite combination of basis waves

The basis: a Hilbert basis `b` of `H = L²(tile)` with `b i` the class of a Hecke wave `ψ i` of parameter `s i`.

* `lintegral_e`, `integral_tile`: integrals over the tile are integrals over the table with `dx dy/y²`.
* `Good f g`: `f` is `C²`, vanishes on the walls, has finite energy, and `f_xx + f_yy = g` on the table; closed under finite
  combinations (`Good.sum`).
* `ev`: the eigenvalue `¼ + (Im s)²`; `good_wave`: a wave is `Good` with `g = −ev · ψ/y²`.
* `table_orth`: the waves of the basis are orthonormal for `dx dy/y²` on the table.
* `mass_comb`, `energy_comb`: for `f = ∑ aᵢ ψᵢ`, `∫ |f|² dx dy/y² = ∑ |aᵢ|²` and `∫ (|f_x|² + |f_y|²) = ∑ evᵢ |aᵢ|²`.

On the proof path: the two quadratic forms on the span of the waves, whose comparison on a grid of squares gives Weyl's law
for the tile (`RH.GravityLaw.WeylLaw.weyl_law`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set UpperHalfPlane RH.BilliardBound

open scoped ENNReal ComplexConjugate

/-! ## 1. The tile and the table -/

/-- The value at `x + iy`. -/
def at' (f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := f (p.1 + p.2 * Complex.I)

/-- The coordinates of a point of `ℍ`. -/
noncomputable def xy (z : ℍ) : ℝ × ℝ := (z.re, z.im)

theorem continuous_xy : Continuous xy := continuous_re.prodMk continuous_im

/-- The hyperbolic area on the table, `dx dy/y²`. -/
noncomputable def hypA : Measure (ℝ × ℝ) := (volume.restrict table).withDensity fun p => ENNReal.ofReal (p.2 ^ 2)⁻¹

theorem measurable_dens : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2)⁻¹ := by fun_prop

/-- **The hyperbolic area of the tile in coordinates is `dx dy/y²` on the table.** -/
theorem mp_xy : MeasurePreserving xy ((volume : Measure ℍ).restrict tile) hypA := by
  refine ⟨continuous_xy.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply continuous_xy.measurable hS, ← lintegral_indicator_one (continuous_xy.measurable hS), hypA,
    withDensity_apply _ hS, ← lintegral_indicator hS]
  have h := lintegral_tile (G := fun z : ℂ => S.indicator (fun _ => (1 : ℝ≥0∞)) (z.re, z.im)) (by
    exact (measurable_const.indicator hS).comp continuous_xy.measurable)
  refine Eq.trans ?_ (h.trans ?_)
  · refine lintegral_congr fun z => ?_
    by_cases hz : xy z ∈ S
    · rw [indicator_of_mem (show z ∈ xy ⁻¹' S from hz), indicator_of_mem (show ((z : ℂ).re, (z : ℂ).im) ∈ S from hz)]; rfl
    · rw [indicator_of_notMem (show z ∉ xy ⁻¹' S from hz),
        indicator_of_notMem (show ((z : ℂ).re, (z : ℂ).im) ∉ S from hz)]
  · refine lintegral_congr fun p => ?_
    have e1 : (p.1 + p.2 * Complex.I : ℂ).re = p.1 := by simp
    have e2 : (p.1 + p.2 * Complex.I : ℂ).im = p.2 := by simp
    simp only [e1, e2, Prod.mk.eta]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem hp, mul_one]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero]

/-- An integral over the tile is the integral over the table with weight `1/y²`. -/
theorem integral_tile {G : ℝ × ℝ → ℂ} (hG : AEStronglyMeasurable G hypA) :
    ∫ z in tile, G (xy z) = ∫ p in table, G p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [← integral_map continuous_xy.measurable.aemeasurable (by rw [mp_xy.map_eq]; exact hG), mp_xy.map_eq, hypA,
    integral_withDensity_eq_integral_toReal_smul measurable_dens (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_comm]

theorem hypA_ac : hypA ≪ (volume : Measure (ℝ × ℝ)).restrict table := withDensity_absolutelyContinuous _ _

/-! ## 2. Finite combinations -/

/-- `f` is `C²` on the upper half plane, vanishes on the walls, has finite energy, and `f_xx + f_yy = g` on the table. -/
structure Good (f : ℂ → ℂ) (g : ℝ × ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ 2 f upper
  walls : Walls f
  fin : IntegrableOn (energy f) table
  eq : ∀ p ∈ table, pxx f p + pyy f p = g p

theorem Good.c1 {f : ℂ → ℂ} {g : ℝ × ℝ → ℂ} (h : Good f g) : ContDiffOn ℝ 1 f upper := h.smooth.of_le (by norm_num)

section Linear

variable {f f' : ℂ → ℂ} {c : ℂ}

/-- A combination `c f + f'`. -/
def comb (c : ℂ) (f f' : ℂ → ℂ) (z : ℂ) : ℂ := c * f z + f' z

theorem px_comb (h : ContDiffOn ℝ 1 f upper) (h' : ContDiffOn ℝ 1 f' upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    px (comb c f f') p = c * px f p + px f' p :=
  (((hasDerivAt_px h hp p.1).const_mul c).add (hasDerivAt_px h' hp p.1)).deriv

theorem py_comb (h : ContDiffOn ℝ 1 f upper) (h' : ContDiffOn ℝ 1 f' upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    py (comb c f f') p = c * py f p + py f' p :=
  (((hasDerivAt_py h hp p.1).const_mul c).add (hasDerivAt_py h' hp p.1)).deriv

theorem pxx_comb (h : ContDiffOn ℝ 2 f upper) (h' : ContDiffOn ℝ 2 f' upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pxx (comb c f f') p = c * pxx f p + pxx f' p := by
  have e : (fun x : ℝ => px (comb c f f') (x, p.2)) = fun x => c * px f (x, p.2) + px f' (x, p.2) := by
    funext x; exact px_comb (h.of_le (by norm_num)) (h'.of_le (by norm_num)) hp
  unfold pxx
  rw [e]
  exact (((hasDerivAt_pxx h hp p.1).const_mul c).add (hasDerivAt_pxx h' hp p.1)).deriv

theorem pyy_comb (h : ContDiffOn ℝ 2 f upper) (h' : ContDiffOn ℝ 2 f' upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pyy (comb c f f') p = c * pyy f p + pyy f' p := by
  have e : (fun y : ℝ => py (comb c f f') (p.1, y)) =ᶠ[nhds p.2] fun y => c * py f (p.1, y) + py f' (p.1, y) := by
    filter_upwards [lt_mem_nhds hp] with y hy
    exact py_comb (h.of_le (by norm_num)) (h'.of_le (by norm_num)) (p := (p.1, y)) hy
  unfold pyy
  rw [e.deriv_eq]
  exact (((hasDerivAt_pyy h hp p.1).const_mul c).add (hasDerivAt_pyy h' hp p.1)).deriv

theorem norm_comb_sq (a b : ℂ) : ‖c * a + b‖ ^ 2 ≤ 2 * ‖c‖ ^ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_le (c * a) b
  rw [norm_mul] at h1
  nlinarith [sq_nonneg (‖c‖ * ‖a‖ - ‖b‖), norm_nonneg (c * a + b), mul_nonneg (norm_nonneg c) (norm_nonneg a), norm_nonneg b]

theorem continuousOn_energy (h : ContDiffOn ℝ 1 f upper) : ContinuousOn (energy f) {p | 0 < p.2} :=
  ((continuousOn_px h).norm.pow 2).add ((continuousOn_py h).norm.pow 2)

theorem Good.comb {g g' : ℝ × ℝ → ℂ} (h : Good f g) (h' : Good f' g') (c : ℂ) :
    Good (comb c f f') fun p => c * g p + g' p := by
  have hs : ContDiffOn ℝ 2 (WeylLaw.comb c f f') upper := (contDiffOn_const.mul h.smooth).add h'.smooth
  refine ⟨hs, fun x y a b d e k => ?_, ?_, fun p hp => ?_⟩
  · unfold WeylLaw.comb; rw [h.walls x y a b d e k, h'.walls x y a b d e k]; simp
  · refine Integrable.mono' ((h.fin.const_mul (2 * ‖c‖ ^ 2)).add (h'.fin.const_mul 2))
      (((continuousOn_energy (hs.of_le (by norm_num))).mono table_subset_upper).aestronglyMeasurable
        measurableSet_table) ?_
    filter_upwards [ae_restrict_mem measurableSet_table] with p hp
    have hy := table_subset_upper hp
    rw [Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _ _)]
    simp only [energy, Pi.add_apply]
    rw [px_comb h.c1 h'.c1 hy, py_comb h.c1 h'.c1 hy]
    have h1 := norm_comb_sq (c := c) (px f p) (px f' p)
    have h2 := norm_comb_sq (c := c) (py f p) (py f' p)
    linarith
  · have hy := table_subset_upper hp
    rw [pxx_comb h.smooth h'.smooth hy, pyy_comb h.smooth h'.smooth hy, ← h.eq p hp, ← h'.eq p hp]
    ring

theorem good_zero : Good (fun _ => 0) fun _ => 0 := by
  have e1 : px (fun _ => 0) = fun _ => 0 := by funext p; simp [px]
  have e2 : py (fun _ => 0) = fun _ => 0 := by funext p; simp [py]
  refine ⟨contDiffOn_const, fun x y _ _ _ _ _ => rfl, ?_, fun p _ => ?_⟩
  · have : energy (fun _ => 0) = fun _ => 0 := by funext p; simp [energy, e1, e2]
    rw [this]; exact integrableOn_zero
  · simp [pxx, pyy, e1, e2]

theorem Good.sum {ι : Type*} {ψ : ι → ℂ → ℂ} {g : ι → ℝ × ℝ → ℂ} (h : ∀ i, Good (ψ i) (g i)) (F : Finset ι) (a : ι → ℂ) :
    Good (fun z => ∑ i ∈ F, a i * ψ i z) fun p => ∑ i ∈ F, a i * g i p := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using good_zero
  | insert i F hi ih =>
    have := (h i).comb ih (a i)
    simp_rw [Finset.sum_insert hi]
    exact this

end Linear

/-! ## 3. The basis -/

/-- The eigenvalue `¼ + (Im s)²` of a wave of parameter `s`. -/
noncomputable def ev (s : ℂ) : ℝ := 1 / 4 + s.im ^ 2

theorem lap_eq_ev {s : ℂ} (hs : s.re = 1 / 2) : RH.SelbergHalf.lap 2 s = (ev s : ℂ) := by
  unfold RH.SelbergHalf.lap ev
  apply Complex.ext
  · rw [Complex.ofReal_re]; simp [Complex.mul_re, hs]; ring
  · rw [Complex.ofReal_im]; simp [Complex.mul_im, hs]; ring

theorem good_wave {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    Good ψ fun p => -(ev s : ℂ) * (at' ψ p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) := by
  refine ⟨by exact_mod_cast h.smooth 2, h.walls, h.finite_energy, fun p hp => ?_⟩
  have hy : 0 < p.2 := table_subset_upper hp
  have h1 := h.lap ⟨p.1 + p.2 * Complex.I, mem_upper hy⟩
  have h2 : RH.Paths.Scattering.hypLap ψ (p.1 + p.2 * Complex.I) =
      RH.SelbergHalf.lap 2 s * ψ (p.1 + p.2 * Complex.I) := h1
  rw [hypLap_eq, lap_eq_ev h.half] at h2
  have hy' : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  unfold at'
  push_cast
  field_simp
  linear_combination -h2

/-- The mass density `|f|²/y²` is integrable on the table. -/
theorem Good.mass {f : ℂ → ℂ} {g : ℝ × ℝ → ℂ} (h : Good f g) :
    IntegrableOn (fun p : ℝ × ℝ => ‖at' f p‖ ^ 2 / p.2 ^ 2) table := integrableOn_norm h.c1 h.walls h.fin

theorem continuousOn_at {f : ℂ → ℂ} (h : ContDiffOn ℝ 1 f upper) : ContinuousOn (at' f) {p | 0 < p.2} :=
  continuousOn_pt h.continuousOn

theorem Good.meas {f : ℂ → ℂ} {g : ℝ × ℝ → ℂ} (h : Good f g) : AEStronglyMeasurable (at' f) (volume.restrict table) :=
  ((continuousOn_at h.c1).mono table_subset_upper).aestronglyMeasurable measurableSet_table

/-- `f̄ f'/y²` is integrable on the table. -/
theorem Good.pair {f f' : ℂ → ℂ} {g g' : ℝ × ℝ → ℂ} (h : Good f g) (h' : Good f' g') :
    IntegrableOn (fun p : ℝ × ℝ => conj (at' f p) * at' f' p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) table := by
  refine Integrable.mono' (h.mass.add h'.mass) (((Complex.continuous_conj.comp_aestronglyMeasurable h.meas).mul
    h'.meas).mul (Complex.continuous_ofReal.measurable.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply, div_eq_mul_inv]
  rw [← add_mul]
  gcongr
  nlinarith [sq_nonneg (‖at' f p‖ - ‖at' f' p‖), sq_nonneg ‖at' f p‖, sq_nonneg ‖at' f' p‖]

section Basis

variable {ι : Type*} (b : HilbertBasis ι ℂ H) {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
  (hw : ∀ i, HeckeWave (ψ i) (s i) (lam i)) (hb : ∀ i, (b i : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ψ i z)

include hw hb

theorem inner_basis (i : ι) (v : H) {G : ℝ × ℝ → ℂ} (hG : AEStronglyMeasurable G (volume.restrict table))
    (hv : (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => G (xy z)) :
    inner ℂ (b i) v = ∫ p in table, G p * conj (at' (ψ i) p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [inner_eq _ _ (hb i) hv, ← integral_tile (G := fun p => G p * conj (at' (ψ i) p))
    ((hG.mul (Complex.continuous_conj.comp_aestronglyMeasurable (good_wave (hw i)).meas)).mono_ac hypA_ac)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [at', xy]
  rw [show (((z.re, z.im) : ℝ × ℝ).1 + ((z.re, z.im) : ℝ × ℝ).2 * Complex.I : ℂ) = z from coe_eq z]

/-- **The waves of the basis are orthonormal on the table for `dx dy/y²`.** -/
theorem table_orth [DecidableEq ι] (i j : ι) :
    ∫ p in table, conj (at' (ψ i) p) * at' (ψ j) p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = if i = j then 1 else 0 := by
  have h1 := orthonormal_iff_ite.1 b.orthonormal i j
  rw [inner_basis b hw hb i (b j) (good_wave (hw j)).meas (by
    refine (hb j).trans (ae_of_all _ fun z => ?_)
    simp only [at', xy]
    rw [show (((z.re, z.im) : ℝ × ℝ).1 + ((z.re, z.im) : ℝ × ℝ).2 * Complex.I : ℂ) = z from coe_eq z])] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only; ring

/-- `∫ f̄ (∑ dᵢ ψᵢ)/y² = ∑ ā̄ᵢ dᵢ` for `f = ∑ aᵢ ψᵢ`. -/
theorem pair_comb (F : Finset ι) (a d : ι → ℂ) :
    ∫ p in table, conj (at' (fun z => ∑ i ∈ F, a i * ψ i z) p) * at' (fun z => ∑ i ∈ F, d i * ψ i z) p *
      (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = ∑ i ∈ F, conj (a i) * d i := by
  classical
  have e : ∀ p : ℝ × ℝ, conj (at' (fun z => ∑ i ∈ F, a i * ψ i z) p) * at' (fun z => ∑ i ∈ F, d i * ψ i z) p *
      (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = ∑ i ∈ F, ∑ j ∈ F, conj (a i) * d j *
        (conj (at' (ψ i) p) * at' (ψ j) p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) := by
    intro p
    simp only [at', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hi := fun i j => (good_wave (hw i)).pair (good_wave (hw j))
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  refine Finset.sum_congr rfl fun i hiF => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  simp_rw [integral_const_mul, table_orth b hw hb]
  simp [hiF]

/-- **Mass**: `∫ |f|² dx dy/y² = ∑ |aᵢ|²` for `f = ∑ aᵢ ψᵢ`. -/
theorem mass_comb (F : Finset ι) (a : ι → ℂ) :
    ∫ p in table, ‖at' (fun z => ∑ i ∈ F, a i * ψ i z) p‖ ^ 2 / p.2 ^ 2 = ∑ i ∈ F, ‖a i‖ ^ 2 := by
  have h := pair_comb b hw hb F a a
  have e : ∀ p : ℝ × ℝ, conj (at' (fun z => ∑ i ∈ F, a i * ψ i z) p) * at' (fun z => ∑ i ∈ F, a i * ψ i z) p *
      (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = ((‖at' (fun z => ∑ i ∈ F, a i * ψ i z) p‖ ^ 2 / p.2 ^ 2 : ℝ) : ℂ) := by
    intro p; rw [Complex.conj_mul']; push_cast; ring
  simp_rw [e, Complex.conj_mul'] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- **Energy**: `∫ (|f_x|² + |f_y|²) = ∑ evᵢ |aᵢ|²` for `f = ∑ aᵢ ψᵢ`, by Green's identity on the table. -/
theorem energy_comb (F : Finset ι) (a : ι → ℂ) :
    ∫ p in table, energy (fun z => ∑ i ∈ F, a i * ψ i z) p = ∑ i ∈ F, ev (s i) * ‖a i‖ ^ 2 := by
  have hg := Good.sum (fun i => good_wave (hw i)) F a
  have hd := Good.sum (fun i => good_wave (hw i)) F fun i => -(ev (s i) : ℂ) * a i
  set f : ℂ → ℂ := fun z => ∑ i ∈ F, a i * ψ i z with hf
  have e : ∀ p ∈ table, conj (f (p.1 + p.2 * Complex.I)) * (pxx f p + pyy f p) =
      conj (at' f p) * at' (fun z => ∑ i ∈ F, -(ev (s i) : ℂ) * a i * ψ i z) p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro p hp
    rw [hg.eq p hp, mul_assoc]
    congr 1
    simp only [at', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h1 := green hg.smooth hg.walls (integrableOn_mass hg.c1 hg.walls hg.fin) hg.fin
    ((integrableOn_congr_fun e measurableSet_table).2 (hg.pair hd))
  rw [setIntegral_congr_fun measurableSet_table e, pair_comb b hw hb F] at h1
  have h2 : ∑ i ∈ F, conj (a i) * (-(ev (s i) : ℂ) * a i) = -((∑ i ∈ F, ev (s i) * ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.conj_mul']; ring
  rw [h2] at h1
  have h3 := neg_injective h1
  exact (Complex.ofReal_injective h3).symm

end Basis

end RH.GravityLaw.WeylLaw
