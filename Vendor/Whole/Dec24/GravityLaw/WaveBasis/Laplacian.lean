import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Basis
import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Diagonal

/-!
# The Laplacian of the table in the basis of Hecke waves

* `IsTableFn f`: `f` is smooth on the upper half plane, zero on the three walls, of finite energy on the table, with
  `hypLap f = −y²(f_xx + f_yy)` square-integrable on the tile. `IsOddTableFn f`: the same for `f` invariant under `SL₂(ℤ)`
  and odd under `z ↦ −z̄`, which then vanishes on the walls.
* `inner_real`: `⟨f, hypLap f⟩` is the energy of `f`, so it is real; `lap_symm`: so `hypLap` is symmetric on these `f`.
* `lap_coeff`: the coefficients of `hypLap f` in a basis of Hecke waves are `s_j(1 − s_j)` times those of `f`.
* `lapOp`, `lapOpOdd`: the Laplacian on these functions as an operator of `L²(tile)`.
* `closure_lapOp`, `closure_lapOpOdd`: its closure is the operator `∑ s_j(1 − s_j) c_j b_j` on its natural domain, which is
  self-adjoint.
* `finite_im_le`, `tendsto_im`: in every basis of Hecke waves `|Im s_j| ≤ T` for finitely many `j` only.

On the proof path: near a spacelike singularity the Wheeler–DeWitt operator of Hartnoll–Yang's table is this Laplacian;
these theorems give it as a self-adjoint operator with a discrete spectrum and the Hecke waves as eigenbasis.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveBasis

open MeasureTheory Set UpperHalfPlane Topology Filter RH.BilliardBound

open scoped ENNReal ComplexConjugate MatrixGroups

open RH.Paths.Scattering (hypLap)

/-! ## 1. The functions -/

/-- Smooth on the half plane, zero on the walls, of finite energy on the table, with square-integrable Laplacian. -/
structure IsTableFn (f : ℂ → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiffOn ℝ n f upper
  walls : Walls f
  finite_energy : IntegrableOn (energy f) table
  memLp_lap : MemLp (fun z : ℍ => hypLap f z) 2 ((volume : Measure ℍ).restrict tile)

/-- Smooth on the half plane, invariant under `SL₂(ℤ)`, odd under `z ↦ −z̄`, of finite energy on the table, with
square-integrable Laplacian. -/
structure IsOddTableFn (f : ℂ → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiffOn ℝ n f upper
  inv : ∀ (γ : SL(2, ℤ)) (z : ℍ), f (γ • z : ℍ) = f z
  odd : ∀ z : ℍ, f (-(starRingEnd ℂ) (z : ℂ)) = -f z
  finite_energy : IntegrableOn (energy f) table
  memLp_lap : MemLp (fun z : ℍ => hypLap f z) 2 ((volume : Measure ℍ).restrict tile)

theorem IsOddTableFn.oddW {f : ℂ → ℂ} (h : IsOddTableFn f) : BilliardBound.Odd fun z : ℍ => f z := by
  intro g z
  show f ↑(g • z) = (chi g : ℂ) * f ↑z
  obtain ⟨σ, hg | hg⟩ := W_cases g
  · rw [hg.2, hg.1, h.inv]
    simp
  · rw [hg.2, hg.1, UpperHalfPlane.coe_J_smul, h.odd, h.inv]
    simp

/-- An odd automorphic function vanishes on the walls. -/
theorem IsOddTableFn.tableFn {f : ℂ → ℂ} (h : IsOddTableFn f) : IsTableFn f :=
  ⟨h.smooth, odd_walls h.oddW, h.finite_energy, h.memLp_lap⟩

theorem IsTableFn.c1 {f : ℂ → ℂ} (h : IsTableFn f) : ContDiffOn ℝ 1 f upper := by exact_mod_cast h.smooth 1

theorem IsTableFn.c2 {f : ℂ → ℂ} (h : IsTableFn f) : ContDiffOn ℝ 2 f upper := by exact_mod_cast h.smooth 2

/-- Such a function is square-integrable on the tile. -/
theorem IsTableFn.memLp {f : ℂ → ℂ} (h : IsTableFn f) :
    MemLp (fun z : ℍ => f z) 2 ((volume : Measure ℍ).restrict tile) := by
  have hc := continuous_of_smooth h.c2
  refine memLp_of_sq hc ?_
  have e := lintegral_tile (G := fun z : ℂ => ‖f z‖ₑ ^ 2) (hc.measurable.enorm.pow_const 2)
  rw [e]
  have hi := (integrableOn_norm h.c1 h.walls h.finite_energy).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hi
  refine ne_top_of_le_ne_top hi.ne (lintegral_mono fun p => le_of_eq ?_)
  rw [Real.enorm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ## 2. Linear combinations -/

section

variable {f g : ℂ → ℂ}

theorem px_add (hf : ContDiffOn ℝ 1 f upper) (hg : ContDiffOn ℝ 1 g upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    px (fun z => f z + g z) p = px f p + px g p :=
  ((hasDerivAt_px hf hp p.1).add (hasDerivAt_px hg hp p.1)).deriv

theorem py_add (hf : ContDiffOn ℝ 1 f upper) (hg : ContDiffOn ℝ 1 g upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    py (fun z => f z + g z) p = py f p + py g p :=
  ((hasDerivAt_py hf hp p.1).add (hasDerivAt_py hg hp p.1)).deriv

theorem pxx_add (hf : ContDiffOn ℝ 2 f upper) (hg : ContDiffOn ℝ 2 g upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pxx (fun z => f z + g z) p = pxx f p + pxx g p := by
  have e : (fun x : ℝ => px (fun z => f z + g z) (x, p.2)) = fun x : ℝ => px f (x, p.2) + px g (x, p.2) :=
    funext fun x => px_add (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) (p := (x, p.2)) hp
  unfold pxx
  rw [e]
  exact ((hasDerivAt_pxx hf hp p.1).add (hasDerivAt_pxx hg hp p.1)).deriv

theorem pyy_add (hf : ContDiffOn ℝ 2 f upper) (hg : ContDiffOn ℝ 2 g upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    pyy (fun z => f z + g z) p = pyy f p + pyy g p := by
  have e : (fun y : ℝ => py (fun z => f z + g z) (p.1, y)) =ᶠ[𝓝 p.2] fun y : ℝ => py f (p.1, y) + py g (p.1, y) := by
    filter_upwards [lt_mem_nhds hp] with y hy
    exact py_add (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) (p := (p.1, y)) hy
  unfold pyy
  rw [e.deriv_eq]
  exact ((hasDerivAt_pyy hf hp p.1).add (hasDerivAt_pyy hg hp p.1)).deriv

theorem px_smul (c : ℂ) (p : ℝ × ℝ) : px (fun z => c * f z) p = c * px f p := deriv_const_mul_field c

theorem py_smul (c : ℂ) (p : ℝ × ℝ) : py (fun z => c * f z) p = c * py f p := deriv_const_mul_field c

theorem pxx_smul (c : ℂ) (p : ℝ × ℝ) : pxx (fun z => c * f z) p = c * pxx f p := by
  unfold pxx
  simp only [px_smul]
  exact deriv_const_mul_field c

theorem pyy_smul (c : ℂ) (p : ℝ × ℝ) : pyy (fun z => c * f z) p = c * pyy f p := by
  unfold pyy
  simp only [py_smul]
  exact deriv_const_mul_field c

theorem hypLap_add (hf : ContDiffOn ℝ 2 f upper) (hg : ContDiffOn ℝ 2 g upper) (z : ℍ) :
    hypLap (fun z => f z + g z) z = hypLap f z + hypLap g z := by
  have hz : 0 < ((z.re, z.im) : ℝ × ℝ).2 := z.im_pos
  simp only [hypLap_eq_Lh, Lh, lapE, pxx_add hf hg hz, pyy_add hf hg hz]
  ring

theorem hypLap_smul (c : ℂ) (z : ℍ) : hypLap (fun z => c * f z) z = c * hypLap f z := by
  simp only [hypLap_eq_Lh, Lh, lapE, pxx_smul, pyy_smul]
  ring

theorem energy_add_le (hf : ContDiffOn ℝ 1 f upper) (hg : ContDiffOn ℝ 1 g upper) {p : ℝ × ℝ} (hp : 0 < p.2) :
    energy (fun z => f z + g z) p ≤ 2 * energy f p + 2 * energy g p := by
  have key : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  unfold energy
  rw [px_add hf hg hp, py_add hf hg hp]
  linarith [key (px f p) (px g p), key (py f p) (py g p)]

theorem continuousOn_energy (hf : ContDiffOn ℝ 1 f upper) : ContinuousOn (energy f) {p | 0 < p.2} :=
  ((continuousOn_px hf).norm.pow 2).add ((continuousOn_py hf).norm.pow 2)

theorem IsTableFn.add (hf : IsTableFn f) (hg : IsTableFn g) : IsTableFn fun z => f z + g z where
  smooth n := (hf.smooth n).add (hg.smooth n)
  walls x y a b c d e := by
    show f _ + g _ = 0
    rw [hf.walls x y a b c d e, hg.walls x y a b c d e, add_zero]
  finite_energy := by
    refine ((hf.finite_energy.const_mul 2).add (hg.finite_energy.const_mul 2)).mono'
      (((continuousOn_energy (hf.c1.add hg.c1)).mono table_subset_upper).aestronglyMeasurable measurableSet_table) ?_
    filter_upwards [ae_restrict_mem measurableSet_table] with p hp
    rw [Real.norm_of_nonneg (energy_nonneg _ _)]
    exact energy_add_le hf.c1 hg.c1 (table_subset_upper hp)
  memLp_lap := (memLp_congr_ae (ae_of_all _ fun z => hypLap_add hf.c2 hg.c2 z)).2 (hf.memLp_lap.add hg.memLp_lap)

theorem IsTableFn.smul (c : ℂ) (hf : IsTableFn f) : IsTableFn fun z => c * f z where
  smooth n := contDiffOn_const.mul (hf.smooth n)
  walls x y a b d e h := by
    show c * f _ = 0
    rw [hf.walls x y a b d e h, mul_zero]
  finite_energy := by
    have e : energy (fun z => c * f z) = fun p => ‖c‖ ^ 2 * energy f p := funext fun p => by
      unfold energy
      rw [px_smul, py_smul, norm_mul, norm_mul]
      ring
    rw [e]
    exact hf.finite_energy.const_mul _
  memLp_lap := (memLp_congr_ae (ae_of_all _ fun z => hypLap_smul c z)).2 (hf.memLp_lap.const_mul c)

theorem IsOddTableFn.add (hf : IsOddTableFn f) (hg : IsOddTableFn g) : IsOddTableFn fun z => f z + g z where
  smooth := (hf.tableFn.add hg.tableFn).smooth
  inv γ z := by rw [hf.inv, hg.inv]
  odd z := by rw [hf.odd, hg.odd]; ring
  finite_energy := (hf.tableFn.add hg.tableFn).finite_energy
  memLp_lap := (hf.tableFn.add hg.tableFn).memLp_lap

theorem IsOddTableFn.smul (c : ℂ) (hf : IsOddTableFn f) : IsOddTableFn fun z => c * f z where
  smooth := (hf.tableFn.smul c).smooth
  inv γ z := by rw [hf.inv]
  odd z := by rw [hf.odd]; ring
  finite_energy := (hf.tableFn.smul c).finite_energy
  memLp_lap := (hf.tableFn.smul c).memLp_lap

end

/-- A Hecke wave is one of these functions, with `hypLap ψ = s(1 − s) ψ`. -/
theorem oddTableFn_of_wave {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) : IsOddTableFn ψ where
  smooth := h.smooth
  inv := h.inv
  odd := h.odd
  finite_energy := h.finite_energy
  memLp_lap := (memLp_congr_ae (ae_of_all _ fun z => h.lap z)).2
    ((memLp_of_sq h.continuous_upper h.lintegral_tile_ne_top).const_mul _)

theorem oddTableFn_zero : IsOddTableFn fun _ => 0 := by
  obtain ⟨ψ, s, lam, h, -⟩ := exists_heckeWave
  have h1 := (oddTableFn_of_wave h).smul 0
  simpa only [zero_mul] using h1

/-! ## 3. Green's identity: the Laplacian is symmetric -/

/-- The integral over the tile in the coordinates of the table. -/
theorem integral_tile (G : ℂ → ℂ) :
    ∫ z : ℍ in tile, G z = ∫ p in table, ((p.2 ^ 2)⁻¹ : ℝ) • G (p.1 + p.2 * Complex.I) := by
  have h := integral_halfPlane ((UpperHalfPlane.coe '' tile).indicator G)
  have e1 : ∫ w : ℍ, (UpperHalfPlane.coe '' tile).indicator G w = ∫ z : ℍ in tile, G z := by
    rw [← integral_indicator measurableSet_tile]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ tile
    · simp only [indicator_of_mem hw, indicator_of_mem (mem_image_of_mem UpperHalfPlane.coe hw)]
    · have : (w : ℂ) ∉ UpperHalfPlane.coe '' tile := by
        rintro ⟨v, hv, he⟩
        exact hw (UpperHalfPlane.ext he ▸ hv)
      simp only [indicator_of_notMem hw, indicator_of_notMem this]
  have hm : ∀ p : ℝ × ℝ, (p.1 + p.2 * Complex.I : ℂ) ∈ UpperHalfPlane.coe '' tile ↔ p ∈ table := fun p => by
    rw [image_tile, mem_preimage, Complex.measurableEquivRealProd_apply]
    simp
  rw [← e1, h, ← integral_indicator measurableSet_table,
    ← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ table
  · have h0 : p ∈ {p : ℝ × ℝ | 0 < p.2} := table_subset_upper hp
    simp only [indicator_of_mem hp, indicator_of_mem h0, indicator_of_mem ((hm p).2 hp)]
  · by_cases h0 : p ∈ {p : ℝ × ℝ | 0 < p.2}
    · simp only [indicator_of_notMem hp, indicator_of_mem h0, indicator_of_notMem fun h => hp ((hm p).1 h), smul_zero]
    · simp only [indicator_of_notMem hp, indicator_of_notMem h0]

/-- `conj f · Δf` is integrable on the table. -/
theorem IsTableFn.integrable_green {f : ℂ → ℂ} (h : IsTableFn f) :
    IntegrableOn (fun p : ℝ × ℝ => conj (f (p.1 + p.2 * Complex.I)) * (pxx f p + pyy f p)) table := by
  have hc := continuous_of_smooth h.c2
  have hi : IntegrableOn (fun z : ℍ => conj (f z) * hypLap f z) tile volume := h.memLp.star.integrable_mul h.memLp_lap
  have hLc : Continuous fun z : ℍ => hypLap f z := by
    simp only [hypLap_eq_Lh]
    exact (Lh_continuous h.c2).neg
  have hm : Measurable fun z : ℍ => ‖conj (f z) * hypLap f z‖ₑ :=
    ((Complex.continuous_conj.comp hc).mul hLc).measurable.enorm
  refine ⟨(((continuousOn_conj h.c2).mul ((continuousOn_pxx h.c2).add (continuousOn_pyy h.c2))).mono
    table_subset_upper).aestronglyMeasurable measurableSet_table, ?_⟩
  have h1 := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at h1 ⊢
  rw [lintegral_tile (G := fun z : ℂ => ‖conj (f z) * hypLap f z‖ₑ) hm] at h1
  refine lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_table fun p hp => ?_)) h1
  have hy : 0 < p.2 := table_subset_upper hp
  simp only [hypLap_eq f p]
  rw [show conj (f (p.1 + p.2 * Complex.I)) * (-((p.2 : ℂ) ^ 2) * (pxx f p + pyy f p)) =
    ((-(p.2 ^ 2) : ℝ) : ℂ) * (conj (f (p.1 + p.2 * Complex.I)) * (pxx f p + pyy f p)) by push_cast; ring,
    enorm_mul (((-(p.2 ^ 2) : ℝ) : ℂ)), ← mul_assoc]
  have e : ‖((-(p.2 ^ 2) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (p.2 ^ 2) := by
    rw [← ofReal_norm, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  rw [e, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- **`⟨f, hypLap f⟩` is the energy of `f`.** -/
theorem inner_eq_energy {f : ℂ → ℂ} (h : IsTableFn f) {v w : H} (hv : (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => f z)
    (hw : (w : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => hypLap f z) :
    inner ℂ v w = ((∫ p in table, energy f p : ℝ) : ℂ) := by
  rw [BilliardBound.inner_eq v w hv hw, integral_tile fun z => hypLap f z * conj (f z)]
  have hg := green h.c2 h.walls (integrableOn_mass h.c1 h.walls h.finite_energy) h.finite_energy h.integrable_green
  have e : ∫ p in table, ((p.2 ^ 2)⁻¹ : ℝ) • (hypLap f (p.1 + p.2 * Complex.I) * conj (f (p.1 + p.2 * Complex.I))) =
      -∫ p in table, conj (f (p.1 + p.2 * Complex.I)) * (pxx f p + pyy f p) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_table fun p hp => ?_
    have hy : (p.2 : ℂ) ≠ 0 := by exact_mod_cast (table_subset_upper hp : 0 < p.2).ne'
    simp only [hypLap_eq f p, Complex.real_smul]
    push_cast
    field_simp
  rw [e, hg, neg_neg]
  rfl

/-- A submodule of pairs with `⟨x, y⟩` real is symmetric. -/
theorem symm_of_real {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {g : Submodule ℂ (V × V)}
    (h : ∀ x ∈ g, (inner ℂ x.1 x.2 : ℂ).im = 0) {x y : V × V} (hx : x ∈ g) (hy : y ∈ g) :
    (inner ℂ x.1 y.2 : ℂ) = inner ℂ x.2 y.1 := by
  have h1 := h _ (g.add_mem hx hy)
  have h2 := h _ (g.add_mem hx (g.smul_mem Complex.I hy))
  have hx0 := h x hx
  have hy0 := h y hy
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_I,
    Complex.neg_re, Complex.neg_im, hx0, hy0] at h1 h2
  rw [← inner_conj_symm x.2 y.1]
  apply Complex.ext
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

/-! ## 4. The operator -/

/-- The pairs `(f, hypLap f)` in `L²(tile) × L²(tile)`, for the functions `IsTableFn`. -/
def lapGraph : Submodule ℂ (H × H) where
  carrier := {x | ∃ f : ℂ → ℂ, IsTableFn f ∧ ((x.1 : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => f z) ∧
    (x.2 : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => hypLap f z}
  add_mem' := by
    rintro x y ⟨f, hf, h1, h2⟩ ⟨g, hg, h3, h4⟩
    refine ⟨_, hf.add hg, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add x.1 y.1, h1, h3] with z a b c
      rw [Prod.fst_add, a, Pi.add_apply, b, c]
    · filter_upwards [Lp.coeFn_add x.2 y.2, h2, h4] with z a b c
      rw [Prod.snd_add, a, Pi.add_apply, b, c, hypLap_add hf.c2 hg.c2]
  zero_mem' := by
    refine ⟨fun _ => 0, oddTableFn_zero.tableFn, ?_, ?_⟩
    · exact Lp.coeFn_zero ℂ 2 _
    · filter_upwards [Lp.coeFn_zero ℂ 2 ((volume : Measure ℍ).restrict tile)] with z a
      have h := hypLap_smul (f := fun _ => 0) 0 z
      simp only [zero_mul] at h
      rw [Prod.snd_zero, a, h]
      rfl
  smul_mem' := by
    rintro c x ⟨f, hf, h1, h2⟩
    refine ⟨_, hf.smul c, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c x.1, h1] with z a b
      rw [Prod.smul_fst, a, Pi.smul_apply, b, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul c x.2, h2] with z a b
      rw [Prod.smul_snd, a, Pi.smul_apply, b, hypLap_smul, smul_eq_mul]

/-- The pairs `(f, hypLap f)` for the functions `IsOddTableFn`. -/
def lapGraphOdd : Submodule ℂ (H × H) where
  carrier := {x | ∃ f : ℂ → ℂ, IsOddTableFn f ∧ ((x.1 : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => f z) ∧
    (x.2 : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => hypLap f z}
  add_mem' := by
    rintro x y ⟨f, hf, h1, h2⟩ ⟨g, hg, h3, h4⟩
    refine ⟨_, hf.add hg, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add x.1 y.1, h1, h3] with z a b c
      rw [Prod.fst_add, a, Pi.add_apply, b, c]
    · filter_upwards [Lp.coeFn_add x.2 y.2, h2, h4] with z a b c
      rw [Prod.snd_add, a, Pi.add_apply, b, c, hypLap_add hf.tableFn.c2 hg.tableFn.c2]
  zero_mem' := by
    refine ⟨fun _ => 0, oddTableFn_zero, ?_, ?_⟩
    · exact Lp.coeFn_zero ℂ 2 _
    · filter_upwards [Lp.coeFn_zero ℂ 2 ((volume : Measure ℍ).restrict tile)] with z a
      have h := hypLap_smul (f := fun _ => 0) 0 z
      simp only [zero_mul] at h
      rw [Prod.snd_zero, a, h]
      rfl
  smul_mem' := by
    rintro c x ⟨f, hf, h1, h2⟩
    refine ⟨_, hf.smul c, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c x.1, h1] with z a b
      rw [Prod.smul_fst, a, Pi.smul_apply, b, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul c x.2, h2] with z a b
      rw [Prod.smul_snd, a, Pi.smul_apply, b, hypLap_smul, smul_eq_mul]

theorem lapGraphOdd_le : lapGraphOdd ≤ lapGraph := fun _ ⟨f, hf, h1, h2⟩ => ⟨f, hf.tableFn, h1, h2⟩

/-- **The Laplacian is symmetric** on these functions. -/
theorem lap_symm {x y : H × H} (hx : x ∈ lapGraph) (hy : y ∈ lapGraph) :
    (inner ℂ x.1 y.2 : ℂ) = inner ℂ x.2 y.1 := by
  refine symm_of_real (g := lapGraph) ?_ hx hy
  rintro x ⟨f, hf, h1, h2⟩
  rw [inner_eq_energy hf h1 h2, Complex.ofReal_im]

/-- The class of a Hecke wave is in the domain, and the Laplacian scales it by `s(1 − s) = ¼ + (Im s)²`. -/
theorem wave_mem_graph {v : H} {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : IsWaveClass v ψ s lam) :
    (v, ((1 / 4 + s.im ^ 2 : ℝ) : ℂ) • v) ∈ lapGraphOdd := by
  refine ⟨ψ, oddTableFn_of_wave h.wave, h.rep, ?_⟩
  filter_upwards [Lp.coeFn_smul ((1 / 4 + s.im ^ 2 : ℝ) : ℂ) v, h.rep] with z a b
  rw [a, Pi.smul_apply, b, h.wave.lap, lap_eq h.wave, smul_eq_mul]

/-- Against a Hecke wave the Laplacian is multiplication by `s(1 − s)`. -/
theorem inner_wave_lap {v : H} {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : IsWaveClass v ψ s lam) {x : H × H}
    (hx : x ∈ lapGraph) : (inner ℂ v x.2 : ℂ) = ((1 / 4 + s.im ^ 2 : ℝ) : ℂ) * inner ℂ v x.1 := by
  have h1 := lap_symm (lapGraphOdd_le (wave_mem_graph h)) hx
  simp only at h1
  rw [h1, inner_smul_left, Complex.conj_ofReal]

section

variable {ι : Type} {b : HilbertBasis ι ℂ H} {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}

theorem lapGraph_le (hb : IsWaveBasis b ψ s lam) :
    lapGraph ≤ (diagOp b fun j => 1 / 4 + (s j).im ^ 2).graph := fun x hx => by
  rw [mem_graph_diagOp]
  intro j
  rw [b.repr_apply_apply, b.repr_apply_apply]
  exact inner_wave_lap (hb j) hx

/-- **The Laplacian in the basis**: for `f` smooth, zero on the walls and of finite energy with `hypLap f` in `L²`, the
coefficients of `hypLap f` are `s_j(1 − s_j)` times those of `f`. -/
theorem lap_coeff (hb : IsWaveBasis b ψ s lam) {f : ℂ → ℂ} (hf : IsTableFn f) (j : ι) :
    b.repr (hf.memLp_lap.toLp _) j = s j * (1 - s j) * b.repr (hf.memLp.toLp _) j := by
  have h := (mem_graph_diagOp b _ _).1 (lapGraph_le hb (x := (hf.memLp.toLp _, hf.memLp_lap.toLp _))
    ⟨f, hf, hf.memLp.coeFn_toLp, hf.memLp_lap.coeFn_toLp⟩) j
  rw [h, ← lap_eq (hb j).wave, RH.SelbergHalf.lap]
  norm_num

/-- The Laplacian `f ↦ hypLap f` as an operator of `L²(tile)`, on the functions `IsTableFn`. -/
noncomputable def lapOp : H →ₗ.[ℂ] H := lapGraph.toLinearPMap

/-- The Laplacian on the odd automorphic functions `IsOddTableFn`. -/
noncomputable def lapOpOdd : H →ₗ.[ℂ] H := lapGraphOdd.toLinearPMap

theorem lapGraph_single : ∀ x ∈ lapGraph, x.1 = 0 → x.2 = 0 := by
  intro x hx h0
  obtain ⟨b, ψ, s, lam, hb, -, -⟩ := exists_waveBasis_joint
  have h := (mem_graph_diagOp b _ _).1 (lapGraph_le hb hx)
  apply b.repr.injective
  ext j
  rw [h j, h0]
  simp

theorem lapOp_graph : lapOp.graph = lapGraph := Submodule.toLinearPMap_graph_eq _ lapGraph_single

theorem lapOpOdd_graph : lapOpOdd.graph = lapGraphOdd :=
  Submodule.toLinearPMap_graph_eq _ fun x hx => lapGraph_single x (lapGraphOdd_le hx)

/-- **The closure of the Laplacian is the operator of the expansion**, for the functions that vanish on the walls. -/
theorem closure_lapOp (hb : IsWaveBasis b ψ s lam) :
    lapOp.IsClosable ∧ lapOp.closure = diagOp b fun j => 1 / 4 + (s j).im ^ 2 :=
  closure_eq_diagOp b _ (fun j => lapOp_graph ▸ lapGraphOdd_le (wave_mem_graph (hb j))) (lapOp_graph ▸ lapGraph_le hb)

/-- **The closure of the Laplacian on the odd automorphic functions is the same operator.** -/
theorem closure_lapOpOdd (hb : IsWaveBasis b ψ s lam) :
    lapOpOdd.IsClosable ∧ lapOpOdd.closure = diagOp b fun j => 1 / 4 + (s j).im ^ 2 :=
  closure_eq_diagOp b _ (fun j => lapOpOdd_graph ▸ wave_mem_graph (hb j))
    (lapOpOdd_graph ▸ lapGraphOdd_le.trans (lapGraph_le hb))

/-- **The Laplacian is essentially self-adjoint** on either class of functions. -/
theorem lapOp_essentially_selfAdjoint : IsSelfAdjoint lapOp.closure ∧ IsSelfAdjoint lapOpOdd.closure := by
  obtain ⟨b, ψ, s, lam, hb, -, -⟩ := exists_waveBasis_joint
  rw [(closure_lapOp hb).2, (closure_lapOpOdd hb).2]
  exact ⟨diagOp_isSelfAdjoint _ _, diagOp_isSelfAdjoint _ _⟩

/-! ## 5. Discreteness, for every basis -/

/-- All the Hecke waves with `|Im s| ≤ T` lie in one finite-dimensional subspace of `L²(tile)`. -/
theorem waves_le_finiteDimensional (T : ℝ) : ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧
    ∀ (v : H) (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), IsWaveClass v ψ s lam → |s.im| ≤ T → v ∈ V := by
  obtain ⟨b, ψ, s, lam, hb, -, hfin⟩ := exists_waveBasis_joint
  refine ⟨Submodule.span ℂ (b '' {j | |(s j).im| ≤ T}), FiniteDimensional.span_of_finite ℂ ((hfin T).image _), ?_⟩
  intro v φ r mu hv hr
  have h0 : ∀ j ∉ (hfin T).toFinset, b.repr v j • b j = 0 := by
    intro j hj
    rw [Set.Finite.mem_toFinset] at hj
    have hj' : T < |(s j).im| := not_le.1 hj
    have h1 := inner_wave_lap (hb j) (lapGraphOdd_le (wave_mem_graph hv))
    simp only at h1
    rw [inner_smul_right] at h1
    have h2 : (((1 / 4 + r.im ^ 2 : ℝ) : ℂ) - ((1 / 4 + (s j).im ^ 2 : ℝ) : ℂ)) * inner ℂ (b j) v = 0 := by
      rw [sub_mul, h1, sub_self]
    have h3 : r.im ^ 2 < (s j).im ^ 2 := sq_lt_sq.2 (hr.trans_lt hj')
    have h4 : ((1 / 4 + r.im ^ 2 : ℝ) : ℂ) - ((1 / 4 + (s j).im ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have := Complex.ofReal_injective h
      linarith
    rw [b.repr_apply_apply, (mul_eq_zero.1 h2).resolve_left h4, zero_smul]
  rw [(b.hasSum_repr v).unique (hasSum_sum_of_ne_finset_zero h0)]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩)
  exact (Set.Finite.mem_toFinset _).1 hj

/-- **Only finitely many waves of the basis have `|Im s_j| ≤ T`.** -/
theorem finite_im_le (hb : IsWaveBasis b ψ s lam) (T : ℝ) : {j | |(s j).im| ≤ T}.Finite := by
  obtain ⟨V, hV, h⟩ := waves_le_finiteDimensional T
  by_contra hinf
  have : Infinite {j | |(s j).im| ≤ T} := Set.infinite_coe_iff.2 hinf
  have hli : LinearIndependent ℂ fun j : {j | |(s j).im| ≤ T} => (⟨b j, h _ _ _ _ (hb j) j.2⟩ : V) :=
    LinearIndependent.of_comp V.subtype (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- **`|Im s_j|` tends to infinity along the basis.** -/
theorem tendsto_im (hb : IsWaveBasis b ψ s lam) : Tendsto (fun j => |(s j).im|) cofinite atTop := by
  rw [tendsto_atTop]
  intro T
  refine (finite_im_le hb T).subset fun j hj => ?_
  exact (not_le.1 (show ¬T ≤ |(s j).im| from hj)).le

end

end RH.GravityLaw.WaveBasis
