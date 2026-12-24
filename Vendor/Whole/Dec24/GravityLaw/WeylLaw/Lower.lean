import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Modes
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Area

/-!
# At least as many waves as walled modes of a grid of squares

* `loBoxes`: the squares of side `1/(2M)` below height `J/(2M)` whose lower left corner is on or outside the unit circle; they
  lie in the table (`cell_sub_table`).
* `lower_le_card`: the number of waves of the basis with eigenvalue below `Λ` is at least the number of walled modes
  `sin sin` of these squares with `m² + n² < Λ/(π²(j + 1)²)`. A combination of more modes than waves can be made orthogonal
  to all these waves; Bessel's inequality in the energy form and Parseval's identity in `L²(tile)` then give
  `Λ · mass ≤ energy`, against `energy < Λ · mass`.

On the proof path: the lower half of Weyl's law on the tile (`RH.GravityLaw.WeylLaw.weyl_law`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set RH.BilliardBound

open scoped ENNReal Real ComplexConjugate

/-! ## 1. The squares inside the table -/

/-- The squares below height `J/(2M)` whose lower left corner is on or outside the unit circle. -/
def loBoxes (M J : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range J).filter fun b => 4 * M ^ 2 ≤ b.1 ^ 2 + b.2 ^ 2

theorem loBoxes_pos {M J : ℕ} {b : ℕ × ℕ} (hb : b ∈ loBoxes M J) :
    b.1 < M ∧ 0 < b.2 ∧ 4 * M ^ 2 ≤ b.1 ^ 2 + b.2 ^ 2 := by
  simp only [loBoxes, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
  refine ⟨hb.1.1, Nat.pos_of_ne_zero fun h0 => ?_, hb.2⟩
  have h1 := hb.2
  have h2 := hb.1.1
  rw [h0] at h1
  nlinarith

theorem cell_sub_table {M J : ℕ} {b : ℕ × ℕ} (hb : b ∈ loBoxes M J) : cell M b ⊆ table := by
  obtain ⟨h1, h2, h3⟩ := loBoxes_pos hb
  have hM : 0 < M := by omega
  have hs := side_pos hM
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  simp only at hx1 hx2 hy1 hy2
  have hb2 : (0 : ℝ) < b.2 := by exact_mod_cast h2
  have hx0 : 0 ≤ (b.1 : ℝ) * side M := by positivity
  have hy0 : 0 < (b.2 : ℝ) * side M := by positivity
  have e4 : (4 * (M : ℝ) ^ 2) * side M ^ 2 = 1 := by unfold side; field_simp; ring
  have h5 : (4 * (M : ℝ) ^ 2) ≤ (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2 := by exact_mod_cast h3
  have h6 : ((b.1 + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast h1
  push_cast at h6
  refine ⟨lt_of_le_of_lt hx0 hx1, ?_, hy0.trans hy1, ?_⟩
  · show x < 1 / 2
    rw [← M_side hM]; nlinarith
  · show 1 < x ^ 2 + y ^ 2
    have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (side M))
    rw [e4] at h7
    have h8 : (b.1 * side M) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx0 hx1.le 2
    have h9 : (b.2 * side M) ^ 2 < y ^ 2 := pow_lt_pow_left₀ hy1 hy0.le two_ne_zero
    nlinarith

/-- The index of a walled mode: a square and `(m, n)`, for the mode `(m + 1, n + 1)`. -/
abbrev Ix : Type := (ℕ × ℕ) × (ℕ × ℕ)

/-- The walled mode of a square. -/
noncomputable def md (M : ℕ) (α : Ix) (z : ℝ × ℝ) : ℝ :=
  sn (α.1.1 * side M) (side M) (α.2.1 + 1) z.1 * sn (α.1.2 * side M) (side M) (α.2.2 + 1) z.2

/-- Its `x` derivative. -/
noncomputable def mx (M : ℕ) (α : Ix) (z : ℝ × ℝ) : ℝ :=
  ((α.2.1 + 1 : ℕ) : ℝ) * π / side M * cs (α.1.1 * side M) (side M) (α.2.1 + 1) z.1 *
    sn (α.1.2 * side M) (side M) (α.2.2 + 1) z.2

/-- Its `y` derivative. -/
noncomputable def my (M : ℕ) (α : Ix) (z : ℝ × ℝ) : ℝ :=
  sn (α.1.1 * side M) (side M) (α.2.1 + 1) z.1 *
    (((α.2.2 + 1 : ℕ) : ℝ) * π / side M * cs (α.1.2 * side M) (side M) (α.2.2 + 1) z.2)

theorem continuous_md (M : ℕ) (α : Ix) : Continuous (md M α) :=
  ((continuous_sn _ _ _).comp continuous_fst).mul ((continuous_sn _ _ _).comp continuous_snd)

theorem continuous_mx (M : ℕ) (α : Ix) : Continuous (mx M α) :=
  (continuous_const.mul ((continuous_cs _ _ _).comp continuous_fst)).mul ((continuous_sn _ _ _).comp continuous_snd)

theorem continuous_my (M : ℕ) (α : Ix) : Continuous (my M α) :=
  ((continuous_sn _ _ _).comp continuous_fst).mul (continuous_const.mul ((continuous_cs _ _ _).comp continuous_snd))

theorem cell_int {M : ℕ} (hM : 0 < M) {b : ℕ × ℕ} (hb : 0 < b.2) {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F {p | 0 < p.2}) :
    IntegrableOn F (cell M b) := by
  have hs := side_pos hM
  have hb' : (0 : ℝ) < b.2 := by exact_mod_cast hb
  have hK : IsCompact (Icc (b.1 * side M) (b.1 * side M + side M) ×ˢ Icc (b.2 * side M) (b.2 * side M + side M)) :=
    isCompact_Icc.prod isCompact_Icc
  refine ((hF.mono fun p hp => ?_).integrableOn_compact hK).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  exact lt_of_lt_of_le (by positivity) hp.2.1

theorem cell_intR {M : ℕ} {b : ℕ × ℕ} {F : ℝ × ℝ → ℝ} (hF : Continuous F) : IntegrableOn F (cell M b) := by
  have hK : IsCompact (Icc (b.1 * side M) (b.1 * side M + side M) ×ˢ Icc (b.2 * side M) (b.2 * side M + side M)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hF.continuousOn.integrableOn_compact hK).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem ind_mul (M : ℕ) (r : Ix → ℝ × ℝ → ℝ) (b : ℕ × ℕ) (q q' : ℕ × ℕ) (z : ℝ × ℝ) :
    (cell M b).indicator (r (b, q)) z * (cell M b).indicator (r (b, q')) z =
      (cell M b).indicator (fun z => r (b, q) z * r (b, q') z) z := by
  by_cases hz : z ∈ cell M b
  · simp only [indicator_of_mem hz]
  · simp only [indicator_of_notMem hz, mul_zero]

theorem cell_disj {M : ℕ} (hM : 0 < M) {b b' : ℕ × ℕ} (h : b ≠ b') {z : ℝ × ℝ} (hz : z ∈ cell M b) : z ∉ cell M b' :=
  fun hz' => Set.disjoint_left.1 (cellc_disj hM h) (prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self hz)
    (prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self hz')

/-- Families on different squares are orthogonal. -/
theorem ind_orth {M : ℕ} (hM : 0 < M) {r : Ix → ℝ × ℝ → ℝ} (hrc : ∀ α, Continuous (r α)) {N : Ix → ℝ}
    (hr : ∀ b q q', ∫ z in cell M b, r (b, q) z * r (b, q') z = if q = q' then N (b, q) else 0) :
    (∀ α β, Integrable fun z => (cell M α.1).indicator (r α) z * (cell M β.1).indicator (r β) z) ∧
    ∀ α β, ∫ z, (cell M α.1).indicator (r α) z * (cell M β.1).indicator (r β) z = if α = β then N α else 0 := by
  have h0 : ∀ α β : Ix, α.1 ≠ β.1 → (fun z => (cell M α.1).indicator (r α) z * (cell M β.1).indicator (r β) z) =
      fun _ => 0 := by
    intro α β h
    funext z
    by_cases hz : z ∈ cell M α.1
    · rw [indicator_of_notMem (cell_disj hM h hz), mul_zero]
    · rw [indicator_of_notMem hz, zero_mul]
  constructor
  · rintro ⟨b, q⟩ ⟨b', q'⟩
    by_cases h : b = b'
    · subst h
      simp only [ind_mul]
      exact (integrable_indicator_iff (measurableSet_cell M b)).2 (cell_intR ((hrc _).mul (hrc _)))
    · rw [h0 _ _ h]; exact integrable_zero _ _ _
  · rintro ⟨b, q⟩ ⟨b', q'⟩
    by_cases h : b = b'
    · subst h
      simp only [ind_mul]
      rw [integral_indicator (measurableSet_cell M b), hr]
      simp only [Prod.mk.injEq, true_and]
    · rw [h0 _ _ h, integral_zero, if_neg fun h2 => h (congrArg Prod.fst h2)]

theorem orth_md (M : ℕ) (hM : 0 < M) (b q q' : ℕ × ℕ) :
    ∫ z in cell M b, md M (b, q) z * md M (b, q') z = if q = q' then side M ^ 2 / 4 else 0 :=
  orth_two (p := fun m => sn (b.1 * side M) (side M) (m + 1)) (q := fun n => sn (b.2 * side M) (side M) (n + 1))
    (sn_orth (side_pos hM)) (sn_orth (side_pos hM)) q q'

theorem orth_mx (M : ℕ) (hM : 0 < M) (b q q' : ℕ × ℕ) :
    ∫ z in cell M b, mx M (b, q) z * mx M (b, q') z =
      if q = q' then (((q.1 + 1 : ℕ) : ℝ) * π / side M) ^ 2 * (side M ^ 2 / 4) else 0 := by
  have h := orth_two (p := fun m => cs (b.1 * side M) (side M) (m + 1)) (q := fun n => sn (b.2 * side M) (side M) (n + 1))
    (cs_orth (side_pos hM)) (sn_orth (side_pos hM)) q q'
  have e : ∀ z, mx M (b, q) z * mx M (b, q') z = (((q.1 + 1 : ℕ) : ℝ) * π / side M) * (((q'.1 + 1 : ℕ) : ℝ) * π / side M) *
      ((cs (b.1 * side M) (side M) (q.1 + 1) z.1 * sn (b.2 * side M) (side M) (q.2 + 1) z.2) *
        (cs (b.1 * side M) (side M) (q'.1 + 1) z.1 * sn (b.2 * side M) (side M) (q'.2 + 1) z.2)) := fun z => by
    unfold mx; ring
  simp_rw [e]
  rw [integral_const_mul]
  refine (congrArg _ h).trans ?_
  split_ifs with hq
  · subst hq; ring
  · rw [mul_zero]

theorem orth_my (M : ℕ) (hM : 0 < M) (b q q' : ℕ × ℕ) :
    ∫ z in cell M b, my M (b, q) z * my M (b, q') z =
      if q = q' then (((q.2 + 1 : ℕ) : ℝ) * π / side M) ^ 2 * (side M ^ 2 / 4) else 0 := by
  have h := orth_two (p := fun m => sn (b.1 * side M) (side M) (m + 1)) (q := fun n => cs (b.2 * side M) (side M) (n + 1))
    (sn_orth (side_pos hM)) (cs_orth (side_pos hM)) q q'
  have e : ∀ z, my M (b, q) z * my M (b, q') z = (((q.2 + 1 : ℕ) : ℝ) * π / side M) * (((q'.2 + 1 : ℕ) : ℝ) * π / side M) *
      ((sn (b.1 * side M) (side M) (q.1 + 1) z.1 * cs (b.2 * side M) (side M) (q.2 + 1) z.2) *
        (sn (b.1 * side M) (side M) (q'.1 + 1) z.1 * cs (b.2 * side M) (side M) (q'.2 + 1) z.2)) := fun z => by
    unfold my; ring
  simp_rw [e]
  rw [integral_const_mul]
  refine (congrArg _ h).trans ?_
  split_ifs with hq
  · subst hq; ring
  · rw [mul_zero]

/-- A finite combination of functions, each cut to its square. -/
noncomputable def cut (M : ℕ) (r : Ix → ℝ × ℝ → ℝ) (A : Finset Ix) (v : Ix → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∑ α ∈ A, v α * (((cell M α.1).indicator (r α) z : ℝ) : ℂ)

theorem ind_memLp {M : ℕ} {r : ℝ × ℝ → ℝ} (hr : Continuous r) (b : ℕ × ℕ) :
    MemLp (fun z => (((cell M b).indicator r z : ℝ) : ℂ)) 2 volume := by
  have e : (fun z => (((cell M b).indicator r z : ℝ) : ℂ)) = (cell M b).indicator fun z => (r z : ℂ) := by
    funext z
    by_cases hz : z ∈ cell M b
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  rw [e, memLp_indicator_iff_restrict (measurableSet_cell M b)]
  have hc : Continuous fun z => (r z : ℂ) := Complex.continuous_ofReal.comp hr
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  exact cell_intR (hc.norm.pow 2)

theorem cut_memLp {M : ℕ} {r : Ix → ℝ × ℝ → ℝ} (hr : ∀ α, Continuous (r α)) (A : Finset Ix) (v : Ix → ℂ) :
    MemLp (cut M r A v) 2 volume := memLp_finsetSum _ fun α _ => (ind_memLp (hr α) α.1).const_mul (v α)

theorem cut_off {M J : ℕ} {r : Ix → ℝ × ℝ → ℝ} {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ) {z : ℝ × ℝ}
    (hz : z ∉ table) : cut M r A v z = 0 :=
  Finset.sum_eq_zero fun α hα => by rw [indicator_of_notMem fun h => hz (cell_sub_table (hA α hα) h)]; simp

/-- The mass of a combination of an orthogonal family. -/
theorem cut_norm {M J : ℕ} (hM : 0 < M) {r : Ix → ℝ × ℝ → ℝ} (hrc : ∀ α, Continuous (r α)) {N : Ix → ℝ}
    (hr : ∀ b q q', ∫ z in cell M b, r (b, q) z * r (b, q') z = if q = q' then N (b, q) else 0)
    {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ) :
    ∫ z in table, ‖cut M r A v z‖ ^ 2 = ∑ α ∈ A, ‖v α‖ ^ 2 * N α := by
  obtain ⟨h1, h2⟩ := ind_orth hM hrc hr
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [cut_off hA v hz]; simp]
  exact sum_orth h1 h2 A v

/-- **A combination of walled modes against a `C²` function**: `∫ (g_x f̄_x + g_y f̄_y) = −∫ g (f̄_xx + f̄_yy)`. -/
theorem cut_parts {M J : ℕ} (hM : 0 < M) {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f upper) :
    ∫ z in table, (cut M (mx M) A v z * conj (px f z) + cut M (my M) A v z * conj (py f z)) =
      -∫ z in table, cut M (md M) A v z * conj (pxx f z + pyy f z) := by
  have hf1 : ContDiffOn ℝ 1 f upper := hf.of_le (by norm_num)
  let P : Ix → ℝ × ℝ → ℂ := fun α z => (mx M α z : ℂ) * conj (px f z) + (my M α z : ℂ) * conj (py f z)
  let Q : Ix → ℝ × ℝ → ℂ := fun α z => (md M α z : ℂ) * conj (pxx f z + pyy f z)
  have cc : ∀ {G : ℝ × ℝ → ℂ} {r : ℝ × ℝ → ℝ}, ContinuousOn G {p | 0 < p.2} → Continuous r →
      ContinuousOn (fun z => (r z : ℂ) * conj (G z)) {p | 0 < p.2} := fun hG hr =>
    (Complex.continuous_ofReal.comp hr).continuousOn.mul (Complex.continuous_conj.comp_continuousOn hG)
  have hP : ∀ α ∈ A, IntegrableOn (P α) (cell M α.1) := fun α hα => by
    have h1 := cc (continuousOn_px hf1) (continuous_mx M α)
    have h2 := cc (continuousOn_py hf1) (continuous_my M α)
    exact cell_int hM (loBoxes_pos (hA α hα)).2.1 (h1.add h2)
  have hQ : ∀ α ∈ A, IntegrableOn (Q α) (cell M α.1) := fun α hα => by
    have h1 : ContinuousOn (fun z => pxx f z + pyy f z) {p : ℝ × ℝ | 0 < p.2} :=
      (continuousOn_pxx hf).add (continuousOn_pyy hf)
    exact cell_int hM (loBoxes_pos (hA α hα)).2.1 (cc h1 (continuous_md M α))
  have gen : ∀ R : Ix → ℝ × ℝ → ℂ, (∀ α ∈ A, IntegrableOn (R α) (cell M α.1)) →
      ∫ z in table, ∑ α ∈ A, v α * (cell M α.1).indicator (R α) z = ∑ α ∈ A, v α * ∫ z in cell M α.1, R α z := by
    intro R hR
    have hI : ∀ α ∈ A, Integrable (fun z => v α * (cell M α.1).indicator (R α) z) (volume.restrict table) := by
      intro α hα
      have h1 : Integrable ((cell M α.1).indicator (R α)) volume :=
        (integrable_indicator_iff (measurableSet_cell M α.1)).2 (hR α hα)
      have h2 : Integrable ((cell M α.1).indicator (R α)) (volume.restrict table) := h1.restrict
      exact h2.const_mul (v α)
    rw [integral_finsetSum _ hI]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [integral_const_mul, setIntegral_indicator (measurableSet_cell M α.1),
      inter_eq_self_of_subset_right (cell_sub_table (hA α hα))]
  have e1 : ∀ z, cut M (mx M) A v z * conj (px f z) + cut M (my M) A v z * conj (py f z) =
      ∑ α ∈ A, v α * (cell M α.1).indicator (P α) z := by
    intro z
    simp only [cut, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hz : z ∈ cell M α.1
    · simp only [indicator_of_mem hz, P]; ring
    · simp only [indicator_of_notMem hz]; simp
  have e2 : ∀ z, cut M (md M) A v z * conj (pxx f z + pyy f z) = ∑ α ∈ A, v α * (cell M α.1).indicator (Q α) z := by
    intro z
    simp only [cut, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hz : z ∈ cell M α.1
    · simp only [indicator_of_mem hz, Q]; ring
    · simp only [indicator_of_notMem hz]; simp
  simp_rw [e1, e2]
  rw [gen P hP, gen Q hQ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := side_pos hM
  have hj : (0 : ℝ) < α.1.2 := by exact_mod_cast (loBoxes_pos (hA α hα)).2.1
  rw [← mul_neg]
  congr 1
  exact walled_parts hf hs (c := α.1.2 * side M) (by positivity) (α.2.1 + 1) (α.2.2 + 1)

/-- The pairs `(m, n)`, `m, n ≥ 0`, with `(m + 1)² + (n + 1)² < ρ`. -/
noncomputable def quad1 (ρ : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (⌈ρ⌉₊ + 1) ×ˢ Finset.range (⌈ρ⌉₊ + 1)).filter fun q =>
    ((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2 < ρ

theorem mem_quad1 {ρ : ℝ} {q : ℕ × ℕ} : q ∈ quad1 ρ ↔ ((q.1 + 1 : ℕ) : ℝ) ^ 2 + ((q.2 + 1 : ℕ) : ℝ) ^ 2 < ρ := by
  simp only [quad1, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have h1 := le_ceil_of_sq h
  have h2 := le_ceil_of_sq (m := q.2 + 1) (n := q.1 + 1) (by linarith)
  exact ⟨by omega, by omega⟩

/-- The number of walled modes of the grid. -/
noncomputable def loCount (M J : ℕ) (Λ : ℝ) : ℕ := ∑ b ∈ loBoxes M J, (quad1 (rho Λ (b.2 + 1))).card

section Basis

variable {ι : Type*} (b : HilbertBasis ι ℂ H) {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
  (hw : ∀ i, HeckeWave (ψ i) (s i) (lam i))
  (hb : ∀ i, (b i : UpperHalfPlane → ℂ) =ᵐ[volume.restrict tile] fun z => ψ i z)

include hw hb

/-- **Bessel's inequality in the energy form**: `∑ evᵢ |cᵢ|² ≤ ∫ (|g_x|² + |g_y|²)` for a combination `g` of walled modes,
`cᵢ = ∫ g ψ̄ᵢ dx dy/y²`. -/
theorem bessel_energy {M J : ℕ} (hM : 0 < M) {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ)
    (F : Finset ι) :
    ∑ i ∈ F, ev (s i) * ‖∫ p in table, cut M (md M) A v p * conj (at' (ψ i) p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 ≤
      (∫ z in table, ‖cut M (mx M) A v z‖ ^ 2) + ∫ z in table, ‖cut M (my M) A v z‖ ^ 2 := by
  set c : ι → ℂ := fun i => ∫ p in table, cut M (md M) A v p * conj (at' (ψ i) p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) with hc
  have hg := Good.sum (fun i => good_wave (hw i)) F c
  set f : ℂ → ℂ := fun z => ∑ i ∈ F, c i * ψ i z with hf
  have hen := energy_comb b hw hb F c
  rw [← hf] at hen
  have hX := (cut_memLp (M := M) (continuous_mx M) A v).restrict table
  have hY := (cut_memLp (M := M) (continuous_my M) A v).restrict table
  have hG := (cut_memLp (M := M) (continuous_md M) A v).restrict table
  have mf : ∀ {D : ℝ × ℝ → ℂ}, ContinuousOn D {p | 0 < p.2} → (∀ p, ‖D p‖ ^ 2 ≤ energy f p) →
      MemLp D 2 (volume.restrict table) := by
    intro D hD hle
    have hm := (hD.mono table_subset_upper).aestronglyMeasurable (μ := volume) measurableSet_table
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine Integrable.mono' hg.fin (hm.norm.pow 2) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle p
  have hfx := mf (continuousOn_px hg.c1) fun p => by unfold energy; nlinarith [sq_nonneg ‖py f p‖]
  have hfy := mf (continuousOn_py hg.c1) fun p => by unfold energy; nlinarith [sq_nonneg ‖px f p‖]
  have ip : ∀ {G D : ℝ × ℝ → ℂ}, MemLp G 2 (volume.restrict table) → MemLp D 2 (volume.restrict table) →
      Integrable (fun p => G p * conj (D p)) (volume.restrict table) := fun hG hD => hG.integrable_mul hD.star
  have sq : ∀ {G : ℝ × ℝ → ℂ}, MemLp G 2 (volume.restrict table) → Integrable (fun p => ‖G p‖ ^ 2) (volume.restrict table) :=
    fun hG => (memLp_two_iff_integrable_sq_norm hG.1).1 hG
  -- the pairing
  have hp : ∫ z in table, (cut M (mx M) A v z * conj (px f z) + cut M (my M) A v z * conj (py f z)) =
      ((∑ i ∈ F, ev (s i) * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [cut_parts hM hA v hg.smooth]
    have mw : ∀ i, MemLp (fun p : ℝ × ℝ => at' (ψ i) p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) 2 (volume.restrict table) := by
      intro i
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => at' (ψ i) p * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) (volume.restrict table) :=
        (good_wave (hw i)).meas.mul (Complex.continuous_ofReal.measurable.comp (by fun_prop)).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hm]
      refine Integrable.mono' ((good_wave (hw i)).mass.const_mul (4 / 3)) (hm.norm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_table] with p hp
      have h34 := table_height hp
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), mul_pow]
      have h5 : (p.2 ^ 2)⁻¹ ≤ 4 / 3 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h6 : 0 ≤ (p.2 ^ 2)⁻¹ := by positivity
      rw [show ‖at' (ψ i) p‖ ^ 2 / p.2 ^ 2 = ‖at' (ψ i) p‖ ^ 2 * (p.2 ^ 2)⁻¹ from div_eq_mul_inv _ _]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖at' (ψ i) p‖) h6) (sub_nonneg.2 h5)]
    have e : ∀ z ∈ table, cut M (md M) A v z * conj (pxx f z + pyy f z) =
        ∑ i ∈ F, -(ev (s i) : ℂ) * conj (c i) * (cut M (md M) A v z * conj (at' (ψ i) z * (((z.2 ^ 2)⁻¹ : ℝ) : ℂ))) := by
      intro z hz
      rw [hg.eq z hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, map_neg, Complex.conj_ofReal]; ring
    rw [setIntegral_congr_fun measurableSet_table e, integral_finsetSum _ fun i _ => (ip hG (mw i)).const_mul _]
    rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    have e3 : ∫ z in table, cut M (md M) A v z * conj (at' (ψ i) z * (((z.2 ^ 2)⁻¹ : ℝ) : ℂ)) = c i := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [map_mul, Complex.conj_ofReal]; ring
    rw [e3, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']; ring
  have hre : ∫ z in table, (cut M (mx M) A v z * conj (px f z) + cut M (my M) A v z * conj (py f z)).re =
      ∑ i ∈ F, ev (s i) * ‖c i‖ ^ 2 := by
    have h1 := integral_re (𝕜 := ℂ) ((ip hX hfx).add (ip hY hfy))
    have h2 := congrArg Complex.re hp
    rw [Complex.ofReal_re] at h2
    exact h1.trans h2
  have h0 : 0 ≤ ∫ z in table, ((‖cut M (mx M) A v z‖ ^ 2 + ‖cut M (my M) A v z‖ ^ 2) + energy f z -
      2 * (cut M (mx M) A v z * conj (px f z) + cut M (my M) A v z * conj (py f z)).re) := by
    refine integral_nonneg fun z => ?_
    have hid : ∀ x y : ℂ, ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * conj y).re := fun x y => by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    have h1 := hid (cut M (mx M) A v z) (px f z)
    have h2 := hid (cut M (my M) A v z) (py f z)
    show 0 ≤ _
    rw [Complex.add_re]
    unfold energy
    nlinarith [sq_nonneg ‖cut M (mx M) A v z - px f z‖, sq_nonneg ‖cut M (my M) A v z - py f z‖]
  have j1 : Integrable (fun z => ‖cut M (mx M) A v z‖ ^ 2 + ‖cut M (my M) A v z‖ ^ 2) (volume.restrict table) :=
    (sq hX).add (sq hY)
  have j2 : Integrable (fun z => ‖cut M (mx M) A v z‖ ^ 2 + ‖cut M (my M) A v z‖ ^ 2 + energy f z)
    (volume.restrict table) := j1.add hg.fin
  have j3 : Integrable (fun z => 2 * (cut M (mx M) A v z * conj (px f z) + cut M (my M) A v z * conj (py f z)).re)
      (volume.restrict table) := by
    have := ((ip hX hfx).add (ip hY hfy)).re
    exact this.const_mul 2
  rw [integral_sub j2 j3, integral_add j1 hg.fin, integral_add (sq hX) (sq hY), integral_const_mul, hre, hen] at h0
  linarith

/-- **At least as many waves as walled modes**: a finite set of waves of the basis that has all those with eigenvalue below
`Λ` has at least `loCount M J Λ` elements, for every grid `M ≥ 1` and every `J`. -/
theorem lower_le_card {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) (F : Finset ι) (hF : ∀ i, ev (s i) < Λ → i ∈ F) :
    loCount M J Λ ≤ F.card := by
  classical
  by_contra hlt
  push Not at hlt
  have hs := side_pos hM
  let A : Finset Ix := (loBoxes M J).biUnion fun q => (quad1 (rho Λ (q.2 + 1))).image fun r => (q, r)
  have hmemA : ∀ α : Ix, α ∈ A ↔ α.1 ∈ loBoxes M J ∧ α.2 ∈ quad1 (rho Λ (α.1.2 + 1)) := by
    rintro ⟨q, r⟩
    simp only [A, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨q', h1, r', h2, rfl, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨q, h1, r, h2, rfl, rfl⟩
  have hAcard : A.card = loCount M J Λ := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun q _ => Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).2
    · intro q _ q' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_image] at hx hx'
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, h⟩ := hx'
      exact hne (congrArg Prod.fst h).symm
  have hA : ∀ α ∈ A, α.1 ∈ loBoxes M J := fun α hα => ((hmemA α).1 hα).1
  let K : Matrix F A ℂ := fun i α => ∫ p in table,
    (((cell M α.1.1).indicator (md M α.1) p : ℝ) : ℂ) * conj (at' (ψ i) p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)
  have hker : LinearMap.ker K.mulVecLin ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe, hAcard]
    exact hlt
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hKu : K.mulVec u = 0 := by simpa using hu
  let v : Ix → ℂ := fun α => if h : α ∈ A then u ⟨α, h⟩ else 0
  have hvu : ∀ α : A, v α = u α := fun α => by simp [v]
  set g := cut M (md M) A v with hg
  let c : ι → ℂ := fun i => ∫ p in table, g p * conj (at' (ψ i) p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)
  -- the class of `g` in `L²(tile)`
  have hgm : StronglyMeasurable g := by
    refine Finset.stronglyMeasurable_fun_sum _ fun α _ => (stronglyMeasurable_const.mul ?_)
    exact (Complex.continuous_ofReal.measurable.comp
      ((continuous_md M α).measurable.indicator (measurableSet_cell M α.1))).stronglyMeasurable
  have hgb : ∀ z, ‖g z‖ ≤ ∑ α ∈ A, ‖v α‖ := by
    intro z
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases hz : z ∈ cell M α.1
    · rw [indicator_of_mem hz, md, abs_mul]
      exact mul_le_one₀ (abs_sn_le _ _ _ _) (abs_nonneg _) (abs_sn_le _ _ _ _)
    · rw [indicator_of_notMem hz]; simp
  have hVm : MemLp (fun z => g (xy z)) 2 ((volume : Measure UpperHalfPlane).restrict tile) :=
    MemLp.of_bound (hgm.comp_measurable continuous_xy.measurable).aestronglyMeasurable _ (ae_of_all _ fun z => hgb _)
  let V : H := hVm.toLp _
  have hV : (V : UpperHalfPlane → ℂ) =ᵐ[volume.restrict tile] fun z => g (xy z) := hVm.coeFn_toLp
  have hcV : ∀ i, inner ℂ (b i) V = c i := fun i => inner_basis b hw hb i V hgm.aestronglyMeasurable hV
  have hnV : ‖V‖ ^ 2 = ∫ p in table, ‖g p‖ ^ 2 / p.2 ^ 2 := by
    have h1 : inner ℂ V V = ((‖V‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [inner_eq V V hV hV, integral_tile (G := fun p => g p * conj (g p))
      ((hgm.mul (Complex.continuous_conj.comp_stronglyMeasurable hgm)).aestronglyMeasurable)] at h1
    have e : ∀ p : ℝ × ℝ, g p * conj (g p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = ((‖g p‖ ^ 2 / p.2 ^ 2 : ℝ) : ℂ) := fun p => by
      rw [Complex.mul_conj']; push_cast; ring
    simp_rw [e] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1.symm
  have hsum : HasSum (fun i => ‖c i‖ ^ 2) (‖V‖ ^ 2) := by
    have h1 := b.hasSum_inner_mul_inner V V
    have h2 : ∀ i, inner ℂ V (b i) * inner ℂ (b i) V = ((‖c i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [← inner_conj_symm V (b i), hcV, Complex.conj_mul']; push_cast; rfl
    simp_rw [h2] at h1
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h3 := (Complex.hasSum_ofReal (f := fun i => ‖c i‖ ^ 2) (x := ‖V‖ ^ 2)).1 (by push_cast at h1 ⊢; exact h1)
    exact h3
  -- the coefficients on the waves of `F` vanish
  have hint : ∀ (i : ι) (α : Ix), α ∈ A → IntegrableOn (fun p : ℝ × ℝ =>
      (((cell M α.1).indicator (md M α) p : ℝ) : ℂ) * conj (at' (ψ i) p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) table := by
    intro i α hα
    have h1 : IntegrableOn (fun p : ℝ × ℝ => (md M α p : ℂ) * conj (at' (ψ i) p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ))
        (cell M α.1) := by
      refine cell_int hM (loBoxes_pos (hA α hα)).2.1 (((Complex.continuous_ofReal.comp
        (continuous_md M α)).continuousOn.mul (Complex.continuous_conj.comp_continuousOn
          (continuousOn_at (good_wave (hw i)).c1))).mul (Complex.continuous_ofReal.comp_continuousOn ?_))
      exact ContinuousOn.inv₀ (by fun_prop) fun p hp => pow_ne_zero 2 (ne_of_gt hp)
    refine (((integrable_indicator_iff (measurableSet_cell M α.1)).2 h1).restrict (s := table)).congr
      (ae_of_all _ fun p => ?_)
    by_cases hz : p ∈ cell M α.1
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz]; simp
  have hc0 : ∀ i ∈ F, c i = 0 := by
    intro i hi
    have h1 := congrFun hKu ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [← h1]
    have h2 : ∑ α : A, K ⟨i, hi⟩ α * u α = ∑ α ∈ A, (∫ p in table,
        (((cell M α.1).indicator (md M α) p : ℝ) : ℂ) * conj (at' (ψ i) p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ)) * v α := by
      rw [← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun α _ => by rw [hvu]
    rw [h2]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun α hα => (hint i α hα).mul_const _]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hg, cut, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by ring
  -- energy at least `Λ` times mass
  have hbes := bessel_energy b hw hb hM hA v
  set En := (∫ z in table, ‖cut M (mx M) A v z‖ ^ 2) + ∫ z in table, ‖cut M (my M) A v z‖ ^ 2 with hEn
  have hge : Λ * ‖V‖ ^ 2 ≤ En := by
    refine hasSum_le_of_sum_le (hsum.mul_left Λ) fun F' => le_trans (Finset.sum_le_sum fun i _ => ?_) (hbes F')
    by_cases hi : i ∈ F
    · show Λ * ‖c i‖ ^ 2 ≤ ev (s i) * ‖c i‖ ^ 2
      rw [hc0 i hi]; simp
    · exact mul_le_mul_of_nonneg_right (not_lt.1 fun h => hi (hF i h)) (by positivity)
  -- energy less than `Λ` times mass
  have hEv : En = ∑ α ∈ A, ‖v α‖ ^ 2 * ((((α.2.1 + 1 : ℕ) : ℝ) ^ 2 + ((α.2.2 + 1 : ℕ) : ℝ) ^ 2) * (π / side M) ^ 2 *
      (side M ^ 2 / 4)) := by
    rw [hEn, cut_norm hM (continuous_mx M) (N := fun α => (((α.2.1 + 1 : ℕ) : ℝ) * π / side M) ^ 2 * (side M ^ 2 / 4))
      (orth_mx M hM) hA v, cut_norm hM (continuous_my M) (N := fun α => (((α.2.2 + 1 : ℕ) : ℝ) * π / side M) ^ 2 *
        (side M ^ 2 / 4)) (orth_my M hM) hA v, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  let w : Ix → ℂ := fun α => v α * (((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹ : ℝ) : ℂ)
  have hmass : ∑ α ∈ A, ‖w α‖ ^ 2 * (side M ^ 2 / 4) ≤ ‖V‖ ^ 2 := by
    rw [hnV, ← cut_norm hM (continuous_md M) (N := fun _ => side M ^ 2 / 4) (orth_md M hM) hA w]
    have hi1 : IntegrableOn (fun p => ‖cut M (md M) A w p‖ ^ 2) table := by
      have := (cut_memLp (M := M) (continuous_md M) A w).restrict table
      exact (memLp_two_iff_integrable_sq_norm this.1).1 this
    have hi2 : IntegrableOn (fun p => ‖g p‖ ^ 2) table := by
      have := (cut_memLp (M := M) (continuous_md M) A v).restrict table
      exact (memLp_two_iff_integrable_sq_norm this.1).1 this
    have hi3 : IntegrableOn (fun p : ℝ × ℝ => ‖g p‖ ^ 2 / p.2 ^ 2) table := by
      refine Integrable.mono' (hi2.const_mul (4 / 3)) ?_ ?_
      · exact ((hgm.measurable.norm.pow_const 2).div (by fun_prop)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_table] with p hp
        have h34 := table_height hp
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg ‖g p‖]
    refine setIntegral_mono_on hi1 hi3 measurableSet_table fun p hp => ?_
    have hp2 : 0 < p.2 := table_subset_upper hp
    by_cases hex : ∃ α ∈ A, p ∈ cell M α.1
    · obtain ⟨β, hβ, hpβ⟩ := hex
      have e : cut M (md M) A w p = g p * (((((β.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹ : ℝ) : ℂ) := by
        simp only [hg, cut, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases h : α.1 = β.1
        · simp only [w, h]; ring
        · rw [indicator_of_notMem (cell_disj hM (Ne.symm h) hpβ)]; simp
      have hY0 : 0 < ((β.1.2 + 1 : ℕ) : ℝ) * side M := by positivity
      rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv, inv_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hp2.le ?_ 2)
      have := hpβ.2.2
      push_cast; linarith
    · push Not at hex
      have e : cut M (md M) A w p = 0 := Finset.sum_eq_zero fun α hα => by
        rw [indicator_of_notMem (hex α hα)]; simp
      rw [e]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  obtain ⟨α₁, hα₁⟩ : ∃ α, u α ≠ 0 := by
    by_contra hc; push Not at hc; exact hu0 (funext hc)
  have hkey : ∀ α ∈ A, ((((α.2.1 + 1 : ℕ) : ℝ) ^ 2 + ((α.2.2 + 1 : ℕ) : ℝ) ^ 2) * (π / side M) ^ 2) <
      Λ * ((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 := by
    intro α hα
    have h1 := mem_quad1.1 ((hmemA α).1 hα).2
    have hπ := Real.pi_pos
    calc _ < rho Λ (α.1.2 + 1) * (π / side M) ^ 2 := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = _ := by
        have : (0 : ℝ) < ((α.1.2 + 1 : ℕ) : ℝ) := by positivity
        unfold rho; field_simp
  have hΛ : 0 < Λ := by
    have h1 := hkey α₁ α₁.2
    by_contra h
    push Not at h
    have h2 : Λ * ((((α₁.1.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    have h3 : 0 ≤ ((((α₁.1.2.1 + 1 : ℕ) : ℝ) ^ 2 + ((α₁.1.2.2 + 1 : ℕ) : ℝ) ^ 2) * (π / side M) ^ 2) := by positivity
    linarith
  have hlt2 : En < Λ * ‖V‖ ^ 2 := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hmass hΛ.le)
    rw [hEv, Finset.mul_sum]
    have ew : ∀ α, Λ * (‖w α‖ ^ 2 * (side M ^ 2 / 4)) =
        ‖v α‖ ^ 2 * (Λ * ((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 * (side M ^ 2 / 4)) := fun α => by
      simp only [w]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    simp_rw [ew]
    refine Finset.sum_lt_sum (fun α hα => ?_) ⟨α₁, α₁.2, ?_⟩
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hkey α hα).le (by positivity)) (by positivity)
    · have h1 : 0 < ‖v α₁‖ ^ 2 := by rw [hvu]; positivity
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (hkey _ α₁.2) (by positivity)) h1
  exact absurd hge (not_le.2 hlt2)

end Basis

end RH.GravityLaw.WeylLaw
