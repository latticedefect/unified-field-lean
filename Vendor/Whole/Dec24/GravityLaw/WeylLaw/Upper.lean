import Vendor.Whole.Dec24.GravityLaw.WeylLaw.BoxIneq

/-!
# At most as many waves as free modes of a grid of squares

The strip `0 ≤ x < ½` is cut into squares of side `1/(2M)`.

* `cell`, `upBoxes`: the squares, and those below height `J/(2M)` whose upper right corner is outside the unit circle; with
  the part of the table above that height they cover the table (`cover`).
* `upper_form`: if the low cosine coefficients of `f` on each of these squares vanish then `Λ ∫ |f|²/y² ≤ ∫ energy`.
* `card_le_upper`: so the number of waves of the basis with eigenvalue below `Λ` is at most the number of those coefficients,
  `∑_{(i,j)} #{(m,n) : m² + n² < Λ/(π²j²)}`.

On the proof path: the upper half of Weyl's law on the tile (`RH.GravityLaw.WeylLaw.weyl_law`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.WeylLaw

open MeasureTheory Set RH.BilliardBound

open scoped ENNReal Real

/-- The side `1/(2M)`. -/
noncomputable def side (M : ℕ) : ℝ := 1 / (2 * M)

theorem side_pos {M : ℕ} (hM : 0 < M) : 0 < side M := by unfold side; positivity

theorem M_side {M : ℕ} (hM : 0 < M) : (M : ℝ) * side M = 1 / 2 := by unfold side; field_simp

/-- The open square with lower left corner `(i, j)/(2M)`. -/
def cell (M : ℕ) (b : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ioo (b.1 * side M) (b.1 * side M + side M) ×ˢ Ioo (b.2 * side M) (b.2 * side M + side M)

/-- The half-open square with lower left corner `(i, j)/(2M)`. -/
def cellc (M : ℕ) (b : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ico (b.1 * side M) (b.1 * side M + side M) ×ˢ Ico (b.2 * side M) (b.2 * side M + side M)

theorem measurableSet_cell (M : ℕ) (b : ℕ × ℕ) : MeasurableSet (cell M b) := measurableSet_Ioo.prod measurableSet_Ioo

theorem measurableSet_cellc (M : ℕ) (b : ℕ × ℕ) : MeasurableSet (cellc M b) := measurableSet_Ico.prod measurableSet_Ico

theorem restrict_cellc (M : ℕ) (b : ℕ × ℕ) (T : Set (ℝ × ℝ)) :
    (volume : Measure (ℝ × ℝ)).restrict (cellc M b ∩ T) = volume.restrict (cell M b ∩ T) := by
  refine Measure.restrict_congr_set (Filter.EventuallyEq.inter ?_ (ae_eq_refl _))
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Ico.symm Ioo_ae_eq_Ico.symm

theorem floor_of_mem {M : ℕ} (hM : 0 < M) {k : ℕ} {x : ℝ} (hx : x ∈ Ico (k * side M) (k * side M + side M)) :
    ⌊x / side M⌋₊ = k := by
  have hs := side_pos hM
  have h0 : 0 ≤ x / side M := div_nonneg (le_trans (by positivity) hx.1) hs.le
  rw [Nat.floor_eq_iff h0, le_div_iff₀ hs, div_lt_iff₀ hs]
  exact ⟨hx.1, by linarith [hx.2]⟩

theorem mem_floor {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ Ico (⌊x / side M⌋₊ * side M) (⌊x / side M⌋₊ * side M + side M) := by
  have hs := side_pos hM
  have h1 := Nat.floor_le (div_nonneg hx hs.le)
  have h2 := Nat.lt_floor_add_one (x / side M)
  rw [le_div_iff₀ hs] at h1
  rw [div_lt_iff₀ hs] at h2
  exact ⟨h1, by linarith⟩

theorem cellc_disj {M : ℕ} (hM : 0 < M) {b b' : ℕ × ℕ} (h : b ≠ b') : Disjoint (cellc M b) (cellc M b') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  exact h (Prod.ext ((floor_of_mem hM hp.1).symm.trans (floor_of_mem hM hp'.1))
    ((floor_of_mem hM hp.2).symm.trans (floor_of_mem hM hp'.2)))

/-- The squares below height `J/(2M)` whose upper right corner is outside the unit circle. -/
def upBoxes (M J : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M ×ˢ Finset.range J).filter fun b => 4 * M ^ 2 < (b.1 + 1) ^ 2 + (b.2 + 1) ^ 2

theorem upBoxes_pos {M J : ℕ} {b : ℕ × ℕ} (hb : b ∈ upBoxes M J) : b.1 < M ∧ b.2 < J ∧ 0 < b.2 := by
  simp only [upBoxes, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
  refine ⟨hb.1.1, hb.1.2, Nat.pos_of_ne_zero fun h0 => ?_⟩
  have h1 := hb.2
  have h2 : b.1 + 1 ≤ M := hb.1.1
  rw [h0] at h1
  nlinarith

theorem cover {M : ℕ} (hM : 0 < M) (J : ℕ) :
    table ⊆ (⋃ b ∈ upBoxes M J, cellc M b ∩ table) ∪ ({p : ℝ × ℝ | J * side M ≤ p.2} ∩ table) := by
  intro p hp
  have hs := side_pos hM
  by_cases hY : (J : ℝ) * side M ≤ p.2
  · exact Or.inr ⟨hY, hp⟩
  · push Not at hY
    left
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have m1 := mem_floor hM h1.le
    have m2 := mem_floor hM h3.le
    set i := ⌊p.1 / side M⌋₊
    set j := ⌊p.2 / side M⌋₊
    refine mem_iUnion₂.2 ⟨(i, j), ?_, ⟨m1, m2⟩, h1, h2, h3, h4⟩
    simp only [upBoxes, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (i : ℝ) * side M < M * side M := by rw [M_side hM]; exact lt_of_le_of_lt m1.1 h2
      exact_mod_cast lt_of_mul_lt_mul_right this hs.le
    · have : (j : ℝ) * side M < J * side M := lt_of_le_of_lt m2.1 hY
      exact_mod_cast lt_of_mul_lt_mul_right this hs.le
    · have e1 : p.1 < (i + 1) * side M := by linarith [m1.2]
      have e2 : p.2 < (j + 1) * side M := by linarith [m2.2]
      have e3 : 1 < ((i + 1) ^ 2 + (j + 1) ^ 2) * side M ^ 2 := by nlinarith
      have e4 : (4 * (M : ℝ) ^ 2) * side M ^ 2 = 1 := by unfold side; field_simp; ring
      have e5 : (4 * (M : ℝ) ^ 2) < (i + 1) ^ 2 + (j + 1) ^ 2 := by
        refine lt_of_mul_lt_mul_right (a := side M ^ 2) ?_ (by positivity)
        rw [e4]; exact e3
      exact_mod_cast e5

/-- The number of the low modes at the square `(i, j)`: `ρ = Λ/(π²j²)`. -/
noncomputable def rho (Λ : ℝ) (j : ℕ) : ℝ := Λ / (π ^ 2 * j ^ 2)

/-- **The two forms on a function without low modes**: `Λ ∫ |f|² dx dy/y² ≤ ∫ (|f_x|² + |f_y|²)`. -/
theorem upper_form {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f upper) (hw : Walls f) {M J : ℕ} (hM : 0 < M) (hJ : 0 < J) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hMJ : M ^ 2 * Λ ≤ π ^ 2 * J ^ 2)
    (H0 : ∀ b ∈ upBoxes M J, ∀ m n : ℕ, (m : ℝ) ^ 2 + (n : ℝ) ^ 2 < rho Λ b.2 →
      ∫ z in cell M b ∩ table, at' f z * (cs (b.1 * side M) (side M) m z.1 * cs (b.2 * side M) (side M) n z.2 : ℝ) = 0) :
    ENNReal.ofReal Λ * ∫⁻ p in table, ENNReal.ofReal (‖at' f p‖ ^ 2 / p.2 ^ 2) ≤
      ∫⁻ p in table, ENNReal.ofReal (energy f p) := by
  have hs := side_pos hM
  have hcusp : MeasurableSet ({p : ℝ × ℝ | J * side M ≤ p.2} ∩ table) :=
    (measurableSet_le measurable_const measurable_snd).inter measurableSet_table
  have hcm : ∀ b, MeasurableSet (cellc M b ∩ table) := fun b => (measurableSet_cellc M b).inter measurableSet_table
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [← ENNReal.ofReal_mul hΛ]
  set Φ : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (Λ * (‖at' f p‖ ^ 2 / p.2 ^ 2)) with hΦ
  set En : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (energy f p) with hEn
  have hbox : ∀ b ∈ upBoxes M J, ∫⁻ p in cellc M b ∩ table, Φ p ≤ ∫⁻ p in cellc M b ∩ table, En p := by
    intro b hb
    obtain ⟨hi, -, hj⟩ := upBoxes_pos hb
    have hj' : (0 : ℝ) < b.2 := by exact_mod_cast hj
    rw [restrict_cellc]
    have h1 := box_ineq hf hw (a := b.1 * side M) (c := b.2 * side M) hs (by positivity) (by
      rw [← M_side hM]
      have : ((b.1 + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hi
      push_cast at this
      nlinarith) (by positivity) (H0 b hb)
    refine le_trans ?_ h1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' ((measurableSet_cell M b).inter measurableSet_table) fun p hp => ?_
    rw [← ENNReal.ofReal_mul (by unfold rho; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : b.2 * side M ≤ p.2 := hp.1.2.1.le
    have e : rho Λ b.2 * (π / side M) ^ 2 = Λ / (b.2 * side M) ^ 2 := by
      unfold rho; field_simp
    rw [e, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hy 2)
  have hcu : ∫⁻ p in {p : ℝ × ℝ | J * side M ≤ p.2} ∩ table, Φ p ≤
      ∫⁻ p in {p : ℝ × ℝ | J * side M ≤ p.2} ∩ table, En p := by
    refine le_trans (setLIntegral_mono' hcusp fun p hp => ENNReal.ofReal_le_ofReal ?_) (cusp_ineq hf hw _)
    have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hy : J * side M ≤ p.2 := hp.1
    have hY0 : 0 < (J : ℝ) * side M := by positivity
    have h2 : Λ ≤ 4 * π ^ 2 * p.2 ^ 2 := by
      calc Λ ≤ 4 * π ^ 2 * (J * side M) ^ 2 := by
            unfold side
            rw [show 4 * π ^ 2 * ((J : ℝ) * (1 / (2 * M))) ^ 2 = π ^ 2 * J ^ 2 / M ^ 2 by field_simp; ring,
              le_div_iff₀ (by positivity)]
            linarith
        _ ≤ _ := by gcongr
    have hp2 : 0 < p.2 ^ 2 := pow_pos (lt_of_lt_of_le hY0 hy) 2
    rw [← mul_div_assoc, div_le_iff₀ hp2]
    nlinarith [sq_nonneg ‖at' f p‖]
  have hdisj : ((upBoxes M J : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint fun b => cellc M b ∩ table :=
    fun b _ b' _ hbb => (cellc_disj hM hbb).mono inter_subset_left inter_subset_left
  have hdis2 : Disjoint (⋃ b ∈ upBoxes M J, cellc M b ∩ table) ({p : ℝ × ℝ | J * side M ≤ p.2} ∩ table) := by
    rw [Set.disjoint_left]
    intro p hp hp'
    obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.1 hp
    have h1 : p.2 < b.2 * side M + side M := hpb.1.2.2
    have h2 : ((b.2 + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast (upBoxes_pos hb).2.1
    have h3 : J * side M ≤ p.2 := hp'.1
    push_cast at h2
    nlinarith
  calc ∫⁻ p in table, Φ p
      ≤ ∫⁻ p in (⋃ b ∈ upBoxes M J, cellc M b ∩ table) ∪ ({p : ℝ × ℝ | J * side M ≤ p.2} ∩ table), Φ p :=
        lintegral_mono_set (cover hM J)
    _ = (∑ b ∈ upBoxes M J, ∫⁻ p in cellc M b ∩ table, Φ p) +
          ∫⁻ p in {p : ℝ × ℝ | J * side M ≤ p.2} ∩ table, Φ p := by
        rw [lintegral_union hcusp hdis2, lintegral_biUnion_finset hdisj fun b _ => hcm b]
    _ ≤ (∑ b ∈ upBoxes M J, ∫⁻ p in cellc M b ∩ table, En p) +
          ∫⁻ p in {p : ℝ × ℝ | J * side M ≤ p.2} ∩ table, En p := by
        exact add_le_add (Finset.sum_le_sum hbox) hcu
    _ = ∫⁻ p in (⋃ b ∈ upBoxes M J, cellc M b ∩ table) ∪ ({p : ℝ × ℝ | J * side M ≤ p.2} ∩ table), En p := by
        rw [lintegral_union hcusp hdis2, lintegral_biUnion_finset hdisj fun b _ => hcm b]
    _ ≤ ∫⁻ p in table, En p := by
        refine lintegral_mono_set (union_subset (iUnion₂_subset fun b _ => inter_subset_right) inter_subset_right)

/-- The pairs `(m, n)`, `m, n ≥ 0`, with `m² + n² < ρ`. -/
noncomputable def quad0 (ρ : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (⌈ρ⌉₊ + 1) ×ˢ Finset.range (⌈ρ⌉₊ + 1)).filter fun q => (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 < ρ

theorem le_ceil_of_sq {ρ : ℝ} {m n : ℕ} (h : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 < ρ) : m < ⌈ρ⌉₊ + 1 := by
  have h1 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
  have h2 : (m : ℝ) < ρ := by nlinarith [sq_nonneg (n : ℝ)]
  have h3 := Nat.le_ceil ρ
  have h4 : (m : ℝ) < ((⌈ρ⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h4

theorem mem_quad0 {ρ : ℝ} {q : ℕ × ℕ} : q ∈ quad0 ρ ↔ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 < ρ := by
  simp only [quad0, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h => ⟨le_ceil_of_sq h, le_ceil_of_sq (m := q.2) (n := q.1) (by linarith)⟩

/-- The number of low modes of the grid. -/
noncomputable def upCount (M J : ℕ) (Λ : ℝ) : ℕ := ∑ b ∈ upBoxes M J, (quad0 (rho Λ b.2)).card

section Basis

variable {ι : Type*} (b : HilbertBasis ι ℂ H) {ψ : ι → ℂ → ℂ} {s : ι → ℂ} {lam : ι → ℕ → ℂ}
  (hw : ∀ i, HeckeWave (ψ i) (s i) (lam i))
  (hb : ∀ i, (b i : UpperHalfPlane → ℂ) =ᵐ[volume.restrict tile] fun z => ψ i z)

include hw hb

/-- **At most as many waves as low modes**: a finite set of waves of the basis with eigenvalue below `Λ` has at most
`upCount M J Λ` elements, for every grid `M ≥ 1` and every `J` with `M²Λ ≤ π²J²`. -/
theorem card_le_upper {M J : ℕ} (hM : 0 < M) (hJ : 0 < J) {Λ : ℝ} (hMJ : M ^ 2 * Λ ≤ π ^ 2 * J ^ 2) (F : Finset ι)
    (hF : ∀ i ∈ F, ev (s i) < Λ) : F.card ≤ upCount M J Λ := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨i₀, hi₀⟩ : F.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hlt)
  have hΛ : 0 ≤ Λ := by
    have := hF i₀ hi₀
    unfold ev at this
    nlinarith [sq_nonneg (s i₀).im]
  let A : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) := (upBoxes M J).sigma fun q => quad0 (rho Λ q.2)
  let e : (Σ _ : ℕ × ℕ, ℕ × ℕ) → ℝ × ℝ → ℝ := fun α z =>
    cs (α.1.1 * side M) (side M) α.2.1 z.1 * cs (α.1.2 * side M) (side M) α.2.2 z.2
  let K : Matrix A F ℂ := fun α i => ∫ z in cell M α.1.1 ∩ table, at' (ψ i) z * (e α.1 z : ℂ)
  have hker : LinearMap.ker K.mulVecLin ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe,
      Finset.card_sigma]
    exact hlt
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hKv : K.mulVec v = 0 := by simpa using hv
  let a : ι → ℂ := fun i => if h : i ∈ F then v ⟨i, h⟩ else 0
  have hav : ∀ i : F, a i = v i := fun i => by simp [a]
  set f : ℂ → ℂ := fun z => ∑ i ∈ F, a i * ψ i z with hf
  have hg := Good.sum (fun i => good_wave (hw i)) F a
  have hci : ∀ (i : ι) (α : Σ _ : ℕ × ℕ, ℕ × ℕ), 0 < α.1.2 →
      IntegrableOn (fun z => at' (ψ i) z * (e α z : ℂ)) (cell M α.1 ∩ table) := by
    intro i α hα
    have hs := side_pos hM
    have hα' : (0 : ℝ) < α.1.2 := by exact_mod_cast hα
    have hcK : IsCompact (Icc (α.1.1 * side M) (α.1.1 * side M + side M) ×ˢ
      Icc (α.1.2 * side M) (α.1.2 * side M + side M)) := isCompact_Icc.prod isCompact_Icc
    have hc : ContinuousOn (fun z => at' (ψ i) z * (e α z : ℂ)) {p : ℝ × ℝ | 0 < p.2} := by
      refine (continuousOn_at (good_wave (hw i)).c1).mul (Continuous.continuousOn ?_)
      exact Complex.continuous_ofReal.comp (((continuous_cs _ _ _).comp continuous_fst).mul
        ((continuous_cs _ _ _).comp continuous_snd))
    refine ((hc.mono fun p hp => ?_).integrableOn_compact hcK).mono_set
      (inter_subset_left.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    exact lt_of_lt_of_le (by positivity) hp.2.1
  have H0 : ∀ q ∈ upBoxes M J, ∀ m n : ℕ, (m : ℝ) ^ 2 + (n : ℝ) ^ 2 < rho Λ q.2 →
      ∫ z in cell M q ∩ table, at' f z * (cs (q.1 * side M) (side M) m z.1 * cs (q.2 * side M) (side M) n z.2 : ℝ) = 0 := by
    intro q hq m n hmn
    have hα : (⟨q, (m, n)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ) ∈ A := Finset.mem_sigma.2 ⟨hq, mem_quad0.2 hmn⟩
    have h1 := congrFun hKv ⟨_, hα⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    have h2 : ∑ i : F, K ⟨_, hα⟩ i * v i = ∑ i ∈ F, (∫ z in cell M q ∩ table, at' (ψ i) z * (e ⟨q, (m, n)⟩ z : ℂ)) * a i := by
      rw [← Finset.sum_coe_sort F]
      exact Finset.sum_congr rfl fun i _ => by rw [hav]
    rw [h2] at h1
    rw [← h1]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun i _ => (hci i ⟨q, (m, n)⟩ (upBoxes_pos hq).2.2).mul_const _]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [at', hf, Finset.sum_mul, e]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key := upper_form hg.c1 hg.walls hM hJ hΛ hMJ H0
  rw [← ofReal_integral_eq_lintegral_ofReal hg.mass (ae_of_all _ fun p => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hg.fin (ae_of_all _ (energy_nonneg _)), mass_comb b hw hb F a,
    energy_comb b hw hb F a, ← ENNReal.ofReal_mul hΛ, ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun i _ => by unfold ev; positivity), Finset.mul_sum] at key
  obtain ⟨i₁, hi₁⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc; push Not at hc; exact hv0 (funext hc)
  refine absurd key (not_le.2 (Finset.sum_lt_sum (fun i hi => ?_) ⟨i₁, i₁.2, ?_⟩))
  · exact mul_le_mul_of_nonneg_right (hF i hi).le (by positivity)
  · rw [hav]
    exact mul_lt_mul_of_pos_right (hF _ i₁.2) (by positivity)

end Basis

end RH.GravityLaw.WeylLaw
