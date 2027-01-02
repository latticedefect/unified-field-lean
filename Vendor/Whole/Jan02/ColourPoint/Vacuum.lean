import Vendor.Whole.Jan02.ColourPoint.Positive

/-!
# One vacuum

Perron and Frobenius's argument for the form of `Form.lean`, with connectedness read from the motion.

* `keeps`: where a nonnegative state of the lowest energy is zero, the resolvent keeps states that live there.
* `cut_dom`: so a state of finite energy cut to the place where the vacuum lives has finite energy.
* `all_or_nothing`: a cut costs motion: a set that can be cut out at finite energy is everything or nothing (`null_or_full`).
* **`vacuum`**: the lowest state is one, positive almost everywhere.
* **`first_lt_second`**: `λ₀ < λ₁`, for every form with motion and a list of levels.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourPoint

open MeasureTheory Filter Topology Complex Set RH.GravityLaw.ManyPoints
open scoped InnerProductSpace ContDiff ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-! ## 1. Cutting a state -/

/-- The state is zero on `A`. -/
def Off (A : Set (ι → ℝ)) (x : St ι) : Prop := ∀ᵐ y, y ∈ A → x y = 0

theorem Off.add {A : Set (ι → ℝ)} {x y : St ι} (hx : Off A x) (hy : Off A y) : Off A (x + y) := by
  filter_upwards [hx, hy, add_ae x y] with z a b c h
  rw [c, a h, b h, add_zero]

theorem Off.sub {A : Set (ι → ℝ)} {x y : St ι} (hx : Off A x) (hy : Off A y) : Off A (x - y) := by
  filter_upwards [hx, hy, sub_ae x y] with z a b c h
  rw [c, a h, b h, sub_zero]

theorem Off.smul {A : Set (ι → ℝ)} {x : St ι} (c : ℂ) (hx : Off A x) : Off A (c • x) := by
  filter_upwards [hx, smul_ae c x] with z a b h
  rw [b, a h, mul_zero]

theorem Off.ab {A : Set (ι → ℝ)} {x : St ι} (hx : Off A x) : Off A (ab x) := by
  filter_upwards [hx, ab_ae x] with z a b h
  rw [b, a h, norm_zero, ofReal_zero]

theorem Off.rp {A : Set (ι → ℝ)} {x : St ι} (hx : Off A x) : Off A (rp x) := by
  filter_upwards [hx, rp_ae x] with z a b h
  rw [b, a h, zero_re, ofReal_zero]

theorem Off.ip {A : Set (ι → ℝ)} {x : St ι} (hx : Off A x) : Off A (ip x) := by
  filter_upwards [hx, ip_ae x] with z a b h
  rw [b, a h, zero_im, ofReal_zero]

theorem inner_off {A : Set (ι → ℝ)} {x y : St ι} (hx : Off A x) (hy : Off Aᶜ y) : ⟪x, y⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hx, hy] with z a b
  by_cases h : z ∈ A
  · rw [a h, inner_zero_left]; rfl
  · rw [b h, inner_zero_right]; rfl

variable {A : Set (ι → ℝ)} (hA : MeasurableSet A)

/-- The state cut to `A`. -/
def cut (x : St ι) : St ι := ((Lp.memLp x).indicator hA).toLp _

theorem cut_ae (x : St ι) : ∀ᵐ y, cut hA x y = A.indicator x y := ((Lp.memLp x).indicator hA).coeFn_toLp

theorem off_cut (x : St ι) : Off Aᶜ (cut hA x) := by
  filter_upwards [cut_ae hA x] with y h k
  rw [h, indicator_of_notMem k]

theorem off_cut' (x : St ι) : Off A (cut hA.compl x) := by
  filter_upwards [cut_ae hA.compl x] with y h k
  rw [h, indicator_of_notMem (notMem_compl_iff.2 k)]

theorem cut_add_cut (x : St ι) : x = cut hA x + cut hA.compl x := by
  refine Lp.ext ?_
  filter_upwards [cut_ae hA x, cut_ae hA.compl x, add_ae (cut hA x) (cut hA.compl x)] with y a b c
  rw [c, a, b]
  exact (congrFun (indicator_self_add_compl A x) y).symm

theorem cut_sub (x y : St ι) : cut hA (x - y) = cut hA x - cut hA y := by
  refine Lp.ext ?_
  filter_upwards [cut_ae hA x, cut_ae hA y, cut_ae hA (x - y), sub_ae x y, sub_ae (cut hA x) (cut hA y)] with z a b c d e
  rw [c, e, a, b]
  by_cases h : z ∈ A
  · simp only [indicator_of_mem h, d]
  · simp only [indicator_of_notMem h, sub_zero]

theorem norm_cut_le (x : St ι) : ‖cut hA x‖ ≤ ‖x‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top x) (eLpNorm_mono_ae ?_)
  filter_upwards [cut_ae hA x] with y h
  rw [h]; exact norm_indicator_le_norm_self _ _

/-- A sum of something on `A` and something off `A` is cut into the two. -/
theorem cut_of_sum {x y z : St ι} (h : x = y + z) (hy : Off Aᶜ y) (hz : Off A z) : cut hA x = y := by
  refine Lp.ext ?_
  filter_upwards [cut_ae hA x, hy, hz, add_ae y z] with t a b c d
  rw [a]
  by_cases k : t ∈ A
  · rw [indicator_of_mem k, h, d, c k, add_zero]
  · rw [indicator_of_notMem k, b k]

/-! ## 2. Where the vacuum lives -/

/-- Where a state lives. -/
def home (w : St ι) : Set (ι → ℝ) := {y | w y ≠ 0}

theorem measurable_home (w : St ι) : MeasurableSet (home w) :=
  (Lp.stronglyMeasurable w).measurable (measurableSet_singleton (0 : ℂ)).compl

section ground

variable (W : Pot ι κ) {c : ℝ} (hc : c ≠ 0) {w : St ι} (hw : NN w) (hE : Eig W c w)

include hc hw hE in
/-- The resolvent keeps the states that are zero where the vacuum lives. -/
theorem keeps {x : St ι} (hx : Off (home w) x) : Off (home w) (rs W x) := by
  have key : ∀ x : St ι, NN x → Off (home w) x → Off (home w) (rs W x) := fun x hn hx => by
    have h1 : ⟪w, x⟫_ℂ = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hx] with z a
      by_cases h : w z = 0
      · rw [h, inner_zero_left]; rfl
      · rw [a h, inner_zero_right]; rfl
    have h2 : (c : ℂ) * ⟪rs W w, x⟫_ℂ = 0 := by
      have e : ⟪(c : ℂ) • rs W w, x⟫_ℂ = c * ⟪rs W w, x⟫_ℂ := by rw [inner_smul_left, conj_ofReal]
      rw [← e, hE, h1]
    have h3 : ⟪w, rs W x⟫_ℂ = 0 := by
      rw [← rs_symm]; exact (mul_eq_zero.1 h2).resolve_left (ofReal_ne_zero.2 hc)
    filter_upwards [nn_orth hw (res_nn W hn) h3] with z a h
    exact a.resolve_left h
  refine nn_induction (p := fun x => Off (home w) (rs W x)) (fun c x h => ?_) (fun x y h k => ?_) x ?_ ?_ ?_ ?_
  · rw [map_smul]; exact h.smul c
  · rw [map_add]; exact h.add k
  · exact key _ (nn_up (rr_rp x)) (hx.rp.ab.add hx.rp)
  · exact key _ (nn_down (rr_rp x)) (hx.rp.ab.sub hx.rp)
  · exact key _ (nn_up (rr_ip x)) (hx.ip.ab.add hx.ip)
  · exact key _ (nn_down (rr_ip x)) (hx.ip.ab.sub hx.ip)

include hc hw hE in
/-- And those that live only there. -/
theorem keeps' {x : St ι} (hx : Off (home w)ᶜ x) : Off (home w)ᶜ (rs W x) := by
  have hA := measurable_home w
  set z := rs W x with hz
  set g := cut hA.compl z with hg
  have h1 : ⟪g, z⟫_ℂ = 0 := by
    rw [hz, ← rs_symm]; exact inner_off (keeps W hc hw hE (off_cut' hA z)) hx
  have h2 : ⟪g, g⟫_ℂ = 0 := by
    have e : ⟪g, z⟫_ℂ = ⟪g, cut hA z⟫_ℂ + ⟪g, g⟫_ℂ := by
      conv_lhs => rw [cut_add_cut hA z, inner_add_right]
    rw [h1, inner_off (off_cut' hA z) (off_cut hA z), zero_add] at e
    exact e.symm
  have h3 : g = 0 := inner_self_eq_zero.1 h2
  have h4 := cut_add_cut hA z
  rw [← hg, h3, add_zero] at h4
  rw [h4]; exact off_cut hA z

include hc hw hE in
theorem rs_cut (f : St ι) : rs W (cut (measurable_home w) f) = cut (measurable_home w) (rs W f) := by
  have hA := measurable_home w
  refine (cut_of_sum hA ?_ (keeps' W hc hw hE (off_cut hA f)) (keeps W hc hw hE (off_cut' hA f))).symm
  rw [← map_add, ← cut_add_cut]

include hc hw hE in
theorem norm_back_cut (f : St ι) : ‖back W (cut (measurable_home w) f)‖ ≤ ‖back W f‖ := by
  have hA := measurable_home w
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_back, norm_back]
  have e1 : rs W f = rs W (cut hA f) + rs W (cut hA.compl f) := by rw [← map_add, ← cut_add_cut]
  have h1 : ⟪f, rs W f⟫_ℂ = ⟪cut hA f, rs W (cut hA f)⟫_ℂ + ⟪cut hA.compl f, rs W (cut hA.compl f)⟫_ℂ := by
    have a : ⟪cut hA.compl f, rs W (cut hA f)⟫_ℂ = 0 := inner_off (off_cut' hA f) (keeps' W hc hw hE (off_cut hA f))
    have b : ⟪cut hA f, rs W (cut hA.compl f)⟫_ℂ = 0 := by
      rw [← rs_symm, ← inner_conj_symm, inner_off (off_cut' hA f) (keeps' W hc hw hE (off_cut hA f)), map_zero]
    conv_lhs => rw [e1, cut_add_cut hA f, inner_add_left, inner_add_right, inner_add_right, ← cut_add_cut hA f, a, b, add_zero, zero_add]
  rw [h1, add_re]
  have h2 := norm_back W (cut hA.compl f)
  nlinarith [sq_nonneg ‖back W (cut hA.compl f)‖]

theorem dense_adj {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : Q →L[ℂ] H) (hB : Function.Injective B) : DenseRange (ContinuousLinearMap.adjoint B) := by
  have h : Dense ((LinearMap.range (ContinuousLinearMap.adjoint B : H →ₗ[ℂ] Q) : Submodule ℂ Q) : Set Q) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_orthogonal'] at hv
    have h1 : B v = 0 := by
      refine ext_inner_right ℂ fun f => ?_
      rw [inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right]
      exact hv _ ⟨f, rfl⟩
    exact (Submodule.mem_bot ℂ).2 (hB (by rw [h1, map_zero]))
  exact h

include hc hw hE in
/-- **A state of finite energy, cut to where the vacuum lives, has finite energy.** -/
theorem cut_dom (u : Dom W) : ∃ v : Dom W, (form W).emb v = cut (measurable_home w) ((form W).emb u) := by
  have hA := measurable_home w
  obtain ⟨v, h, -⟩ := exists_weak (form W).emb (cut hA ((form W).emb u)) (norm_nonneg u) fun ε hε => by
    obtain ⟨f, hf⟩ := Metric.denseRange_iff.1 (dense_adj (form W).emb (form W).inj) u ε hε
    rw [dist_eq_norm] at hf
    have hf' : ‖back W f - u‖ < ε := by rw [norm_sub_rev]; exact hf
    refine ⟨back W (cut hA f), (norm_back_cut W hc hw hE f).trans ?_, ?_⟩
    · have := norm_sub_norm_le (back W f) u
      linarith
    · have e : (form W).emb (back W (cut hA f)) = cut hA ((form W).emb (back W f)) := rs_cut W hc hw hE f
      rw [e, ← cut_sub, ← map_sub]
      exact (norm_cut_le hA _).trans (((form W).contr _).trans hf'.le)
  exact ⟨v, h⟩

end ground

/-! ## 3. A cut costs motion -/

/-- The state moved by `h`. -/
def mv (h : ι → ℝ) : St ι →ₗᵢ[ℂ] St ι := Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + h) (measurePreserving_add_right volume h)

theorem mv_ae (h : ι → ℝ) (x : St ι) : ∀ᵐ y, mv h x y = x (y + h) := Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume h)

theorem ae_shift (h : ι → ℝ) {p : (ι → ℝ) → Prop} (hp : ∀ᵐ y, p y) : ∀ᵐ y, p (y + h) :=
  (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hp

theorem sq_norm_lint (x : St ι) : ENNReal.ofReal (‖x‖ ^ 2) = ∫⁻ y, ‖x y‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Moving a state costs its energy. -/
theorem mv_le (W : Pot ι κ) (h : ι → ℝ) (u : Dom W) :
    W.s ^ 2 * ‖mv h ((form W).emb u) - (form W).emb u‖ ^ 2 ≤ (∑ k, h k ^ 2) * ‖u‖ ^ 2 := by
  have hm : Continuous (mv (ι := ι) h) := (mv h).continuous
  refine (dense_ofTest W).induction_on (p := fun u => W.s ^ 2 * ‖mv h ((form W).emb u) - (form W).emb u‖ ^ 2 ≤ (∑ k, h k ^ 2) * ‖u‖ ^ 2) u
    (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
  have h0 : 0 ≤ ∑ k, h k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖mv h (toSt f) - toSt f‖ ^ 2 ≤ (∑ k, h k ^ 2) * grad f := by
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 (grad_nonneg f))).1 ?_
    rw [sq_norm_lint]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (shift_le f h)
    filter_upwards [sub_ae (mv h (toSt f)) (toSt f), mv_ae h (toSt f), toSt_ae f, ae_shift h (toSt_ae f)] with y a b c d
    rw [a, b, c, d]
  have h2 := mul_le_mul_of_nonneg_left (grad_le W f) h0
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg W.s)
  show W.s ^ 2 * ‖mv h (toSt f) - toSt f‖ ^ 2 ≤ _
  calc _ ≤ W.s ^ 2 * ((∑ k, h k ^ 2) * grad f) := h3
    _ = (∑ k, h k ^ 2) * (W.s ^ 2 * grad f) := by ring
    _ ≤ _ := h2

/-- The places that a step of `h` carries across the edge of `A`. -/
def cross (A : Set (ι → ℝ)) (h : ι → ℝ) : Set (ι → ℝ) := {x | ¬ (x + h ∈ A ↔ x ∈ A)}

/-- The box of half side `n`. -/
def box (ι : Type*) (n : ℕ) : Set (ι → ℝ) := {x | ∀ i, |x i| ≤ n}

theorem cross_steps (A : Set (ι → ℝ)) (k : ι → ℝ) (N : ℕ) {x : ι → ℝ} (hx : x ∈ cross A ((N : ℝ) • k)) :
    ∃ j < N, x + (j : ℝ) • k ∈ cross A k := by
  by_contra hc
  push Not at hc
  refine hx ?_
  have : ∀ m ≤ N, (x + (m : ℝ) • k ∈ A ↔ x ∈ A) := fun m => by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := not_not.1 (hc m hm)
      rw [← ih (Nat.le_of_succ_le hm), ← h1, add_assoc]
      push_cast
      rw [add_smul, one_smul]
  exact this N le_rfl

/-- **A set whose edge costs nothing is everything or nothing.** -/
theorem null_or_full (hA : MeasurableSet A) (h : ∀ n : ℕ, ∃ C : ℝ, ∀ k : ι → ℝ, (∀ i, |k i| ≤ 1) →
    volume (box ι n ∩ cross A k) ≤ ENNReal.ofReal (C * ∑ i, k i ^ 2)) : volume A = 0 ∨ volume Aᶜ = 0 := by
  have small : ∀ k : ι → ℝ, (∀ i, |k i| ≤ 1) → volume (cross A k) = 0 := by
    intro k hk
    have hn : ∀ n : ℕ, volume (box ι n ∩ cross A k) = 0 := by
      intro n
      obtain ⟨C, hC⟩ := h (n + 1)
      have hb : ∀ N : ℕ, volume (box ι n ∩ cross A k) ≤ ENNReal.ofReal (C * (∑ i, k i ^ 2) * (1 / ((N : ℝ) + 1))) := by
        intro N
        have M0 : (0 : ℝ) < N + 1 := by positivity
        set q : ι → ℝ := ((N : ℝ) + 1)⁻¹ • k with hq
        have hkq : k = ((N + 1 : ℕ) : ℝ) • q := by rw [hq, smul_smul]; push_cast; rw [mul_inv_cancel₀ M0.ne', one_smul]
        have hq1 : ∀ i, |q i| ≤ 1 := fun i => by
          rw [hq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
          exact mul_le_one₀ (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])) (abs_nonneg _) (hk i)
        have hsub : box ι n ∩ cross A k ⊆ ⋃ j ∈ Finset.range (N + 1), (fun x => x + (j : ℝ) • q) ⁻¹' (box ι (n + 1) ∩ cross A q) := by
          rintro x ⟨hx1, hx2⟩
          rw [hkq] at hx2
          obtain ⟨j, hj, hj2⟩ := cross_steps A q (N + 1) hx2
          refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, fun i => ?_, hj2⟩
          have a : |(j : ℝ) * q i| ≤ 1 := by
            have e : (j : ℝ) * q i = (j * ((N : ℝ) + 1)⁻¹) * k i := by rw [hq, Pi.smul_apply, smul_eq_mul]; ring
            rw [e, abs_mul, abs_of_nonneg (by positivity)]
            refine mul_le_one₀ ?_ (abs_nonneg _) (hk i)
            rw [← div_eq_mul_inv, div_le_one M0]; exact_mod_cast hj.le
          have b := abs_add_le (x i) ((j : ℝ) * q i)
          have d := hx1 i
          show |x i + (j : ℝ) * q i| ≤ ((n + 1 : ℕ) : ℝ)
          push_cast; linarith
        have hs : ∑ i, q i ^ 2 = (((N : ℝ) + 1)⁻¹) ^ 2 * ∑ i, k i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hq, Pi.smul_apply, smul_eq_mul, mul_pow]
        calc volume (box ι n ∩ cross A k) ≤ ∑ j ∈ Finset.range (N + 1), volume ((fun x => x + (j : ℝ) • q) ⁻¹' (box ι (n + 1) ∩ cross A q)) :=
              (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
          _ = ((N + 1 : ℕ) : ENNReal) * volume (box ι (n + 1) ∩ cross A q) := by
              simp only [measure_preimage_add_right, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((N : ℝ) + 1) * ENNReal.ofReal (C * ∑ i, q i ^ 2) := by
              refine mul_le_mul' (le_of_eq ?_) (hC q hq1)
              rw [← ENNReal.ofReal_natCast]; push_cast; rfl
          _ = _ := by
              rw [← ENNReal.ofReal_mul M0.le, hs]
              congr 1
              field_simp
      have ht : Tendsto (fun N : ℕ => ENNReal.ofReal (C * (∑ i, k i ^ 2) * (1 / ((N : ℝ) + 1)))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * ∑ i, k i ^ 2)
        rw [mul_zero] at this
        simpa using ENNReal.tendsto_ofReal this
      exact le_antisymm (ge_of_tendsto' ht hb) (zero_le)
    have hu : cross A k ⊆ ⋃ n : ℕ, box ι n ∩ cross A k := fun x hx => by
      obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, |x i|)
      exact mem_iUnion.2 ⟨n, fun i => (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hn, hx⟩
    exact measure_mono_null hu (measure_iUnion_null hn)
  have all : ∀ k : ι → ℝ, volume (cross A k) = 0 := by
    intro k
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, |k i|)
    have M0 : (0 : ℝ) < N + 1 := by positivity
    set q : ι → ℝ := ((N : ℝ) + 1)⁻¹ • k with hq
    have hkq : k = ((N + 1 : ℕ) : ℝ) • q := by rw [hq, smul_smul]; push_cast; rw [mul_inv_cancel₀ M0.ne', one_smul]
    have hq1 : ∀ i, |q i| ≤ 1 := fun i => by
      rw [hq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ M0, mul_one]
      have := Finset.single_le_sum (f := fun i => |k i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
    refine measure_mono_null (t := ⋃ j : ℕ, (fun x => x + (j : ℝ) • q) ⁻¹' cross A q) (fun x hx => ?_)
      (measure_iUnion_null fun j => by rw [measure_preimage_add_right]; exact small q hq1)
    rw [hkq] at hx
    obtain ⟨j, -, hj⟩ := cross_steps A q (N + 1) hx
    exact mem_iUnion.2 ⟨j, hj⟩
  by_cases h0 : volume A = 0
  · exact Or.inl h0
  right
  have hm : MeasurableSet {p : (ι → ℝ) × (ι → ℝ) | p.2 + p.1 ∈ A ↔ p.2 ∈ A} := by
    have a : MeasurableSet {p : (ι → ℝ) × (ι → ℝ) | p.2 + p.1 ∈ A} := (measurable_snd.add measurable_fst) hA
    have b : MeasurableSet {p : (ι → ℝ) × (ι → ℝ) | p.2 ∈ A} := measurable_snd hA
    exact a.iff b
  have h1 : ∀ᵐ k : ι → ℝ, ∀ᵐ x : ι → ℝ, (x + k ∈ A ↔ x ∈ A) := .of_forall fun k => all k
  have h2 := (Measure.ae_ae_comm hm).1 h1
  have h3 : ∃ᵐ x : ι → ℝ, x ∈ A := by rw [frequently_ae_mem_iff]; exact h0
  obtain ⟨x, hx, hx2⟩ := (h3.and_eventually h2).exists
  have h4 : volume ((fun k => x + k) ⁻¹' Aᶜ) = 0 := by
    have : ∀ᵐ k : ι → ℝ, x + k ∈ A := hx2.mono fun k a => a.2 hx
    exact this
  rwa [measure_preimage_add] at h4

/-- A test function that is one on a box. -/
theorem exists_plateau (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) : ∃ b : Test ι, ∀ x ∈ box ι n, b.1 x = 1 := by
  let B : ContDiffBump (0 : ι → ℝ) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  refine ⟨⟨fun x => (B x : ℂ), ofRealCLM.contDiff.comp B.contDiff, B.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) ofReal_zero⟩, fun x hx => ?_⟩
  show (B x : ℂ) = 1
  rw [B.one_of_mem_closedBall, ofReal_one]
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ n)).2 (fun i => hx i) |>.trans ?_
  show (n : ℝ) ≤ n + 1
  linarith

/-- **All or nothing**: the vacuum lives everywhere. -/
theorem home_full (W : Pot ι κ) (hs : W.s ≠ 0) {c : ℝ} (hc : c ≠ 0) {w : St ι} (hw : NN w) (hE : Eig W c w) (h0 : w ≠ 0) : ∀ᵐ y, w y ≠ 0 := by
  have hA := measurable_home w
  have hs2 : 0 < W.s ^ 2 := by positivity
  have h := null_or_full hA fun n => by
    obtain ⟨b, hb⟩ := exists_plateau ι (n + 1)
    obtain ⟨v, hv⟩ := cut_dom W hc hw hE (ofTest W b)
    refine ⟨‖v‖ ^ 2 / W.s ^ 2, fun k hk => ?_⟩
    have h1 := mv_le W k v
    rw [hv] at h1
    have hv2 : (form W).emb (ofTest W b) = toSt b := rfl
    rw [hv2] at h1
    have h2 : ‖mv k (cut hA (toSt b)) - cut hA (toSt b)‖ ^ 2 ≤ ‖v‖ ^ 2 / W.s ^ 2 * ∑ i, k i ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs2]; linarith
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal h2)
    have hcm : MeasurableSet (box ι n ∩ cross (home w) k) := by
      refine MeasurableSet.inter ?_ ?_
      · have : box ι n = ⋂ i, {x : ι → ℝ | |x i| ≤ (n : ℝ)} := by ext; simp [box]
        rw [this]
        exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).abs measurable_const
      · exact (((measurable_add_const k) hA).iff hA).compl
    rw [sq_norm_lint, ← lintegral_indicator_one hcm]
    refine lintegral_mono_ae ?_
    have e : ∀ᵐ y, cut hA (toSt b) y = (home w).indicator b.1 y := by
      filter_upwards [cut_ae hA (toSt b), toSt_ae b] with y a d
      rw [a]
      by_cases m : y ∈ home w
      · rw [indicator_of_mem m, indicator_of_mem m, d]
      · rw [indicator_of_notMem m, indicator_of_notMem m]
    filter_upwards [sub_ae (mv k (cut hA (toSt b))) (cut hA (toSt b)), mv_ae k (cut hA (toSt b)), e, ae_shift k e] with y a1 a2 a3 a4
    refine indicator_apply_le' (fun hy => ?_) fun _ => zero_le
    rw [a1, a2, a3, a4]
    have b1 : b.1 y = 1 := hb y fun i => (hy.1 i).trans (by push_cast; linarith)
    have b2 : b.1 (y + k) = 1 := hb _ fun i => by
      have := abs_add_le (y i) (k i)
      have a := hy.1 i; have d := hk i
      show |y i + k i| ≤ ((n + 1 : ℕ) : ℝ)
      push_cast; linarith
    have hy2 := hy.2
    by_cases m : y ∈ home w
    · have m' : y + k ∉ home w := fun t => hy2 (by tauto)
      rw [indicator_of_mem m, indicator_of_notMem m', b1]; simp
    · have m' : y + k ∈ home w := by by_contra t; exact hy2 (by tauto)
      rw [indicator_of_notMem m, indicator_of_mem m', b2]; simp
  rcases h with h | h
  · exfalso
    refine h0 (Lp.ext ?_)
    have a : ∀ᵐ y, y ∉ home w := measure_eq_zero_iff_ae_notMem.1 h
    filter_upwards [a, zero_ae (ι := ι)] with y a d
    rw [not_not.1 a, d]
  · have a : ∀ᵐ y, y ∈ home w := by
      rw [ae_iff]; exact h
    exact a

/-! ## 4. One vacuum -/

section one

variable (W : Pot ι κ) (hs : W.s ≠ 0) {c : ℝ} (hc : c ≠ 0) (hf : ∀ u : Dom W, c * ‖(form W).emb u‖ ^ 2 ≤ ‖u‖ ^ 2)

theorem Eig.add {x y : St ι} (hx : Eig W c x) (hy : Eig W c y) : Eig W c (x + y) := by
  unfold Eig at *; rw [map_add, smul_add, hx, hy]

theorem Eig.sub {x y : St ι} (hx : Eig W c x) (hy : Eig W c y) : Eig W c (x - y) := by
  unfold Eig at *; rw [map_sub, smul_sub, hx, hy]

theorem Eig.smul {x : St ι} (a : ℂ) (hx : Eig W c x) : Eig W c (a • x) := by
  unfold Eig at *; rw [map_smul, smul_comm, hx]

/-- The resolvent keeps real states real. -/
theorem rs_real {x : St ι} (hx : RR x) : RR (rs W x) := by
  have a := (res_nn W (nn_up hx)).real
  have b := (res_nn W (nn_down hx)).real
  have e : rs W x = (1 / 2 : ℂ) • rs W (ab x + x) - (1 / 2 : ℂ) • rs W (ab x - x) := by
    conv_lhs => rw [real_split x, map_sub, map_smul, map_smul]
  rw [e]
  filter_upwards [a, b, sub_ae ((1 / 2 : ℂ) • rs W (ab x + x)) ((1 / 2 : ℂ) • rs W (ab x - x)), smul_ae (1 / 2) (rs W (ab x + x)),
    smul_ae (1 / 2) (rs W (ab x - x))] with z a b c d e
  rw [c, d, e, sub_im, mul_im, mul_im, a, b]; simp

/-- The parts of an eigenstate are eigenstates. -/
theorem eig_parts {x : St ι} (hx : Eig W c x) : Eig W c (rp x) ∧ Eig W c (ip x) := by
  have a := rs_real W (rr_rp x)
  have b := rs_real W (rr_ip x)
  have e : x = (c : ℂ) • rs W (rp x) + (c : ℂ) • (I • rs W (ip x)) := by
    conv_lhs => rw [← show (c : ℂ) • rs W x = x from hx, split x, map_add, map_smul, smul_add]
  have key : ∀ᵐ z, x z = (c : ℂ) * rs W (rp x) z + (c : ℂ) * (I * rs W (ip x) z) := by
    have h1 := add_ae ((c : ℂ) • rs W (rp x)) ((c : ℂ) • (I • rs W (ip x)))
    rw [← e] at h1
    filter_upwards [h1, smul_ae (c : ℂ) (rs W (rp x)), smul_ae (c : ℂ) (I • rs W (ip x)), smul_ae I (rs W (ip x))] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  constructor
  · refine Lp.ext ?_
    filter_upwards [key, a, b, rp_ae x, smul_ae (c : ℂ) (rs W (rp x))] with z k a b r s
    rw [s, r, k]
    refine Complex.ext ?_ ?_ <;> simp [a, b]
  · refine Lp.ext ?_
    filter_upwards [key, a, b, ip_ae x, smul_ae (c : ℂ) (rs W (ip x))] with z k a b r s
    rw [s, r, k]
    refine Complex.ext ?_ ?_ <;> simp [a, b]

include hs hc hf in
/-- A real state of the lowest energy has one sign. -/
theorem one_sign {x : St ι} (hx : Eig W c x) (hr : RR x) : NN x ∨ NN (-x) := by
  have h1 := (ab_ground W hf hx).add W hx
  by_cases h0 : ab x + x = 0
  · right
    have : -x = ab x := (eq_neg_of_add_eq_zero_left h0).symm
    rw [this]; exact nn_ab x
  · left
    have h2 := home_full W hs hc (nn_up hr) h1 h0
    filter_upwards [h2, add_ae (ab x) x, ab_ae x, hr] with y a b d e
    have f : x y = (((x y).re : ℝ) : ℂ) := Complex.ext rfl (by rw [ofReal_im]; exact e)
    have n : ‖x y‖ = |(x y).re| := by rw [f, norm_real, ofReal_re, Real.norm_eq_abs]
    rw [b, d, n, f, ofReal_re] at a
    rcases le_total 0 (x y).re with p | p
    · rw [n, abs_of_nonneg p]; exact f
    · exact absurd (by rw [abs_of_nonpos p]; push_cast; ring) a

include hs hc hf in
/-- **One vacuum**: if there is a state of the lowest energy, there is one that is positive almost everywhere, and every other is a multiple of it. -/
theorem vacuum {e : St ι} (he : Eig W c e) (h0 : e ≠ 0) :
    ∃ w : St ι, ‖w‖ = 1 ∧ NN w ∧ (∀ᵐ y, w y ≠ 0) ∧ Eig W c w ∧ ∀ x, Eig W c x → ∃ a : ℂ, x = a • w := by
  have n0 : 0 < ‖e‖ := norm_pos_iff.2 h0
  set w : St ι := ((‖e‖⁻¹ : ℝ) : ℂ) • ab e with hw
  have hwE : Eig W c w := (ab_ground W hf he).smul W _
  have hwn : ‖w‖ = 1 := by rw [hw, norm_smul, norm_real, norm_inv, norm_norm, norm_ab, inv_mul_cancel₀ n0.ne']
  have hwN : NN w := by
    filter_upwards [nn_ab e, smul_ae ((‖e‖⁻¹ : ℝ) : ℂ) (ab e)] with y a b
    rw [b, norm_mul, norm_real, norm_inv, norm_norm, a, norm_real, norm_norm]; push_cast; rfl
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hwn; exact zero_ne_one hwn
  have hwf := home_full W hs hc hwN hwE hw0
  -- a state of one sign at right angles to the vacuum is zero
  have zero : ∀ y : St ι, NN y → ⟪w, y⟫_ℂ = 0 → y = 0 := fun y hy h => by
    refine Lp.ext ?_
    filter_upwards [nn_orth hwN hy h, hwf, zero_ae (ι := ι)] with z a b d
    rw [a.resolve_left b, d]
  have real : ∀ x : St ι, Eig W c x → RR x → ∃ a : ℂ, x = a • w := fun x hx hr => by
    have hi : (⟪w, x⟫_ℂ).im = 0 := by
      have h1 : ⟪w, x⟫_ℂ = ∫ z, (((⟪w z, x z⟫_ℂ).re : ℝ) : ℂ) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hwN.real, hr] with z a b
        refine Complex.ext rfl ?_
        simp [RCLike.inner_apply, a, b]
      rw [h1, integral_complex_ofReal, ofReal_im]
    set t : ℂ := ⟪w, x⟫_ℂ with ht
    have hy : Eig W c (x - t • w) := hx.sub W (hwE.smul W t)
    have ho : ⟪w, x - t • w⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hwn, ← ht]; simp
    have hyr : RR (x - t • w) := by
      filter_upwards [sub_ae x (t • w), smul_ae t w, hr, hwN.real] with z a b d e
      rw [a, b, sub_im, mul_im, d, e, hi]; simp
    refine ⟨t, sub_eq_zero.1 ?_⟩
    rcases one_sign W hs hc hf hy hyr with h | h
    · exact zero _ h ho
    · exact neg_eq_zero.1 (zero _ h (by rw [inner_neg_right, ho, neg_zero]))
  refine ⟨w, hwn, hwN, hwf, hwE, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := eig_parts W hx
  obtain ⟨a, ha⟩ := real _ h1 (rr_rp x)
  obtain ⟨b, hb⟩ := real _ h2 (rr_ip x)
  exact ⟨a + I * b, by rw [add_smul, mul_smul, ← ha, ← hb]; exact split x⟩

end one

/-! ## 5. Levels -/

section general

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectral_eig {j : FormEmb Q H} (S : Spectral j (1 : Q →L[ℂ] Q)) (n : ℕ) :
    ((1 + S.lam n : ℝ) : ℂ) • j.emb (ContinuousLinearMap.adjoint j.emb (S.e n)) = S.e n := by
  have h : S.φ n = ((1 + S.lam n : ℝ) : ℂ) • ContinuousLinearMap.adjoint j.emb (S.e n) := by
    refine ext_inner_left ℂ fun v => ?_
    have a := S.eig n v
    rw [ContinuousLinearMap.one_apply] at a
    rw [a, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]; push_cast; rfl
  rw [← map_smul, ← h, S.emb_φ]

theorem spectral_floor {j : FormEmb Q H} (S : Spectral j (1 : Q →L[ℂ] Q)) (u : Q) : (1 + S.lam 0) * ‖j.emb u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h := S.rayleigh_ge le_rfl 0 u fun k hk => absurd hk (Nat.not_lt_zero k)
  rwa [ContinuousLinearMap.one_apply, self_re] at h

end general

/-- **The gap is strict**: with motion and a list of levels, `λ₀ < λ₁`. -/
theorem first_lt_second (W : Pot ι κ) (hs : W.s ≠ 0) (S : Spectral (form W) 1) : S.lam 0 < S.lam 1 := by
  refine lt_of_le_of_ne (S.mono (Nat.zero_le 1)) fun h => ?_
  have hc : (1 + S.lam 0 : ℝ) ≠ 0 := by have := S.nonneg le_rfl 0; positivity
  have h0 : Eig W (1 + S.lam 0) (S.e 0) := spectral_eig S 0
  have h1 : Eig W (1 + S.lam 0) (S.e 1) := by rw [h]; exact spectral_eig S 1
  obtain ⟨w, hn, -, -, -, hu⟩ := vacuum W hs hc (spectral_floor S) h0 (S.e.orthonormal.ne_zero 0)
  obtain ⟨a, ha⟩ := hu _ h0
  obtain ⟨b, hb⟩ := hu _ h1
  have h2 : ⟪S.e 0, S.e 1⟫_ℂ = 0 := S.e.orthonormal.2 (by norm_num)
  have a0 : a ≠ 0 := fun t => S.e.orthonormal.ne_zero 0 (by rw [ha, t, zero_smul])
  have b0 : b ≠ 0 := fun t => S.e.orthonormal.ne_zero 1 (by rw [hb, t, zero_smul])
  rw [ha, hb, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hn] at h2
  simp [a0, b0] at h2

end RH.ColourPoint

end
