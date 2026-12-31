import Vendor.Whole.Dec30.FreeString.RealTime
import Vendor.Whole.Dec30.FreeString.Signal

/-!
# Signals travel with speed one

`SpeedOne` is about the vacuum: the expectation in it of the commutator of two exponentials of fields.

* `word_arc`: a word of one insertion is, up to any `ε` and for all large `n`, a combination of kicks averaged over small arcs that lie where the test function is not small.
* **`no_signal`**: the vacuum expectation of the commutator of two insertions tends to `0` when their supports are farther apart than `|τ|`.
* `word_linear`: an insertion of a small test function is linear in it, uniformly in the number of points.
* **`signal`**: for every speed `c < 1` there are test functions farther apart than `c |τ|` whose commutator has a vacuum expectation bounded away from `0` for all large `n`.
* **`speedOne`**: the clause `SpeedOne`, for every limit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. Distances on the circle -/

theorem circDist_scale {L : ℝ} (hL : 0 < L) (x y : ℝ) : circDist L (x * L) (y * L) = L * circDist 1 x y := by
  unfold circDist
  rw [AddCircle.norm_eq, AddCircle.norm_eq]
  have e : L⁻¹ * (x * L - y * L) = x - y := by field_simp
  rw [e, inv_one, one_mul, ← sub_mul, mul_one, show (x - y) * L - round (x - y) * L = L * ((x - y) - round (x - y)) by ring, abs_mul, abs_of_pos hL]

theorem continuous_circDist (L : ℝ) : Continuous fun q : ℝ × ℝ => circDist L q.1 q.2 := by
  unfold circDist
  exact continuous_norm.comp ((AddCircle.continuous_mk' L).comp (continuous_fst.sub continuous_snd))

theorem circDist_add_left {L : ℝ} (x y : ℝ) (n : ℤ) : circDist L (x + n • L) y = circDist L x y := by
  unfold circDist
  congr 1
  rw [show x + n • L - y = (x - y) + n • L by ring, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

theorem circDist_add_right {L : ℝ} (x y : ℝ) (n : ℤ) : circDist L x (y + n • L) = circDist L x y := by
  unfold circDist
  congr 1
  rw [show x - (y + n • L) = (x - y) + (-n) • L by rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- **Where the two test functions are not small they are farther apart by a margin.** -/
theorem exists_margin {L : ℝ} (hL : 0 < L) (h k : Test L) {d : ℝ} (hd : Apart h k d) {η : ℝ} (hη : 0 < η) :
    ∃ d' : ℝ, d < d' ∧ ∀ x y, η ≤ |h.1 x| → η ≤ |k.1 y| → d' ≤ circDist L x y := by
  set S : Set (ℝ × ℝ) := (Icc 0 L ×ˢ Icc 0 L) ∩ ({q | η ≤ |h.1 q.1|} ∩ {q | η ≤ |k.1 q.2|}) with hS
  have hc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const (h.2.1.continuous.comp continuous_fst).abs).inter (isClosed_le continuous_const (k.2.1.continuous.comp continuous_snd).abs))
  have red : ∀ x y, η ≤ |h.1 x| → η ≤ |k.1 y| → ∃ q ∈ S, circDist L q.1 q.2 = circDist L x y := fun x y hx hy => by
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hL x 0
    obtain ⟨m', hm', -⟩ := existsUnique_add_zsmul_mem_Ico hL y 0
    rw [zero_add] at hm hm'
    refine ⟨(x + m • L, y + m' • L), ⟨⟨⟨hm.1, hm.2.le⟩, ⟨hm'.1, hm'.2.le⟩⟩, ?_, ?_⟩, ?_⟩
    · show η ≤ |h.1 (x + m • L)|; rwa [h.2.2.zsmul m x]
    · show η ≤ |k.1 (y + m' • L)|; rwa [k.2.2.zsmul m' y]
    · rw [circDist_add_left, circDist_add_right]
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨d + 1, by linarith, fun x y hx hy => ?_⟩
    obtain ⟨q, hq, -⟩ := red x y hx hy
    rw [he] at hq; exact absurd hq (notMem_empty _)
  · obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn hne (continuous_circDist L).continuousOn
    refine ⟨circDist L q.1 q.2, hd _ _ ?_ ?_, fun x y hx hy => ?_⟩
    · exact fun h0 => by have := hq.2.1; rw [Set.mem_ofPred_eq, h0, abs_zero] at this; linarith
    · exact fun h0 => by have := hq.2.2; rw [Set.mem_ofPred_eq, h0, abs_zero] at this; linarith
    · obtain ⟨q', hq', e⟩ := red x y hx hy
      rw [← e]; exact hmin hq'

section lattice

variable {κ : Type*} {T : WaveSystem κ} {L : ℝ} {g : ℕ → ℝ} (hg : Tuned T errN g)
include hg

/-! ## 2. A word of one insertion -/

/-- The field number `v` with the test function `h`, on the vacuum. -/
def fv (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) (n v : ℕ) (h : Test L) : HN (n + 1) := vop (g n) (pv v) pt (wgt L n h) (Om T g n)

omit hg in
theorem vop_sub_weight {N : ℕ} (a p : ℝ) (ρ : Fin N → Fin N → ℝ) (w w' : Fin N → ℝ) (F : HN N) : vop a p ρ w F - vop a p ρ w' F = vop a p ρ (w - w') F := by
  rw [vop_apply, vop_apply, vop_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  rw [amp, amp, amp, Pi.sub_apply]; push_cast; ring

omit hg in
theorem vop_smul_weight {N : ℕ} (a p t : ℝ) (ρ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) (F : HN N) : vop a p ρ (t • w) F = (t : ℂ) • vop a p ρ w F := by
  rw [vop_apply, vop_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  rw [amp, amp, Pi.smul_apply, smul_eq_mul]; push_cast; ring

omit hg in
theorem fv_ae (n v : ℕ) (h : Test L) : (fv T L g n v h : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => (smear L (insA g) n v h z : ℂ) * Om T g n z := by
  filter_upwards [vop_ae (g n) (pv v) pt (wgt L n h) (Om T g n), smear_eq_vtx L (g := g) n v h] with z e1 e2
  rw [e2]; exact e1

/-- The weights of the test function where it is at least `η`. -/
def cutw (L : ℝ) (n : ℕ) (h : Test L) (η : ℝ) (i : Fin (n + 1)) : ℝ := if η ≤ |h.1 (i * (L / (n + 1)))| then wgt L n h i else 0

omit hg in
theorem cutw_ne {n : ℕ} {h : Test L} {η : ℝ} {i : Fin (n + 1)} (hi : cutw L n h η i ≠ 0) : η ≤ |h.1 (i * (L / (n + 1)))| := by
  by_contra hc
  exact hi (if_neg hc)

omit hg in
theorem wb_cut (hL : 0 < L) {h : Test L} {b : ℝ} (hb : ∀ x, |h.1 x| ≤ b) (n : ℕ) (η : ℝ) : Wb (L * b) (cutw L n h η) := fun i => by
  unfold cutw
  split_ifs
  · exact wb_wgt hL hb n i
  · have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0)
    rw [abs_zero]; positivity

omit hg in
theorem wb_sub_cut (hL : 0 < L) {h : Test L} {η : ℝ} (hη : 0 < η) (n : ℕ) : Wb (L * η) (wgt L n h - cutw L n h η) := fun i => by
  rw [Pi.sub_apply, cutw]
  split_ifs with hc
  · rw [sub_self, abs_zero]; positivity
  · rw [sub_zero, wgt, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (not_le.1 hc).le hL.le) (by positivity)

omit hg in
/-- `k` kicks averaged over arcs: a sum of `k` terms `± p box_i` with `w_i ≠ 0`. -/
theorem reach_quad {N : ℕ} [NeZero N] {f : ℝ → ℝ} {p p' M : ℝ} (hp : |p| ≤ 1) (hp' : |p'| ≤ 1) (hM : 0 ≤ M) {ρ : Fin N → Fin N → ℝ} {w w' : Fin N → ℝ}
    (h : ∀ i j, w i ≠ 0 → w' j ≠ 0 → |quad f (ρ i) (ρ j)| ≤ M) (k k' : ℕ) :
    ∀ {c c' : Fin N → ℝ}, Reach p ρ w (fun c => c = 0) k c → Reach p' ρ w' (fun c => c = 0) k' c' → |quad f c c'| ≤ k * k' * M := by
  have hw : ∀ {q : ℝ} {u : Fin N → ℝ} {i}, amp q ρ u i ≠ 0 → u i ≠ 0 := fun h0 h1 => h0 (by rw [amp, h1, zero_mul])
  have step : ∀ (k' : ℕ) (i : Fin N) {c' : Fin N → ℝ}, w i ≠ 0 → Reach p' ρ w' (fun c => c = 0) k' c' → |quad f (ρ i) c'| ≤ k' * M := fun k' => by
    induction k' with
    | zero => rintro i c' - (rfl : c' = 0); simp [quad, act]
    | succ k' ih =>
      rintro i c' hi ⟨c₀, j, h1, h2, h3⟩
      have a1 := ih i hi h1
      have a2 : |p' * quad f (ρ i) (ρ j)| ≤ M := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hp').trans (h i j hi (hw h2))
      push_cast
      rcases h3 with rfl | rfl
      · rw [quad_add_right, quad_smul_right]
        exact (abs_add_le _ _).trans (by linarith)
      · rw [quad_add_right, quad_neg_right, quad_smul_right]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  induction k with
  | zero => rintro c c' (rfl : c = 0) -; simp [quad]
  | succ k ih =>
    rintro c c' ⟨c₀, i, h1, h2, h3⟩ hc'
    have a1 := ih h1 hc'
    have a2 : |p * quad f (ρ i) c'| ≤ k' * M := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans (step k' i (hw h2) hc')
    push_cast
    rcases h3 with rfl | rfl
    · rw [quad_add_left, quad_smul_left]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [quad_add_left, quad_neg_left, quad_smul_left]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

/-- **A word of one insertion is a combination of kicks averaged over small arcs.** The numbers `K`, `S`, `Q` do not depend on `n`. -/
theorem word_arc (hL : 0 < L) (v : ℕ) (h : Test L) (ε : ℝ) (hε : 0 < ε) : ∃ η r₁ : ℝ, 0 < η ∧ 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → ∃ (K : ℕ) (B Q : ℝ), 0 ≤ B ∧ 0 ≤ Q ∧ ∀ᶠ n : ℕ in atTop,
    ∃ y, InComb T (g n) (fun c => (∃ k ≤ K, Reach (pv v) (box ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊) (cutw L n h η) (fun c => c = 0) k c) ∧ Adm Q (v + 1) n c) B y ∧
      ‖phaseOp (smear L (insA g) n v h) (Om T g n) - y‖ ≤ ε := by
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  obtain ⟨C, hC, hsz⟩ := vop_size hg
  set η : ℝ := ε / (3 * (C * L)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨r₁, hr₁, h1⟩ := vop_smooth hg (L * b) (ε / 3) (by positivity) (by positivity)
  refine ⟨η, min r₁ (1 / 2), hη0, lt_min hr₁ (by norm_num), fun r hr hrr => ?_⟩
  obtain ⟨Bd, N₁, hBd, h2⟩ := box_bound r hr (hrr.trans_le (min_le_right _ _))
  set S := L * b * Real.exp Bd with hS
  obtain ⟨K, hK⟩ := ((tl_tendsto S).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).exists
  refine ⟨K, Real.exp S * 1, Qk 0 Bd K, by positivity, Qk_nonneg le_rfl hBd.le K, ?_⟩
  filter_upwards [h1 r hr (hrr.trans_le (min_le_left _ _)) v, eventually_ge_atTop (max N₁ (v + 1))] with n k1 hn
  have hn1 : N₁ ≤ n + 1 := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
  have hnv : v + 1 ≤ n := (le_max_right _ _).trans hn
  set m := ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊
  set w := cutw L n h η
  have hw : Wb (L * b) w := wb_cut hL hb n η
  have hSw : ∑ i, |amp (pv v) (box m) w i| ≤ S := sum_amp_box hw v hBd.le fun i => (h2 (n + 1) hn1 i).1
  have h0 : InComb T (g n) (fun c : Fin (n + 1) → ℝ => c = 0) 1 (Om T g n) := by
    have := InComb.single (T := T) (g := g n) (P := fun c : Fin (n + 1) → ℝ => c = 0) rfl
    rwa [kick_zero] at this
  refine ⟨tay (g n) (pv v) (box m) w K (Om T g n), (h0.tay hSw K).mono ?_ le_rfl, ?_⟩
  · rintro c ⟨k, hk, hc⟩
    refine ⟨⟨k, hk.le, hc⟩, ?_⟩
    have hmono : ∀ (j : ℕ) {d : Fin (n + 1) → ℝ}, Reach (pv v) (box m) w (fun c => c = 0) j d → Reach (pv v) (box m) w (Adm 0 (1 * (v + 1)) n) j d := fun j => by
      induction j with
      | zero => rintro d (rfl : d = 0); exact ⟨by simp, 0, by simp⟩
      | succ j ih => rintro d ⟨c₀, i, e1, e2, e3⟩; exact ⟨c₀, i, ih e1, e2, e3⟩
    have := (Reach.adm one_pos (fun i => (h2 (n + 1) hn1 i).2) k (hmono k hc)).mono (Qk_mono le_rfl hBd.le hk.le)
    rwa [one_mul] at this
  · have a1 : ‖phaseOp (smear L (insA g) n v h) (Om T g n) - phaseOp (vtx (g n) (pv v) (box m) w) (Om T g n)‖ ≤ ε / 3 + ε / 3 := by
      refine (phase_sub_le _ _ (ae_of_all _ fun _ => le_rfl) (d := fv T L g n v h - vop (g n) (pv v) (box m) w (Om T g n)) ?_).trans ?_
      · filter_upwards [Lp.coeFn_sub (fv T L g n v h) (vop (g n) (pv v) (box m) w (Om T g n)), fv_ae n v h, vop_ae (g n) (pv v) (box m) w (Om T g n)] with z e1 e2 e3
        rw [e1, Pi.sub_apply, e2, e3]; push_cast; ring
      · have e : fv T L g n v h - vop (g n) (pv v) (box m) w (Om T g n) = vop (g n) (pv v) pt (wgt L n h - w) (Om T g n) +
            (vop (g n) (pv v) pt w (Om T g n) - vop (g n) (pv v) (box m) w (Om T g n)) := by rw [← vop_sub_weight, fv]; abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ((hsz v n _ _ hnv (wb_sub_cut hL hη0 n)).trans (le_of_eq ?_)) (k1 w hw))
        rw [hη]; field_simp
    have a2 : ‖phaseOp (vtx (g n) (pv v) (box m) w) (Om T g n) - tay (g n) (pv v) (box m) w K (Om T g n)‖ ≤ ε / 3 := by
      refine (phase_taylor (g n) (pv v) (box m) w hSw K _).trans ?_
      rw [norm_vac, mul_one]; exact hK.le
    calc _ = ‖(phaseOp (smear L (insA g) n v h) (Om T g n) - phaseOp (vtx (g n) (pv v) (box m) w) (Om T g n)) +
          (phaseOp (vtx (g n) (pv v) (box m) w) (Om T g n) - tay (g n) (pv v) (box m) w K (Om T g n))‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε := by linarith

omit hg in
/-- **The inverse of an insertion has the conjugate combination.** -/
theorem bar_close {n : ℕ} (s : C(Fin (n + 1) → ℍ, ℝ)) {ι : Type} [Fintype ι] (β : ι → ℂ) (c : ι → Fin (n + 1) → ℝ) :
    ‖phaseOp (-s) (Om T g n) - ∑ j, conj (β j) • kick T (n + 1) (g n) (-(c j))‖ = ‖phaseOp s (Om T g n) - ∑ j, β j • kick T (n + 1) (g n) (c j)‖ := by
  have key : ∀ᵐ z ∂muN (n + 1), ‖(phaseOp (-s) (Om T g n) - ∑ j, conj (β j) • kick T (n + 1) (g n) (-(c j)) : HN (n + 1)) z‖ =
      ‖(phaseOp s (Om T g n) - ∑ j, β j • kick T (n + 1) (g n) (c j) : HN (n + 1)) z‖ := by
    filter_upwards [Lp.coeFn_sub (phaseOp (-s) (Om T g n)) (∑ j, conj (β j) • kick T (n + 1) (g n) (-(c j))), Lp.coeFn_sub (phaseOp s (Om T g n)) (∑ j, β j • kick T (n + 1) (g n) (c j)),
      coeFn_sum_smul (fun j => conj (β j)) fun j => kick T (n + 1) (g n) (-(c j)), coeFn_sum_smul β fun j => kick T (n + 1) (g n) (c j), phaseOp_ae s (Om T g n), phaseOp_ae (-s) (Om T g n),
      ae_all_iff.2 fun j => phaseOp_ae (strPhase (g n) (c j)) (Om T g n), ae_all_iff.2 fun j => phaseOp_ae (strPhase (g n) (-(c j))) (Om T g n)] with z e1 e2 e3 e4 e5 e6 e7 e8
    rw [e1, e2, Pi.sub_apply, Pi.sub_apply, e3, e4, e5, e6]
    have h1 : ∑ j, conj (β j) * (kick T (n + 1) (g n) (-(c j)) : (Fin (n + 1) → ℍ) → ℂ) z = conj (∑ j, β j * Complex.exp ((strPhase (g n) (c j) z : ℂ) * Complex.I)) * Om T g n z := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show kick T (n + 1) (g n) (-(c j)) = phaseOp (strPhase (g n) (-(c j))) (Om T g n) from rfl, e8, strPhase_neg, ContinuousMap.neg_apply, map_mul, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring_nf
    have h2 : ∑ j, β j * (kick T (n + 1) (g n) (c j) : (Fin (n + 1) → ℍ) → ℂ) z = (∑ j, β j * Complex.exp ((strPhase (g n) (c j) z : ℂ) * Complex.I)) * Om T g n z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show kick T (n + 1) (g n) (c j) = phaseOp (strPhase (g n) (c j)) (Om T g n) from rfl, e7]; ring
    have h3 : Complex.exp (((-s) z : ℂ) * Complex.I) = conj (Complex.exp ((s z : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ContinuousMap.neg_apply]; push_cast; ring_nf
    rw [h1, h2, h3, ← sub_mul, ← sub_mul, norm_mul, norm_mul, ← map_sub, RCLike.norm_conj]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (key.mono fun z hz => hz.le)) (Lp.norm_le_norm_of_ae_le (key.mono fun z hz => hz.ge))

/-! ## 3. Outside the light cone -/

/-- The commutator of two insertions in the vacuum, on `n + 1` tables. -/
def com (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) (n v u : ℕ) (h k : Test L) (τ : ℝ) : ℂ :=
  ⟪phaseOp (-smear L (insA g) n v h) (Om T g n), evoN T L g n (((-τ : ℝ) : ℂ) * Complex.I) (phaseOp (smear L (insA g) n u k) (Om T g n))⟫_ℂ -
    ⟪phaseOp (-smear L (insA g) n u k) (Om T g n), evoN T L g n ((τ : ℂ) * Complex.I) (phaseOp (smear L (insA g) n v h) (Om T g n))⟫_ℂ

/-- **No signal outside the light cone.** -/
theorem no_signal (hL : 0 < L) (v u : ℕ) (h k : Test L) (τ : ℝ) (hA : Apart h k |τ|) : Tendsto (fun n => com T L g n v u h k τ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  set ε₁ : ℝ := min 1 (ε / 16) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨η, r₁, hη, hr₁, h1⟩ := word_arc hg hL v h ε₁ hε₁0
  obtain ⟨η', r₁', hη', hr₁', h1'⟩ := word_arc hg hL u k ε₁ hε₁0
  obtain ⟨d', hd', hm⟩ := exists_margin hL h k hA (lt_min hη hη')
  set r : ℝ := min (min r₁ r₁') ((d' - |τ|) / L) / 4 with hr
  have hgap : 0 < (d' - |τ|) / L := div_pos (sub_pos.2 hd') hL
  have hr0 : 0 < r := by positivity
  have hr1 : r < r₁ := by have := (min_le_left (min r₁ r₁') ((d' - |τ|) / L)).trans (min_le_left _ _); rw [hr]; linarith [show 0 < min (min r₁ r₁') ((d' - |τ|) / L) by positivity]
  have hr2 : r < r₁' := by have := (min_le_left (min r₁ r₁') ((d' - |τ|) / L)).trans (min_le_right _ _); rw [hr]; linarith [show 0 < min (min r₁ r₁') ((d' - |τ|) / L) by positivity]
  have hr3 : |τ| / L + 2 * r < d' / L := by
    have := min_le_right (min r₁ r₁') ((d' - |τ|) / L)
    have e : d' / L = |τ| / L + (d' - |τ|) / L := by field_simp; ring
    rw [e, hr]; linarith
  obtain ⟨K, B, Q, hB, hQ, h2⟩ := h1 r hr0 hr1
  obtain ⟨K', B', Q', hB', hQ', h2'⟩ := h1' r hr0 hr2
  set M : ℝ := ε / (16 * (B * B' + 1) * (K * K' + 1)) with hMd
  have hM : 0 < M := by positivity
  obtain ⟨N₀, h3⟩ := signal_outside r (|τ| / L) (d' / L) M hr0 (by positivity) hr3 hM
  set ε₂ : ℝ := ε / (16 * (B * B' + 1)) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have hmain : ∀ᶠ n : ℕ in atTop, ‖com T L g n v u h k τ‖ ≤ 3 * ε / 4 := by
    filter_upwards [h2, h2', eventually_ge_atTop N₀, comm_kick hg hL (max Q Q') ((v + 1) * (u + 1)) (hQ.trans (le_max_left _ _)) (by positivity) τ ε₂ hε₂0] with
      n ⟨y, ⟨ι, i1, β, c, c1, c2, hy⟩, hxy⟩ ⟨y', ⟨ι', i1', β', c', c1', c2', hy'⟩, hxy'⟩ hn h4
    subst hy hy'
    set s := smear L (insA g) n v h
    set s' := smear L (insA g) n u k
    set U := evoN T L g n (((-τ : ℝ) : ℂ) * Complex.I)
    set U' := evoN T L g n ((τ : ℂ) * Complex.I)
    have hO : ‖Om T g n‖ = 1 := norm_vac _ _ _
    have b1 := (bar_close (T := T) (g := g) s β c).le.trans hxy
    have b1' := (bar_close (T := T) (g := g) s' β' c').le.trans hxy'
    have e1 : ε₁ ≤ 1 := min_le_left _ _
    have e2 : ε₁ ≤ ε / 16 := min_le_right _ _
    -- replacing the four words
    have rep : ∀ (V : HN (n + 1) →L[ℂ] HN (n + 1)) (x z x' z' : HN (n + 1)), (∀ w, ‖V w‖ ≤ ‖w‖) → ‖x‖ ≤ 1 → ‖x'‖ ≤ 1 → ‖x - z‖ ≤ ε₁ → ‖x' - z'‖ ≤ ε₁ →
        ‖⟪x, V x'⟫_ℂ - ⟪z, V z'⟫_ℂ‖ ≤ 3 * ε₁ := fun V x z x' z' hV hx hx' hd hd' => by
      have hz : ‖z‖ ≤ 2 := by
        have := norm_sub_norm_le z x
        rw [norm_sub_rev] at this; linarith
      have e : ⟪x, V x'⟫_ℂ - ⟪z, V z'⟫_ℂ = ⟪x - z, V x'⟫_ℂ + ⟪z, V (x' - z')⟫_ℂ := by rw [map_sub, inner_sub_left, inner_sub_right]; ring
      rw [e]
      have a1 : ‖⟪x - z, V x'⟫_ℂ‖ ≤ ε₁ * 1 := (norm_inner_le_norm _ _).trans (mul_le_mul hd ((hV _).trans hx') (norm_nonneg _) hε₁0.le)
      have a2 : ‖⟪z, V (x' - z')⟫_ℂ‖ ≤ 2 * ε₁ := (norm_inner_le_norm _ _).trans (mul_le_mul hz ((hV _).trans hd') (norm_nonneg _) (by norm_num))
      exact (norm_add_le _ _).trans (by linarith)
    have hph : ∀ q : C(Fin (n + 1) → ℍ, ℝ), ‖phaseOp q (Om T g n)‖ ≤ 1 := fun q => (norm_phaseOp_le _ _).trans hO.le
    have r1 := rep U _ _ _ _ (norm_evoN_le T L g n _) (hph (-s)) (hph s') b1 hxy'
    have r2 := rep U' _ _ _ _ (norm_evoN_le T L g n _) (hph (-s')) (hph s) b1' hxy
    -- the kicks
    have q0 : ∀ j l, |quad (sigF (τ * (((n : ℝ) + 1) / (2 * L)))) (c j) (c' l)| ≤ K * K' * M := fun j l => by
      obtain ⟨⟨m1, hm1, hr1'⟩, -⟩ := c1 j
      obtain ⟨⟨m2, hm2, hr2'⟩, -⟩ := c1' l
      have key := reach_quad (f := sigF (τ * (((n : ℝ) + 1) / (2 * L)))) (p := pv v) (p' := pv u) (M := M) (by rw [abs_of_pos (pv_pos v)]; exact pv_le v)
        (by rw [abs_of_pos (pv_pos u)]; exact pv_le u) hM.le (fun a b ha hb => by
          have g1 := (min_le_left η η').trans (cutw_ne ha)
          have g2 := (min_le_right η η').trans (cutw_ne hb)
          have g3 := hm _ _ g1 g2
          have g4 : circDist L ((a : ℝ) * (L / ((n : ℝ) + 1))) ((b : ℝ) * (L / ((n : ℝ) + 1))) = L * circDist 1 ((a : ℝ) / ((n + 1 : ℕ) : ℝ)) ((b : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            rw [← circDist_scale hL]; push_cast; congr 1 <;> ring
          rw [g4] at g3
          have g5 := h3 (n + 1) (hn.trans (Nat.le_succ n)) a b (by rw [div_le_iff₀ hL]; linarith)
          have g6 : (|τ| / L * ((n + 1 : ℕ) : ℝ) / 2 : ℝ) = |τ| * (((n : ℝ) + 1) / (2 * L)) := by push_cast; field_simp
          rw [g6] at g5
          rcases abs_cases τ with ⟨ha', -⟩ | ⟨ha', -⟩
          · rwa [ha'] at g5
          · rw [ha'] at g5
            have g7 : ∀ x y : Fin (n + 1) → ℝ, quad (sigF (-τ * (((n : ℝ) + 1) / (2 * L)))) x y = -quad (sigF (τ * (((n : ℝ) + 1) / (2 * L)))) x y := fun x y => by
              rw [← neg_one_mul (quad _ x y), ← quad_mul_const]
              refine quad_congr (fun k _ => ?_) _ _
              unfold sigF
              split_ifs
              · ring
              · rw [show 2 * (-τ * (((n : ℝ) + 1) / (2 * L))) * nu (n + 1) k = -(2 * (τ * (((n : ℝ) + 1) / (2 * L))) * nu (n + 1) k) by ring, Real.sin_neg]; ring
            rwa [g7, abs_neg] at g5) m1 m2 hr1' hr2'
      refine key.trans (mul_le_mul_of_nonneg_right ?_ hM.le)
      exact mul_le_mul (by exact_mod_cast hm1) (by exact_mod_cast hm2) (by positivity) (by positivity)
    have q1 : ∀ j l, ‖⟪kick T (n + 1) (g n) (-(c j)), U (kick T (n + 1) (g n) (c' l))⟫_ℂ - ⟪kick T (n + 1) (g n) (-(c' l)), U' (kick T (n + 1) (g n) (c j))⟫_ℂ‖ ≤ 2 * (K * K' * M) + 2 * ε₂ := fun j l => by
      refine (h4 (c j) (c' l) (((c1 j).2.mul (Nat.succ_pos u)).mono (le_max_left _ _)) ?_).trans (by linarith [q0 j l])
      rw [mul_comm]; exact ((c1' l).2.mul (Nat.succ_pos v)).mono (le_max_right _ _)
    have q2 : ⟪∑ j, conj (β j) • kick T (n + 1) (g n) (-(c j)), U (∑ l, β' l • kick T (n + 1) (g n) (c' l))⟫_ℂ -
        ⟪∑ l, conj (β' l) • kick T (n + 1) (g n) (-(c' l)), U' (∑ j, β j • kick T (n + 1) (g n) (c j))⟫_ℂ =
        ∑ j, ∑ l, β j * β' l * (⟪kick T (n + 1) (g n) (-(c j)), U (kick T (n + 1) (g n) (c' l))⟫_ℂ - ⟪kick T (n + 1) (g n) (-(c' l)), U' (kick T (n + 1) (g n) (c j))⟫_ℂ) := by
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_conj, mul_sub, Finset.sum_sub_distrib]
      simp only [Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    have q3 : ‖∑ j, ∑ l, β j * β' l * (⟪kick T (n + 1) (g n) (-(c j)), U (kick T (n + 1) (g n) (c' l))⟫_ℂ - ⟪kick T (n + 1) (g n) (-(c' l)), U' (kick T (n + 1) (g n) (c j))⟫_ℂ)‖ ≤
        B * B' * (2 * (K * K' * M) + 2 * ε₂) := by
      have hX : 0 ≤ 2 * (K * K' * M) + 2 * ε₂ := by positivity
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (le_trans (le_of_eq (Finset.sum_mul _ _ _).symm)
        ((mul_le_mul_of_nonneg_right c2 (by positivity : 0 ≤ B' * (2 * (K * K' * M) + 2 * ε₂))).trans (le_of_eq (by ring)))))
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm)
        (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (Finset.sum_mul _ _ _).symm) (mul_le_mul_of_nonneg_right c2' hX)) (norm_nonneg _))))
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (q1 j l) (norm_nonneg _)) (norm_nonneg _)
    have q4 : B * B' * (2 * (K * K' * M) + 2 * ε₂) ≤ ε / 4 := by
      have hBB : 0 ≤ B * B' := mul_nonneg hB hB'
      have t1 : B * B' * (2 * (K * K' * M)) ≤ ε / 8 := by
        have : B * B' * (2 * (K * K' * M)) = ε / 8 * ((B * B' / (B * B' + 1)) * ((K : ℝ) * K' / (K * K' + 1))) := by rw [hMd]; field_simp; ring
        rw [this]
        refine mul_le_of_le_one_right (by positivity) (mul_le_one₀ (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))
      have t2 : B * B' * (2 * ε₂) ≤ ε / 8 := by
        have : B * B' * (2 * ε₂) = ε / 8 * (B * B' / (B * B' + 1)) := by rw [hε₂]; field_simp; ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
      rw [mul_add]; linarith
    rw [← q2] at q3
    set X := ⟪∑ j, conj (β j) • kick T (n + 1) (g n) (-(c j)), U (∑ l, β' l • kick T (n + 1) (g n) (c' l))⟫_ℂ
    set Y := ⟪∑ l, conj (β' l) • kick T (n + 1) (g n) (-(c' l)), U' (∑ j, β j • kick T (n + 1) (g n) (c j))⟫_ℂ
    have e : com T L g n v u h k τ = (⟪phaseOp (-s) (Om T g n), U (phaseOp s' (Om T g n))⟫_ℂ - X) - (⟪phaseOp (-s') (Om T g n), U' (phaseOp s (Om T g n))⟫_ℂ - Y) + (X - Y) := by
      unfold com; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (⟪phaseOp (-s) (Om T g n), U (phaseOp s' (Om T g n))⟫_ℂ - X) (⟪phaseOp (-s') (Om T g n), U' (phaseOp s (Om T g n))⟫_ℂ - Y)
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hmain
  refine ⟨n₀, fun n hn => ?_⟩
  rw [dist_zero_right]
  exact (hn₀ n hn.le).trans_lt (by linarith)

/-! ## 4. Small insertions are linear -/

/-- **An insertion of a small test function is linear in it**, uniformly in the number of points. -/
theorem word_linear (hL : 0 < L) (v : ℕ) (h : Test L) (η : ℝ) (hη : 0 < η) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ ε₀ →
    ‖phaseOp (smear L (insA g) n v (t • h)) (Om T g n) - Om T g n - ((t : ℂ) * Complex.I) • fv T L g n v h‖ ≤ η * |t| := by
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  obtain ⟨r₁, hr₁, h1⟩ := vop_smooth hg (L * b) (η / 4) (by positivity) (by positivity)
  set r := min (r₁ / 2) (1 / 4) with hr
  have hr0 : 0 < r := lt_min (half_pos hr₁) (by norm_num)
  have hr1 : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  obtain ⟨Bd, N₁, hBd, h2⟩ := box_bound r hr0 ((min_le_right _ _).trans_lt (by norm_num))
  set S := L * b * Real.exp Bd with hS
  refine ⟨η / (4 * (S ^ 2 + 1)), by positivity, ?_⟩
  filter_upwards [h1 r hr0 hr1 v, eventually_ge_atTop N₁] with n k1 hn t ht
  have hn1 : N₁ ≤ n + 1 := hn.trans (Nat.le_succ n)
  set m := ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊
  set w := wgt L n h
  have hw : Wb (L * b) w := wb_wgt hL hb n
  have hSw : ∑ i, |amp (pv v) (box m) w i| ≤ S := sum_amp_box hw v hBd.le fun i => (h2 (n + 1) hn1 i).1
  set d := fv T L g n v h
  set d' := vop (g n) (pv v) (box m) w (Om T g n)
  -- pointwise
  have key : ∀ᵐ z ∂muN (n + 1), ‖(phaseOp (smear L (insA g) n v (t • h)) (Om T g n) - Om T g n - ((t : ℂ) * Complex.I) • d : HN (n + 1)) z‖ ≤
      2 * |t| * ‖(d - d' : HN (n + 1)) z‖ + 2 * (|t| * S) ^ 2 * ‖Om T g n z‖ := by
    filter_upwards [Lp.coeFn_sub (phaseOp (smear L (insA g) n v (t • h)) (Om T g n) - Om T g n) (((t : ℂ) * Complex.I) • d), Lp.coeFn_sub (phaseOp (smear L (insA g) n v (t • h)) (Om T g n)) (Om T g n),
      phaseOp_ae (smear L (insA g) n v (t • h)) (Om T g n), Lp.coeFn_smul ((t : ℂ) * Complex.I) d, Lp.coeFn_sub d d', fv_ae (T := T) (L := L) (g := g) n v h,
      vop_ae (g n) (pv v) (box m) w (Om T g n)] with z e1 e2 e3 e4 e5 e6 e7
    set a := smear L (insA g) n v h z
    set a' := vtx (g n) (pv v) (box m) w z
    have ha' : |a'| ≤ S := (abs_vtx_le _ _ _ _ z).trans hSw
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, e4, Pi.smul_apply, e5, Pi.sub_apply, e6, e7, smul_eq_mul, CircleTime.smear_smul, ContinuousMap.smul_apply, smul_eq_mul]
    have f1 : Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) * Om T g n z - Om T g n z - (t : ℂ) * Complex.I * ((a : ℂ) * Om T g n z) =
        (Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) - 1 - ((t * a : ℝ) : ℂ) * Complex.I) * Om T g n z := by push_cast; ring
    rw [f1, norm_mul, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have f2 : Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) - 1 - ((t * a : ℝ) : ℂ) * Complex.I =
        (Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) - Complex.exp (((t * a' : ℝ) : ℂ) * Complex.I)) - ((t * a - t * a' : ℝ) : ℂ) * Complex.I +
          (Complex.exp (((t * a' : ℝ) : ℂ) * Complex.I) - 1 - ((t * a' : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have f3 : ‖Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) - Complex.exp (((t * a' : ℝ) : ℂ) * Complex.I)‖ ≤ |t| * |a - a'| := by
      refine (norm_exp_sub_exp_le (by simp) (by simp)).trans (le_of_eq ?_)
      rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
    have f4 : ‖((t * a - t * a' : ℝ) : ℂ) * Complex.I‖ = |t| * |a - a'| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
    have f5 := norm_exp_second (t * a')
    have f6 : (t * a') ^ 2 ≤ (|t| * S) ^ 2 := by
      rw [← sq_abs (t * a'), abs_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ha' (abs_nonneg _)) 2
    rw [f2]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) - Complex.exp (((t * a' : ℝ) : ℂ) * Complex.I)) (((t * a - t * a' : ℝ) : ℂ) * Complex.I)
    rw [f4] at this
    linarith
  -- in norm
  have k2 : ‖phaseOp (smear L (insA g) n v (t • h)) (Om T g n) - Om T g n - ((t : ℂ) * Complex.I) • d‖ ≤ ‖(2 * |t|) • (absV (d - d') : HN (n + 1)) + (2 * (|t| * S) ^ 2) • absV (Om T g n)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [key, Lp.coeFn_add ((2 * |t|) • (absV (d - d') : HN (n + 1))) ((2 * (|t| * S) ^ 2) • absV (Om T g n)), Lp.coeFn_smul (2 * |t|) (absV (d - d') : HN (n + 1)),
      Lp.coeFn_smul (2 * (|t| * S) ^ 2) (absV (Om T g n)), absV_ae (d - d'), absV_ae (Om T g n)] with z e1 e2 e3 e4 e5 e6
    refine e1.trans (le_of_eq ?_)
    rw [e2, Pi.add_apply, e3, e4, Pi.smul_apply, Pi.smul_apply, e5, e6, Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine k2.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, norm_absV, norm_absV, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), norm_vac, mul_one]
  have k3 : ‖d - d'‖ ≤ η / 4 := k1 w hw
  have k4 : 2 * (|t| * S) ^ 2 ≤ η * |t| / 2 := by
    have h5 : |t| * (4 * (S ^ 2 + 1)) ≤ η := by rwa [le_div_iff₀ (by positivity)] at ht
    have h6 : |t| * S ^ 2 * 4 ≤ η := by nlinarith [abs_nonneg t]
    have h7 := mul_le_mul_of_nonneg_left h6 (abs_nonneg t)
    nlinarith
  have k5 := mul_le_mul_of_nonneg_left k3 (show 0 ≤ 2 * |t| by positivity)
  linarith

/-! ## 5. Inside the light cone -/

omit hg in
/-- A nonnegative test function that is positive somewhere keeps a mean on the lattices. -/
theorem sum_wgt_ge (hL : 0 < L) (h : Test L) (h0 : ∀ x, 0 ≤ h.1 x) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < L) (hp : 0 < h.1 q) : ∃ m : ℝ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, m ≤ ∑ i, wgt L n h i := by
  obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 h.2.1.continuous q (h.1 q / 2) (half_pos hp)
  set δ₁ := min δ (L - q) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ (sub_pos.2 hq)
  set c := h.1 q / 2 with hc
  have hc0 : 0 < c := half_pos hp
  refine ⟨c * (δ₁ / 4), by positivity, ?_⟩
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually_ge_atTop (4 * L / δ₁)] with n hn
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set a : ℝ := L / ((n : ℝ) + 1) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ δ₁ / 4 := by
    rw [ha, div_le_iff₀ hN]; rw [div_le_iff₀ hδ₁0] at hn; linarith
  have haN : a * ((n : ℝ) + 1) = L := by rw [ha]; field_simp
  set i₀ := ⌈q / a⌉₊
  set M := ⌊δ₁ / (2 * a)⌋₊
  have b1 : q ≤ i₀ * a := by have := Nat.le_ceil (q / a); rwa [div_le_iff₀ ha0] at this
  have b2 : i₀ * a < q + a := by
    have := Nat.ceil_lt_add_one (show 0 ≤ q / a by positivity)
    have h3 := mul_lt_mul_of_pos_right this ha0
    rwa [add_mul, div_mul_cancel₀ _ ha0.ne', one_mul] at h3
  have b3 : (M : ℝ) * a ≤ δ₁ / 2 := by
    have := Nat.floor_le (show 0 ≤ δ₁ / (2 * a) by positivity)
    have h3 := mul_le_mul_of_nonneg_right this ha0.le
    refine h3.trans (le_of_eq ?_); field_simp
  have b4 : δ₁ / 2 - a ≤ M * a := by
    have := (Nat.lt_floor_add_one (δ₁ / (2 * a))).le
    have h3 := mul_le_mul_of_nonneg_right this ha0.le
    have h4 : δ₁ / (2 * a) * a = δ₁ / 2 := by field_simp
    rw [h4, add_mul, one_mul] at h3; linarith
  -- the points between `q` and `q + δ₁`
  have b5 : ∀ l : Fin M, q ≤ ((i₀ + l : ℕ) : ℝ) * a ∧ ((i₀ + l : ℕ) : ℝ) * a < q + δ₁ := fun l => by
    have hl : ((l : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast l.2
    have := mul_le_mul_of_nonneg_right hl ha0.le
    push_cast
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (l : ℕ)) ha0.le]
  have b6 : ∀ l : Fin M, i₀ + (l : ℕ) < n + 1 := fun l => by
    have h3 := (b5 l).2.trans_le (show q + δ₁ ≤ L by have := min_le_right δ (L - q); linarith)
    rw [← haN, mul_comm a] at h3
    have := lt_of_mul_lt_mul_right h3 ha0.le
    exact_mod_cast this
  let e : Fin M ↪ Fin (n + 1) := ⟨fun l => ⟨i₀ + l, b6 l⟩, fun l l' hll => by
    have := congrArg Fin.val hll
    exact Fin.ext (Nat.add_left_cancel this)⟩
  have b7 : ∀ i : Fin (n + 1), 0 ≤ wgt L n h i := fun i => mul_nonneg ha0.le (h0 _)
  calc c * (δ₁ / 4) ≤ c * (M * a) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    _ = ∑ _l : Fin M, a * c := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ∑ l : Fin M, wgt L n h (e l) := by
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ ha0.le
      have h3 := h1 (((i₀ + l : ℕ) : ℝ) * a) (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [(b5 l).1])]
        have := min_le_left δ (L - q); linarith [(b5 l).2])
      rw [Real.dist_eq] at h3
      have h4 := (abs_lt.1 h3).1
      show c ≤ h.1 (((i₀ + l : ℕ) : ℝ) * (L / ((n : ℝ) + 1)))
      rw [hc] at h4 ⊢; linarith
    _ = ∑ i ∈ Finset.univ.map e, wgt L n h i := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ i, wgt L n h i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => b7 i

omit hg in
theorem zfl_neg_neg {N : ℕ} [NeZero N] (σ : ℂ) (c c' : Fin N → ℝ) : zfl σ (-c) (-c') = zfl σ c c' := by
  have s : ∀ d : Fin N → ℝ, ∑ j, (-d) j = -∑ j, d j := fun d => by simp
  have e : ∀ k, cp (-c) (-c') k = cp c c' k := fun k => by simp [cp, coefC, coefS]
  unfold zfl
  simp only [s, neg_inj]
  congr 2
  unfold zex zq
  simp only [s, e, quad_neg_left, quad_neg_right, neg_neg, neg_sq]

/-- **The two-point function in real time, on arcs inside the light cone, has an imaginary part bounded below.** -/
theorem im_lower (hL : 0 < L) (h k : Test L) (h0 : ∀ x, 0 ≤ h.1 x) (k0 : ∀ x, 0 ≤ k.1 x) {τ d r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (hd : d + 2 * r < τ / L) (hd' : d + τ / L + 2 * r < 1)
    (hs : ∀ x y, h.1 x ≠ 0 → k.1 y ≠ 0 → circDist L x y ≤ L * d) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    (∑ i, wgt L n h i) * (∑ j, wgt L n k j) / 96 - ε ≤ (⟪vop (g n) (pv 0) (box ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊) (wgt L n h) (Om T g n),
      evoN T L g n (((-τ : ℝ) : ℂ) * Complex.I) (vop (g n) (pv 0) (box ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊) (wgt L n k) (Om T g n))⟫_ℂ).im := by
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  obtain ⟨b', hb0', hb'⟩ := test_bound hL k
  obtain ⟨Bd, N₁, hBd, h2⟩ := box_bound r hr hr'
  obtain ⟨N₂, h3⟩ := signal_inside r (τ / L) d (1 / 8) hr hd hd' (by norm_num)
  obtain ⟨N₃, h4⟩ := green_real_ge r (τ / L) hr
  set S := L * b * Real.exp Bd with hS
  set S' := L * b' * Real.exp Bd with hS'
  have hp1 : pv 0 = 1 := by simp [pv]
  filter_upwards [eventually_ge_atTop (max N₁ (max N₂ N₃)), real_two_pt hg hL Bd 1 hBd.le one_pos (-τ) (ε / (S * S' + 1)) (by positivity)] with n hn h5
  have hn1 : N₁ ≤ n + 1 := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
  have hn2 : N₂ ≤ n + 1 := (((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
  have hn3 : N₃ ≤ n + 1 := (((le_max_right _ _).trans (le_max_right _ _)).trans hn).trans (Nat.le_succ n)
  set m := ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊
  set U := evoN T L g n (((-τ : ℝ) : ℂ) * Complex.I)
  set w := wgt L n h
  set w' := wgt L n k
  set A := fun i => amp (pv 0) (box m) w i
  set A' := fun j => amp (pv 0) (box m) w' j
  set ρ : Fin (n + 1) → Fin (n + 1) → ℝ := fun i => pv 0 • box m i
  have hρ : ∀ i, ρ i = box m i := fun i => by show pv 0 • box m i = _; rw [hp1, one_smul]
  have hw : Wb (L * b) w := wb_wgt hL hb n
  have hw' : Wb (L * b') w' := wb_wgt hL hb' n
  have hA : ∑ i, |A i| ≤ S := sum_amp_box hw 0 hBd.le fun i => (h2 (n + 1) hn1 i).1
  have hA' : ∑ i, |A' i| ≤ S' := sum_amp_box hw' 0 hBd.le fun i => (h2 (n + 1) hn1 i).1
  set σ : ℝ := τ * (((n : ℝ) + 1) / (2 * L)) with hσ
  have eσ : (τ / L * ((n + 1 : ℕ) : ℝ) / 2 : ℝ) = σ := by rw [hσ]; push_cast; field_simp
  have hsum : ∀ i, ∑ j, ρ i j = 1 := fun i => by rw [hρ]; exact sum_box m i
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  have hadm : ∀ i, Adm Bd 1 n (ρ i) := fun i => ⟨by rw [hρ, hcast]; exact (h2 (n + 1) hn1 i).2, 1, by rw [hsum]; simp⟩
  -- the four pairs
  set Z := fun i j => zfl (((-σ : ℝ) : ℂ) * Complex.I) (ρ i) (ρ j)
  have eq0 : (-τ * (((n : ℝ) + 1) / (2 * L)) : ℝ) = -σ := by rw [hσ]; ring
  rw [eq0] at h5
  have z1 : ∀ i j, zfl (((-σ : ℝ) : ℂ) * Complex.I) (ρ i) (-(ρ j)) = 0 := fun i j => by
    rw [zfl, if_neg]; simp only [Pi.neg_apply]; rw [Finset.sum_neg_distrib, hsum, hsum]; norm_num
  have z2 : ∀ i j, zfl (((-σ : ℝ) : ℂ) * Complex.I) (-(ρ i)) (ρ j) = 0 := fun i j => by
    rw [zfl, if_neg]; simp only [Pi.neg_apply]; rw [Finset.sum_neg_distrib, hsum, hsum]; norm_num
  set ε' := ε / (S * S' + 1)
  set F := fun i j => (⟪kick T (n + 1) (g n) (ρ i), U (kick T (n + 1) (g n) (ρ j))⟫_ℂ + ⟪kick T (n + 1) (g n) (ρ i), U (kick T (n + 1) (g n) (-(ρ j)))⟫_ℂ) +
    (⟪kick T (n + 1) (g n) (-(ρ i)), U (kick T (n + 1) (g n) (ρ j))⟫_ℂ + ⟪kick T (n + 1) (g n) (-(ρ i)), U (kick T (n + 1) (g n) (-(ρ j)))⟫_ℂ)
  have hF : ∀ i j, ‖F i j - 2 * Z i j‖ ≤ 4 * ε' := fun i j => by
    have a1 := h5 _ _ (hadm i) (hadm j)
    have a2 := h5 _ _ (hadm i) (hadm j).neg
    have a3 := h5 _ _ (hadm i).neg (hadm j)
    have a4 := h5 _ _ (hadm i).neg (hadm j).neg
    rw [z1, sub_zero] at a2
    rw [z2, sub_zero] at a3
    rw [zfl_neg_neg] at a4
    have e : F i j - 2 * Z i j = ((⟪kick T (n + 1) (g n) (ρ i), U (kick T (n + 1) (g n) (ρ j))⟫_ℂ - Z i j) + ⟪kick T (n + 1) (g n) (ρ i), U (kick T (n + 1) (g n) (-(ρ j)))⟫_ℂ) +
        (⟪kick T (n + 1) (g n) (-(ρ i)), U (kick T (n + 1) (g n) (ρ j))⟫_ℂ + (⟪kick T (n + 1) (g n) (-(ρ i)), U (kick T (n + 1) (g n) (-(ρ j)))⟫_ℂ - Z i j)) := by simp only [F]; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add a1 a2)) ((norm_add_le _ _).trans (add_le_add a3 a4))).trans (le_of_eq (by ring)))
  have kk : ∀ c : Fin (n + 1) → ℝ, phaseOp (strPhase (g n) c) (Om T g n) = kick T (n + 1) (g n) c := fun _ => rfl
  have e1 : ⟪vop (g n) (pv 0) (box m) w (Om T g n), U (vop (g n) (pv 0) (box m) w' (Om T g n))⟫_ℂ = ∑ i, ∑ j, ((A i * A' j / 4 : ℝ) : ℂ) * F i j := by
    rw [vop_apply, vop_apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kk, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, Complex.conj_ofReal]
    simp only [F, A, A', ρ]
    push_cast; ring
  -- the string's value
  have e2 : ∀ i j, (((A i * A' j / 4 : ℝ) : ℂ) * (2 * Z i j)).im = w i * w' j / 2 * (Real.exp (quad (cosF σ) (box m i) (box m j)) * Real.sin (quad (sigF σ) (box m i) (box m j))) := fun i j => by
    have h6 := zex_imag σ (ρ i) (ρ j) (by rw [hsum, hsum]; norm_num)
    simp only [Z]
    rw [zfl, if_pos ((hsum i).trans (hsum j).symm), h6, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hρ, hρ, Real.exp_add]
    have h7 : A i * A' j * Real.exp (-(quad covF (box m i) (box m i) / 2 + quad covF (box m j) (box m j) / 2)) = w i * w' j := by
      simp only [A, A', amp, hp1]
      rw [neg_add, Real.exp_add, one_pow, one_mul, one_mul]
      have p1 := Real.exp_add (quad covF (box m i) (box m i) / 2) (-(quad covF (box m i) (box m i) / 2))
      have p2 := Real.exp_add (quad covF (box m j) (box m j) / 2) (-(quad covF (box m j) (box m j) / 2))
      rw [add_neg_cancel, Real.exp_zero] at p1 p2
      calc _ = w i * w' j * (Real.exp (quad covF (box m i) (box m i) / 2) * Real.exp (-(quad covF (box m i) (box m i) / 2))) *
            (Real.exp (quad covF (box m j) (box m j) / 2) * Real.exp (-(quad covF (box m j) (box m j) / 2))) := by ring
        _ = _ := by rw [← p1, ← p2]; ring
    rw [← h7]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have w0 : ∀ i, 0 ≤ w i := fun i => mul_nonneg (by positivity) (h0 _)
  have w0' : ∀ i, 0 ≤ w' i := fun i => mul_nonneg (by positivity) (k0 _)
  have e3 : ∀ i j, w i * w' j / 96 ≤ (((A i * A' j / 4 : ℝ) : ℂ) * (2 * Z i j)).im := fun i j => by
    rw [e2]
    by_cases hz : w i = 0 ∨ w' j = 0
    · rcases hz with hz | hz <;> simp [hz]
    push Not at hz
    have hx : h.1 (i * (L / (n + 1))) ≠ 0 := fun h' => hz.1 (by simp only [w, wgt, h', mul_zero])
    have hy : k.1 (j * (L / (n + 1))) ≠ 0 := fun h' => hz.2 (by simp only [w', wgt, h', mul_zero])
    have g1 := hs _ _ hx hy
    have g4 : circDist L ((i : ℝ) * (L / ((n : ℝ) + 1))) ((j : ℝ) * (L / ((n : ℝ) + 1))) = L * circDist 1 ((i : ℝ) / ((n + 1 : ℕ) : ℝ)) ((j : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [← circDist_scale hL]; push_cast; congr 1 <;> ring
    rw [g4] at g1
    have g2 := h3 (n + 1) hn2 i j (le_of_mul_le_mul_left g1 hL)
    have g3 := h4 (n + 1) hn3 i j
    rw [eσ] at g2 g3
    rw [abs_le] at g2
    set x := quad (sigF σ) (box m i) (box m j)
    set y := quad (cosF σ) (box m i) (box m j)
    have s1 : 1 / 16 ≤ Real.sin x := by
      have h8 := Real.mul_le_sin (x := x) (by linarith [g2.1]) (by have := Real.pi_gt_three; linarith [g2.2])
      have h9 : 1 / 2 ≤ 2 / π := by rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_le_four]
      nlinarith [g2.1]
    have s2 : 1 / 3 ≤ Real.exp y := by
      have h8 : Real.exp (-1) ≤ Real.exp y := Real.exp_le_exp.2 g3
      have h9 := Real.exp_one_lt_d9
      have h10 : 1 / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith)
      linarith
    have s3 : 1 / 48 ≤ Real.exp y * Real.sin x := by nlinarith [Real.exp_pos y]
    have s4 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ w i * w' j / 2 by have := mul_nonneg (w0 i) (w0' j); positivity)
    linarith
  -- the sum
  have hSS : 0 ≤ S * S' := by positivity
  have e4 : ‖∑ i, ∑ j, ((A i * A' j / 4 : ℝ) : ℂ) * F i j - ∑ i, ∑ j, ((A i * A' j / 4 : ℝ) : ℂ) * (2 * Z i j)‖ ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    have t1 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), ‖∑ j, ((A i * A' j / 4 : ℝ) : ℂ) * F i j - ∑ j, ((A i * A' j / 4 : ℝ) : ℂ) * (2 * Z i j)‖ ≤ |A i| * (S' * ε') := fun i _ => by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm)
        (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (Finset.sum_mul _ _ _).symm) (mul_le_mul_of_nonneg_right hA' (by positivity : 0 ≤ ε'))) (abs_nonneg _))))
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      refine (mul_le_mul_of_nonneg_left (hF i j) (by positivity)).trans (le_of_eq (by ring))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum t1).trans ?_)
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hA (by positivity)).trans ?_
    have : S * (S' * ε') = ε * (S * S' / (S * S' + 1)) := by simp only [ε']; field_simp
    rw [this]
    exact mul_le_of_le_one_right hε.le (div_le_one_of_le₀ (by linarith) (by positivity))
  have e5 : (∑ i, w i) * (∑ j, w' j) / 96 ≤ (∑ i, ∑ j, ((A i * A' j / 4 : ℝ) : ℂ) * (2 * Z i j)).im := by
    rw [Complex.im_sum, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.im_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => e3 i j
  have e6 := (abs_le.1 ((Complex.abs_im_le_norm _).trans e4)).1
  rw [Complex.sub_im] at e6
  show _ ≤ (⟪vop (g n) (pv 0) (box m) w (Om T g n), U (vop (g n) (pv 0) (box m) w' (Om T g n))⟫_ℂ).im
  rw [e1]
  linarith

omit hg in
theorem fv_eq_smear_neg (n v : ℕ) (h : Test L) (t : ℝ) : -smear L (insA g) n v (t • h) = smear L (insA g) n v ((-t) • h) := by
  rw [CircleTime.smear_smul, CircleTime.smear_smul]
  ext z
  rw [ContinuousMap.neg_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, neg_mul]

set_option maxHeartbeats 1000000 in
-- one long estimate, with many real inequalities
/-- **Signals of every speed below one.** -/
theorem signal (hL : 0 < L) (c : ℝ) (hc0 : 0 < c) (hc : c < 1) : ∃ (h k : Test L) (τ δ : ℝ), Apart h k (c * |τ|) ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ ‖com T L g n 0 0 h k τ‖ := by
  -- the two test functions, at a distance between `c L/4` and `L/4`
  set q : ℝ := (1 + c) / 8 * L with hq
  set ϱ : ℝ := (1 - c) / 32 * L with hϱ
  have hc1 : 0 < 1 - c := by linarith
  have hϱ0 : 0 < ϱ := by positivity
  have hϱ2 : ϱ ≤ L / 2 := by rw [hϱ]; nlinarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ L / 4 := by rw [hq]; nlinarith
  set h₁ := bump hL 0 ϱ
  set k₁ := bump hL q ϱ
  have hdist : circDist L 0 q = q := by
    unfold circDist
    rw [zero_sub, AddCircle.coe_neg, norm_neg]
    rw [AddCircle.norm_eq]
    have e : round (L⁻¹ * q) = 0 := by
      rw [round_eq_zero_iff]
      have : L⁻¹ * q ≤ 1 / 4 := by rw [inv_mul_le_iff₀ hL]; linarith
      have : 0 ≤ L⁻¹ * q := by positivity
      constructor <;> linarith
    rw [e]; simp [abs_of_nonneg hq0]
  have tri : ∀ x y z, circDist L x z ≤ circDist L x y + circDist L y z := fun x y z => by
    unfold circDist
    have : ((x - z : ℝ) : AddCircle L) = ((x - y : ℝ) : AddCircle L) + ((y - z : ℝ) : AddCircle L) := by rw [← AddCircle.coe_add]; congr 1; ring
    rw [this]; exact norm_add_le _ _
  have sym : ∀ x y, circDist L x y = circDist L y x := fun x y => by
    unfold circDist; rw [← norm_neg, ← AddCircle.coe_neg, neg_sub]
  have near : ∀ x y, h₁.1 x ≠ 0 → k₁.1 y ≠ 0 → q - 2 * ϱ < circDist L x y ∧ circDist L x y ≤ q + 2 * ϱ := fun x y hx hy => by
    have a1 := (bump_pos_iff hL 0 hϱ0.le hϱ2 x).1 hx
    have a2 := (bump_pos_iff hL q hϱ0.le hϱ2 y).1 hy
    have b1 := tri 0 x q
    have b2 := tri x y q
    have b3 := tri x 0 y
    have b4 := tri 0 q y
    rw [hdist, sym 0 x] at b1
    rw [hdist, sym q y] at b4
    constructor <;> linarith
  set τ : ℝ := L / 4 with hτ
  have hτ0 : 0 < τ := by positivity
  have hAp : Apart h₁ k₁ (c * |τ|) := fun x y hx hy => by
    refine lt_trans ?_ (near x y hx hy).1
    rw [abs_of_pos hτ0, hτ, hq, hϱ]
    nlinarith
  -- sizes
  obtain ⟨b, hb0, hb⟩ := test_bound hL h₁
  obtain ⟨b', hb0', hb'⟩ := test_bound hL k₁
  obtain ⟨C, hC, hsz⟩ := vop_size hg
  have p1 : h₁.1 0 ≠ 0 := (bump_pos_iff hL 0 hϱ0.le hϱ2 0).2 (by simp [circDist, hϱ0])
  have p2 : k₁.1 q ≠ 0 := (bump_pos_iff hL q hϱ0.le hϱ2 q).2 (by simp [circDist, hϱ0])
  obtain ⟨m₁, hm₁, hs1⟩ := sum_wgt_ge hL h₁ (bump_nonneg hL 0 ϱ) le_rfl hL (lt_of_le_of_ne (bump_nonneg hL 0 ϱ 0) p1.symm)
  obtain ⟨m₂, hm₂, hs2⟩ := sum_wgt_ge hL k₁ (bump_nonneg hL q ϱ) hq0 (by linarith) (lt_of_le_of_ne (bump_nonneg hL q ϱ q) p2.symm)
  set κ₀ := m₁ * m₂ / 96 with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  set N := C * (L * b) + C * (L * b') + 1 with hN
  have hN0 : 1 ≤ N := by have : 0 ≤ C * (L * b) + C * (L * b') := by positivity
                         linarith
  have hN00 : 0 < N := by linarith
  -- the arcs
  set ε₄ := min 1 (κ₀ / (16 * N)) with hε₄
  have hε₄0 : 0 < ε₄ := by positivity
  obtain ⟨r₁, hr₁, g1⟩ := vop_smooth hg (L * b) ε₄ (by positivity) hε₄0
  obtain ⟨r₂, hr₂, g2⟩ := vop_smooth hg (L * b') ε₄ (by positivity) hε₄0
  set r := min (min r₁ r₂) (1 - c) / 64 with hr
  have hr0 : 0 < r := by positivity
  have hmin : 0 < min (min r₁ r₂) (1 - c) := by positivity
  have hr1 : r < r₁ := by have := (min_le_left (min r₁ r₂) (1 - c)).trans (min_le_left _ _); rw [hr]; linarith
  have hr2 : r < r₂ := by have := (min_le_left (min r₁ r₂) (1 - c)).trans (min_le_right _ _); rw [hr]; linarith
  have hr3 : r ≤ (1 - c) / 64 := by rw [hr]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have eτ : τ / L = 1 / 4 := by rw [hτ]; field_simp
  have g3 := im_lower hg hL h₁ k₁ (bump_nonneg hL 0 ϱ) (bump_nonneg hL q ϱ) (τ := τ) (d := (3 + c) / 16) hr0 (by linarith) (by rw [eτ]; linarith) (by rw [eτ]; linarith)
    (fun x y hx hy => (near x y hx hy).2.trans (le_of_eq (by rw [hq, hϱ]; ring))) (κ₀ / 4) (by positivity)
  -- small test functions
  set η := min 1 (κ₀ / (16 * N)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨t₁, ht₁, l1⟩ := word_linear hg hL 0 h₁ η hη0
  obtain ⟨t₂, ht₂, l2⟩ := word_linear hg hL 0 k₁ η hη0
  set ε := min t₁ t₂ with hε
  have hε0 : 0 < ε := lt_min ht₁ ht₂
  refine ⟨ε • h₁, ε • k₁, τ, ε ^ 2 * κ₀ / 2, CircleTime.Apart.smul hAp ε, by positivity, ?_⟩
  filter_upwards [hs1, hs2, g1 r hr0 hr1 0, g2 r hr0 hr2 0, g3, l1, l2, eventually_ge_atTop 1] with n n1 n2 n3 n4 n5 n6 n7 n8
  set m := ⌊r * ((n + 1 : ℕ) : ℝ)⌋₊
  set U := evoN T L g n (((-τ : ℝ) : ℂ) * Complex.I) with hU
  set U' := evoN T L g n ((τ : ℂ) * Complex.I) with hU'
  set a := fv T L g n 0 h₁
  set a' := fv T L g n 0 k₁
  set d := vop (g n) (pv 0) (box m) (wgt L n h₁) (Om T g n)
  set d' := vop (g n) (pv 0) (box m) (wgt L n k₁) (Om T g n)
  have w1 : Wb (L * b) (wgt L n h₁) := wb_wgt hL hb n
  have w2 : Wb (L * b') (wgt L n k₁) := wb_wgt hL hb' n
  have a1 : ‖a - d‖ ≤ ε₄ := n3 _ w1
  have a2 : ‖a' - d'‖ ≤ ε₄ := n4 _ w2
  have hbb : 0 ≤ C * (L * b) := by positivity
  have hbb' : 0 ≤ C * (L * b') := by positivity
  have a3 : ‖a‖ ≤ N := (hsz 0 n _ _ (by omega) w1).trans (by rw [hN]; linarith)
  have a4 : ‖a'‖ ≤ N := (hsz 0 n _ _ (by omega) w2).trans (by rw [hN]; linarith)
  have hUn : ∀ x, ‖U x‖ ≤ ‖x‖ := norm_evoN_le T L g n _
  have hUn' : ∀ x, ‖U' x‖ ≤ ‖x‖ := norm_evoN_le T L g n _
  -- the imaginary part
  have a5 : 5 * κ₀ / 8 ≤ (⟪a, U a'⟫_ℂ).im := by
    have s1 : κ₀ - κ₀ / 4 ≤ (⟪d, U d'⟫_ℂ).im := by
      refine le_trans (sub_le_sub_right ?_ _) n5
      rw [hκ₀]
      exact div_le_div_of_nonneg_right (mul_le_mul n1 n2 hm₂.le (hm₁.le.trans n1)) (by norm_num)
    have e : ⟪a, U a'⟫_ℂ - ⟪d, U d'⟫_ℂ = ⟪a - d, U a'⟫_ℂ + ⟪d, U (a' - d')⟫_ℂ := by rw [map_sub, inner_sub_left, inner_sub_right]; ring
    have hd1 : ‖d‖ ≤ N := by
      have q1 := hsz 0 n _ _ (by omega) w1
      have q2 := norm_sub_norm_le d a
      rw [norm_sub_rev] at q2
      have q3 : ε₄ ≤ 1 := min_le_left _ _
      change ‖a‖ ≤ _ at q1
      rw [hN]; linarith
    have s2 : ‖⟪a, U a'⟫_ℂ - ⟪d, U d'⟫_ℂ‖ ≤ κ₀ / 8 := by
      have hη4 : ε₄ * N ≤ κ₀ / 16 := by
        have := mul_le_mul_of_nonneg_right (min_le_right 1 (κ₀ / (16 * N))) hN00.le
        refine this.trans (le_of_eq ?_); field_simp
      have t1 : ‖⟪a - d, U a'⟫_ℂ‖ ≤ ε₄ * N := (norm_inner_le_norm _ _).trans (mul_le_mul a1 ((hUn _).trans a4) (norm_nonneg _) hε₄0.le)
      have t2 : ‖⟪d, U (a' - d')⟫_ℂ‖ ≤ N * ε₄ := (norm_inner_le_norm _ _).trans (mul_le_mul hd1 ((hUn _).trans a2) (norm_nonneg _) hN00.le)
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    have s3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans s2)).1
    rw [Complex.sub_im] at s3
    linarith
  -- the commutator to second order
  have hεabs : |ε| = ε := abs_of_pos hε0
  have o1 := n6 ε (by rw [hεabs]; exact min_le_left _ _)
  have o2 := n6 (-ε) (by rw [abs_neg, hεabs]; exact min_le_left _ _)
  have o3 := n7 ε (by rw [hεabs]; exact min_le_right _ _)
  have o4 := n7 (-ε) (by rw [abs_neg, hεabs]; exact min_le_right _ _)
  rw [abs_neg] at o2 o4
  rw [hεabs] at o1 o2 o3 o4
  have flip : ∀ (x o y : HN (n + 1)), x - o - (((-ε : ℝ) : ℂ) * Complex.I) • y = x - o + ((ε : ℂ) * Complex.I) • y := fun x o y => by
    push_cast; rw [neg_mul, _root_.neg_smul, sub_neg_eq_add]
  rw [flip] at o2 o4
  have key := comm_abstract (o := Om T g n) (x₁ := phaseOp (-smear L (insA g) n 0 (ε • h₁)) (Om T g n)) (x₂ := phaseOp (smear L (insA g) n 0 (ε • k₁)) (Om T g n))
    (y₁ := phaseOp (-smear L (insA g) n 0 (ε • k₁)) (Om T g n)) (y₂ := phaseOp (smear L (insA g) n 0 (ε • h₁)) (Om T g n)) (a := a) (a' := a') (U := U) (U' := U')
    (ε := ε) (δ := η * ε) (δ' := η * ε) (N := N) (N' := N) hUn hUn'
    (fun x y => by
      rw [hU, evoN_adjoint, hU']; congr 2
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring)
    (fun x y => by
      rw [hU', evoN_adjoint, hU]; congr 2
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring)
    (evoN_vac T L g n (by simp)) (evoN_vac T L g n (by simp))
    (by rw [phaseOp_adjoint, neg_neg]) (by rw [phaseOp_adjoint, neg_neg]) hε0.le a3 a4
    (by rw [fv_eq_smear_neg]; exact o2) o3 (by rw [fv_eq_smear_neg]; exact o4) o1
  change _ ≤ ‖com T L g n 0 0 (ε • h₁) (ε • k₁) τ‖ + _ at key
  have a6 := (le_abs_self _).trans' a5
  have a7 : η * N ≤ κ₀ / 16 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (κ₀ / (16 * N))) hN00.le
    refine this.trans (le_of_eq ?_); field_simp
  have a8 : η ≤ 1 := min_le_left _ _
  have a9 : η * η ≤ κ₀ / 16 := le_trans (mul_le_mul_of_nonneg_left (a8.trans hN0) hη0.le) a7
  have hε2 : 0 < ε ^ 2 := by positivity
  have b1 : η * ε * (ε * N + η * ε) + ε * N * (η * ε) + (η * ε * (ε * N + η * ε) + ε * N * (η * ε)) = ε ^ 2 * (4 * (η * N) + 2 * (η * η)) := by ring
  rw [b1] at key
  have b2 := mul_le_mul_of_nonneg_left (show 4 * (η * N) + 2 * (η * η) ≤ 3 * κ₀ / 8 by linarith) hε2.le
  have b3 := mul_le_mul_of_nonneg_left a6 (show 0 ≤ 2 * ε ^ 2 by positivity)
  nlinarith

/-! ## 6. The clause -/

/-- **The clause `SpeedOne`, in every limit**: in the vacuum, commutators vanish outside the light cone of speed one, and for no smaller speed. -/
theorem speedOne (hL : 0 < L) {p : ℕ → ℕ} (hp : StrictMono p) {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g (insA g) p K) : SpeedOne K := by
  have hw : ∀ (n v : ℕ) (h : Test L), word T L g (insA g) n [Letter.weyl v h] = phaseOp (smear L (insA g) n v h) (Om T g n) := fun _ _ _ => rfl
  -- the commutator of the limit is the limit of the commutators
  have key : ∀ (v u : ℕ) (h k : Test L) (τ : ℝ), ∃ Φ Ψ, RealTime K [Letter.weyl v (-h)] [Letter.weyl u k] Φ ∧ RealTime K [Letter.weyl u (-k)] [Letter.weyl v h] Ψ ∧
      Tendsto (fun j => com T L g (p j) v u h k τ) atTop (𝓝 (Φ ((-τ : ℝ) * Complex.I) - Ψ (τ * Complex.I))) := fun v u h k τ => by
    obtain ⟨Φ, a1, a2⟩ := word_realTime hg hL hp hK [Letter.weyl v (-h)] [Letter.weyl u k]
    obtain ⟨Ψ, b1, b2⟩ := word_realTime hg hL hp hK [Letter.weyl u (-k)] [Letter.weyl v h]
    refine ⟨Φ, Ψ, a1, b1, ((a2 (-τ)).sub (b2 τ)).congr fun j => ?_⟩
    simp only [hw, smear_neg]; rfl
  refine ⟨fun v u h k τ hA => ?_, fun c hc0 hc => ?_⟩
  · obtain ⟨Φ, Ψ, a, b, hl⟩ := key v u h k τ
    exact ⟨Φ, Ψ, a, b, sub_eq_zero.1 (tendsto_nhds_unique hl ((no_signal hg hL v u h k τ hA).comp hp.tendsto_atTop))⟩
  · obtain ⟨h, k, τ, δ, hA, hδ, hev⟩ := signal hg hL c hc0 hc
    obtain ⟨Φ, Ψ, a, b, hl⟩ := key 0 0 h k τ
    refine ⟨0, 0, h, k, τ, hA, Φ, Ψ, a, b, fun he => ?_⟩
    rw [he, sub_self] at hl
    have h1 := le_of_tendsto_of_tendsto tendsto_const_nhds hl.norm (hp.tendsto_atTop.eventually hev)
    rw [norm_zero] at h1
    linarith

end lattice

end RH.GravityLaw.FreeString
