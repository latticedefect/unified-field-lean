import Vendor.Whole.Dec29.ZeroFree.Continue
import Vendor.Whole.Dec29.ActionBound.Step

/-!
# No zeros near the real couplings, and the gap at every coupling

Tom, 2026-12-29: "what is the physcial picture from from start to finish what do we see mathetmically and geometrically and please finish htis".

The partition function of a box is `Z(β) = ∫ e^{−β S}`, an entire function of a complex `β` (`siteZc`, `differentiable_siteZc`). Its zeros are Fisher's; a phase transition is a place where they come down to the real axis as the box grows.

* **`NoZeros N b B δ`** (open at weak coupling): the two boxes `a × (2a)³` and `(2a)⁴`, for every `a` from some `a₀` on, have no zero at the couplings with `b ≤ Re β ≤ B`, `|Im β| < δ`.
* **`cost_exp`**: where every coupling of a segment has a small box, the cost of a doubling is at most `e^{−m a}`, one `m` for the segment.
* **`smallBox_of_noZeros`**: with no zeros up to `B`, the smallness at strong coupling is carried along the axis to `B`: every coupling there has a small box. By Hadamard's three lines on ellipses (Tom's Vitali door, `YangMills.VitaliDoor.ellipse_step`).
* **`gap_of_noZeros`**: for every `SU(N)`, with some `δ > 0` for each `B`, the lattice theory has its gap at every `β ≥ 0`, in every volume. **`gap_su2`**: for `SU(2)`, from `2/5` on.
* **`zeros_reach_axis`**: turned round, a coupling with no small box has zeros of arbitrarily large boxes as near to the real segment below it as one likes.

**Against the Vitali door.** `StripBoundAt` asked for no zeros and, apart, for a bound on the ratio of the partition functions. The second is not needed: where there are no zeros the logarithms are bounded by the volume (`log_ext`, Borel and Carathéodory), and a power of the volume does not matter against `e^{−m a}`.

**What it is not.** `NoZeros` is a hypothesis past strong coupling. For `SU(N)`, `N ≥ 5`, and for compact light it should fail at the transition of Wilson's action. For `SU(2)` the Fisher zeros were found to stay more than `0.15` from the axis (arXiv:1005.1993, in ym_gap's record). The gap it gives at `β` falls like `2^{−16(β−β₁)/d}`, `d` of the size of `δ`; that is a gap at
each coupling and not one in the units of the continuum (`Scaling.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ZeroFree

open MeasureTheory StatementsV3 Filter Topology Real Set Metric RH.TransferOperator RH.OneBox RH.ActionBound RH.WeakCoupling

/-! ## The partition function at a complex coupling -/

section complex

variable {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X)

/-- **The partition function at a complex coupling**: `∫ e^{−z S}`. -/
def siteZc (N : ℕ) (sh : Fin 4 → X → X) (z : ℂ) : ℂ :=
  ProbabilityTheory.complexMGF (fun U : X → Fin 4 → SUN N => act4 sh U) (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) (-z)

theorem siteZc_eq (z : ℂ) : siteZc N sh z = ∫ U : X → Fin 4 → SUN N, Complex.exp (-(z * act4 sh U)) ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N := by
  unfold siteZc ProbabilityTheory.complexMGF
  simp only [neg_mul]

theorem mgf_eq (s : ℝ) : ProbabilityTheory.mgf (fun U : X → Fin 4 → SUN N => act4 sh U) (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) (-s) = siteZ N sh s := by
  unfold ProbabilityTheory.mgf siteZ
  simp only [neg_mul]

theorem siteZc_ofReal (s : ℝ) : siteZc N sh s = (siteZ N sh s : ℂ) := by
  unfold siteZc
  rw [← Complex.ofReal_neg, ProbabilityTheory.complexMGF_ofReal, mgf_eq]

theorem differentiable_siteZc : Differentiable ℂ (siteZc N sh) := by
  have hu : ProbabilityTheory.integrableExpSet (fun U : X → Fin 4 → SUN N => act4 sh U) (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) = Set.univ := Set.eq_univ_of_forall fun t => by
    have := RH.TwistedTorus.int_siteZ (N := N) sh (-t)
    simpa [ProbabilityTheory.integrableExpSet] using this
  have h := ProbabilityTheory.differentiableOn_complexMGF (X := fun U : X → Fin 4 → SUN N => act4 sh U) (μ := Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N)
  rw [hu, interior_univ] at h
  intro z
  exact (h.differentiableAt (by simp)).comp z differentiable_neg.differentiableAt

theorem norm_siteZc_le {z : ℂ} (hz : 0 ≤ z.re) : ‖siteZc N sh z‖ ≤ 1 := by
  refine ProbabilityTheory.norm_complexMGF_le_mgf.trans ?_
  rw [Complex.neg_re, mgf_eq]
  exact (siteZ_bounds sh hz).2

theorem neg_log_siteZ {s : ℝ} (hs : 0 ≤ s) : -log (siteZ N sh s) ≤ s * (12 * Fintype.card X) := by
  have := log_le_log (exp_pos _) (siteZ_bounds (N := N) sh hs).1
  rw [log_exp] at this
  linarith

end complex

/-- The box at a complex coupling. -/
def boxZc (N : ℕ) (z : ℂ) (t a b c : ℕ) : ℂ := siteZc N (boxSh t a b c) z

/-- **No zeros near the real couplings from `b` to `B`** (open at weak coupling): for all large `a` the boxes `a × (2a)³` and `(2a)⁴` have no zero with `b ≤ Re z ≤ B` and `|Im z| < δ`. -/
def NoZeros (N : ℕ) (b B δ : ℝ) : Prop := ∃ a₀ : ℕ, ∀ a, a₀ ≤ a → ∀ z : ℂ, b ≤ z.re → z.re ≤ B → |z.im| < δ → boxZc N z a (2 * a) (2 * a) (2 * a) ≠ 0 ∧ boxZc N z (2 * a) (2 * a) (2 * a) (2 * a) ≠ 0

/-! ## The start: one exponent for a segment of small boxes -/

theorem cost_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {a : ℕ} (ha : 2 ≤ a) : 0 ≤ cost (boxZ N β) a :=
  (RH.ToricCode.boxDefect_nonneg' N hβ ha).trans (defect_le_cost (box_boxZ N hβ) a)

/-- **Where every coupling has a small box the cost falls with one exponent.** -/
theorem cost_exp {N : ℕ} {b β₁ : ℝ} (hb : 0 ≤ b) (hs : ∀ β ∈ Icc b β₁, SmallBox N β) : ∃ m : ℝ, 0 < m ∧ ∃ A : ℕ, 2 ≤ A ∧ ∀ β ∈ Icc b β₁, ∀ a : ℕ, A ≤ a → cost (boxZ N β) a ≤ exp (-(m * a)) := by
  have key : ∃ m : ℝ, 0 < m ∧ ∃ A : ℕ, 2 ≤ A ∧ ∀ β ∈ Icc b β₁, 0 ≤ β → ∀ a : ℕ, A ≤ a → cost (boxZ N β) a ≤ exp (-(m * a)) := by
    refine isCompact_Icc.induction_on (p := fun S => ∃ m : ℝ, 0 < m ∧ ∃ A : ℕ, 2 ≤ A ∧ ∀ β ∈ S, 0 ≤ β → ∀ a : ℕ, A ≤ a → cost (boxZ N β) a ≤ exp (-(m * a))) ⟨1, one_pos, 2, le_rfl, fun β h => absurd h (notMem_empty β)⟩ ?_ ?_ ?_
    · rintro S T hST ⟨m, hm, A, hA2, hA⟩
      exact ⟨m, hm, A, hA2, fun β hβ => hA β (hST hβ)⟩
    · rintro S T ⟨m, hm, A, hA2, hA⟩ ⟨m', hm', A', hA2', hA'⟩
      refine ⟨min m m', lt_min hm hm', max A A', hA2.trans (le_max_left _ _), fun β hβ h0 a ha => ?_⟩
      have e : ∀ {k : ℝ}, min m m' ≤ k → exp (-(k * a)) ≤ exp (-(min m m' * a)) := fun hk => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg a)))
      exact hβ.elim (fun h => (hA β h h0 a ((le_max_left _ _).trans ha)).trans (e (min_le_left _ _))) fun h => (hA' β h h0 a ((le_max_right _ _).trans ha)).trans (e (min_le_right _ _))
    · intro β₀ hβ₀
      have h0 := hb.trans hβ₀.1
      obtain ⟨L, hL, hc⟩ := cost_of_small (box_boxZ N h0) (hs β₀ hβ₀)
      have hc' : cost (boxZ N β₀) L < 1 / 100 := hc.trans_lt (by norm_num)
      set c := -log (80 * (1 / 100)) / (2 * L)
      have hc0 : 0 < c := div_pos (neg_pos.2 (log_neg (by norm_num) (by norm_num))) (by positivity)
      have ht : Tendsto (fun a : ℕ => exp (c / 2 * a)) atTop atTop := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
      obtain ⟨A, hA⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 32))
      refine ⟨{β | cost (boxZ N β) L < 1 / 100}, mem_nhdsWithin_of_mem_nhds ((hasDerivAt_cost N L β₀).continuousAt.eventually (gt_mem_nhds hc')), c / 2, by positivity, max A (2 * L), le_max_of_le_right (by omega), fun β hβ hβ0 a ha => ?_⟩
      have hb := box_boxZ N hβ0
      have e1 : excess (boxZ N β) a ≤ exp (-(c * a)) := excess_exp hb hL (u := 1 / 100) (by norm_num) (by norm_num) (by linarith [defect_le_cost hb L, show cost (boxZ N β) L < 1 / 100 from hβ]) ((le_max_right _ _).trans ha)
      have e2 := defect_le_excess hb (extensive_boxZ N hβ0) (show 2 ≤ a by omega)
      have e3 := hA a ((le_max_left _ _).trans ha)
      set y := exp (-(c / 2 * a)) with hy
      have y0 : 0 < y := exp_pos _
      have e4 : exp (-(c * a)) = y * y := by rw [hy, ← exp_add]; congr 1; ring
      have e5 : y * 32 ≤ 1 := by
        calc y * 32 ≤ y * exp (c / 2 * a) := mul_le_mul_of_nonneg_left e3 y0.le
          _ = 1 := by rw [hy, ← exp_add, neg_add_cancel, exp_zero]
      rw [e4] at e1
      have u1 : 16 * (y * y) ≤ y / 2 := by nlinarith
      have u2 : 16 * (y * y) < 1 := by linarith
      refine (cost_le hb (u := 16 * (y * y)) u2 (by linarith)).trans ?_
      have u3 : 0 < 1 - 16 * (y * y) := by linarith
      have u4 : (1 - 16 * (y * y))⁻¹ ≤ 1 + 2 * (16 * (y * y)) := by
        rw [inv_le_iff_one_le_mul₀ u3]
        nlinarith [mul_pos y0 y0]
      linarith
  obtain ⟨m, hm, A, hA2, hA⟩ := key
  exact ⟨m, hm, A, hA2, fun β hβ => hA β hβ (hb.trans hβ.1)⟩

/-! ## The gap carried along the couplings -/

/-- A power of the volume against an exponential. -/
theorem poly_exp (C : ℝ) {κ : ℝ} (hκ : 0 < κ) : Tendsto (fun a : ℕ => (6 + C * (a : ℝ) ^ 4) * exp (-(κ * a))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun a : ℕ => κ * (a : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hκ
  have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp h0
  have h2 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h0
  have h3 := (h2.const_mul 6).add (h1.const_mul (C / κ ^ 4))
  rw [mul_zero, mul_zero, add_zero] at h3
  refine h3.congr fun a => ?_
  show 6 * ((κ * (a : ℝ)) ^ 0 * exp (-(κ * a))) + C / κ ^ 4 * ((κ * (a : ℝ)) ^ 4 * exp (-(κ * a))) = _
  rw [pow_zero, one_mul, mul_pow]
  field_simp

/-- **The cost at every coupling up to `B`**, from no zeros up to `B + δ`: at the distance `k d/16` from the start the exponent is `m 2^{−k}`. -/
theorem cost_of_noZeros {N : ℕ} {b β₁ B δ : ℝ} (h0 : 0 ≤ b) (h1 : b < β₁) (hδ : 0 < δ) (hs : ∀ β ∈ Icc b β₁, SmallBox N β) (hz : NoZeros N b (B + δ) δ) :
    ∃ m d : ℝ, 0 < m ∧ 0 < d ∧ ∃ A : ℕ, 2 ≤ A ∧ ∀ a : ℕ, A ≤ a → ∀ k : ℕ, ∀ β, β₁ ≤ β → β ≤ B → β ≤ β₁ + k * (d / 16) → cost (boxZ N β) a ≤ (6 + 1152 * B * (a : ℝ) ^ 4) * exp (-(m * (1 / 2) ^ k * a)) := by
  obtain ⟨m, hm, A, hA2, hA⟩ := cost_exp h0 hs
  obtain ⟨a₀, ha₀⟩ := hz
  set d := min (δ / 2) ((β₁ - b) / 4) with hd
  have hd0 : 0 < d := lt_min (by positivity) (by linarith)
  have hd1 : 2 * d ≤ δ := by have := min_le_left (δ / 2) ((β₁ - b) / 4); linarith
  have hd2 : 4 * d ≤ β₁ - b := by have := min_le_right (δ / 2) ((β₁ - b) / 4); linarith
  refine ⟨m, d, hm, hd0, max A a₀, hA2.trans (le_max_left _ _), fun a ha k β hβ hβB hk => ?_⟩
  have ha2 : 2 ≤ a := hA2.trans ((le_max_left _ _).trans ha)
  have hB0 : 0 ≤ B := by linarith
  set M := 6 + 1152 * B * (a : ℝ) ^ 4 with hM
  have hM1 : 1 ≤ M := by have : 0 ≤ 1152 * B * (a : ℝ) ^ 4 := by positivity
                         linarith
  have hε1 : exp (-(m * a)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have key := carry (F := fun s => cost (boxZ N s) a) (β₁ := β₁) (B := B) (δ := d) (M := M) (ε := exp (-(m * a))) hd0 (by linarith) (exp_pos _).le (hε1.trans hM1) (fun c c1 c2 => ?_) (fun s s1 s2 => ?_) k β (by linarith) hβB hk
  · have p1 : M ^ (1 - (1 / 2 : ℝ) ^ k) ≤ M := by
      calc M ^ (1 - (1 / 2 : ℝ) ^ k) ≤ M ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hM1 (by have : (0 : ℝ) < (1 / 2) ^ k := by positivity
                                                                                          linarith)
        _ = M := rpow_one M
    have p2 : exp (-(m * a)) ^ ((1 / 2 : ℝ) ^ k) = exp (-(m * (1 / 2) ^ k * a)) := by rw [← exp_mul]; congr 1; ring
    rw [p2] at key
    exact (le_abs_self _).trans (key.trans (mul_le_mul_of_nonneg_right p1 (exp_pos _).le))
  · have hc0 : 0 ≤ c := by linarith
    have hball : ∀ z ∈ ball (c : ℂ) (2 * d), b ≤ z.re ∧ z.re ≤ B + δ ∧ |z.im| < δ := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz
      have r1 := (Complex.abs_re_le_norm (z - c)).trans_lt hz
      have r2 := (Complex.abs_im_le_norm (z - c)).trans_lt hz
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at r1
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at r2
      exact ⟨by linarith [r1.1], by linarith [r1.2], by linarith⟩
    obtain ⟨f, f1, f2, f3⟩ := cost_ext (Φ := siteZc N (boxSh a (2 * a) (2 * a) (2 * a))) (Ψ := siteZc N (boxSh (2 * a) (2 * a) (2 * a) (2 * a))) (φ := siteZ N (boxSh a (2 * a) (2 * a) (2 * a))) (ψ := siteZ N (boxSh (2 * a) (2 * a) (2 * a) (2 * a)))
      (c := c) hd0 (differentiable_siteZc _) (differentiable_siteZc _) (fun z hz => ha₀ a ((le_max_right _ _).trans ha) z (hball z hz).1 (hball z hz).2.1 (hball z hz).2.2)
      (fun z hz => ⟨norm_siteZc_le _ (h0.trans (hball z hz).1), norm_siteZc_le _ (h0.trans (hball z hz).1)⟩) (siteZc_ofReal _) (siteZc_ofReal _) (siteZ_pos _ _) (siteZ_pos _ _) (neg_log_siteZ _ hc0) (neg_log_siteZ _ hc0)
    refine ⟨f, f1, fun z hz => (f2 z hz).trans ?_, f3⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have : c * (a : ℝ) ^ 4 ≤ B * (a : ℝ) ^ 4 := mul_le_mul_of_nonneg_right c2 (by positivity)
    rw [hM]
    linarith [show 6 + 6 * (c * (12 * ((a : ℝ) * (2 * a * (2 * a * (2 * a)))))) + 3 * (c * (12 * (2 * (a : ℝ) * (2 * a * (2 * a * (2 * a)))))) = 6 + 1152 * (c * (a : ℝ) ^ 4) by ring]
  · have s0 : s ∈ Icc b β₁ := ⟨by linarith, s2⟩
    show |cost (boxZ N s) a| ≤ _
    rw [abs_of_nonneg (cost_nonneg (h0.trans s0.1) ha2)]
    exact hA s s0 a ((le_max_left _ _).trans ha)

/-- **No zeros up to `B` give a small box at every coupling up to `B`.** -/
theorem smallBox_of_noZeros {N : ℕ} {b β₁ B δ : ℝ} (h0 : 0 ≤ b) (h1 : b < β₁) (hδ : 0 < δ) (hs : ∀ β ∈ Icc b β₁, SmallBox N β) (hz : NoZeros N b (B + δ) δ) : ∀ β ∈ Icc b B, SmallBox N β := fun β hβ => by
  rcases le_total β β₁ with h | h
  · exact hs β ⟨hβ.1, h⟩
  obtain ⟨m, d, hm, hd, A, hA2, hA⟩ := cost_of_noZeros h0 h1 hδ hs hz
  set k := ⌈(β - β₁) / (d / 16)⌉₊
  have hk : β ≤ β₁ + k * (d / 16) := by
    have : (β - β₁) / (d / 16) ≤ (k : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  obtain ⟨a, h2, h3⟩ := ((poly_exp (1152 * B) (show 0 < m * (1 / 2) ^ k by positivity)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 900 by norm_num)) |>.and (eventually_ge_atTop A)).exists
  exact small_of_cost (box_boxZ N (h0.trans hβ.1)) (hA2.trans h3) ((hA a h3 k β h hβ.2 hk).trans h2.le)

/-- **The gap of the lattice theory at every coupling, in every volume, from no zeros near the real couplings**, for every `SU(N)`. -/
theorem gap_of_noZeros {N : ℕ} (hz : ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ NoZeros N (1 / 28) B δ) {β : ℝ} (hβ : 0 ≤ β) : UniformGap N β := by
  rcases le_total β (1 / 14) with h | h
  · exact RH.SpectralWeight.uniformGap_fourteenth N hβ h
  obtain ⟨δ, hδ, a₀, h2⟩ := hz (β + 1)
  have h3 : NoZeros N (1 / 28) (β + min δ 1) (min δ 1) := ⟨a₀, fun a ha z z1 z2 z3 => h2 a ha z z1 (z2.trans (by linarith [min_le_right δ 1])) (z3.trans_le (min_le_left _ _))⟩
  exact uniformGap_of_smallBox hβ (smallBox_of_noZeros (by norm_num) (by norm_num) (lt_min hδ one_pos) (fun s hs => RH.SpectralWeight.smallBox_fourteenth N (by linarith [hs.1]) hs.2) h3 β ⟨by linarith, le_rfl⟩)

/-- **For `SU(2)`**, where the start reaches `2/5`: no zeros are asked only from `1/5` on. -/
theorem gap_su2 (hz : ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ NoZeros 2 (1 / 5) B δ) {β : ℝ} (hβ : 0 ≤ β) : UniformGap 2 β := by
  rcases le_total β (2 / 5) with h | h
  · exact RH.PatchGap.uniformGap_two_fifths hβ h
  obtain ⟨δ, hδ, a₀, h2⟩ := hz (β + 1)
  have h3 : NoZeros 2 (1 / 5) (β + min δ 1) (min δ 1) := ⟨a₀, fun a ha z z1 z2 z3 => h2 a ha z z1 (z2.trans (by linarith [min_le_right δ 1])) (z3.trans_le (min_le_left _ _))⟩
  exact uniformGap_of_smallBox hβ (smallBox_of_noZeros (by norm_num) (by norm_num) (lt_min hδ one_pos) (fun s hs => RH.TwistedTorus.start_two_fifths s (by linarith [hs.1]) hs.2) h3 β ⟨by linarith, le_rfl⟩)

/-- **Where no box is small the zeros reach the axis**: for every `δ > 0` arbitrarily large boxes have a zero within `δ` of the real segment that ends there. -/
theorem zeros_reach_axis {N : ℕ} {βs : ℝ} (h1 : 1 / 28 ≤ βs) (hn : ¬ SmallBox N βs) {δ : ℝ} (hδ : 0 < δ) (a₀ : ℕ) :
    ∃ a, a₀ ≤ a ∧ ∃ z : ℂ, 1 / 28 ≤ z.re ∧ z.re ≤ βs + δ ∧ |z.im| < δ ∧ (boxZc N z a (2 * a) (2 * a) (2 * a) = 0 ∨ boxZc N z (2 * a) (2 * a) (2 * a) (2 * a) = 0) := by
  by_contra hcon
  push Not at hcon
  exact hn (smallBox_of_noZeros (by norm_num) (by norm_num) hδ (fun s hs => RH.SpectralWeight.smallBox_fourteenth N (by linarith [hs.1]) hs.2) ⟨a₀, fun a ha z z1 z2 z3 => hcon a ha z z1 z2 z3⟩ βs ⟨h1, le_rfl⟩)

end RH.ZeroFree

end

#print axioms RH.ZeroFree.differentiable_siteZc
#print axioms RH.ZeroFree.cost_exp
#print axioms RH.ZeroFree.cost_of_noZeros
#print axioms RH.ZeroFree.smallBox_of_noZeros
#print axioms RH.ZeroFree.gap_of_noZeros
#print axioms RH.ZeroFree.gap_su2
#print axioms RH.ZeroFree.zeros_reach_axis
