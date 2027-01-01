import Vendor.Whole.Jan01.CrystalStep.Numbers

/-!
# The gap of the quantum step of the smallest `SU(3)` crystal, in each phase of the centre, at every weak coupling

The state of one layer is a function of its four links. `stepT b` is one step forward and one step back, `turnU` the turn of the first link by the centre of `SU(3)`: `turnU³ = 1`.

* **`phase_gap`**: for every `θ` above `7 − 4√3 = (2 − √3)²` there is `b₀` such that for all `b ≥ b₀`:
  * on the states that the turn keeps, one level on top, and every other at most `θ` times it;
  * on the states of the other two phases (`f + U f + U² f = 0`; on real functions the two are one space) one level on top, twice, once for each phase, and every other at most `θ` times it.
* **`levels_meet`**: the top levels of the phases come together, to any precision, as `b` grows. So on all states at once there is no gap that holds at every weak coupling.

What it is not: one point in each layer. It says nothing about a large volume.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory StatementsV3 Real Filter Topology RH.TransferOperator RH.OneBox

/-! ## A symmetry of order three on the states -/

section turn3

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : C(X × X, ℝ)} (τ : Turn3 μ K)

namespace Turn3

/-- The turn on states. -/
def U (k : ZMod 3) : L2 μ →L[ℝ] L2 μ := (Lp.compMeasurePreservingₗᵢ ℝ (τ.t k) (τ.mp k)).toContinuousLinearMap

theorem U_ae (k : ZMod 3) (f : L2 μ) : (τ.U k f : X → ℝ) =ᵐ[μ] fun x => f (τ.t k x) := Lp.coeFn_compMeasurePreserving f (τ.mp k)

theorem comp_ae (k : ZMod 3) {g g' : X → ℝ} (h : g =ᵐ[μ] g') : (fun x => g (τ.t k x)) =ᵐ[μ] fun x => g' (τ.t k x) := (τ.mp k).quasiMeasurePreserving.ae_eq_comp h

def eqv (k : ZMod 3) : X ≃ᵐ X where
  toFun := τ.t k
  invFun := τ.t (-k)
  left_inv x := by rw [τ.add, neg_add_cancel, τ.zero]
  right_inv x := by rw [τ.add, add_neg_cancel, τ.zero]
  measurable_toFun := (τ.cont k).measurable
  measurable_invFun := (τ.cont (-k)).measurable

theorem integral_t (k : ZMod 3) (g : X → ℝ) : ∫ x, g (τ.t k x) ∂μ = ∫ x, g x ∂μ :=
  (show MeasurePreserving (τ.eqv k) μ μ from τ.mp k).integral_comp' g

theorem integral_turn (k : ZMod 3) (x : X) (f : L2 μ) : ∫ y, K (x, τ.t k y) * f y ∂μ = ∫ y, K (x, y) * τ.U (-k) f y ∂μ := by
  have h := τ.integral_t k fun y => K (x, y) * f (τ.t (-k) y)
  simp only [τ.add, neg_add_cancel, τ.zero] at h
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards [τ.U_ae (-k) f] with y hy
  rw [hy]

theorem U_add (k l : ZMod 3) (f : L2 μ) : τ.U k (τ.U l f) = τ.U (k + l) f := by
  apply Lp.ext
  filter_upwards [τ.U_ae k (τ.U l f), τ.comp_ae k (τ.U_ae l f), τ.U_ae (k + l) f] with x h1 h2 h3
  rw [h1, h2, h3, τ.add, add_comm l k]

theorem U_zero (f : L2 μ) : τ.U 0 f = f := by
  apply Lp.ext
  filter_upwards [τ.U_ae 0 f] with x h1
  rw [h1, τ.zero]

theorem U_inner (k : ZMod 3) (f g : L2 μ) : inner ℝ (τ.U k f) (τ.U k g) = inner ℝ f g := (Lp.compMeasurePreservingₗᵢ ℝ (τ.t k) (τ.mp k)).inner_map_map f g

theorem U_adj (k : ZMod 3) (f g : L2 μ) : inner ℝ (τ.U k f) g = inner ℝ f (τ.U (-k) g) := by
  rw [← τ.U_inner k f, τ.U_add, add_neg_cancel, τ.U_zero]

theorem U_kerOp (k : ZMod 3) (f : L2 μ) : τ.U k (kerOp μ K f) = kerOp μ K (τ.U k f) := by
  apply Lp.ext
  filter_upwards [τ.U_ae k (kerOp μ K f), τ.comp_ae k (kerOp_ae μ K f), kerOp_ae μ K (τ.U k f)] with x h1 h2 h3
  rw [h1, h2, h3]
  have h := τ.integral_turn (-k) x f
  rw [neg_neg] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← τ.inv (-k) (τ.t k x) y, τ.add, neg_add_cancel, τ.zero]

/-- The part of a state that the turn keeps. -/
def P : L2 μ →L[ℝ] L2 μ := (1 / 3 : ℝ) • ∑ k, τ.U k

theorem P_apply (f : L2 μ) : τ.P f = (1 / 3 : ℝ) • ∑ k, τ.U k f := by unfold P; simp

theorem U_P (l : ZMod 3) (f : L2 μ) : τ.U l (τ.P f) = τ.P f := by
  rw [P_apply, map_smul, map_sum]
  simp only [τ.U_add]
  exact congrArg (fun x : L2 μ => (1 / 3 : ℝ) • x) (Equiv.sum_comp (Equiv.addLeft l) fun k => τ.U k f)

theorem P_fix {f : L2 μ} (h : ∀ k, τ.U k f = f) : τ.P f = f := by
  rw [P_apply]; simp only [h]; rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num

theorem P_P (f : L2 μ) : τ.P (τ.P f) = τ.P f := τ.P_fix fun k => τ.U_P k f

theorem P_U (l : ZMod 3) (f : L2 μ) : τ.P (τ.U l f) = τ.P f := by
  rw [P_apply, P_apply]
  simp only [τ.U_add]
  exact congrArg (fun x : L2 μ => (1 / 3 : ℝ) • x) (Equiv.sum_comp (Equiv.addRight l) fun k => τ.U k f)

theorem P_symm (f g : L2 μ) : inner ℝ (τ.P f) g = inner ℝ f (τ.P g) := by
  rw [P_apply, P_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  simp only [τ.U_adj, conj_trivial]
  exact congrArg (fun x : ℝ => 1 / 3 * x) (Equiv.sum_comp (Equiv.neg (ZMod 3)) fun k => inner ℝ f (τ.U k g))

theorem P_kerOp (f : L2 μ) : τ.P (kerOp μ K f) = kerOp μ K (τ.P f) := by
  rw [P_apply, P_apply, map_smul, map_sum]; simp only [τ.U_kerOp]

/-- **The operator on the states that the turn keeps.** -/
theorem kerOp_ev (f : L2 μ) : kerOp μ τ.ev f = kerOp μ K (τ.P f) := by
  have h1 : kerOp μ K (τ.P f) = (1 / 3 : ℝ) • ∑ k, kerOp μ K (τ.U (-k) f) := by
    rw [P_apply, map_smul, map_sum]
    exact congrArg (fun x : L2 μ => (1 / 3 : ℝ) • x) (Equiv.sum_comp (Equiv.neg (ZMod 3)) fun k => kerOp μ K (τ.U k f)).symm
  rw [h1]
  apply Lp.ext
  have h2 : ∀ᵐ x ∂μ, ∀ k : ZMod 3, kerOp μ K (τ.U (-k) f) x = ∫ y, K (x, y) * τ.U (-k) f y ∂μ := ae_all_iff.2 fun k => kerOp_ae μ K (τ.U (-k) f)
  filter_upwards [kerOp_ae μ τ.ev f, h2, Lp.coeFn_smul (1 / 3 : ℝ) (∑ k, kerOp μ K (τ.U (-k) f)), Lp.coeFn_finsetSum (Finset.univ : Finset (ZMod 3)) fun k => kerOp μ K (τ.U (-k) f)] with x a1 a2 a3 a4
  rw [a1, a3, Pi.smul_apply, a4, Finset.sum_apply]
  simp only [a2, ← τ.integral_turn]
  have hi : ∀ k ∈ (Finset.univ : Finset (ZMod 3)), Integrable (fun y => K (x, τ.t k y) * f y) μ := fun k _ =>
    (integrable_L2 μ f).bdd_mul (c := ‖K‖) ((K.continuous.comp (Continuous.prodMk_right x)).comp (τ.cont k)).aestronglyMeasurable (Eventually.of_forall fun y => K.norm_coe_le_norm _)
  rw [← integral_finsetSum _ hi, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show τ.ev (x, y) * f y = 1 / 3 * ∑ k, K (x, τ.t k y) * f y
  rw [τ.ev_apply, ← Finset.sum_mul]; ring

theorem ev_symm (hK : ∀ x y, K (x, y) = K (y, x)) (x y : X) : τ.ev (x, y) = τ.ev (y, x) := by
  rw [τ.ev_apply, τ.ev_apply, ← Equiv.sum_comp (Equiv.neg (ZMod 3)) fun k => K (x, τ.t k y)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  show K (x, τ.t (-k) y) = K (y, τ.t k x)
  rw [← τ.inv k x, τ.add, add_neg_cancel, τ.zero, hK]

/-- The trace with a turn in it. -/
def tr (n : ℕ) (k : ZMod 3) : ℝ := ∫ x, iter μ K n (x, τ.t k x) ∂μ

theorem cyc_ev (n : ℕ) : cyclic μ τ.ev (n + 1) = (∑ k, τ.tr n k) / 3 := by
  rw [cyclic_eq_iter]
  simp only [τ.iter_ev]
  have hi : ∀ k ∈ (Finset.univ : Finset (ZMod 3)), Integrable (fun x => iter μ K n (x, τ.t k x)) μ := fun k _ => ci ((iter μ K n).continuous.comp (continuous_id.prodMk (τ.cont k)))
  rw [integral_div, integral_finsetSum _ hi]; rfl

theorem cyc_all (n : ℕ) : cyclic μ K (n + 1) = τ.tr n 0 := by
  rw [cyclic_eq_iter]; unfold tr; simp only [τ.zero]

end Turn3

end turn3

/-! ## Levels from traces -/

/-- A level above `q`, when the sums of two consecutive powers leave no other way. -/
theorem exists_top {ι : Type} {l : ι → ℝ} (h0 : ∀ i, 0 ≤ l i) {N : ℕ} {A B q : ℝ} (hA : HasSum (fun i => l i ^ N) A) (hB : HasSum (fun i => l i ^ (N + 1)) B) (h : q * A < B) : ∃ i, q < l i := by
  by_contra hcon
  push Not at hcon
  refine absurd (hasSum_le (fun i => ?_) hB (hA.mul_left q)) (not_le.2 h)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (hcon i) (pow_nonneg (h0 i) N)

/-- **The norm off some levels.** -/
theorem norm_off {ι : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : HilbertBasis ι ℝ H) {T : H →L[ℝ] H} (hsymm : (T : H →ₗ[ℝ] H).IsSymmetric) {lam : ι → ℝ}
    (he : ∀ i, T (e i) = lam i • e i) (hnn : ∀ i, 0 ≤ lam i) {S : Set ι} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hle : ∀ i ∉ S, lam i ≤ Λ) {f : H} (hf : ∀ i ∈ S, inner ℝ (e i) f = 0) : ‖T f‖ ≤ Λ * ‖f‖ := by
  have hei : ∀ i (g : H), inner ℝ (e i) (T g) = lam i * inner ℝ (e i) g := fun i g => by
    have h : inner ℝ (T (e i)) g = inner ℝ (e i) (T g) := hsymm (e i) g
    rw [← h, he, real_inner_smul_left]
  have hnorm : ∀ g : H, HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  refine le_of_sq_le_sq ?_ (mul_nonneg hΛ (norm_nonneg f))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (hnorm (T f)) ((hnorm f).mul_left _)
  rw [hei, mul_pow]
  by_cases hi : i ∈ S
  · rw [hf i hi]; simp
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i hi) 2) (sq_nonneg _)

/-! ## The step is symmetric and positive -/

/-- One step forward, averaged over the change of axes. -/
def hf (b : ℝ) : C(Lay × Lay, ℝ) := ⟨fun p => ∫ g, wK b (far.act g p.1, p.2) ∂sunHaar 3, continuous_int (f := fun (p : Lay × Lay) g => wK b (far.act g p.1, p.2))
  ((wK b).continuous.comp ((far.cont.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst)))⟩

/-- **One step forward and one step back is the half step times its transpose.** -/
theorem stepT_eq (b : ℝ) : stepT b = comp (hQ (Fin 4)) (hf b) (swapKer (hf b)) := by
  ext ⟨U, U'⟩
  have hw := (wK b).continuous
  have hac := far.cont
  have hs := (s0 b).continuous
  show ∫ g, s0 b (U, far.act g U') ∂sunHaar 3 = ∫ V, (∫ g, wK b (far.act g U, V) ∂sunHaar 3) * ∫ h, wK b (far.act h U', V) ∂sunHaar 3 ∂hQ (Fin 4)
  have h1 : ∀ V, (∫ g, wK b (far.act g U, V) ∂sunHaar 3) * ∫ h, wK b (far.act h U', V) ∂sunHaar 3 = ∫ g, ∫ h, wK b (far.act g U, V) * wK b (far.act h U', V) ∂sunHaar 3 ∂sunHaar 3 := fun V => by
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun g => (integral_const_mul _ _).symm)
  simp only [h1]
  have hc3 : Continuous fun q : (Lay × SUN 3) × SUN 3 => wK b (far.act q.1.2 U, q.1.1) * wK b (far.act q.2 U', q.1.1) :=
    (hw.comp ((hac.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const)).prodMk (continuous_fst.comp continuous_fst))).mul
      (hw.comp ((hac.comp (continuous_snd.prodMk continuous_const)).prodMk (continuous_fst.comp continuous_fst)))
  rw [integral_integral_swap (ci (continuous_int (f := fun (q : Lay × SUN 3) h => wK b (far.act q.2 U, q.1) * wK b (far.act h U', q.1)) hc3))]
  have h2 : ∀ g, ∫ V, ∫ h, wK b (far.act g U, V) * wK b (far.act h U', V) ∂sunHaar 3 ∂hQ (Fin 4) = ∫ h, s0 b (U, far.act h U') ∂sunHaar 3 := fun g => by
    have hc4 : Continuous fun q : Lay × SUN 3 => wK b (far.act g U, q.1) * wK b (far.act q.2 U', q.1) :=
      hc3.comp (f := fun q : Lay × SUN 3 => ((q.1, g), q.2)) (by fun_prop)
    rw [integral_integral_swap (ci hc4)]
    have h3 : ∀ h, ∫ V, wK b (far.act g U, V) * wK b (far.act h U', V) ∂hQ (Fin 4) = s0 b (U, far.act (g⁻¹ * h) U') := fun h => by
      show s0 b (far.act g U, far.act h U') = _
      rw [← s0_far b g⁻¹, far.mul, far.mul, inv_mul_cancel, far.one]
    simp only [h3]
    exact integral_mul_left_eq_self (fun h => s0 b (U, far.act h U')) g⁻¹
  simp only [h2]
  rw [integral_const, probReal_univ, one_smul]

theorem stepT_symm (b : ℝ) (U U' : Lay) : stepT b (U, U') = stepT b (U', U) := by
  rw [stepT_eq]
  show ∫ V, hf b (U, V) * hf b (U', V) ∂hQ (Fin 4) = ∫ V, hf b (U', V) * hf b (U, V) ∂hQ (Fin 4)
  exact integral_congr_ae (Eventually.of_forall fun V => mul_comm _ _)

theorem stepT_nonneg (b : ℝ) (f : L2 (hQ (Fin 4))) : 0 ≤ inner ℝ f (kerOp (hQ (Fin 4)) (stepT b) f) := by
  have h : kerOp (hQ (Fin 4)) (stepT b) f = kerOp (hQ (Fin 4)) (hf b) (kerOp (hQ (Fin 4)) (swapKer (hf b)) f) := by rw [stepT_eq, kerOp_comp]; rfl
  rw [h, ← inner_kerOp_swap']
  exact real_inner_self_nonneg
where inner_kerOp_swap' : inner ℝ (kerOp (hQ (Fin 4)) (swapKer (hf b)) f) (kerOp (hQ (Fin 4)) (swapKer (hf b)) f) = inner ℝ f (kerOp (hQ (Fin 4)) (hf b) (kerOp (hQ (Fin 4)) (swapKer (hf b)) f)) := by
        rw [inner_kerOp_swap, real_inner_comm]

/-! ## The gap in each phase -/

/-- **One step forward and one step back**, on the states of one layer. -/
def TT3 (b : ℝ) : L2 (hQ (Fin 4)) →L[ℝ] L2 (hQ (Fin 4)) := kerOp (hQ (Fin 4)) (stepT b)
/-- **The turn of the first link by the centre**, on states. -/
def turnU : L2 (hQ (Fin 4)) →L[ℝ] L2 (hQ (Fin 4)) := (turn 0).U 1

theorem turnU_eq (b : ℝ) : turnU = (turn b).U 1 := rfl

theorem U_all (b : ℝ) {f : L2 (hQ (Fin 4))} (h : turnU f = f) (k : ZMod 3) : (turn b).U k f = f := by
  have h1 : (turn b).U 1 f = f := h
  have h2 : (turn b).U 2 f = f := by rw [show (2 : ZMod 3) = 1 + 1 from rfl, ← (turn b).U_add, h1, h1]
  fin_cases k
  · exact (turn b).U_zero f
  · exact h1
  · exact h2

theorem P_eq (b : ℝ) (f : L2 (hQ (Fin 4))) : (turn b).P f = (1 / 3 : ℝ) • (f + turnU f + turnU (turnU f)) := by
  rw [(turn b).P_apply]
  congr 1
  have h : ∑ k : ZMod 3, (turn b).U k f = (turn b).U 0 f + (turn b).U 1 f + (turn b).U 2 f := Fin.sum_univ_three _
  rw [h, (turn b).U_zero, show (2 : ZMod 3) = 1 + 1 from rfl, ← (turn b).U_add]; rfl

theorem tr_eq (b : ℝ) (m : ℕ) (k : ZMod 3) : (turn b).tr m k = ∫ w : Cfg m, exp (-(b * SS k w)) ∂hQ (Kap m) := trace_eq b k m

/-- The scaled traces of the two parts. -/
theorem even_trace (m : ℕ) : Tendsto (fun b => sc b ^ (m + 1) * cyclic (hQ (Fin 4)) (turn b).ev (m + 1)) atTop (𝓝 (DD (m + 1))) := by
  have h0 := scaled_trace m
  have h1 := scaled_twist m (show (1 : ZMod 3) ≠ 0 by decide)
  have h2 := scaled_twist m (show (2 : ZMod 3) ≠ 0 by decide)
  have h := ((h0.add h1).add h2).div_const 3
  rw [add_zero, add_zero, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at h
  refine h.congr fun b => ?_
  rw [(turn b).cyc_ev, show ∑ k : ZMod 3, (turn b).tr m k = (turn b).tr m 0 + (turn b).tr m 1 + (turn b).tr m 2 from Fin.sum_univ_three _, tr_eq, tr_eq, tr_eq]; ring

theorem odd_trace (m : ℕ) : Tendsto (fun b => sc b ^ (m + 1) * (cyclic (hQ (Fin 4)) (stepT b) (m + 1) - cyclic (hQ (Fin 4)) (turn b).ev (m + 1))) atTop (𝓝 (2 * DD (m + 1))) := by
  have h := (scaled_trace m).sub (even_trace m)
  rw [show 3 * DD (m + 1) - DD (m + 1) = 2 * DD (m + 1) by ring] at h
  refine h.congr fun b => ?_
  rw [(turn b).cyc_all, tr_eq]; ring

theorem scale_sum {ι : Type} {l : ι → ℝ} {n : ℕ} {A : ℝ} (s : ℝ) (h : HasSum (fun i => l i ^ n) A) : HasSum (fun i => (s * l i) ^ n) (s ^ n * A) := by
  simp only [mul_pow]; exact h.mul_left _

/-- What is proved of one part of the states: levels on top, all at the scaled height between `1 − ε` and `1 + ε`, and the others at most `θ` times them. -/
structure EvenGap (b θ lam : ℝ) : Prop where
  pos : 0 < lam
  gap : ∃ Ω : L2 (hQ (Fin 4)), ‖Ω‖ = 1 ∧ turnU Ω = Ω ∧ TT3 b Ω = lam • Ω ∧ ∀ f, turnU f = f → inner ℝ Ω f = 0 → ‖TT3 b f‖ ≤ θ * lam * ‖f‖

structure OtherGap (b θ lam : ℝ) : Prop where
  pos : 0 < lam
  gap : ∃ Ω₁ Ω₂ : L2 (hQ (Fin 4)), ‖Ω₁‖ = 1 ∧ ‖Ω₂‖ = 1 ∧ inner ℝ Ω₁ Ω₂ = 0 ∧ (Ω₁ + turnU Ω₁ + turnU (turnU Ω₁) = 0) ∧ (Ω₂ + turnU Ω₂ + turnU (turnU Ω₂) = 0) ∧
    TT3 b Ω₁ = lam • Ω₁ ∧ TT3 b Ω₂ = lam • Ω₂ ∧ ∀ f, f + turnU f + turnU (turnU f) = 0 → inner ℝ Ω₁ f = 0 → inner ℝ Ω₂ f = 0 → ‖TT3 b f‖ ≤ θ * lam * ‖f‖

theorem even_part {b θ ε q : ℝ} (hb : 0 < b) (hθ : 0 < θ) (hq : 0 < q) (hqε : 1 - ε < q) (hε : 0 < ε) {n : ℕ}
    (h1 : q * (sc b ^ (n + 2) * cyclic (hQ (Fin 4)) (turn b).ev (n + 2)) < sc b ^ (n + 3) * cyclic (hQ (Fin 4)) (turn b).ev (n + 3))
    (h2 : sc b ^ (n + 2) * cyclic (hQ (Fin 4)) (turn b).ev (n + 2) - q ^ (n + 2) < (θ * q) ^ (n + 2)) (h3 : sc b ^ (n + 2) * cyclic (hQ (Fin 4)) (turn b).ev (n + 2) < (1 + ε) ^ (n + 2)) :
    ∃ lam, EvenGap b θ lam ∧ |sc b * lam - 1| < ε := by
  classical
  have hs := sc_pos hb
  obtain ⟨ι, -, e, l, he, hsum⟩ := hasSum_eigenvalues (hQ (Fin 4)) (K := (turn b).ev) ((turn b).ev_symm (stepT_symm b))
  have hsymP : ∀ f g, inner ℝ ((turn b).P f) g = inner ℝ f ((turn b).P g) := (turn b).P_symm
  have hl : ∀ i, 0 ≤ l i := fun i => by
    have h4 := stepT_nonneg b ((turn b).P (e i))
    have h5 : inner ℝ ((turn b).P (e i)) (kerOp (hQ (Fin 4)) (stepT b) ((turn b).P (e i))) = l i := by
      rw [hsymP, (turn b).P_kerOp, (turn b).P_P, ← (turn b).kerOp_ev, he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i]; norm_num
    rwa [h5] at h4
  have hl' : ∀ i, 0 ≤ sc b * l i := fun i => mul_nonneg hs.le (hl i)
  have sN := scale_sum (sc b) (hsum n)
  have sN1 := scale_sum (sc b) (hsum (n + 1))
  obtain ⟨i, hi⟩ := exists_top hl' sN sN1 h1
  have hli : 0 < l i := pos_of_mul_pos_right (hq.trans hi) hs.le
  have hother : ∀ j, j ≠ i → l j ≤ θ * l i := fun j hj => by
    have h4 : (sc b * l i) ^ (n + 2) + (sc b * l j) ^ (n + 2) ≤ sc b ^ (n + 2) * cyclic (hQ (Fin 4)) (turn b).ev (n + 2) := by
      have := sum_le_hasSum ({i, j} : Finset ι) (fun k _ => pow_nonneg (hl' k) (n + 2)) sN
      rwa [Finset.sum_pair hj.symm] at this
    have h5 : q ^ (n + 2) ≤ (sc b * l i) ^ (n + 2) := pow_le_pow_left₀ hq.le hi.le _
    have h6 : (sc b * l j) ^ (n + 2) < (θ * (sc b * l i)) ^ (n + 2) := by
      have h7 : (θ * q) ^ (n + 2) ≤ (θ * (sc b * l i)) ^ (n + 2) := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi.le hθ.le) _
      linarith
    have h8 := lt_of_pow_lt_pow_left₀ (n + 2) (mul_nonneg hθ.le (hl' i)) h6
    have h9 : sc b * l j < sc b * (θ * l i) := by linarith [h8, show θ * (sc b * l i) = sc b * (θ * l i) by ring]
    exact (lt_of_mul_lt_mul_left h9 hs.le).le
  have hinv : turnU (e i) = e i := by
    have h4 : (turn b).U 1 (kerOp (hQ (Fin 4)) (turn b).ev (e i)) = kerOp (hQ (Fin 4)) (turn b).ev (e i) := by rw [(turn b).kerOp_ev, ← (turn b).P_kerOp, (turn b).U_P]
    rw [he, map_smul] at h4
    exact smul_right_injective _ hli.ne' h4
  have hTe : ∀ f, turnU f = f → TT3 b f = kerOp (hQ (Fin 4)) (turn b).ev f := fun f hf => by rw [(turn b).kerOp_ev, (turn b).P_fix (U_all b hf)]; rfl
  refine ⟨l i, ⟨hli, e i, e.orthonormal.1 i, hinv, by rw [hTe _ hinv, he], fun f hf h0 => ?_⟩, ?_⟩
  · rw [hTe f hf]
    exact norm_off e (kerOp_symm (hQ (Fin 4)) ((turn b).ev_symm (stepT_symm b))) he hl (S := {i}) (by positivity) (fun j hj => hother j hj) fun j hj => by rw [Set.mem_singleton_iff.1 hj]; exact h0
  · have h4 : (sc b * l i) ^ (n + 2) ≤ sc b ^ (n + 2) * cyclic (hQ (Fin 4)) (turn b).ev (n + 2) := le_hasSum sN i fun k _ => pow_nonneg (hl' k) _
    have h5 := lt_of_pow_lt_pow_left₀ (n + 2) (by linarith) (h4.trans_lt h3)
    rw [abs_lt]; constructor <;> linarith

theorem other_part {b θ ε q : ℝ} (hb : 0 < b) (hθ : 0 < θ) (hq : 0 < q) (hqε : 1 - ε < q) (hε : 0 < ε) {n : ℕ}
    (h1 : q * (sc b ^ (n + 2) * (cyclic (hQ (Fin 4)) (stepT b) (n + 2) - cyclic (hQ (Fin 4)) (turn b).ev (n + 2))) < sc b ^ (n + 3) * (cyclic (hQ (Fin 4)) (stepT b) (n + 3) - cyclic (hQ (Fin 4)) (turn b).ev (n + 3)))
    (h2 : sc b ^ (n + 2) * (cyclic (hQ (Fin 4)) (stepT b) (n + 2) - cyclic (hQ (Fin 4)) (turn b).ev (n + 2)) - 2 * q ^ (n + 2) < (θ * q) ^ (n + 2))
    (h3 : sc b ^ (n + 2) * (cyclic (hQ (Fin 4)) (stepT b) (n + 2) - cyclic (hQ (Fin 4)) (turn b).ev (n + 2)) - q ^ (n + 2) < (1 + ε) ^ (n + 2)) :
    ∃ lam, OtherGap b θ lam ∧ |sc b * lam - 1| < ε := by
  classical
  have hs := sc_pos hb
  set μ := hQ (Fin 4) with hμ
  set T := kerOp μ (stepT b) with hT
  set E := kerOp μ (turn b).ev with hE
  have hEP : ∀ f, E f = T ((turn b).P f) := (turn b).kerOp_ev
  have hPT : ∀ f, (turn b).P (T f) = T ((turn b).P f) := (turn b).P_kerOp
  set R := T - E with hR
  have hRc : IsCompactOperator R := (kerOp_compact μ (stepT b)).sub (kerOp_compact μ (turn b).ev)
  have hTs := kerOp_symm μ (stepT_symm b)
  have hEs := kerOp_symm μ ((turn b).ev_symm (stepT_symm b))
  have hRs : (R : L2 μ →ₗ[ℝ] L2 μ).IsSymmetric := fun f g => by
    show inner ℝ (T f - E f) g = inner ℝ f (T g - E g)
    rw [inner_sub_left, inner_sub_right]
    exact congrArg₂ (· - ·) (hTs f g) (hEs f g)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, hι, e, l, he⟩ := exists_eigenbasis hRc hRs
  -- the powers
  have hTE : ∀ f, T (E f) = E (E f) := fun f => by rw [hEP (E f), hEP f, hPT, (turn b).P_P]
  have hET : ∀ f, E (T f) = E (E f) := fun f => by rw [hEP (T f), hPT, hEP (E f), hEP f, hPT, (turn b).P_P]
  have hpow : ∀ n, R ^ (n + 1) = T ^ (n + 1) - E ^ (n + 1) := fun n => by
    induction n with
    | zero => simp [hR]
    | succ n ih =>
      have c1 : T * E = E * E := ContinuousLinearMap.ext hTE
      have c2 : E * T = E * E := ContinuousLinearMap.ext hET
      have c3 : ∀ k, T ^ (k + 1) * E = E ^ (k + 1) * E := fun k => by
        induction k with
        | zero => simpa using c1
        | succ k ih2 =>
          have cm : E * E ^ (k + 1) = E ^ (k + 1) * E := (pow_succ' E (k + 1)).symm.trans (pow_succ E (k + 1))
          calc T ^ (k + 1 + 1) * E = T * (T ^ (k + 1) * E) := by rw [pow_succ' T, mul_assoc]
            _ = T * (E * E ^ (k + 1)) := by rw [ih2, cm]
            _ = E * (E * E ^ (k + 1)) := by rw [← mul_assoc, c1, mul_assoc]
            _ = E * (E ^ (k + 1) * E) := by rw [cm]
            _ = E ^ (k + 1 + 1) * E := by rw [← mul_assoc, ← pow_succ']
      have c4 : E ^ (n + 1) * T = E ^ (n + 1) * E := by rw [pow_succ, mul_assoc, c2, ← mul_assoc]
      rw [pow_succ, ih, hR, mul_sub, sub_mul, sub_mul, c3, c4, ← pow_succ, ← pow_succ]; abel
  have hepow : ∀ k i, (R ^ k) (e i) = l i ^ k • e i := fun k i => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, he i, smul_smul, pow_succ]
  have hsum : ∀ k, HasSum (fun i => l i ^ (k + 2)) (cyclic μ (stepT b) (k + 2) - cyclic μ (turn b).ev (k + 2)) := fun k => by
    have h4 := (hasSum_trace μ e (stepT b) k).sub (hasSum_trace μ e (turn b).ev k)
    refine h4.congr_fun fun i => ?_
    have h5 : (kerOp μ (stepT b) ^ (k + 2)) (e i) - (kerOp μ (turn b).ev ^ (k + 2)) (e i) = l i ^ (k + 2) • e i := by
      rw [← hepow (k + 2) i, hpow (k + 1)]; rfl
    rw [← inner_sub_right, h5, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i]; norm_num
  have hPR : ∀ f, (turn b).P (R f) = 0 := fun f => by
    show (turn b).P (T f - E f) = 0
    rw [map_sub, hPT, hEP, hPT, (turn b).P_P, sub_self]
  have hRfix : ∀ f, (turn b).P f = 0 → T f = R f := fun f hf => by show T f = T f - E f; rw [hEP, hf, map_zero, sub_zero]
  have hl : ∀ i, 0 ≤ l i := fun i => by
    have h4 := stepT_nonneg b (e i - (turn b).P (e i))
    have h5 : inner ℝ (e i - (turn b).P (e i)) (T (e i - (turn b).P (e i))) = l i := by
      have h6 : T (e i - (turn b).P (e i)) = R (e i) := by rw [map_sub, ← hEP]; rfl
      rw [h6, inner_sub_left, (turn b).P_symm, hPR, inner_zero_right, sub_zero, he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i]; norm_num
    rwa [h5] at h4
  have hl' : ∀ i, 0 ≤ sc b * l i := fun i => mul_nonneg hs.le (hl i)
  have sN := scale_sum (sc b) (hsum n)
  have sN1 := scale_sum (sc b) (hsum (n + 1))
  obtain ⟨i, hi⟩ := exists_top hl' sN sN1 h1
  have hli : 0 < l i := pos_of_mul_pos_right (hq.trans hi) hs.le
  have hker : ∀ i, 0 < l i → (turn b).P (e i) = 0 := fun i hi => by
    have h4 := hPR (e i)
    rw [he, map_smul] at h4
    exact (smul_eq_zero.1 h4).resolve_left hi.ne'
  have hUR : ∀ k f, (turn b).U k (R f) = R ((turn b).U k f) := fun k f => by
    show (turn b).U k (T f - E f) = T ((turn b).U k f) - E ((turn b).U k f)
    rw [map_sub, (turn b).U_kerOp, hEP, hEP, (turn b).U_kerOp, (turn b).P_U, (turn b).U_P]
  -- the same level a second time
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ l j = l i := by
    set v := (turn b).U 1 (e i) - (turn b).U 2 (e i) with hv
    have hRv : R v = l i • v := by rw [hv, map_sub, ← hUR, ← hUR, he, map_smul, map_smul, smul_sub]
    have hvi : inner ℝ (e i) v = 0 := by
      rw [hv, inner_sub_right, real_inner_comm, (turn b).U_adj, show -(1 : ZMod 3) = 2 from rfl, sub_self]
    have hv0 : v ≠ 0 := fun h0 => by
      have h4 : (turn b).U 1 (e i) = (turn b).U 2 (e i) := sub_eq_zero.1 h0
      have h5 : (turn b).U 1 (e i) = e i := by
        have h6 := congrArg ((turn b).U 2) h4
        rw [(turn b).U_add, (turn b).U_add, show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) + 2 = 1 from rfl, (turn b).U_zero] at h6
        exact h6.symm
      have h7 := (turn b).P_fix (U_all b h5)
      rw [hker i hli] at h7
      have h8 := e.orthonormal.1 i
      rw [← h7, norm_zero] at h8
      exact zero_ne_one h8
    by_contra hcon
    push Not at hcon
    refine hv0 ?_
    have hz : ∀ j, inner ℝ (e j) v = 0 := fun j => by
      by_cases hji : j = i
      · rw [hji]; exact hvi
      · have h4 : inner ℝ (R (e j)) v = inner ℝ (e j) (R v) := hRs (e j) v
        rw [he, hRv, real_inner_smul_left, inner_smul_right] at h4
        have h5 : (l j - l i) * inner ℝ (e j) v = 0 := by linear_combination h4
        exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 (hcon j hji))
    have h6 := e.hasSum_inner_mul_inner v v
    have h7 : ∀ j, inner ℝ v (e j) * inner ℝ (e j) v = 0 := fun j => by rw [hz, mul_zero]
    simp only [h7] at h6
    have h8 := h6.unique hasSum_zero
    exact inner_self_eq_zero.1 h8
  have hpair : ∀ k, k ≠ i → k ≠ j → 2 * (sc b * l i) ^ (n + 2) + (sc b * l k) ^ (n + 2) ≤ sc b ^ (n + 2) * (cyclic μ (stepT b) (n + 2) - cyclic μ (turn b).ev (n + 2)) := fun k hk1 hk2 => by
    have h4 := sum_le_hasSum ({i, j, k} : Finset ι) (fun k _ => pow_nonneg (hl' k) (n + 2)) sN
    rw [Finset.sum_insert (by simp [hji.symm, hk1.symm]), Finset.sum_pair hk2.symm, hj] at h4
    linarith
  have hother : ∀ k ∉ ({i, j} : Set ι), l k ≤ θ * l i := fun k hk => by
    have hk1 : k ≠ i := fun h => hk (by rw [h]; exact Set.mem_insert _ _)
    have hk2 : k ≠ j := fun h => hk (by rw [h]; exact Set.mem_insert_of_mem _ rfl)
    have h4 := hpair k hk1 hk2
    have h5 : q ^ (n + 2) ≤ (sc b * l i) ^ (n + 2) := pow_le_pow_left₀ hq.le hi.le _
    have h6 : (sc b * l k) ^ (n + 2) < (θ * (sc b * l i)) ^ (n + 2) := by
      have h7 : (θ * q) ^ (n + 2) ≤ (θ * (sc b * l i)) ^ (n + 2) := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi.le hθ.le) _
      linarith
    have h8 := lt_of_pow_lt_pow_left₀ (n + 2) (mul_nonneg hθ.le (hl' i)) h6
    have h9 : sc b * l k < sc b * (θ * l i) := by linarith [h8, show θ * (sc b * l i) = sc b * (θ * l i) by ring]
    exact (lt_of_mul_lt_mul_left h9 hs.le).le
  have hPz : ∀ f, (turn b).P f = 0 ↔ f + turnU f + turnU (turnU f) = 0 := fun f => by rw [P_eq, smul_eq_zero_iff_right (by norm_num)]
  have hlj : 0 < l j := by rw [hj]; exact hli
  refine ⟨l i, ⟨hli, e i, e j, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hji.symm, (hPz _).1 (hker i hli), (hPz _).1 (hker j hlj), ?_, ?_, fun f hf h0 h0' => ?_⟩, ?_⟩
  · show T (e i) = _; rw [hRfix _ (hker i hli), he]
  · show T (e j) = _; rw [hRfix _ (hker j hlj), he, hj]
  · show ‖T f‖ ≤ _
    rw [hRfix f ((hPz f).2 hf)]
    refine norm_off e hRs he hl (S := {i, j}) (by positivity) hother fun k hk => ?_
    rcases hk with rfl | hk
    · exact h0
    · rw [Set.mem_singleton_iff.1 hk]; exact h0'
  · have h4 : (sc b * l i) ^ (n + 2) + q ^ (n + 2) ≤ sc b ^ (n + 2) * (cyclic μ (stepT b) (n + 2) - cyclic μ (turn b).ev (n + 2)) := by
      have h5 := sum_le_hasSum ({i, j} : Finset ι) (fun k _ => pow_nonneg (hl' k) (n + 2)) sN
      rw [Finset.sum_pair hji.symm, hj] at h5
      have h6 : q ^ (n + 2) ≤ (sc b * l i) ^ (n + 2) := pow_le_pow_left₀ hq.le hi.le _
      linarith
    have h5 := lt_of_pow_lt_pow_left₀ (n + 2) (by linarith) (show (sc b * l i) ^ (n + 2) < (1 + ε) ^ (n + 2) by linarith)
    rw [abs_lt]; constructor <;> linarith

/-- Both parts at once, with the heights of their top levels. -/
theorem both_parts {θ ε : ℝ} (hθ : tt < θ) (hε : 0 < ε) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b, b₀ ≤ b → ∃ lam lam' : ℝ, EvenGap b θ lam ∧ OtherGap b θ lam' ∧ |sc b * lam - 1| < ε ∧ |sc b * lam' - 1| < ε := by
  obtain ⟨N, q, hN, hq, hqε, c1, c2, c3⟩ := choose_N hθ hε
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hθ0 : 0 < θ := tt_pos.trans hθ
  have hD := DD_ge (n := n + 2) (by omega)
  have hqN : q ^ (n + 2) ≤ 1 := by
    have : q < 1 := by nlinarith [DD_ge (n := n + 3) (by omega), DD_le_prev n]
    exact pow_le_one₀ hq.le this.le
  have e2 := even_trace (n + 1)
  have e3 := even_trace (n + 2)
  have o2 := odd_trace (n + 1)
  have o3 := odd_trace (n + 2)
  have hθq : 0 < (θ * q) ^ (n + 2) := by positivity
  have a1 := (e2.const_mul q).eventually_lt e3 c1
  have a2 := (e2.sub_const (q ^ (n + 2))).eventually (gt_mem_nhds (show DD (n + 2) - q ^ (n + 2) < (θ * q) ^ (n + 2) by nlinarith))
  have a3 := e2.eventually (gt_mem_nhds (show DD (n + 2) < (1 + ε) ^ (n + 2) by linarith))
  have a4 := (o2.const_mul q).eventually_lt o3 (by show q * (2 * DD (n + 2)) < 2 * DD (n + 3); linarith)
  have a5 := (o2.sub_const (2 * q ^ (n + 2))).eventually (gt_mem_nhds (show 2 * DD (n + 2) - 2 * q ^ (n + 2) < (θ * q) ^ (n + 2) by linarith))
  have a6 := (o2.sub_const (q ^ (n + 2))).eventually (gt_mem_nhds (show 2 * DD (n + 2) - q ^ (n + 2) < (1 + ε) ^ (n + 2) from c3))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (a1.and (a2.and (a3.and (a4.and (a5.and a6)))))
  refine ⟨max b₀ 1, by positivity, fun b hb => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb₀ b ((le_max_left _ _).trans hb)
  have hb0 : 0 < b := one_pos.trans_le ((le_max_right _ _).trans hb)
  obtain ⟨lam, g1, g2⟩ := even_part hb0 hθ0 hq hqε hε h1 h2 h3
  obtain ⟨lam', g3, g4⟩ := other_part hb0 hθ0 hq hqε hε h4 h5 h6
  exact ⟨lam, lam', g1, g3, g2, g4⟩
where DD_le_prev (n : ℕ) : DD (n + 3) ≤ DD (n + 2) := by
        refine Finset.prod_le_prod (fun c _ => by positivity) fun c _ => ?_
        have h0 := rr_pos c
        have h1 := (rr_le c).trans_lt tt_lt
        have h2 : rr c ^ (n + 3) ≤ rr c ^ (n + 2) := pow_le_pow_of_le_one h0.le h1.le (by omega)
        have h3 : rr c ^ (n + 2) < 1 := pow_lt_one₀ h0.le h1 (by omega)
        exact inv_anti₀ (pow_pos (by linarith) 4) (pow_le_pow_left₀ (by linarith) (by linarith) 4)

/-- **The gap of the smallest `SU(3)` crystal with flux, in each phase of the centre, at every weak coupling.** For every `θ > (2 − √3)²` there is `b₀` so that for all `b ≥ b₀` one step forward and one step
back has, in each phase, one level on top, and every other level at most `θ` times it. -/
theorem phase_gap {θ : ℝ} (hθ : (2 - √3) ^ 2 < θ) : ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b, b₀ ≤ b → (∃ lam, EvenGap b θ lam) ∧ ∃ lam, OtherGap b θ lam := by
  obtain ⟨b₀, h0, h⟩ := both_parts (θ := θ) (by rw [tt, rr_slow]; exact hθ) one_pos
  exact ⟨b₀, h0, fun b hb => by obtain ⟨l, l', h1, h2, -, -⟩ := h b hb; exact ⟨⟨l, h1⟩, l', h2⟩⟩

/-- **The top levels of the phases come together** as the coupling goes to zero. -/
theorem levels_meet {θ ε : ℝ} (hθ : (2 - √3) ^ 2 < θ) (hε : 0 < ε) : ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b, b₀ ≤ b → ∃ lam lam' : ℝ, EvenGap b θ lam ∧ OtherGap b θ lam' ∧ |lam' / lam - 1| < ε := by
  set δ := min (1 / 2) (ε / 8) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨b₀, h0, h⟩ := both_parts (θ := θ) (by rw [tt, rr_slow]; exact hθ) hδ0
  refine ⟨b₀, h0, fun b hb => ?_⟩
  obtain ⟨l, l', h1, h2, h3, h4⟩ := h b hb
  refine ⟨l, l', h1, h2, ?_⟩
  have hs := sc_pos (h0.trans_le hb)
  have d1 : δ ≤ 1 / 2 := min_le_left _ _
  have d2 : δ ≤ ε / 8 := min_le_right _ _
  have e1 : l' / l - 1 = (sc b * l' - sc b * l) / (sc b * l) := by
    have := h1.pos.ne'
    field_simp
  rw [abs_lt] at h3 h4
  have h5 : 1 / 2 < sc b * l := by linarith [h3.1]
  rw [e1, abs_div, abs_of_pos (by linarith : 0 < sc b * l), div_lt_iff₀ (by linarith)]
  have h6 : |sc b * l' - sc b * l| < 2 * δ := by rw [abs_lt]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  nlinarith

end RH.CrystalStep
