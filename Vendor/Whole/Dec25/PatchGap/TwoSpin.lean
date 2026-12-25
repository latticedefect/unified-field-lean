import Vendor.Whole.Dec25.PatchGap.SpinMoments
import Vendor.Whole.Dec25.SpectralWeight.CoefInfluence
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The correlation of two spins in arbitrary fields

Two unit vectors `v u`, `v' w` with the weight `e^{⟪h, v u⟫ + ⟪k, v' w⟫ + b ⟪v u, v' w⟫}`, `‖h‖, ‖k‖ ≤ 2`, `0 ≤ b ≤ 2/5`.

* `centre`: there are `p, q` with `p` the mean of `v` in the field `h + b q` and `q` the mean of `v'` in the field `k + b p`.
* `core`: about these means the coupling is `b ⟪X, Y⟫`; its first order gives `b/4`, since each component of `X` and `Y` has variance at most `1/4`,
  and the rest is `b²` times a fourth moment.
* **`two_cor`**: any function of `u` and any function of `w` have correlation at most `kapp b`, about `b/4 + 0.18 b²`, for all fields.
* **`near_cor`**: the same for a weight between `1 - θ` and `1` times this one, with `(kapp b + θ/2)/(1 - θ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open MeasureTheory Filter Topology RH.SpectralWeight
open scoped InnerProductSpace

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ## Elementary -/

theorem exp_rem {y Y : ℝ} (hy : |y| ≤ Y) (hY : Y ≤ 1) : |Real.exp y - 1 - y| ≤ (1 / 2 + Y / 6 + 5 * Y ^ 2 / 96) * y ^ 2 := by
  have h := Real.exp_bound (hy.trans hY) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have h0 := abs_nonneg y
  have e2 : |y| ^ 2 = y ^ 2 := sq_abs y
  have e4 : |y| ^ 4 = y ^ 2 * y ^ 2 := by rw [show |y| ^ 4 = |y| ^ 2 * |y| ^ 2 by ring, e2]
  have h3 : |y ^ 3| ≤ Y * y ^ 2 := by
    rw [abs_pow, show |y| ^ 3 = |y| * |y| ^ 2 by ring, e2]; exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  have h4 : y ^ 2 * y ^ 2 ≤ Y ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right (by rw [← e2]; exact pow_le_pow_left₀ h0 hy 2) (sq_nonneg _)
  rw [e4] at h
  have e : Real.exp y - 1 - y = (Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) + (y ^ 2 / 2 + y ^ 3 / 6) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h5 : |y ^ 2 / 2 + y ^ 3 / 6| ≤ y ^ 2 / 2 + Y * y ^ 2 / 6 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / 2), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  nlinarith

theorem csq {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f g ρ : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hρ : Continuous ρ) (h0 : ∀ x, 0 ≤ ρ x) :
    (∫ x, f x * g x * ρ x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 * ρ x ∂μ) * ∫ x, g x ^ 2 * ρ x ∂μ := by
  have h := cs μ (f := fun x => f x * Real.sqrt (ρ x)) (g := fun x => g x * Real.sqrt (ρ x)) (by fun_prop) (by fun_prop)
  have e : ∀ x, Real.sqrt (ρ x) * Real.sqrt (ρ x) = ρ x := fun x => Real.mul_self_sqrt (h0 x)
  have e1 : ∀ a b x, a * Real.sqrt (ρ x) * (b * Real.sqrt (ρ x)) = a * b * ρ x := fun a b x => by rw [mul_mul_mul_comm, e]
  simp only [e1] at h
  simpa only [sq] using h

/-- The bound of the correlation at the coupling `b`. -/
def kapp (b : ℝ) : ℝ := b / 4 + b ^ 2 * (1 / 2 + 9 / 4 * b / 6 + 5 * (9 / 4 * b) ^ 2 / 96) * (35356 / 100000)

theorem kapp_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ kapp b := by unfold kapp; positivity

theorem kapp_mono {b c : ℝ} (hb : 0 ≤ b) (h : b ≤ c) : kapp b ≤ kapp c := by unfold kapp; gcongr

/-! ## The common centre -/

/-- **The common centre**: each mean in the field that the other makes. -/
theorem centre {h k : E} (hh : ‖h‖ ≤ 2) (hk : ‖k‖ ≤ 2) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2 / 5) :
    ∃ p q : E, p = mn (h + b • q) ∧ q = mn (k + b • p) ∧ ‖h + b • q‖ ≤ 11 / 5 ∧ ‖k + b • p‖ ≤ 11 / 5 := by
  have hf : ∀ {h x : E}, ‖h‖ ≤ 2 → ‖x‖ ≤ 1 / 2 → ‖h + b • x‖ ≤ 11 / 5 := fun {h x} hh hx => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    nlinarith [norm_nonneg x]
  set f : E → E := fun q => mn (k + b • mn (h + b • q)) with hfdef
  set s := Metric.closedBall (0 : E) (1 / 2) with hs
  have hmem : ∀ {x : E}, x ∈ s ↔ ‖x‖ ≤ 1 / 2 := fun {x} => mem_closedBall_zero_iff
  have h1 : ∀ {q : E}, q ∈ s → ‖mn (h + b • q)‖ ≤ 1 / 2 := fun hq => norm_mn_le (hf hh (hmem.1 hq))
  have hmaps : Set.MapsTo f s s := fun q hq => hmem.2 (norm_mn_le (hf hk (h1 hq)))
  have hlip : ∀ {h x y : E}, ‖h‖ ≤ 2 → ‖x‖ ≤ 1 / 2 → ‖y‖ ≤ 1 / 2 → ‖mn (h + b • x) - mn (h + b • y)‖ ≤ 1 / 2 * ‖x - y‖ := fun {h x y} hh hx hy => by
    refine (mn_lip (hf hh hx) (hf hh hy)).trans ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    nlinarith [norm_nonneg (x - y)]
  have hcon : ContractingWith (1 / 2 : NNReal) (hmaps.restrict f s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    show ‖f x - f y‖ ≤ _
    refine (hlip hk (h1 x.2) (h1 y.2)).trans ?_
    have := hlip hh (hmem.1 x.2) (hmem.1 y.2)
    have h3 := norm_nonneg ((x : E) - y)
    push_cast
    linarith
  obtain ⟨q, hq, hfix, -⟩ := hcon.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hmaps (x := 0) (hmem.2 (by simp)) (edist_ne_top _ _)
  exact ⟨mn (h + b • q), q, rfl, hfix.symm, hf hh (hmem.1 hq), hf hk (h1 hq)⟩

/-! ## The core estimate -/

variable {μ} {v v' : G → E} (H : IsSpin μ v) (H' : IsSpin μ v')

include H H'

omit [CompleteSpace E] H H' in
theorem ig {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Continuous f) : Integrable f μ := integrable_cont μ hf

omit [CompleteSpace E] H H' in
theorem fub {f : G × G → ℝ} (hf : Continuous f) : ∫ p, f p ∂(μ.prod μ) = ∫ u, ∫ w, f (u, w) ∂μ ∂μ :=
  integral_prod f (ig (μ.prod μ) hf)

/-- **About the common centre**: a function `F` of mean zero and any `K`. -/
theorem core {h k : E} (hh : ‖h‖ ≤ 11 / 5) (hk : ‖k‖ ≤ 11 / 5) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2 / 5) (F K : C(G, ℝ))
    (hF : ∫ u, F u * Real.exp ⟪h, v u⟫_ℝ ∂μ = 0) :
    |∫ p, F p.1 * K p.2 * Real.exp (b * ⟪v p.1 - mn h, v' p.2 - mn k⟫_ℝ) * (Real.exp ⟪h, v p.1⟫_ℝ * Real.exp ⟪k, v' p.2⟫_ℝ) ∂(μ.prod μ)| ≤
      kapp b * Real.sqrt ((∫ u, F u ^ 2 * Real.exp ⟪h, v u⟫_ℝ ∂μ) * (∫ w, K w ^ 2 * Real.exp ⟪k, v' w⟫_ℝ ∂μ) *
        (J 1 (‖h‖ ^ 2 / 4) * J 1 (‖k‖ ^ 2 / 4))) := by
  have cv := H.cont
  have cv' := H'.cont
  set α : G → ℝ := fun u => Real.exp ⟪h, v u⟫_ℝ with hα
  set γ : G → ℝ := fun w => Real.exp ⟪k, v' w⟫_ℝ with hγ
  set X : G → E := fun u => v u - mn h with hX
  set Y : G → E := fun w => v' w - mn k with hY
  have cα : Continuous α := by fun_prop
  have cγ : Continuous γ := by fun_prop
  have cX : Continuous X := by fun_prop
  have cY : Continuous Y := by fun_prop
  have pα : ∀ u, 0 < α u := fun _ => Real.exp_pos _
  have pγ : ∀ u, 0 < γ u := fun _ => Real.exp_pos _
  set Z1 := J 1 (‖h‖ ^ 2 / 4) with hZ1
  set Z2 := J 1 (‖k‖ ^ 2 / 4) with hZ2
  have z1 : 0 < Z1 := J_pos 1 (sq4 h)
  have z2 : 0 < Z2 := J_pos 1 (sq4 k)
  set A := ∫ u, F u ^ 2 * α u ∂μ with hA
  set B := ∫ w, K w ^ 2 * γ w ∂μ with hB
  have hA0 : 0 ≤ A := integral_nonneg fun u => mul_nonneg (sq_nonneg _) (pα u).le
  have hB0 : 0 ≤ B := integral_nonneg fun u => mul_nonneg (sq_nonneg _) (pγ u).le
  set D := Real.sqrt (A * B * (Z1 * Z2)) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = A * B * (Z1 * Z2) := Real.sq_sqrt (by positivity)
  -- the splitting
  have esplit : ∀ p : G × G, F p.1 * K p.2 * Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) * (α p.1 * γ p.2) =
      F p.1 * α p.1 * (K p.2 * γ p.2) + b * (F p.1 * α p.1 * (K p.2 * γ p.2 * ⟪X p.1, Y p.2⟫_ℝ)) +
        F p.1 * K p.2 * (Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) - 1 - b * ⟪X p.1, Y p.2⟫_ℝ) * (α p.1 * γ p.2) := fun p => by ring
  have t1 : ∫ p, F p.1 * α p.1 * (K p.2 * γ p.2) ∂(μ.prod μ) = 0 := by
    rw [integral_prod_mul (fun u => F u * α u) (fun w => K w * γ w), hF, zero_mul]
  -- the first order
  have t2 : |∫ p, F p.1 * α p.1 * (K p.2 * γ p.2 * ⟪X p.1, Y p.2⟫_ℝ) ∂(μ.prod μ)| ≤ 1 / 4 * D := by
    set Q : E := ∫ w, (K w * γ w) • Y w ∂μ with hQ
    have iQ : Integrable (fun w => (K w * γ w) • Y w) μ :=
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
    have eQ : ∀ x : E, ∫ w, K w * γ w * ⟪x, Y w⟫_ℝ ∂μ = ⟪x, Q⟫_ℝ := fun x => by
      rw [hQ, ← integral_inner iQ]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [real_inner_smul_right]
    have hQn : ‖Q‖ ^ 2 ≤ B * Z2 / 4 := by
      have e1 : ‖Q‖ ^ 2 = ∫ w, K w * ⟪Q, Y w⟫_ℝ * γ w ∂μ := by
        rw [← real_inner_self_eq_norm_sq, ← eQ]
        exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
      have h1 := csq μ (f := fun w => K w) (g := fun w => ⟪Q, Y w⟫_ℝ) (ρ := γ) (by fun_prop) (by fun_prop) cγ fun w => (pγ w).le
      rw [← e1] at h1
      have h2 : ∫ w, ⟪Q, Y w⟫_ℝ ^ 2 * γ w ∂μ ≤ ‖Q‖ ^ 2 / 4 * Z2 := var_le H' Q hk
      have h3 : (‖Q‖ ^ 2) ^ 2 ≤ B * (‖Q‖ ^ 2 / 4 * Z2) := h1.trans (mul_le_mul_of_nonneg_left h2 hB0)
      rcases (sq_nonneg ‖Q‖).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · exact le_of_mul_le_mul_left (by linarith) h0
    have e2 : ∫ p, F p.1 * α p.1 * (K p.2 * γ p.2 * ⟪X p.1, Y p.2⟫_ℝ) ∂(μ.prod μ) = ∫ u, F u * ⟪Q, X u⟫_ℝ * α u ∂μ := by
      rw [fub (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only
      rw [integral_const_mul, eQ, real_inner_comm]; ring
    rw [e2]
    have h1 := csq μ (f := fun w => F w) (g := fun w => ⟪Q, X w⟫_ℝ) (ρ := α) (by fun_prop) (by fun_prop) cα fun w => (pα w).le
    have h2 : ∫ w, ⟪Q, X w⟫_ℝ ^ 2 * α w ∂μ ≤ ‖Q‖ ^ 2 / 4 * Z1 := var_le H Q hh
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hD2]
    calc _ ≤ A * (‖Q‖ ^ 2 / 4 * Z1) := h1.trans (mul_le_mul_of_nonneg_left h2 hA0)
      _ ≤ A * (B * Z2 / 4 / 4 * Z1) := by gcongr
      _ = _ := by ring
  -- the rest
  set c := 1 / 2 + 9 / 4 * b / 6 + 5 * (9 / 4 * b) ^ 2 / 96 with hc
  have hc0 : 0 ≤ c := by positivity
  have t3 : |∫ p, F p.1 * K p.2 * (Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) - 1 - b * ⟪X p.1, Y p.2⟫_ℝ) * (α p.1 * γ p.2) ∂(μ.prod μ)| ≤
      b ^ 2 * c * (35356 / 100000) * D := by
    have hs : ∀ p : G × G, |⟪X p.1, Y p.2⟫_ℝ| ≤ 9 / 4 := fun p =>
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_dev_le H hh p.1) (norm_dev_le H' hk p.2) (norm_nonneg _) (by norm_num)).trans (by norm_num))
    have h1 := csq (μ.prod μ) (f := fun p => F p.1 * K p.2) (g := fun p => Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) - 1 - b * ⟪X p.1, Y p.2⟫_ℝ)
      (ρ := fun p => α p.1 * γ p.2) (by fun_prop) (by fun_prop) (by fun_prop) fun p => (mul_pos (pα _) (pγ _)).le
    have e1 : ∫ p, (F p.1 * K p.2) ^ 2 * (α p.1 * γ p.2) ∂(μ.prod μ) = A * B := by
      rw [hA, hB, ← integral_prod_mul (fun u => F u ^ 2 * α u) (fun w => K w ^ 2 * γ w)]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
    have h2 : ∫ p, (Real.exp (b * ⟪X p.1, Y p.2⟫_ℝ) - 1 - b * ⟪X p.1, Y p.2⟫_ℝ) ^ 2 * (α p.1 * γ p.2) ∂(μ.prod μ) ≤
        (b ^ 2 * c) ^ 2 * (Z1 * Z2 / 8) := by
      have h3 : ∫ p, ⟪X p.1, Y p.2⟫_ℝ ^ 4 * (α p.1 * γ p.2) ∂(μ.prod μ) ≤ Z1 * Z2 / 8 := by
        rw [fub (by fun_prop)]
        calc _ ≤ ∫ u, ‖X u‖ ^ 4 * α u * (Z2 / 8) ∂μ := by
              refine integral_mono ?_ (ig μ (by fun_prop)) fun u => ?_
              · exact (ig (μ.prod μ) (f := fun p : G × G => ⟪X p.1, Y p.2⟫_ℝ ^ 4 * (α p.1 * γ p.2)) (by fun_prop)).integral_prod_left
              · have h4 := mul_le_mul_of_nonneg_left (fourth_le H' (X u) hk) (pα u).le
                rw [← integral_const_mul] at h4
                calc _ = ∫ w, α u * (⟪X u, v' w - mn k⟫_ℝ ^ 4 * Real.exp ⟪k, v' w⟫_ℝ) ∂μ :=
                      integral_congr_ae (Eventually.of_forall fun w => by simp only [hY, hγ]; ring)
                  _ ≤ _ := h4.trans (le_of_eq (by rw [← hZ2]; ring))
          _ = (∫ u, ‖X u‖ ^ 4 * α u ∂μ) * (Z2 / 8) := integral_mul_const _ _
          _ ≤ Z1 * (Z2 / 8) := mul_le_mul_of_nonneg_right (norm_four_le H hh) (by positivity)
          _ = _ := by ring
      calc _ ≤ ∫ p, (b ^ 2 * c) ^ 2 * (⟪X p.1, Y p.2⟫_ℝ ^ 4 * (α p.1 * γ p.2)) ∂(μ.prod μ) := by
            refine integral_mono (ig _ (by fun_prop)) (ig _ (by fun_prop)) fun p => ?_
            have h4 : |b * ⟪X p.1, Y p.2⟫_ℝ| ≤ 9 / 4 * b := by
              rw [abs_mul, abs_of_nonneg hb]; nlinarith [hs p]
            have h5 := pow_le_pow_left₀ (abs_nonneg _) (exp_rem h4 (by linarith)) 2
            rw [sq_abs, ← hc] at h5
            have := mul_le_mul_of_nonneg_right h5 (mul_pos (pα p.1) (pγ p.2)).le
            exact this.trans (le_of_eq (by ring))
        _ = (b ^ 2 * c) ^ 2 * ∫ p, ⟪X p.1, Y p.2⟫_ℝ ^ 4 * (α p.1 * γ p.2) ∂(μ.prod μ) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, hD2]
    rw [e1] at h1
    calc _ ≤ A * B * ((b ^ 2 * c) ^ 2 * (Z1 * Z2 / 8)) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (b ^ 2 * c) ^ 2 * (A * B * (Z1 * Z2)) * (1 / 8) := by ring
      _ ≤ (b ^ 2 * c) ^ 2 * (A * B * (Z1 * Z2)) * (35356 / 100000) ^ 2 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  refine (le_of_eq (congrArg abs (integral_congr_ae (Eventually.of_forall esplit)))).trans ?_
  rw [integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), t1, zero_add, integral_const_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hb]
  have := mul_le_mul_of_nonneg_left t2 hb
  unfold kapp
  rw [← hc]
  linarith

/-! ## Any two functions -/

/-- The weight of two coupled spins in fields. -/
def twoW (v v' : G → E) (h k : E) (b : ℝ) (p : G × G) : ℝ := Real.exp (⟪h, v p.1⟫_ℝ + ⟪k, v' p.2⟫_ℝ + b * ⟪v p.1, v' p.2⟫_ℝ)

omit [CompleteSpace E] in
theorem continuous_twoW (h k : E) (b : ℝ) : Continuous (twoW v v' h k b) := by
  have cv := H.cont
  have cv' := H'.cont
  unfold twoW; fun_prop

omit [CompleteSpace E] in
/-- About a common centre the weight is at least the product weight, after an average over one spin. -/
theorem marg_ge {h k : E} (b : ℝ) (F : C(G, ℝ)) :
    (∫ u, F u ^ 2 * Real.exp ⟪h, v u⟫_ℝ ∂μ) * J 1 (‖k‖ ^ 2 / 4) ≤
      ∫ p, F p.1 ^ 2 * (Real.exp (b * ⟪v p.1 - mn h, v' p.2 - mn k⟫_ℝ) * (Real.exp ⟪h, v p.1⟫_ℝ * Real.exp ⟪k, v' p.2⟫_ℝ)) ∂(μ.prod μ) := by
  have cv := H.cont
  have cv' := H'.cont
  have e0 : (∫ u, F u ^ 2 * Real.exp ⟪h, v u⟫_ℝ ∂μ) * J 1 (‖k‖ ^ 2 / 4) =
      ∫ p, F p.1 ^ 2 * Real.exp ⟪h, v p.1⟫_ℝ * Real.exp ⟪k, v' p.2⟫_ℝ ∂(μ.prod μ) := by
    rw [← H'.mgf k]; exact (integral_prod_mul (fun u => F u ^ 2 * Real.exp ⟪h, v u⟫_ℝ) fun w => Real.exp ⟪k, v' w⟫_ℝ).symm
  have e1 : ∫ p, F p.1 ^ 2 * Real.exp ⟪h, v p.1⟫_ℝ * (b * (⟪v p.1 - mn h, v' p.2 - mn k⟫_ℝ * Real.exp ⟪k, v' p.2⟫_ℝ)) ∂(μ.prod μ) = 0 := by
    rw [fub (by fun_prop)]
    simp only [integral_const_mul, mean_zero H', mul_zero, integral_zero]
  rw [e0, ← add_zero (∫ p, _ ∂_), ← e1, ← integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop))]
  refine integral_mono (ig _ (by fun_prop)) (ig _ (by fun_prop)) fun p => ?_
  have h1 := Real.add_one_le_exp (b * ⟪v p.1 - mn h, v' p.2 - mn k⟫_ℝ)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ F p.1 ^ 2 * (Real.exp ⟪h, v p.1⟫_ℝ * Real.exp ⟪k, v' p.2⟫_ℝ))
  simp only
  linarith

omit [CompleteSpace E] H H' in
theorem swapI (f : G × G → ℝ) : ∫ p, f p.swap ∂(μ.prod μ) = ∫ p, f p ∂(μ.prod μ) := integral_prod_swap f

/-- **The correlation of two spins in arbitrary fields**, one of the functions of mean zero. -/
theorem two_cor {h k : E} (hh : ‖h‖ ≤ 2) (hk : ‖k‖ ≤ 2) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2 / 5) (F K : C(G, ℝ))
    (hK : ∫ p, K p.2 * twoW v v' h k b p ∂(μ.prod μ) = 0) :
    |∫ p, F p.1 * K p.2 * twoW v v' h k b p ∂(μ.prod μ)| ≤
      kapp b * Real.sqrt ((∫ p, F p.1 ^ 2 * twoW v v' h k b p ∂(μ.prod μ)) * ∫ p, K p.2 ^ 2 * twoW v v' h k b p ∂(μ.prod μ)) := by
  have cv := H.cont
  have cv' := H'.cont
  obtain ⟨p₀, q₀, hp, hq, hp1, hq1⟩ := centre hh hk hb hb'
  set h' := h + b • q₀ with hh'
  set k' := k + b • p₀ with hk'
  set C := Real.exp (-(b * ⟪p₀, q₀⟫_ℝ)) with hC
  have hC0 : 0 < C := Real.exp_pos _
  set W : G × G → ℝ := fun p => Real.exp (b * ⟪v p.1 - mn h', v' p.2 - mn k'⟫_ℝ) * (Real.exp ⟪h', v p.1⟫_ℝ * Real.exp ⟪k', v' p.2⟫_ℝ) with hW
  have cW : Continuous W := by rw [hW]; fun_prop
  have eW : ∀ p, twoW v v' h k b p = C * W p := fun p => by
    rw [hW, hC]
    simp only
    rw [← hp, ← hq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, twoW]
    congr 1
    rw [hh', hk', inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm q₀ (v p.1)]
    ring
  set Z1 := J 1 (‖h'‖ ^ 2 / 4)
  set Z2 := J 1 (‖k'‖ ^ 2 / 4)
  have z1 : 0 < Z1 := J_pos 1 (sq4 h')
  have z2 : 0 < Z2 := J_pos 1 (sq4 k')
  -- the functions about their product means
  set s := (∫ u, F u * Real.exp ⟪h', v u⟫_ℝ ∂μ) / Z1 with hs
  set F' : C(G, ℝ) := F - ContinuousMap.const _ s with hF'
  have eF : ∀ u, F' u = F u - s := fun _ => rfl
  have i0 : ∫ u, F u * Real.exp ⟪h', v u⟫_ℝ ∂μ = s * Z1 := (div_mul_cancel₀ _ z1.ne').symm
  have hF0 : ∫ u, F' u * Real.exp ⟪h', v u⟫_ℝ ∂μ = 0 := by
    simp only [eF, sub_mul]
    rw [integral_sub (ig μ (by fun_prop)) (ig μ (by fun_prop)), integral_const_mul, H.mgf, i0, sub_self]
  have hFsq : ∫ u, F' u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ ≤ ∫ u, F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ := by
    have e : ∀ u, F' u ^ 2 * Real.exp ⟪h', v u⟫_ℝ = F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ + -(2 * s) * (F u * Real.exp ⟪h', v u⟫_ℝ) +
        s ^ 2 * Real.exp ⟪h', v u⟫_ℝ := fun u => by rw [eF]; ring
    simp only [e]
    rw [integral_add (ig μ (by fun_prop)) (ig μ (by fun_prop)), integral_add (ig μ (by fun_prop)) (ig μ (by fun_prop)), integral_const_mul,
      integral_const_mul, H.mgf, i0]
    nlinarith [mul_nonneg (sq_nonneg s) z1.le]
  have hK' : ∫ p, K p.2 * W p ∂(μ.prod μ) = 0 := by
    have : ∫ p, K p.2 * twoW v v' h k b p ∂(μ.prod μ) = C * ∫ p, K p.2 * W p ∂(μ.prod μ) := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only [eW]; ring)
    rw [this] at hK
    exact (mul_eq_zero.1 hK).resolve_left hC0.ne'
  have e1 : ∫ p, F p.1 * K p.2 * twoW v v' h k b p ∂(μ.prod μ) = C * ∫ p, F' p.1 * K p.2 * W p ∂(μ.prod μ) := by
    have e2 : ∀ p : G × G, F p.1 * K p.2 * twoW v v' h k b p = C * (F' p.1 * K p.2 * W p) + C * s * (K p.2 * W p) := fun p => by
      rw [eW, eF]; ring
    simp only [e2]
    rw [integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_const_mul, integral_const_mul, hK', mul_zero, add_zero]
  have hcore := core H H' hp1 hq1 hb hb' F' K hF0
  -- the norms
  have n1 : ∫ p, F p.1 ^ 2 * twoW v v' h k b p ∂(μ.prod μ) = C * ∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only [eW]; ring)
  have n2 : ∫ p, K p.2 ^ 2 * twoW v v' h k b p ∂(μ.prod μ) = C * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only [eW]; ring)
  have m1 : (∫ u, F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ) * Z2 ≤ ∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ) := marg_ge H H' b F
  have m2 : (∫ u, K u ^ 2 * Real.exp ⟪k', v' u⟫_ℝ ∂μ) * Z1 ≤ ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ) := by
    refine (marg_ge H' H (h := k') (k := h') b K).trans (le_of_eq ?_)
    rw [← swapI (μ := μ) fun p => K p.2 ^ 2 * W p]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hW, Prod.fst_swap, Prod.snd_swap]
    rw [real_inner_comm]; ring
  have a0 : 0 ≤ ∫ u, F' u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ := integral_nonneg fun u => by positivity
  have a1 : 0 ≤ ∫ u, K u ^ 2 * Real.exp ⟪k', v' u⟫_ℝ ∂μ := integral_nonneg fun u => by positivity
  rw [e1, abs_mul, abs_of_pos hC0, n1, n2]
  have e3 : ∫ p, F' p.1 * K p.2 * W p ∂(μ.prod μ) = ∫ p, F' p.1 * K p.2 * Real.exp (b * ⟪v p.1 - mn h', v' p.2 - mn k'⟫_ℝ) *
      (Real.exp ⟪h', v p.1⟫_ℝ * Real.exp ⟪k', v' p.2⟫_ℝ) ∂(μ.prod μ) :=
    integral_congr_ae (Eventually.of_forall fun p => by simp only [hW]; ring)
  rw [← e3] at hcore
  have e4 : Real.sqrt (C * (∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ)) * (C * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ))) =
      C * Real.sqrt ((∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ)) * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ)) := by
    rw [show C * (∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ)) * (C * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ)) =
      C ^ 2 * ((∫ p, F p.1 ^ 2 * W p ∂(μ.prod μ)) * ∫ p, K p.2 ^ 2 * W p ∂(μ.prod μ)) by ring, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0.le]
  rw [e4, mul_left_comm (kapp b)]
  refine mul_le_mul_of_nonneg_left (hcore.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (kapp_nonneg hb))) hC0.le
  calc _ ≤ (∫ u, F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ) * (∫ u, K u ^ 2 * Real.exp ⟪k', v' u⟫_ℝ ∂μ) * (Z1 * Z2) := by gcongr
    _ = ((∫ u, F u ^ 2 * Real.exp ⟪h', v u⟫_ℝ ∂μ) * Z2) * ((∫ u, K u ^ 2 * Real.exp ⟪k', v' u⟫_ℝ ∂μ) * Z1) := by ring
    _ ≤ _ := mul_le_mul m1 m2 (by positivity) (integral_nonneg fun p => mul_nonneg (sq_nonneg _) (by simp only [hW]; positivity))

omit [CompleteSpace E] H H' in
/-- **Two functions of one variable each have correlation at most `κ`** in the weight `K` on `G × G`. -/
def Cor2 (μ : Measure G) (R : G × G → ℝ) (κ : ℝ) : Prop :=
  ∀ F K : C(G, ℝ), ∫ p, F p.1 * R p ∂(μ.prod μ) = 0 → |∫ p, F p.1 * K p.2 * R p ∂(μ.prod μ)| ≤
    κ * Real.sqrt ((∫ p, F p.1 ^ 2 * R p ∂(μ.prod μ)) * ∫ p, K p.2 ^ 2 * R p ∂(μ.prod μ))

/-- **A weight near that of two coupled spins.** -/
theorem near_cor {h k : E} (hh : ‖h‖ ≤ 2) (hk : ‖k‖ ≤ 2) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2 / 5) {R : G × G → ℝ} (cR : Continuous R)
    {C θ κ : ℝ} (hC : 0 < C) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (h1 : ∀ p, C * (1 - θ) * twoW v v' h k b p ≤ R p) (h2 : ∀ p, R p ≤ C * twoW v v' h k b p)
    (hκ : kapp b + θ / 2 ≤ κ * (1 - θ)) : Cor2 μ R κ := by
  intro F K hF
  set P := μ.prod μ
  set W := twoW v v' h k b with hW
  have cW : Continuous W := continuous_twoW H H' h k b
  have pW : ∀ p, 0 < W p := fun _ => Real.exp_pos _
  have pR : ∀ p, 0 < R p := fun p => (mul_pos (mul_pos hC (by linarith)) (pW p)).trans_le (h1 p)
  have hZ : 0 < ∫ p, W p ∂P := int_pos P cW pW
  set t := (∫ p, K p.2 * W p ∂P) / ∫ p, W p ∂P with ht
  set K' : C(G, ℝ) := K - ContinuousMap.const _ t with hK'
  have eK : ∀ u, K' u = K u - t := fun _ => rfl
  have i0 : ∫ p, K p.2 * W p ∂P = t * ∫ p, W p ∂P := (div_mul_cancel₀ _ hZ.ne').symm
  have k0 : ∫ p, K' p.2 * W p ∂P = 0 := by
    simp only [eK, sub_mul]
    rw [integral_sub (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_const_mul, i0, sub_self]
  have ksq : ∫ p, K' p.2 ^ 2 * W p ∂P ≤ ∫ p, K p.2 ^ 2 * W p ∂P := by
    have e : ∀ p : G × G, K' p.2 ^ 2 * W p = K p.2 ^ 2 * W p + -(2 * t) * (K p.2 * W p) + t ^ 2 * W p := fun p => by rw [eK]; ring
    simp only [e]
    rw [integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_const_mul,
      integral_const_mul, i0]
    nlinarith [mul_nonneg (sq_nonneg t) hZ.le]
  set NF := ∫ p, F p.1 ^ 2 * W p ∂P with hNF
  set NK := ∫ p, K p.2 ^ 2 * W p ∂P with hNK
  set NK' := ∫ p, K' p.2 ^ 2 * W p ∂P with hNK'
  have nF : 0 ≤ NF := integral_nonneg fun p => mul_nonneg (sq_nonneg _) (pW p).le
  have nK : 0 ≤ NK := integral_nonneg fun p => mul_nonneg (sq_nonneg _) (pW p).le
  have nK' : 0 ≤ NK' := integral_nonneg fun p => mul_nonneg (sq_nonneg _) (pW p).le
  have e1 : ∫ p, F p.1 * K p.2 * R p ∂P = C * (1 - θ / 2) * ∫ p, F p.1 * K' p.2 * W p ∂P +
      ∫ p, F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p) ∂P := by
    have e2 : ∀ p : G × G, F p.1 * K p.2 * R p = C * (1 - θ / 2) * (F p.1 * K' p.2 * W p) +
        F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p) + t * (F p.1 * R p) := fun p => by rw [eK]; ring
    simp only [e2]
    rw [integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_const_mul,
      integral_const_mul, hF, mul_zero, add_zero]
  have b1 := two_cor H H' hh hk hb hb' F K' k0
  have b2 : |∫ p, F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p) ∂P| ≤ C * (θ / 2) * Real.sqrt (NF * NK') := by
    have h3 : ∀ p : G × G, |F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p)| ≤ C * (θ / 2) * (|F p.1| * |K' p.2| * W p) := fun p => by
      have h4 : |R p - C * (1 - θ / 2) * W p| ≤ C * (θ / 2) * W p := by
        rw [abs_le]; constructor <;> linarith [h1 p, h2 p]
      rw [abs_mul, abs_mul]
      calc _ ≤ |F p.1| * |K' p.2| * (C * (θ / 2) * W p) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have h5 : ∫ p, |F p.1| * |K' p.2| * W p ∂P ≤ Real.sqrt (NF * NK') := by
      refine Real.le_sqrt_of_sq_le ?_
      have := csq P (f := fun p => |F p.1|) (g := fun p => |K' p.2|) (ρ := W) (by fun_prop) (by fun_prop) cW fun p => (pW p).le
      simpa only [sq_abs] using this
    calc _ ≤ ∫ p, |F p.1 * K' p.2 * (R p - C * (1 - θ / 2) * W p)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ p, C * (θ / 2) * (|F p.1| * |K' p.2| * W p) ∂P := integral_mono (ig _ (by fun_prop)) (ig _ (by fun_prop)) h3
      _ = C * (θ / 2) * ∫ p, |F p.1| * |K' p.2| * W p ∂P := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  have hS : Real.sqrt (NF * NK') ≤ Real.sqrt (NF * NK) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ksq nF)
  set S := Real.sqrt (NF * NK) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have b3 : |∫ p, F p.1 * K p.2 * R p ∂P| ≤ C * (kapp b + θ / 2) * S := by
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg hC.le (by linarith) : 0 ≤ C * (1 - θ / 2))]
    have c1 : C * (1 - θ / 2) * |∫ p, F p.1 * K' p.2 * W p ∂P| ≤ C * (kapp b * S) := by
      have c2 : |∫ p, F p.1 * K' p.2 * W p ∂P| ≤ kapp b * S := b1.trans (mul_le_mul_of_nonneg_left hS (kapp_nonneg hb))
      calc _ ≤ C * 1 * |∫ p, F p.1 * K' p.2 * W p ∂P| := by gcongr; linarith
        _ ≤ C * 1 * (kapp b * S) := by gcongr
        _ = _ := by ring
    have c3 : C * (θ / 2) * Real.sqrt (NF * NK') ≤ C * (θ / 2) * S := mul_le_mul_of_nonneg_left hS (by positivity)
    linarith
  -- the norms in `R`
  have r1 : C * (1 - θ) * NF ≤ ∫ p, F p.1 ^ 2 * R p ∂P := by
    rw [hNF, ← integral_const_mul]
    exact integral_mono (ig _ (by fun_prop)) (ig _ (by fun_prop)) fun p => by
      have := mul_le_mul_of_nonneg_left (h1 p) (sq_nonneg (F p.1)); simp only; linarith
  have r2 : C * (1 - θ) * NK ≤ ∫ p, K p.2 ^ 2 * R p ∂P := by
    rw [hNK, ← integral_const_mul]
    exact integral_mono (ig _ (by fun_prop)) (ig _ (by fun_prop)) fun p => by
      have := mul_le_mul_of_nonneg_left (h1 p) (sq_nonneg (K p.2)); simp only; linarith
  have hc0 : 0 ≤ C * (1 - θ) := mul_nonneg hC.le (by linarith)
  have hκ0 : 0 ≤ κ := by
    by_contra hneg
    push Not at hneg
    nlinarith [kapp_nonneg hb]
  have r3 : C * (1 - θ) * S ≤ Real.sqrt ((∫ p, F p.1 ^ 2 * R p ∂P) * ∫ p, K p.2 ^ 2 * R p ∂P) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hSdef, Real.sq_sqrt (mul_nonneg nF nK)]
    calc _ = (C * (1 - θ) * NF) * (C * (1 - θ) * NK) := by ring
      _ ≤ _ := mul_le_mul r1 r2 (mul_nonneg hc0 nK) ((mul_nonneg hc0 nF).trans r1)
  calc _ ≤ C * (kapp b + θ / 2) * S := b3
    _ ≤ C * (κ * (1 - θ)) * S := by gcongr
    _ = κ * (C * (1 - θ) * S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left r3 hκ0

end RH.PatchGap

#print axioms RH.PatchGap.core
#print axioms RH.PatchGap.two_cor
#print axioms RH.PatchGap.near_cor
