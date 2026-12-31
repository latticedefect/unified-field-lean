import Vendor.Whole.Dec31.CurvatureGap.Frame
import Vendor.Whole.Dec31.CurvatureGap.ExpMem

/-!
# One small random turn

`stepM s`: the law of `h e^{± s ξ_a} h⁻¹`, with `h` Haar distributed, `a` one of the `2N²` directions and a fair sign. It is invariant under
conjugation (`stepM_conj`) and inversion (`stepM_inv`), and sits within `s` of the identity (`stepM_mono`).

* **`second_moment`**: `∫ Re Tr (Q (g − 1)) ℓ(g − 1) = (s²/2N²) ℓ(pr Qᴴ) + O(s³)` for a real-linear `ℓ`.
* **`curvature_moment`**: `∫ ‖[X, g]‖² ≥ (s²/2N²) (2N ‖X‖² − O(s))` for `X` in `su N`: the curvature seen by one step.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Matrix NormedSpace RH.SpectralWeight
open scoped Matrix.Norms.Frobenius ENNReal

variable {N : ℕ}

/-! ## The exponential near zero -/

/-- The element `e^X` of the group, `X` in `su N`. -/
def ex {X : Mat N} (hX : X ∈ su N) : SUN N := ⟨exp X, exp_mem hX⟩

theorem coe_ex {X : Mat N} (hX : X ∈ su N) : ((ex hX : SUN N) : Mat N) = exp X := rfl

theorem smul_mem_su {X : Mat N} (hX : X ∈ su N) (t : ℝ) : t • X ∈ su N := (su N).smul_mem t hX

theorem hasDerivAt_exp_line (X : Mat N) (t : ℝ) : HasDerivAt (fun u : ℝ => exp (u • X)) (exp (t • X) * X) t :=
  hasDerivAt_exp_smul_const X t

theorem norm_exp_sub_one_le {X : Mat N} (hX : X ∈ su N) : ‖exp X - 1‖ ≤ ‖X‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun u : ℝ => exp (u • X)) (f' := fun t => exp (t • X) * X)
    (C := ‖X‖) (fun t _ => (hasDerivAt_exp_line X t).hasDerivWithinAt) fun t _ => by
      rw [← coe_ex (smul_mem_su hX t), norm_unitary_mul]
  simpa using h

theorem norm_exp_sub_one_sub_le {X : Mat N} (hX : X ∈ su N) : ‖exp X - 1 - X‖ ≤ ‖X‖ ^ 2 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun u : ℝ => exp (u • X) - u • X)
    (f' := fun t => exp (t • X) * X - (1 : ℝ) • X)
    (C := ‖X‖ ^ 2) (fun t _ => ((hasDerivAt_exp_line X t).sub ((hasDerivAt_id t).smul_const X)).hasDerivWithinAt) fun t ht => by
      rw [one_smul, show exp (t • X) * X - X = (exp (t • X) - 1) * X by rw [sub_mul, one_mul], sq]
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (norm_exp_sub_one_le (smul_mem_su hX t)).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have e : exp X - 1 - X = exp ((1 : ℝ) • X) - (1 : ℝ) • X - (exp ((0 : ℝ) • X) - (0 : ℝ) • X) := by
    rw [one_smul, zero_smul, exp_zero]; abel
  rw [e]; exact h

theorem norm_exp_mul_exp_sub_le {A B : Mat N} (hA : A ∈ su N) (hB : B ∈ su N) :
    ‖exp A * exp B - exp (A + B)‖ ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖A‖ * ‖B‖ + ‖A + B‖ ^ 2 := by
  have e : exp A * exp B - exp (A + B) =
      (exp A - 1 - A) + (exp B - 1 - B) + (exp A - 1) * (exp B - 1) - (exp (A + B) - 1 - (A + B)) := by noncomm_ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_exp_sub_one_sub_le hA) (norm_exp_sub_one_sub_le hB))) ?_)) (norm_exp_sub_one_sub_le ((su N).add_mem hA hB)))
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_exp_sub_one_le hA) (norm_exp_sub_one_le hB) (norm_nonneg _) (norm_nonneg _))

/-! ## Conjugation -/

/-- `h X h⁻¹`. -/
def rot (h : SUN N) (X : Mat N) : Mat N := (h : Mat N) * X * (h : Mat N)ᴴ

theorem star_mul_coe (h : SUN N) : (h : Mat N)ᴴ * (h : Mat N) = 1 := mem_unitaryGroup_iff'.1 h.2.1

theorem coe_mul_star (h : SUN N) : (h : Mat N) * (h : Mat N)ᴴ = 1 := mem_unitaryGroup_iff.1 h.2.1

theorem trace_rot (h : SUN N) (X : Mat N) : (rot h X).trace = X.trace := by
  unfold rot; rw [trace_mul_comm, ← mul_assoc, star_mul_coe, one_mul]

theorem star_rot (h : SUN N) (X : Mat N) : (rot h X)ᴴ = rot h Xᴴ := by
  unfold rot; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]

theorem rot_mem (h : SUN N) {X : Mat N} (hX : X ∈ su N) : rot h X ∈ su N :=
  ⟨by rw [star_rot, hX.1]; unfold rot; rw [mul_neg, neg_mul], by rw [trace_rot, hX.2]⟩

theorem norm_rot (h : SUN N) (X : Mat N) : ‖rot h X‖ = ‖X‖ := by
  unfold rot; rw [← coe_inv, norm_mul_unitary, norm_unitary_mul]

theorem rot_mul (h : SUN N) (X Y : Mat N) : rot h (X * Y) = rot h X * rot h Y := by
  unfold rot
  rw [show (h : Mat N) * X * (h : Mat N)ᴴ * ((h : Mat N) * Y * (h : Mat N)ᴴ) =
    (h : Mat N) * X * ((h : Mat N)ᴴ * (h : Mat N)) * Y * (h : Mat N)ᴴ by noncomm_ring, star_mul_coe]
  noncomm_ring

theorem rot_inv_rot (h : SUN N) (X : Mat N) : rot h (rot h⁻¹ X) = X := by
  unfold rot
  rw [coe_inv, conjTranspose_conjTranspose, show (h : Mat N) * ((h : Mat N)ᴴ * X * (h : Mat N)) * (h : Mat N)ᴴ =
    ((h : Mat N) * (h : Mat N)ᴴ) * X * ((h : Mat N) * (h : Mat N)ᴴ) by noncomm_ring, coe_mul_star, one_mul, mul_one]

theorem rot_exp (h : SUN N) (X : Mat N) : rot h (exp X) = exp (rot h X) := by
  have hu : ((h : Mat N))⁻¹ = (h : Mat N)ᴴ := inv_eq_right_inv (coe_mul_star h)
  unfold rot
  rw [← hu]
  exact (Matrix.exp_conj _ X ⟨⟨(h : Mat N), (h : Mat N)ᴴ, coe_mul_star h, star_mul_coe h⟩, rfl⟩).symm

theorem ip_rot (h : SUN N) (X Y : Mat N) : ip (rot h X) (rot h Y) = ip X Y := by
  unfold ip; rw [star_rot, ← rot_mul, trace_rot]

/-- The part in `su N` turns with the matrix. -/
theorem pr_rot (h : SUN N) (W : Mat N) : pr (rot h W) = rot h (pr W) := by
  have hs : sk (rot h W) = rot h (sk W) := by
    rw [sk_apply, sk_apply, star_rot]; unfold rot
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  rw [pr_apply, pr_apply, hs, trace_rot]
  unfold rot
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, coe_mul_star]

/-- **The turned directions resolve `su N` too.** -/
theorem frame_sum_rot (hN : N ≠ 0) (h : SUN N) (Q : Mat N) : ∑ a : Dir N, ip Q (rot h (xi a)) • rot h (xi a) = pr Q := by
  have e : ∀ a : Dir N, ip Q (rot h (xi a)) • rot h (xi a) = rot h (ip (rot h⁻¹ Q) (xi a) • xi a) := fun a => by
    rw [← ip_rot h (rot h⁻¹ Q), rot_inv_rot]; unfold rot; rw [mul_smul_comm, smul_mul_assoc]
  simp only [e]
  have e2 : ∑ a : Dir N, rot h (ip (rot h⁻¹ Q) (xi a) • xi a) = rot h (∑ a : Dir N, ip (rot h⁻¹ Q) (xi a) • xi a) := by
    unfold rot; rw [Finset.mul_sum, Finset.sum_mul]
  rw [e2, frame_sum hN, pr_rot, rot_inv_rot]

theorem curvature_sum_rot (h : SUN N) {X : Mat N} (hX : X ∈ su N) :
    ∑ a : Dir N, ‖br X (rot h (xi a))‖ ^ 2 = 2 * N * ‖X‖ ^ 2 := by
  have e : ∀ a : Dir N, ‖br X (rot h (xi a))‖ ^ 2 = ‖br (rot h⁻¹ X) (xi a)‖ ^ 2 := fun a => by
    have : br X (rot h (xi a)) = rot h (br (rot h⁻¹ X) (xi a)) := by
      have h1 : ∀ A B : Mat N, rot h (A - B) = rot h A - rot h B := fun A B => by unfold rot; rw [mul_sub, sub_mul]
      unfold br
      rw [h1, rot_mul, rot_mul, rot_inv_rot]
    rw [this, norm_rot]
  simp only [e]
  rw [curvature_sum (rot_mem h⁻¹ hX).2, norm_rot]

/-! ## The step -/

/-- The turn by `± s` in the direction `ξ_a`. -/
def el (hN : N ≠ 0) (s : ℝ) (k : Dir N × Bool) : SUN N := ex (smul_mem_su (xi_mem hN k.1) (if k.2 then s else -s))

/-- **The law of one step.** -/
def stepM (hN : N ≠ 0) (s : ℝ) : Measure (SUN N) :=
  (Fintype.card (Dir N × Bool) : ℝ≥0∞)⁻¹ • ∑ k : Dir N × Bool, Measure.map (fun h => h * el hN s k * h⁻¹) (sunHaar N)

theorem continuous_conj (g : SUN N) : Continuous fun h : SUN N => h * g * h⁻¹ := by fun_prop

theorem card_ne_zero (hN : N ≠ 0) : Fintype.card (Dir N × Bool) ≠ 0 := by
  simp [Dir, hN]

instance (hN : N ≠ 0) (s : ℝ) : IsProbabilityMeasure (stepM hN s) := by
  constructor
  unfold stepM
  have h1 : ∀ k : Dir N × Bool, (Measure.map (fun h => h * el hN s k * h⁻¹) (sunHaar N)) Set.univ = 1 := fun k => by
    rw [Measure.map_apply (continuous_conj _).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast card_ne_zero hN) (ENNReal.natCast_ne_top _)

theorem integral_stepM (hN : N ≠ 0) (s : ℝ) {F : SUN N → ℝ} (hF : Continuous F) :
    ∫ g, F g ∂stepM hN s = (Fintype.card (Dir N × Bool) : ℝ)⁻¹ * ∑ k : Dir N × Bool, ∫ h, F (h * el hN s k * h⁻¹) ∂sunHaar N := by
  unfold stepM
  rw [integral_smul_measure, integral_finsetSum_measure fun k _ => ?_]
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_map (continuous_conj _).measurable.aemeasurable hF.aestronglyMeasurable
  · have : IsProbabilityMeasure (Measure.map (fun h => h * el hN s k * h⁻¹) (sunHaar N)) :=
      Measure.isProbabilityMeasure_map (continuous_conj _).measurable.aemeasurable
    exact integrable_cont _ hF

instance : Measure.IsMulLeftInvariant (sunHaar N) := by unfold sunHaar; infer_instance

theorem haar_left (k : SUN N) (F : SUN N → ℝ) : ∫ h, F (k * h) ∂sunHaar N = ∫ h, F h ∂sunHaar N :=
  integral_mul_left_eq_self F k

/-- **The step does not see a change of frame.** -/
theorem stepM_conj (hN : N ≠ 0) (s : ℝ) (k : SUN N) {F : SUN N → ℝ} (hF : Continuous F) :
    ∫ g, F (k * g * k⁻¹) ∂stepM hN s = ∫ g, F g ∂stepM hN s := by
  rw [integral_stepM hN s (F := fun g => F (k * g * k⁻¹)) (by fun_prop), integral_stepM hN s hF]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [← haar_left k fun h => F (h * el hN s a * h⁻¹)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  show F _ = F _
  congr 1; group

theorem el_inv (hN : N ≠ 0) (s : ℝ) (a : Dir N) (b : Bool) : (el hN s (a, b))⁻¹ = el hN s (a, !b) := by
  apply Subtype.ext
  rw [coe_inv]
  unfold el ex
  show (exp _)ᴴ = exp _
  rw [← Matrix.exp_conjTranspose, (smul_mem_su (xi_mem hN a) _).1]
  congr 1
  cases b <;> simp

/-- **The step is as likely as its inverse.** -/
theorem stepM_inv (hN : N ≠ 0) (s : ℝ) {F : SUN N → ℝ} (hF : Continuous F) :
    ∫ g, F g⁻¹ ∂stepM hN s = ∫ g, F g ∂stepM hN s := by
  rw [integral_stepM hN s (F := fun g => F g⁻¹) (by fun_prop), integral_stepM hN s hF]
  refine congrArg _ (Fintype.sum_equiv ((Equiv.refl (Dir N)).prodCongr Equiv.boolNot) _ _ fun k => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  show F (h * el hN s k * h⁻¹)⁻¹ = F (h * el hN s (k.1, !k.2) * h⁻¹)
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, el_inv, mul_assoc]

theorem conj_el (hN : N ≠ 0) (s : ℝ) (k : Dir N × Bool) (h : SUN N) :
    ((h * el hN s k * h⁻¹ : SUN N) : Mat N) = exp ((if k.2 then s else -s) • rot h (xi k.1)) := by
  have : ((h * el hN s k * h⁻¹ : SUN N) : Mat N) = rot h (exp ((if k.2 then s else -s) • xi k.1)) := rfl
  rw [this, rot_exp]
  congr 1
  unfold rot; rw [mul_smul_comm, smul_mul_assoc]

theorem abs_sign (s : ℝ) (b : Bool) : |if b then s else -s| = |s| := by cases b <;> simp

theorem norm_dir_le (hN : N ≠ 0) (s : ℝ) (k : Dir N × Bool) (h : SUN N) : ‖(if k.2 then s else -s) • rot h (xi k.1)‖ ≤ |s| := by
  rw [norm_smul, Real.norm_eq_abs, abs_sign, norm_rot]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_xi_le hN _)

theorem near_el (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (k : Dir N × Bool) (h : SUN N) :
    ‖((h * el hN s k * h⁻¹ : SUN N) : Mat N) - 1‖ ≤ s := by
  rw [conj_el]
  refine (norm_exp_sub_one_le (smul_mem_su (rot_mem h (xi_mem hN _)) _)).trans ((norm_dir_le hN s k h).trans (abs_of_nonneg hs).le)

/-- **The step stays within `s` of the identity.** -/
theorem stepM_mono (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) {F G : SUN N → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ g : SUN N, ‖(g : Mat N) - 1‖ ≤ s → F g ≤ G g) : ∫ g, F g ∂stepM hN s ≤ ∫ g, G g ∂stepM hN s := by
  rw [integral_stepM hN s hF, integral_stepM hN s hG]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  exact integral_mono (integrable_cont _ (hF.comp (continuous_conj _))) (integrable_cont _ (hG.comp (continuous_conj _)))
    fun x => h _ (near_el hN hs k x)

theorem stepM_const (hN : N ≠ 0) (s c : ℝ) : ∫ _g, c ∂stepM hN s = c := by simp

theorem stepM_abs_le (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) {F : SUN N → ℝ} (hF : Continuous F) {B : ℝ}
    (h : ∀ g : SUN N, ‖(g : Mat N) - 1‖ ≤ s → |F g| ≤ B) : |∫ g, F g ∂stepM hN s| ≤ B := by
  rw [abs_le]
  constructor
  · rw [← stepM_const hN s (-B)]
    exact stepM_mono hN hs continuous_const hF fun g hg => (abs_le.1 (h g hg)).1
  · rw [← stepM_const hN s B]
    exact stepM_mono hN hs hF continuous_const fun g hg => (abs_le.1 (h g hg)).2

/-- The number of directions, `2N²`. -/
def nd (N : ℕ) : ℝ := (Fintype.card (Dir N) : ℝ)

theorem nd_pos (hN : N ≠ 0) : 0 < nd N := by
  have h : 0 < Fintype.card (Dir N) := by simp [Dir]; omega
  unfold nd
  exact_mod_cast h

/-- The average over the step of a function that is `s² q(ξ)` up to `B`, for a function `q` of the direction with a known sum. -/
theorem stepM_quadratic (hN : N ≠ 0) (s : ℝ) {F : SUN N → ℝ} (hF : Continuous F) {q : Mat N → ℝ} {S B : ℝ}
    (hq : ∀ h : SUN N, ∑ a : Dir N, q (rot h (xi a)) = S)
    (h : ∀ (k : Dir N × Bool) (h : SUN N), |F (h * el hN s k * h⁻¹) - s ^ 2 * q (rot h (xi k.1))| ≤ B) :
    |∫ g, F g ∂stepM hN s - s ^ 2 / nd N * S| ≤ B := by
  have hn := nd_pos hN
  have hc : (Fintype.card (Dir N × Bool) : ℝ) = 2 * nd N := by unfold nd; rw [Fintype.card_prod, Fintype.card_bool]; push_cast; ring
  have hc0 : 0 < (Fintype.card (Dir N × Bool) : ℝ) := by rw [hc]; positivity
  set c := (Fintype.card (Dir N × Bool) : ℝ) with hcdef
  have hint : ∀ k : Dir N × Bool, Integrable (fun x => F (x * el hN s k * x⁻¹)) (sunHaar N) := fun k =>
    integrable_cont _ (hF.comp (continuous_conj _))
  have hpt : ∀ x : SUN N, |c⁻¹ * ∑ k : Dir N × Bool, F (x * el hN s k * x⁻¹) - s ^ 2 / nd N * S| ≤ B := fun x => by
    have e1 : s ^ 2 / nd N * S = c⁻¹ * ∑ k : Dir N × Bool, s ^ 2 * q (rot x (xi k.1)) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      rw [← Finset.mul_sum, hq x, hc]
      push_cast
      field_simp
    rw [e1, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hc0), inv_mul_le_iff₀ hc0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h k x).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e2 : ∫ g, F g ∂stepM hN s - s ^ 2 / nd N * S =
      ∫ x, (c⁻¹ * ∑ k : Dir N × Bool, F (x * el hN s k * x⁻¹) - s ^ 2 / nd N * S) ∂sunHaar N := by
    rw [integral_stepM hN s hF, integral_sub ((integrable_finsetSum _ fun k _ => hint k).const_mul _) (integrable_const _),
      integral_const_mul, integral_finsetSum _ fun k _ => hint k, integral_const]
    simp [hcdef]
  rw [e2]
  have h1 := norm_integral_le_of_norm_le_const (μ := sunHaar N) (C := B)
    (f := fun x => c⁻¹ * ∑ k : Dir N × Bool, F (x * el hN s k * x⁻¹) - s ^ 2 / nd N * S)
    (Filter.Eventually.of_forall fun x => hpt x)
  simpa using h1

/-- A real-linear function on matrices bounded by `M`. -/
structure Lin (l : Mat N → ℝ) (M : ℝ) : Prop where
  add : ∀ H K, l (H + K) = l H + l K
  smul : ∀ (c : ℝ) (H : Mat N), l (c • H) = c * l H
  bd : ∀ H, |l H| ≤ M * ‖H‖

namespace Lin

variable {l : Mat N → ℝ} {M : ℝ}

theorem sub (h : Lin l M) (H K : Mat N) : l (H - K) = l H - l K := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ K, h.add, h.smul]; ring

theorem sum (h : Lin l M) {ι : Type*} (s : Finset ι) (H : ι → Mat N) : l (∑ a ∈ s, H a) = ∑ a ∈ s, l (H a) := by
  let L : Mat N →ₗ[ℝ] ℝ := { toFun := l, map_add' := h.add, map_smul' := fun c H => by rw [h.smul]; rfl }
  exact map_sum L H s

theorem continuous (h : Lin l M) : Continuous l := by
  rw [continuous_iff_continuousAt]
  intro H
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (g := fun K => M * ‖K - H‖) (fun K => ?_) ?_)
  · rw [Real.dist_eq, ← h.sub]; exact h.bd _
  · have : Continuous fun K : Mat N => M * ‖K - H‖ := continuous_const.mul (continuous_id.sub continuous_const).norm
    have h1 := this.tendsto H
    simpa using h1

end Lin

/-- `Re Tr (Q H)`. -/
def tr (Q H : Mat N) : ℝ := (Q * H).trace.re

theorem tr_eq_ip (Q H : Mat N) : tr Q H = ip Qᴴ H := by
  rw [ip_comm]; unfold tr ip; rw [conjTranspose_conjTranspose, trace_mul_comm]

theorem abs_tr_le (Q H : Mat N) : |tr Q H| ≤ ‖Q‖ * ‖H‖ := by
  rw [tr_eq_ip]; refine (abs_ip_le _ _).trans (le_of_eq ?_); rw [frobenius_norm_conjTranspose]

theorem lin_tr (Q : Mat N) : Lin (tr Q) ‖Q‖ where
  add H K := by rw [tr_eq_ip, ip_add_right, ← tr_eq_ip, ← tr_eq_ip]
  smul c H := by rw [tr_eq_ip, ip_smul_right, ← tr_eq_ip]
  bd := abs_tr_le Q

theorem continuous_coe_sub_one : Continuous fun g : SUN N => (g : Mat N) - 1 := continuous_subtype_val.sub continuous_const

/-- One step, split: `g − 1 = D + R` with `D = ± s ξ`, `‖D‖ ≤ s`, `‖R‖ ≤ s²`. -/
theorem step_split (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (k : Dir N × Bool) (h : SUN N) :
    ∃ R : Mat N, ((h * el hN s k * h⁻¹ : SUN N) : Mat N) - 1 = (if k.2 then s else -s) • rot h (xi k.1) + R ∧ ‖R‖ ≤ s ^ 2 := by
  refine ⟨((h * el hN s k * h⁻¹ : SUN N) : Mat N) - 1 - (if k.2 then s else -s) • rot h (xi k.1), by abel, ?_⟩
  rw [conj_el]
  refine (norm_exp_sub_one_sub_le (smul_mem_su (rot_mem h (xi_mem hN _)) _)).trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_dir_le hN s k h).trans (abs_of_nonneg hs).le) 2

theorem sign_sq (s : ℝ) (b : Bool) : (if b then s else -s) ^ 2 = s ^ 2 := by cases b <;> simp

/-- **The second moment of a step.** -/
theorem second_moment (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (Q : Mat N) {l : Mat N → ℝ} {M : ℝ} (hM : 0 ≤ M) (hl : Lin l M) :
    |∫ g : SUN N, tr Q ((g : Mat N) - 1) * l ((g : Mat N) - 1) ∂stepM hN s - s ^ 2 / nd N * l (pr Qᴴ)| ≤ 2 * ‖Q‖ * M * s ^ 3 := by
  refine stepM_quadratic hN s (((lin_tr Q).continuous.comp continuous_coe_sub_one).mul (hl.continuous.comp continuous_coe_sub_one))
    (q := fun H => tr Q H * l H) (fun h => ?_) fun k h => ?_
  · rw [← frame_sum_rot hN h, hl.sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hl.smul, tr_eq_ip]
  · obtain ⟨R, hR, hRn⟩ := step_split hN hs k h
    have hD := (norm_dir_le hN s k h).trans (abs_of_nonneg hs).le
    have hg := near_el hN hs k h
    set t := (if k.2 then s else -s) with ht
    set x := rot h (xi k.1) with hx
    have e : s ^ 2 * (tr Q x * l x) = tr Q (t • x) * l (t • x) := by
      rw [(lin_tr Q).smul, hl.smul, ← sign_sq s k.2, ← ht]; ring
    show |tr Q _ * l _ - s ^ 2 * (tr Q x * l x)| ≤ _
    rw [e]
    set G := ((h * el hN s k * h⁻¹ : SUN N) : Mat N) - 1 with hG
    have e2 : tr Q G * l G - tr Q (t • x) * l (t • x) = tr Q G * l R + tr Q R * l (t • x) := by
      have h1 : l G = l (t • x) + l R := by rw [hR, hl.add]
      have h2 : tr Q G = tr Q (t • x) + tr Q R := by rw [hR, (lin_tr Q).add]
      rw [h1, h2]; ring
    rw [e2]
    have hQ := norm_nonneg Q
    have b1 : |tr Q G * l R| ≤ (‖Q‖ * s) * (M * s ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul ((abs_tr_le Q G).trans (mul_le_mul_of_nonneg_left hg hQ))
        ((hl.bd R).trans (mul_le_mul_of_nonneg_left hRn hM)) (abs_nonneg _) (by positivity)
    have b2 : |tr Q R * l (t • x)| ≤ (‖Q‖ * s ^ 2) * (M * s) := by
      rw [abs_mul]
      exact mul_le_mul ((abs_tr_le Q R).trans (mul_le_mul_of_nonneg_left hRn hQ))
        ((hl.bd _).trans (mul_le_mul_of_nonneg_left hD hM)) (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    ring

theorem norm_br_le (X Y : Mat N) : ‖br X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  unfold br
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le X Y) (norm_mul_le Y X)).trans (le_of_eq ?_))
  ring

theorem continuous_br (X : Mat N) : Continuous fun g : SUN N => br X (g : Mat N) := by
  unfold br
  exact (continuous_const.mul continuous_subtype_val).sub (continuous_subtype_val.mul continuous_const)

/-- **The curvature seen by one step.** -/
theorem curvature_moment (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) {X : Mat N} (hX : X ∈ su N) :
    |∫ g : SUN N, ‖br X (g : Mat N)‖ ^ 2 ∂stepM hN s - s ^ 2 / nd N * (2 * N * ‖X‖ ^ 2)| ≤ 8 * ‖X‖ ^ 2 * s ^ 3 := by
  refine stepM_quadratic hN s ((continuous_br X).norm.pow 2) (q := fun H => ‖br X H‖ ^ 2) (fun h => curvature_sum_rot h hX) fun k h => ?_
  obtain ⟨R, hR, hRn⟩ := step_split hN hs k h
  have hD := (norm_dir_le hN s k h).trans (abs_of_nonneg hs).le
  have hg := near_el hN hs k h
  set t := (if k.2 then s else -s) with ht
  set x := rot h (xi k.1) with hx
  have hXn := norm_nonneg X
  have e : s ^ 2 * ‖br X x‖ ^ 2 = ‖br X (t • x)‖ ^ 2 := by
    have : br X (t • x) = t • br X x := by unfold br; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ht, sign_sq]
  show |‖br X _‖ ^ 2 - s ^ 2 * ‖br X x‖ ^ 2| ≤ _
  rw [e]
  have e1 : br X ((h * el hN s k * h⁻¹ : SUN N) : Mat N) = br X (((h * el hN s k * h⁻¹ : SUN N) : Mat N) - 1) := by
    unfold br; rw [mul_sub, sub_mul, mul_one, one_mul]; abel
  rw [e1]
  set G := ((h * el hN s k * h⁻¹ : SUN N) : Mat N) - 1 with hG
  have e2 : br X G - br X (t • x) = br X R := by rw [hR]; unfold br; rw [mul_add, add_mul]; abel
  have b1 : |‖br X G‖ - ‖br X (t • x)‖| ≤ 2 * ‖X‖ * s ^ 2 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [e2]
    exact (norm_br_le X R).trans (mul_le_mul_of_nonneg_left hRn (by positivity))
  have b2 : ‖br X G‖ ≤ 2 * ‖X‖ * s := (norm_br_le X G).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have b3 : ‖br X (t • x)‖ ≤ 2 * ‖X‖ * s := (norm_br_le X _).trans (mul_le_mul_of_nonneg_left hD (by positivity))
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul (add_le_add b2 b3) b1 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

end RH.CurvatureGap

end
