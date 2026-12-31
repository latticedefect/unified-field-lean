import Vendor.Whole.Dec31.CurvatureGap.Walk

/-!
# One step shrinks every slope: the curvature against the pull of the action, the estimates

`Slope f a`: along every one-parameter arc `u e^X` of the group, `f` moves by at most `a ‖X‖`.

The three statements are in `OneStep.lean`; the estimates behind them are here.

* **`walk_slope`**: if `f` has slope `a` and smoothness `M ≥ a`, and `A` moves matrices by at most `k` (`OpBd`), one step of the walk has slope
  `a (1 − (s²/8N²)(N/2 − k)) + C s³ M`. The walk started at `u e^X` is compared with the walk started at `u` with the steps carried by parallel
  transport, `g ↦ e^{−X/2} g e^{X/2}`; the step does not see that change of frame (`stepM_conj`). The two ends then differ by
  `½ (g⁻¹ X g + X)`, shorter than `X` by the curvature. That is the `N/2`. The two acceptances differ by the second derivative of the action
  along `X`, at most `k ‖X‖`. (Remark: for a commuting group `g⁻¹ X g = X` and the first gain is zero.)
* **`walk_compare`**: two actions `A`, `B` move one step by at most `(s²/8N²) a ‖A − B‖ + C s³ M`.
* **`walk_inv`**: the walk keeps the law with density `e^{Re Tr (A u)}` exactly.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Matrix NormedSpace RH.SpectralWeight Real
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {f : Mat N → ℝ} {f' : Mat N → Mat N → ℝ} {M : ℝ}

/-- The slope along the arcs of the group. -/
def Slope (f : Mat N → ℝ) (a : ℝ) : Prop :=
  ∀ (u : SUN N) (X : Mat N) (hX : X ∈ su N), |f ((u * ex hX : SUN N) : Mat N) - f (u : Mat N)| ≤ a * ‖X‖

/-- `A` moves matrices by at most the factor `k`, on both sides. -/
structure OpBd (A : Mat N) (k : ℝ) : Prop where
  left : ∀ X : Mat N, ‖A * X‖ ≤ k * ‖X‖
  right : ∀ X : Mat N, ‖X * A‖ ≤ k * ‖X‖

theorem le_of_small {x b c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → x ≤ b + c * t) : x ≤ b := by
  by_contra hx
  push Not at hx
  have hp : 0 < (x - b) / (2 * (c + 1)) := div_pos (by linarith) (by linarith)
  have h1 := h (min 1 ((x - b) / (2 * (c + 1)))) (lt_min one_pos hp) (min_le_left _ _)
  have h2 : c * min 1 ((x - b) / (2 * (c + 1))) ≤ c * ((x - b) / (2 * (c + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc
  have h3 : (c + 1) * ((x - b) / (2 * (c + 1))) = (x - b) / 2 := by field_simp
  nlinarith

/-- The derivative at `u`, read in the frame of the group. -/
theorem Smooth.lin (h : Smooth f f' M) (u : SUN N) : Lin (fun H => f' (u : Mat N) ((u : Mat N) * H)) M where
  add H K := by rw [mul_add, h.add _ (coe_mem_dom u)]
  smul c H := by rw [mul_smul_comm, h.smul _ (coe_mem_dom u)]
  bd H := by have := h.bd _ (coe_mem_dom u) ((u : Mat N) * H); rwa [norm_unitary_mul] at this

theorem Smooth.taylor_coe (h : Smooth f f' M) (hM : 0 ≤ M) (u g : SUN N) :
    |f ((u * g : SUN N) : Mat N) - f (u : Mat N) - f' (u : Mat N) ((u : Mat N) * ((g : Mat N) - 1))| ≤ M * ‖(g : Mat N) - 1‖ ^ 2 := by
  have h1 := h.taylor hM (coe_mem_dom u) (coe_mem_dom (u * g))
  have e : ((u * g : SUN N) : Mat N) - u = (u : Mat N) * ((g : Mat N) - 1) := by rw [Submonoid.coe_mul, mul_sub, mul_one]
  rwa [e, norm_unitary_mul] at h1

/-- **The derivative along the group is bounded by the slope.** -/
theorem Smooth.der_slope (h : Smooth f f' M) (hM : 0 ≤ M) {a : ℝ} (hs : Slope f a) (u : SUN N) {Y : Mat N} (hY : Y ∈ su N) :
    |f' (u : Mat N) ((u : Mat N) * Y)| ≤ a * ‖Y‖ := by
  refine le_of_small (c := 2 * M * ‖Y‖ ^ 2) (by positivity) fun t ht _ => ?_
  have hl := h.lin u
  have hty := smul_mem_su hY t
  have n1 : ‖t • Y‖ = t * ‖Y‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  have b1 := hs u _ hty
  have b2 := h.taylor_coe hM u (ex hty)
  have b3 := hl.bd (exp (t • Y) - 1 - t • Y)
  have c1 : ‖((ex hty : SUN N) : Mat N) - 1‖ ≤ t * ‖Y‖ := by rw [← n1]; exact norm_exp_sub_one_le hty
  have c2 : ‖exp (t • Y) - 1 - t • Y‖ ≤ (t * ‖Y‖) ^ 2 := by rw [← n1]; exact norm_exp_sub_one_sub_le hty
  have b2' := b2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) c1 2) hM)
  have b3' := b3.trans (mul_le_mul_of_nonneg_left c2 hM)
  rw [hl.sub, hl.smul] at b3'
  rw [n1] at b1
  have e : ((ex hty : SUN N) : Mat N) = exp (t • Y) := rfl
  rw [e] at b2'
  have key : t * |f' (u : Mat N) ((u : Mat N) * Y)| ≤ t * (a * ‖Y‖ + 2 * M * ‖Y‖ ^ 2 * t) := by
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
    have h1 := abs_le.1 b1
    have h2 := abs_le.1 b2'
    have h3 := abs_le.1 b3'
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  exact le_of_mul_le_mul_left key ht

/-! ## Two walks, carried along -/

theorem half_mem {X : Mat N} (hX : X ∈ su N) : (1 / 2 : ℝ) • X ∈ su N := smul_mem_su hX _

theorem ex_half_sq {X : Mat N} (hX : X ∈ su N) : ex (half_mem hX) * ex (half_mem hX) = ex hX := by
  apply Subtype.ext
  show exp ((1 / 2 : ℝ) • X) * exp ((1 / 2 : ℝ) • X) = exp X
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  norm_num

/-- The arithmetic of the first two terms. -/
theorem t12_arith {a M x y b p α s T1 T2 : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hx : 0 ≤ x) (hs : 0 ≤ s) (hα : 0 ≤ α) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : 1 / 2 - 1 / 4 * (α * s) ≤ p) (hy : y ^ 2 + 1 / 4 * b ^ 2 = x ^ 2) (hbs : b ≤ 2 * x * s)
    (h1 : |T1| ≤ a * x) (h2 : |T2| ≤ a * y + 2 * M * x ^ 2) :
    x * |(1 - p) * T1 + p * T2| ≤ a * x ^ 2 - a / 16 * b ^ 2 + a * α / 8 * s ^ 3 * x ^ 2 + 2 * M * x ^ 3 := by
  have hxy : x * y ≤ x ^ 2 - 1 / 8 * b ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hb2 : b ^ 2 ≤ 4 * x ^ 2 * s ^ 2 := by nlinarith [mul_self_le_mul_self hb hbs]
  have h3 : |(1 - p) * T1 + p * T2| ≤ (1 - p) * (a * x) + p * (a * y + 2 * M * x ^ 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hp0)
  have h4 := mul_le_mul_of_nonneg_left h3 hx
  have h5 : p * a * (x * y) ≤ p * a * (x ^ 2 - 1 / 8 * b ^ 2) := mul_le_mul_of_nonneg_left hxy (by positivity)
  have h6 : p * (M * x ^ 3) ≤ 1 * (M * x ^ 3) := mul_le_mul_of_nonneg_right hp1 (by positivity)
  have h7 : (1 / 2 - 1 / 4 * (α * s)) * (a * b ^ 2) ≤ p * (a * b ^ 2) := mul_le_mul_of_nonneg_right hp (by positivity)
  have h8 : a * α * s * b ^ 2 ≤ a * α * s * (4 * x ^ 2 * s ^ 2) := mul_le_mul_of_nonneg_left hb2 (by positivity)
  nlinarith

/-- The arithmetic of the third term. -/
theorem t3_arith {M x s α d τ w0 w1 p0 p1 ψ0 ψ1 l : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hα : 0 ≤ α)
    (hd : w1 - w0 = d) (hdt : |d - τ| ≤ α * x ^ 2 * s) (hτ : |τ| ≤ α * x * s) (hw0 : |w0| ≤ α * s)
    (hp1 : |p1 - p0| ≤ 1 / 4 * |w1 - w0|) (hp2 : |p1 - p0 - 1 / 4 * (w1 - w0)| ≤ 1 / 4 * (|w1| + |w0|) * |w1 - w0|)
    (hψ : |ψ1 - ψ0| ≤ 2 * M * x) (hψ0 : |ψ0| ≤ M * s) (hl : |ψ0 - l| ≤ M * s ^ 2) :
    |(p1 - p0) * ψ1 - 1 / 4 * (τ * l)| ≤ M * x * s ^ 3 * (2 * α ^ 2 + α / 4) + 5 / 4 * α * M * x ^ 2 := by
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hd1 : |d| ≤ 2 * α * x * s := by
    have h1 : |d| ≤ |d - τ| + |τ| := by have := abs_add_le (d - τ) τ; simpa using this
    have h2 : α * x ^ 2 * s ≤ α * x * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hα) hs
    linarith
  have hw1 : |w1| ≤ 3 * α * s := by
    have h1 : |w1| ≤ |w1 - w0| + |w0| := by have := abs_add_le (w1 - w0) w0; simpa using this
    rw [hd] at h1
    have h2 : α * s * x ≤ α * s * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
    nlinarith
  rw [hd] at hp1 hp2
  have e : (p1 - p0) * ψ1 - 1 / 4 * (τ * l) =
      (p1 - p0) * (ψ1 - ψ0) + (p1 - p0 - 1 / 4 * d) * ψ0 + 1 / 4 * ((d - τ) * ψ0) + 1 / 4 * (τ * (ψ0 - l)) := by ring
  have b1 : |(p1 - p0) * (ψ1 - ψ0)| ≤ 1 / 4 * (2 * α * x * s) * (2 * M * x) := abs_mul_le_mul (hp1.trans (by linarith)) hψ
  have b2 : |(p1 - p0 - 1 / 4 * d) * ψ0| ≤ 1 / 4 * (4 * α * s) * (2 * α * x * s) * (M * s) := by
    refine abs_mul_le_mul (hp2.trans ?_) hψ0
    exact mul_le_mul (by linarith) hd1 (abs_nonneg _) (by positivity)
  have b3 : |1 / 4 * ((d - τ) * ψ0)| ≤ 1 / 4 * (α * x ^ 2 * s * (M * s)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_mul hdt hψ0) (by norm_num)
  have b4 : |1 / 4 * (τ * (ψ0 - l))| ≤ 1 / 4 * (α * x * s * (M * s ^ 2)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_mul hτ hl) (by norm_num)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add3_le b1 b2 b3) b4).trans ?_)
  have c1 : α * M * x ^ 2 * s ≤ α * M * x ^ 2 * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have c2 : α * M * x ^ 2 * s ^ 2 ≤ α * M * x ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hs hs1) (by positivity)
  nlinarith

/-- The matrix that the action pulls with along `X`: `½ (A u X + X A u)`. -/
def pull (A : Mat N) (u : SUN N) (X : Mat N) : Mat N := A * u * ((1 / 2 : ℝ) • X) + (1 / 2 : ℝ) • X * (A * u)

theorem norm_half (X : Mat N) : ‖(1 / 2 : ℝ) • X‖ = 1 / 2 * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]

theorem norm_pull_le {A : Mat N} {k : ℝ} (hA : OpBd A k) (u : SUN N) (X : Mat N) : ‖pull A u X‖ ≤ k * ‖X‖ := by
  have h1 : ‖A * (u : Mat N) * ((1 / 2 : ℝ) • X)‖ ≤ k * (1 / 2 * ‖X‖) := by
    rw [mul_assoc, ← norm_half]; refine (hA.left _).trans (le_of_eq ?_); rw [norm_unitary_mul]
  have h2 : ‖(1 / 2 : ℝ) • X * (A * (u : Mat N))‖ ≤ k * (1 / 2 * ‖X‖) := by
    rw [← mul_assoc, norm_mul_unitary, ← norm_half]; exact hA.right _
  exact (norm_add_le _ _).trans (by linarith)

theorem opBd_norm (A : Mat N) : OpBd A ‖A‖ := ⟨fun X => norm_mul_le A X, fun X => (norm_mul_le X A).trans (le_of_eq (mul_comm _ _))⟩

theorem norm_br_rot (X : Mat N) (g : SUN N) : ‖rot g⁻¹ X - X‖ = ‖br X (g : Mat N)‖ := by
  have e : br X (g : Mat N) = (g : Mat N) * (rot g⁻¹ X - X) := by
    unfold br rot
    rw [coe_inv, conjTranspose_conjTranspose, mul_sub, ← mul_assoc, ← mul_assoc, coe_mul_star, one_mul]
  rw [e, norm_unitary_mul]

/-- **The two ends after one carried step**: shorter by the curvature. -/
theorem ends_le (h : Smooth f f' M) (hM : 0 ≤ M) {a : ℝ} (hs : Slope f a) (u g : SUN N) {X : Mat N} (hX : X ∈ su N) :
    ∃ y : ℝ, y ^ 2 + 1 / 4 * ‖br X (g : Mat N)‖ ^ 2 = ‖X‖ ^ 2 ∧
      |f ((u * ex (half_mem hX) * g * ex (half_mem hX) : SUN N) : Mat N) - f ((u * g : SUN N) : Mat N)| ≤ a * y + 2 * M * ‖X‖ ^ 2 := by
  have hX' := rot_mem g⁻¹ hX
  have hsum : (1 / 2 : ℝ) • rot g⁻¹ X + (1 / 2 : ℝ) • X ∈ su N := (su N).add_mem (half_mem hX') (half_mem hX)
  refine ⟨‖(1 / 2 : ℝ) • rot g⁻¹ X + (1 / 2 : ℝ) • X‖, ?_, ?_⟩
  · have h1 := parallelogram ((1 / 2 : ℝ) • rot g⁻¹ X) ((1 / 2 : ℝ) • X)
    rw [← smul_sub, norm_half, norm_half, norm_half, norm_rot, norm_br_rot] at h1
    linarith
  · have e : ((u * ex (half_mem hX) * g * ex (half_mem hX) : SUN N) : Mat N) =
        ((u * g : SUN N) : Mat N) * (exp ((1 / 2 : ℝ) • rot g⁻¹ X) * exp ((1 / 2 : ℝ) • X)) := by
      have e1 : exp ((1 / 2 : ℝ) • rot g⁻¹ X) = (g : Mat N)ᴴ * exp ((1 / 2 : ℝ) • X) * (g : Mat N) := by
        have : (1 / 2 : ℝ) • rot g⁻¹ X = rot g⁻¹ ((1 / 2 : ℝ) • X) := by unfold rot; rw [mul_smul_comm, smul_mul_assoc]
        rw [this, ← rot_exp]; unfold rot; rw [coe_inv, conjTranspose_conjTranspose]
      rw [e1]
      simp only [Submonoid.coe_mul, coe_ex]
      rw [show (u : Mat N) * (g : Mat N) * ((g : Mat N)ᴴ * exp ((1 / 2 : ℝ) • X) * (g : Mat N) * exp ((1 / 2 : ℝ) • X)) =
        (u : Mat N) * ((g : Mat N) * (g : Mat N)ᴴ) * exp ((1 / 2 : ℝ) • X) * (g : Mat N) * exp ((1 / 2 : ℝ) • X) by noncomm_ring,
        coe_mul_star, mul_one]
    have b1 := hs (u * g) _ hsum
    have b2 := h.diff_le (coe_mem_dom (u * g * ex hsum)) (coe_mem_dom (u * ex (half_mem hX) * g * ex (half_mem hX)))
    have b3 : ‖((u * ex (half_mem hX) * g * ex (half_mem hX) : SUN N) : Mat N) - ((u * g * ex hsum : SUN N) : Mat N)‖ ≤ 2 * ‖X‖ ^ 2 := by
      have e3 : ((u * g * ex hsum : SUN N) : Mat N) =
          ((u * g : SUN N) : Mat N) * exp ((1 / 2 : ℝ) • rot g⁻¹ X + (1 / 2 : ℝ) • X) := rfl
      rw [e, e3, ← mul_sub, norm_unitary_mul]
      refine (norm_exp_mul_exp_sub_le (half_mem hX') (half_mem hX)).trans ?_
      have n1 : ‖(1 / 2 : ℝ) • rot g⁻¹ X + (1 / 2 : ℝ) • X‖ ≤ ‖X‖ :=
        (norm_add_le _ _).trans (by rw [norm_half, norm_half, norm_rot]; linarith)
      have n2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
      rw [norm_half, norm_half, norm_rot]
      nlinarith [norm_nonneg X]
    have b4 := b2.trans (mul_le_mul_of_nonneg_left b3 hM)
    refine (abs_sub_le _ (f ((u * g * ex hsum : SUN N) : Mat N)) _).trans ?_
    linarith

/-- What the carried step gains, against the pull. -/
theorem gain_carried (A : Mat N) (u g : SUN N) {X : Mat N} (hX : X ∈ su N) {s : ℝ} (hg : ‖(g : Mat N) - 1‖ ≤ s) :
    |tr A (((u * ex (half_mem hX) * g * ex (half_mem hX) : SUN N) : Mat N) - ((u * ex (half_mem hX) * ex (half_mem hX) : SUN N) : Mat N)) -
      gain A (u : Mat N) g - tr (pull A u X) ((g : Mat N) - 1)| ≤ ‖A‖ * ‖X‖ ^ 2 * s := by
  set P := (1 / 2 : ℝ) • X with hP
  set p := exp P - 1 with hp
  set G := (g : Mat N) - 1 with hG
  have hq : ((ex (half_mem hX) : SUN N) : Mat N) = 1 + p := by rw [coe_ex, hp]; abel
  have hgg : (g : Mat N) = 1 + G := by rw [hG]; abel
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hg
  have e1 : tr (pull A u X) G = tr A ((u : Mat N) * (P * G + G * P)) := by
    unfold tr pull
    rw [add_mul, trace_add, mul_add, mul_add, trace_add]
    congr 2
    · congr 1; rw [← hP]; noncomm_ring
    · rw [← hP, mul_assoc, trace_mul_comm]; congr 1; noncomm_ring
  have e2 : tr A (((u * ex (half_mem hX) * g * ex (half_mem hX) : SUN N) : Mat N) -
      ((u * ex (half_mem hX) * ex (half_mem hX) : SUN N) : Mat N)) - gain A (u : Mat N) g - tr (pull A u X) G =
      tr A ((u : Mat N) * ((p - P) * G + G * (p - P) + p * G * p)) := by
    rw [e1]
    unfold gain
    rw [← (lin_tr A).sub, ← (lin_tr A).sub]
    congr 1
    simp only [Submonoid.coe_mul]
    rw [hq, ← hG, hgg]
    noncomm_ring
  rw [e2]
  refine (abs_tr_le _ _).trans ?_
  rw [norm_unitary_mul, mul_assoc ‖A‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg A)
  have n1 : ‖p‖ ≤ 1 / 2 * ‖X‖ := (norm_exp_sub_one_le (half_mem hX)).trans (norm_half X).le
  have n2 : ‖p - P‖ ≤ (1 / 2 * ‖X‖) ^ 2 := by
    have := norm_exp_sub_one_sub_le (half_mem hX); rwa [norm_half] at this
  have hXn := norm_nonneg X
  have m1 : ‖(p - P) * G‖ ≤ (1 / 2 * ‖X‖) ^ 2 * s := (norm_mul_le _ _).trans (mul_le_mul n2 hg (norm_nonneg G) (by positivity))
  have m2 : ‖G * (p - P)‖ ≤ s * (1 / 2 * ‖X‖) ^ 2 := (norm_mul_le _ _).trans (mul_le_mul hg n2 (norm_nonneg (p - P)) hs0)
  have m3 : ‖p * G * p‖ ≤ 1 / 2 * ‖X‖ * s * (1 / 2 * ‖X‖) :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul n1 hg (norm_nonneg G) (by positivity))) n1 (norm_nonneg p)
      (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add m1 m2)) m3).trans ?_)
  nlinarith [mul_nonneg (sq_nonneg ‖X‖) hs0]

end RH.CurvatureGap

end
