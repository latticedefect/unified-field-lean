import Vendor.Whole.Dec29.FractalFabric.Turn
import Vendor.Whole.Dec29.FractalFabric.Axis

/-!
# Pushing the turn to `±1` hardly changes the charge

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

`Loop c P lam`: a path of unit slices with the turn `P`, each slice within `lam x` of the first at `x`.

* `curl_tilt`: the curl of a field tilted towards another.
* `size_le_reg`: what a path costs at a site, when it follows `c` up to `lam`.
* **`stage_one`**: the turn is pushed to `±1` outside a layer, the slices with it.
* **`stage_two`**: the path is moved to any other path near the first slice with the same turn.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset

section tilt

variable {A ι : Type*} [AddCommGroup A] (e : ι → A)

/-- Two fields are within `a` at `x` and one step on. -/
def Close (a : ℝ) (X Y : A → ι → Q) (x : A) : Prop := (∀ κ, ‖X x κ - Y x κ‖ ≤ a) ∧ ∀ μ κ, ‖X (x + e μ) κ - Y (x + e μ) κ‖ ≤ a

lemma Close.nonneg {a : ℝ} {X Y : A → ι → Q} {x : A} (h : Close e a X Y x) (κ : ι) : 0 ≤ a := (norm_nonneg _).trans (h.1 κ)

lemma curl_tilt {U Z Z₀ : A → ι → Q} {a b τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {x : A} (ha : Close e a U Z₀ x) (hb : Close e b Z Z₀ x) (μ ν : ι) :
    ‖curl e (fun x κ => U x κ + τ • (Z x κ - Z₀ x κ)) μ ν x‖ ≤ ‖curl e U μ ν x‖ + ‖curl e Z μ ν x‖ + ‖curl e Z₀ μ ν x‖ + (4 * (a * b) + 2 * (b * b)) := by
  have a0 := ha.nonneg e μ
  have b0 := hb.nonneg e μ
  have id : curl e (fun x κ => U x κ + τ • (Z x κ - Z₀ x κ)) μ ν x = curl e U μ ν x + τ • (curl e Z μ ν x - curl e Z₀ μ ν x) +
      τ • (((U x μ - Z₀ x μ) * (Z (x + e μ) ν - Z₀ (x + e μ) ν) - (U x ν - Z₀ x ν) * (Z (x + e ν) μ - Z₀ (x + e ν) μ)) + ((Z x μ - Z₀ x μ) * (U (x + e μ) ν - Z₀ (x + e μ) ν) - (Z x ν - Z₀ x ν) * (U (x + e ν) μ - Z₀ (x + e ν) μ))) -
      (τ * (1 - τ)) • ((Z x μ - Z₀ x μ) * (Z (x + e μ) ν - Z₀ (x + e μ) ν) - (Z x ν - Z₀ x ν) * (Z (x + e ν) μ - Z₀ (x + e ν) μ)) := by
    unfold curl
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, smul_smul]
    module
  have p : ∀ X Y : Q, ∀ c d : ℝ, ‖X‖ ≤ c → ‖Y‖ ≤ d → 0 ≤ c → ‖X * Y‖ ≤ c * d := fun X Y c d h h' hc => by rw [norm_mul]; exact mul_le_mul h h' (norm_nonneg _) hc
  have q : ∀ X Y : Q, ∀ c d : ℝ, ‖X‖ ≤ c → ‖Y‖ ≤ d → ‖X - Y‖ ≤ c + d := fun X Y c d h h' => (norm_sub_le _ _).trans (add_le_add h h')
  have sm : ∀ (X : Q) (t c : ℝ), 0 ≤ t → t ≤ 1 → ‖X‖ ≤ c → ‖t • X‖ ≤ c := fun X t c h h' hX => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h]
    exact (mul_le_of_le_one_left (norm_nonneg _) h').trans hX
  have w1 := q _ _ _ _ (p _ _ _ _ (ha.1 μ) (hb.2 μ ν) a0) (p _ _ _ _ (ha.1 ν) (hb.2 ν μ) a0)
  have w2 := q _ _ _ _ (p _ _ _ _ (hb.1 μ) (ha.2 μ ν) b0) (p _ _ _ _ (hb.1 ν) (ha.2 ν μ) b0)
  have w3 := q _ _ _ _ (p _ _ _ _ (hb.1 μ) (hb.2 μ ν) b0) (p _ _ _ _ (hb.1 ν) (hb.2 ν μ) b0)
  have k1 := sm _ τ _ h0 h1 (q _ _ _ _ (le_refl ‖curl e Z μ ν x‖) (le_refl ‖curl e Z₀ μ ν x‖))
  have k2 := sm _ τ _ h0 h1 ((norm_add_le _ _).trans (add_le_add w1 w2))
  have k3 := sm _ (τ * (1 - τ)) _ (mul_nonneg h0 (sub_nonneg.2 h1)) (mul_le_one₀ h1 (sub_nonneg.2 h1) (by linarith)) w3
  rw [id]
  refine (q _ _ _ _ ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl k1)) k2)) k3).trans_eq ?_
  ring

end tilt

section loop

variable {T : Type*} [AddCommGroup T] [Fintype T] (s : Fin 3 → T) {L : ℕ} [NeZero L]

/-- **A path of unit slices with a turn**, each slice near the first. -/
structure Loop (L : ℕ) (c : ℕ → T → Fin 3 → Q) (P : T → Q) (lam : T → ℝ) (Λ : ℝ) : Prop where
  cu : ∀ t x k, ‖c t x k‖ = 1
  pu : ∀ x, ‖P x‖ = 1
  close : c L = gauge s P (c 0)
  near : ∀ t ≤ L, ∀ x k, ‖c t x k - c 0 x k‖ ≤ lam x
  small : ∀ x, lam x ≤ Λ

/-- The nearness at a place and one step on. -/
def wide (lam : T → ℝ) (x : T) : ℝ := lam x + ∑ k, lam (x + s k)

/-- The curl of the first slice, its square. -/
def first (c : ℕ → T → Fin 3 → Q) (x : T) : ℝ := ∑ i, ∑ j, ‖curl s (c 0) i j x‖ ^ 2

/-- What bounds the cost at a site of every path that follows `c`. -/
def reg (κ : ℝ) (c : ℕ → T → Fin 3 → Q) (P : T → Q) (lam : T → ℝ) (z : T × ZMod L) : ℝ :=
  3 * size (stT s L) (fld c P) z ^ 2 + 27 * κ ^ 2 * (first s c z.1 + wide s lam z.1 ^ 4 + wide s lam z.1 ^ 2 / (L : ℝ) ^ 2)

omit [Fintype T] in
lemma lam_wide {lam : T → ℝ} (h0 : ∀ x, 0 ≤ lam x) (x : T) : lam x ≤ wide s lam x ∧ ∀ k, lam (x + s k) ≤ wide s lam x :=
  ⟨le_add_of_nonneg_right (sum_nonneg fun k _ => h0 _), fun k => (single_le_sum (f := fun k => lam (x + s k)) (fun k _ => h0 _) (mem_univ k)).trans (le_add_of_nonneg_left (h0 x))⟩

omit [Fintype T] in
lemma wide_nonneg {lam : T → ℝ} (h0 : ∀ x, 0 ≤ lam x) (x : T) : 0 ≤ wide s lam x := (h0 x).trans (lam_wide s h0 x).1

omit [Fintype T] in
lemma close_of {lam : T → ℝ} (h0 : ∀ x, 0 ≤ lam x) {κ : ℝ} (hκ : 0 ≤ κ) {X Y : T → Fin 3 → Q} (h : ∀ x k, ‖X x k - Y x k‖ ≤ κ * lam x) (x : T) : Close s (κ * wide s lam x) X Y x :=
  ⟨fun k => (h x k).trans (mul_le_mul_of_nonneg_left (lam_wide s h0 x).1 hκ), fun i k => (h _ k).trans (mul_le_mul_of_nonneg_left ((lam_wide s h0 x).2 i) hκ)⟩

/-- **What a path costs at a site, when it follows `c`.** -/
lemma size_le_reg {c d : ℕ → T → Fin 3 → Q} {P m : T → Q} {lam : T → ℝ} (h0 : ∀ x, 0 ≤ lam x) (hP : ∀ x, ‖P x‖ = 1) (hc : c L = gauge s P (c 0)) (hm0 : ∀ x, m x ≠ 0) (hm : ∀ x, ‖m x‖ ≤ 1) (hd : d L = gauge s m (d 0))
    {κ : ℝ} (hκ : 0 ≤ κ) (h1 : ∀ t ≤ L, ∀ i j x, ‖curl s (d t) i j x‖ ≤ ‖curl s (c t) i j x‖ + κ * ‖curl s (c 0) i j x‖ + κ * wide s lam x ^ 2)
    (h2 : ∀ t < L, ∀ x k, ‖d t x k - d (t + 1) x k‖ ≤ ‖c t x k - c (t + 1) x k‖ + κ * (wide s lam x / L)) (z : T × ZMod L) :
    size (stT s L) (fld d m) z ^ 2 ≤ reg s κ c P lam z := by
  have hw := wide_nonneg s h0 z.1
  have ht : z.2.val < L := ZMod.val_lt _
  unfold reg
  rw [size_fld s hm0 hd, size_fld s (fun x => ne_of_unit (hP x)) hc]
  have sq3 : ∀ a b c d : ℝ, 0 ≤ d → d ≤ a + b + c → d ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c d h0 h => by
    have := pow_le_pow_left₀ h0 h 2
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have sq2 : ∀ a b d : ℝ, 0 ≤ d → d ≤ a + b → d ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b d h0 h => by
    have := pow_le_pow_left₀ h0 h 2
    nlinarith [sq_nonneg (a - b)]
  have k1 : ∑ i, ∑ j, ‖curl s (d z.2.val) i j z.1‖ ^ 2 ≤ 3 * ∑ i, ∑ j, ‖curl s (c z.2.val) i j z.1‖ ^ 2 + 3 * κ ^ 2 * first s c z.1 + 27 * κ ^ 2 * wide s lam z.1 ^ 4 := by
    calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (3 * ‖curl s (c z.2.val) i j z.1‖ ^ 2 + 3 * (κ * ‖curl s (c 0) i j z.1‖) ^ 2 + 3 * (κ * wide s lam z.1 ^ 2) ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => sq3 _ _ _ _ (norm_nonneg _) (h1 _ ht.le i j z.1)
      _ = _ := by
          unfold first
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_sum]; push_cast; ring
  have k2 : ∑ k, ‖(d z.2.val z.1 k - d (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then m (z.1 + s k) else 1)‖ ^ 2 ≤
      2 * ∑ k, ‖(c z.2.val z.1 k - c (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then P (z.1 + s k) else 1)‖ ^ 2 + 6 * κ ^ 2 * (wide s lam z.1 ^ 2 / (L : ℝ) ^ 2) := by
    calc _ ≤ ∑ k : Fin 3, (2 * ‖(c z.2.val z.1 k - c (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then P (z.1 + s k) else 1)‖ ^ 2 + 2 * (κ * (wide s lam z.1 / L)) ^ 2) := by
          refine sum_le_sum fun k _ => ?_
          have e1 : ‖(c z.2.val z.1 k - c (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then P (z.1 + s k) else 1)‖ = ‖c z.2.val z.1 k - c (z.2.val + 1) z.1 k‖ := by
            rw [norm_mul]; split_ifs
            · rw [hP, mul_one]
            · rw [norm_one, mul_one]
          have e2 : ‖(d z.2.val z.1 k - d (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then m (z.1 + s k) else 1)‖ ≤ ‖d z.2.val z.1 k - d (z.2.val + 1) z.1 k‖ := by
            rw [norm_mul]
            refine mul_le_of_le_one_right (norm_nonneg _) ?_
            split_ifs
            · exact hm _
            · rw [norm_one]
          rw [e1]
          exact sq2 _ _ _ (norm_nonneg _) (e2.trans (h2 _ ht z.1 k))
      _ = _ := by
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, div_pow, ← mul_sum]; push_cast; ring
  have n1 : 0 ≤ first s c z.1 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have n2 : 0 ≤ wide s lam z.1 ^ 2 / (L : ℝ) ^ 2 := by positivity
  have n3 : 0 ≤ ∑ k, ‖(c z.2.val z.1 k - c (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then P (z.1 + s k) else 1)‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n4 : 0 ≤ κ ^ 2 * first s c z.1 := by positivity
  have n5 : 0 ≤ κ ^ 2 * (wide s lam z.1 ^ 2 / (L : ℝ) ^ 2) := by positivity
  linarith

/-- The speed of a changing frame. -/
lemma gauge_deriv {m : ℝ → T → Q} {dm : T → Q} {r : ℝ} (hm : ∀ x, HasDerivAt (fun r => m r x) (dm x) r) (hm0 : ∀ x, m r x ≠ 0) (A : T → Fin 3 → Q) (x : T) (k : Fin 3) :
    HasDerivAt (fun r => gauge s (m r) A x k) ((dm x * A x k - gauge s (m r) A x k * dm (x + s k)) * (m r (x + s k))⁻¹) r := by
  have hi : HasDerivAt (fun r => (m r (x + s k))⁻¹) (-((m r (x + s k))⁻¹ * dm (x + s k) * (m r (x + s k))⁻¹)) r := by
    refine ((hasFDerivAt_inv' (𝕜 := ℝ) (hm0 (x + s k))).comp_hasDerivAt r (hm (x + s k))).congr_deriv ?_
    simp [ContinuousLinearMap.mulLeftRight_apply]
  refine (((hm x).mul_const (A x k)).fun_mul hi).congr_deriv ?_
  unfold gauge; noncomm_ring

variable {c : ℕ → T → Fin 3 → Q} {P : T → Q} {lam : T → ℝ} {Λ : ℝ}

/-- The turn, part of the way to `±1`. -/
def mr (P : T → Q) (r : ℝ) : T → Q := fun x => (1 - r) • P x + r • rho (P x)

variable (L) in
/-- The slices, part of the way. -/
def cr (c : ℕ → T → Fin 3 → Q) (P : T → Q) (r : ℝ) : ℕ → T → Fin 3 → Q := fun t x k => c t x k + ((t : ℝ) / L) • (gauge s (mr P r) (c 0) x k - c L x k)

section one

variable (h : Loop s L c P lam Λ)
include h

omit [Fintype T] in
lemma Loop.lam_nonneg (x : T) : 0 ≤ lam x := (norm_nonneg _).trans (h.near 0 (Nat.zero_le _) x 0)

omit [Fintype T] [NeZero L] in
lemma Loop.turn (x : T) (k : Fin 3) : ‖P x * c 0 x k - c 0 x k * P (x + s k)‖ ≤ lam x := by
  have h1 : P x * c 0 x k - c 0 x k * P (x + s k) = (c L x k - c 0 x k) * P (x + s k) := by
    rw [h.close]; unfold gauge
    rw [sub_mul, mul_assoc (P x * c 0 x k), inv_mul_cancel₀ (ne_of_unit (h.pu _)), mul_one]
  rw [h1, norm_mul, h.pu, mul_one]; exact h.near L le_rfl x k

omit [Fintype T] [NeZero L] in
lemma Loop.turn_rho (x : T) (k : Fin 3) : ‖rho (P x) * c 0 x k - c 0 x k * rho (P (x + s k))‖ ≤ 18 * lam x := by
  have hA := ne_of_unit (h.cu 0 x k)
  have e1 : ∀ X Y : Q, X * c 0 x k - c 0 x k * Y = (X - c 0 x k * Y * (c 0 x k)⁻¹) * c 0 x k := fun X Y => by rw [sub_mul, inv_mul_cancel_right₀ hA]
  have h1 := h.turn s x k
  rw [e1, norm_mul, h.cu, mul_one] at h1
  rw [e1, norm_mul, h.cu, mul_one, ← rho_conj hA]
  refine (rho_lip (h.pu x) ?_).trans (by linarith)
  rw [norm_mul, norm_mul, norm_inv, h.cu, h.pu]; norm_num

omit [Fintype T] [NeZero L] in
lemma Loop.mr_norm {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : T) : ‖mr P r x‖ ≤ 1 ∧ 1 / 2 ≤ ‖mr P r x‖ := by
  have hu := rho_unit (h.pu x)
  constructor
  · unfold mr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, h.pu, hu, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]; linarith
  · have h1 : ‖mr P r x‖ ^ 2 = (1 - r) ^ 2 + 2 * ((1 - r) * r * inner ℝ (P x) (rho (P x))) + r ^ 2 := by
      unfold mr
      rw [@norm_add_sq_real Q, norm_smul, norm_smul, h.pu, hu, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]; ring
    have h2 : 0 ≤ (1 - r) * r * inner ℝ (P x) (rho (P x)) := mul_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hr.1) rho_inner
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1]; nlinarith [sq_nonneg (r - 1 / 2)]

omit [Fintype T] [NeZero L] in
lemma Loop.mr_ne {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : T) : mr P r x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (h.mr_norm s hr x).2)

omit [Fintype T] [NeZero L] in
lemma Loop.mr_inv {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : T) : ‖(mr P r x)⁻¹‖ ≤ 2 := by
  rw [norm_inv]; exact (inv_anti₀ (by norm_num) (h.mr_norm s hr x).2).trans_eq (by norm_num)

omit [Fintype T] in
lemma Loop.mr_turn {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : T) (k : Fin 3) : ‖gauge s (mr P r) (c 0) x k - c 0 x k‖ ≤ 36 * lam x := by
  have h0 := h.lam_nonneg s x
  have h1 : gauge s (mr P r) (c 0) x k - c 0 x k = ((1 - r) • (P x * c 0 x k - c 0 x k * P (x + s k)) + r • (rho (P x) * c 0 x k - c 0 x k * rho (P (x + s k)))) * (mr P r (x + s k))⁻¹ := by
    have h2 : (1 - r) • (P x * c 0 x k - c 0 x k * P (x + s k)) + r • (rho (P x) * c 0 x k - c 0 x k * rho (P (x + s k))) = mr P r x * c 0 x k - c 0 x k * mr P r (x + s k) := by
      unfold mr; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [h2, sub_mul, mul_assoc (c 0 x k), mul_inv_cancel₀ (h.mr_ne s hr _), mul_one]; rfl
  rw [h1, norm_mul]
  have h3 : ‖(1 - r) • (P x * c 0 x k - c 0 x k * P (x + s k)) + r • (rho (P x) * c 0 x k - c 0 x k * rho (P (x + s k)))‖ ≤ 18 * lam x := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]
    calc _ ≤ (1 - r) * (18 * lam x) + r * (18 * lam x) := add_le_add (mul_le_mul_of_nonneg_left ((h.turn s x k).trans (by linarith)) (sub_nonneg.2 hr.2)) (mul_le_mul_of_nonneg_left (h.turn_rho s x k) hr.1)
      _ = _ := by ring
  calc _ ≤ 18 * lam x * 2 := mul_le_mul h3 (h.mr_inv s hr _) (norm_nonneg _) (by linarith)
    _ = _ := by ring

omit [Fintype T] in
lemma Loop.tilt {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : T) (k : Fin 3) : ‖gauge s (mr P r) (c 0) x k - c L x k‖ ≤ 37 * lam x := by
  have h1 : gauge s (mr P r) (c 0) x k - c L x k = (gauge s (mr P r) (c 0) x k - c 0 x k) - (c L x k - c 0 x k) := by abel
  rw [h1]
  exact (norm_sub_le _ _).trans ((add_le_add (h.mr_turn s hr x k) (h.near L le_rfl x k)).trans_eq (by ring))

omit [AddCommGroup T] [Fintype T] h in
lemma frac {t : ℕ} (ht : t ≤ L) : 0 ≤ (t : ℝ) / L ∧ (t : ℝ) / L ≤ 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  exact ⟨by positivity, (div_le_one hL).2 (by exact_mod_cast ht)⟩

omit [Fintype T] in
lemma Loop.cr_near {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t ≤ L) (x : T) (k : Fin 3) : ‖cr s L c P r t x k - c 0 x k‖ ≤ 38 * lam x := by
  have h1 : cr s L c P r t x k - c 0 x k = (c t x k - c 0 x k) + ((t : ℝ) / L) • (gauge s (mr P r) (c 0) x k - c L x k) := by unfold cr; abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (frac ht).1]
  calc _ ≤ lam x + 1 * (37 * lam x) := add_le_add (h.near t ht x k) (mul_le_mul (frac ht).2 (h.tilt s hr x k) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

omit [Fintype T] in
lemma Loop.cr_curl {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t ≤ L) (i j : Fin 3) (x : T) :
    ‖curl s (cr s L c P r t) i j x‖ ≤ ‖curl s (c t) i j x‖ + 3100 * ‖curl s (c 0) i j x‖ + 3100 * wide s lam x ^ 2 := by
  have l0 := h.lam_nonneg s
  have c1 : Close s (2 * wide s lam x) (c t) (c L) x := close_of s l0 (by norm_num) (fun x k => by
    rw [show c t x k - c L x k = (c t x k - c 0 x k) - (c L x k - c 0 x k) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add (h.near t ht x k) (h.near L le_rfl x k)).trans_eq (by ring))) x
  have c2 : Close s (37 * wide s lam x) (gauge s (mr P r) (c 0)) (c L) x := close_of s l0 (by norm_num) (fun x k => h.tilt s hr x k) x
  have k := curl_tilt s (frac ht).1 (frac ht).2 c1 c2 i j
  have k1 : ‖curl s (gauge s (mr P r) (c 0)) i j x‖ ≤ 2 * ‖curl s (c 0) i j x‖ := by
    rw [curl_gauge s fun x => h.mr_ne s hr x, norm_mul, norm_mul]
    calc _ ≤ 1 * ‖curl s (c 0) i j x‖ * 2 := by gcongr; exacts [(h.mr_norm s hr x).1, h.mr_inv s hr _]
      _ = _ := by ring
  have k2 : ‖curl s (c L) i j x‖ = ‖curl s (c 0) i j x‖ := by
    rw [h.close, curl_gauge s fun x => ne_of_unit (h.pu x), norm_mul, norm_mul, norm_inv, h.pu, h.pu]; norm_num
  have n := norm_nonneg (curl s (c 0) i j x)
  have e1 : curl s (cr s L c P r t) i j x = curl s (fun x κ => c t x κ + ((t : ℝ) / L) • (gauge s (mr P r) (c 0) x κ - c L x κ)) i j x := rfl
  rw [e1]
  nlinarith [sq_nonneg (wide s lam x)]

omit [Fintype T] in
lemma Loop.cr_step {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (x : T) (k : Fin 3) : ‖cr s L c P r t x k - cr s L c P r (t + 1) x k‖ ≤ ‖c t x k - c (t + 1) x k‖ + 3100 * (wide s lam x / L) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 : cr s L c P r t x k - cr s L c P r (t + 1) x k = (c t x k - c (t + 1) x k) - (1 / L : ℝ) • (gauge s (mr P r) (c 0) x k - c L x k) := by
    unfold cr
    have : (((t + 1 : ℕ) : ℝ) / L) = (t : ℝ) / L + 1 / L := by push_cast; ring
    rw [this]; module
  rw [h1]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 := h.tilt s hr x k
  have h3 := (lam_wide s (h.lam_nonneg s) x).1
  have h4 := h.lam_nonneg s x
  calc _ ≤ 1 / L * (3100 * wide s lam x) := by gcongr; linarith
    _ = _ := by ring

omit [Fintype T] in
lemma Loop.cr_close {r : ℝ} : cr s L c P r L = gauge s (mr P r) (cr s L c P r 0) := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h0 : cr s L c P r 0 = c 0 := by funext x k; unfold cr; simp
  rw [h0]; funext x k; unfold cr
  rw [div_self hL, one_smul]; abel

omit [Fintype T] in
lemma Loop.cr_zero : cr s L c P 0 = c := by
  have hm : mr P 0 = P := by funext x; unfold mr; simp
  funext t x k; unfold cr
  rw [hm, ← h.close, sub_self, smul_zero, add_zero]

/-- **The turn is pushed to `±1`.** -/
theorem stage_one (hΛ : Λ ≤ 1 / 100) : |charge (stT s L) (fld (cr s L c P 1) (fun x => rho (P x))) - charge (stT s L) (fld c P)| ≤ 10 ^ 6 * (243 * (182 * Λ) * ∑ z : T × ZMod L, reg s 3100 c P lam z + 162 * seam (L := L) (reg s 3100 c P lam)) := by
  have l0 := h.lam_nonneg s
  have hd : ∀ r x, HasDerivAt (fun r => mr P r x) (rho (P x) - P x) r := fun r x => by
    unfold mr
    refine ((((hasDerivAt_id r).const_sub 1).smul_const (P x)).add ((hasDerivAt_id r).smul_const (rho (P x)))).congr_deriv ?_
    simp; abel
  have key := move s (L := L) (c := cr s L c P) (m := mr P) (dm := fun _ x => rho (P x) - P x) (Λ := 182 * Λ) (g := reg s 3100 c P lam)
    (v := fun r t x k => ((t : ℝ) / L) • (((rho (P x) - P x) * c 0 x k - gauge s (mr P r) (c 0) x k * (rho (P (x + s k)) - P (x + s k))) * (mr P r (x + s k))⁻¹))
    (fun r hr t ht x k => by
      have := (gauge_deriv s (fun x => hd r x) (fun x => h.mr_ne s hr x) (c 0) x k).sub_const (c L x k)
      exact (this.fun_const_smul ((t : ℝ) / L)).const_add (c t x k))
    (fun r _ x => hd r x)
    (fun r hr t ht x k => by
      have h1 := h.cr_near s hr ht.le x k
      have h2 := norm_le_norm_add_norm_sub' (cr s L c P r t x k) (c 0 x k)
      rw [h.cu] at h2; linarith [h.small x])
    (fun r hr t ht x k => by
      have h1 := h.cr_near s hr ht.le x k
      have h2 := norm_le_norm_add_norm_sub' (c 0 x k) (cr s L c P r t x k)
      rw [h.cu, norm_sub_rev] at h2; linarith [h.small x])
    (fun r hr x => (h.mr_norm s hr x).1.trans (by norm_num)) (fun r hr x => (h.mr_norm s hr x).2)
    (fun r hr t ht x k => by
      have e1 : (rho (P x) - P x) * c 0 x k - gauge s (mr P r) (c 0) x k * (rho (P (x + s k)) - P (x + s k)) =
          ((rho (P x) * c 0 x k - c 0 x k * rho (P (x + s k))) - (P x * c 0 x k - c 0 x k * P (x + s k))) - (gauge s (mr P r) (c 0) x k - c 0 x k) * (rho (P (x + s k)) - P (x + s k)) := by noncomm_ring
      have n1 : ‖rho (P (x + s k)) - P (x + s k)‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [rho_unit (h.pu _), h.pu]; norm_num)
      have n2 : ‖(rho (P x) - P x) * c 0 x k - gauge s (mr P r) (c 0) x k * (rho (P (x + s k)) - P (x + s k))‖ ≤ 91 * lam x := by
        rw [e1]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (h.turn_rho s x k) (h.turn s x k))) ((norm_mul_le _ _).trans (mul_le_mul (h.mr_turn s hr x k) n1 (norm_nonneg _) (by linarith [l0 x])))).trans_eq ?_)
        ring
      show ‖((t : ℝ) / L) • (((rho (P x) - P x) * c 0 x k - gauge s (mr P r) (c 0) x k * (rho (P (x + s k)) - P (x + s k))) * (mr P r (x + s k))⁻¹)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (frac ht.le).1, norm_mul]
      calc _ ≤ 1 * (91 * lam x * 2) := by
            refine mul_le_mul (frac ht.le).2 (mul_le_mul n2 (h.mr_inv s hr _) (norm_nonneg _) (by linarith [l0 x])) (by positivity) (by norm_num)
        _ ≤ _ := by linarith [h.small x])
    (fun r _ x => (norm_sub_le _ _).trans_eq (by rw [rho_unit (h.pu _), h.pu]; norm_num))
    (fun r hr z => size_le_reg s l0 h.pu h.close (fun x => h.mr_ne s hr x) (fun x => (h.mr_norm s hr x).1) (h.cr_close s) (by norm_num) (fun t ht i j x => h.cr_curl s hr ht i j x) (fun t _ x k => h.cr_step s hr t x k) z)
  have m1 : mr P 1 = fun x => rho (P x) := by funext x; unfold mr; simp
  have m0 : mr P 0 = P := by funext x; unfold mr; simp
  rw [m1, m0, h.cr_zero] at key
  exact key

/-- **The path is moved to another path near the first slice, with the same turn.** -/
theorem stage_two {d : ℕ → T → Fin 3 → Q} (hdu : d L = gauge s (fun x => rho (P x)) (d 0)) {κ : ℝ} (hκ : 1 ≤ κ) (hΛ : (38 + κ) * Λ ≤ 1 / 4)
    (hn : ∀ t ≤ L, ∀ x k, ‖d t x k - c 0 x k‖ ≤ κ * lam x) (hcu : ∀ t ≤ L, ∀ i j x, ‖curl s (d t) i j x‖ ≤ κ * ‖curl s (c 0) i j x‖ + κ * wide s lam x ^ 2)
    (hst : ∀ t < L, ∀ x k, ‖d t x k - d (t + 1) x k‖ ≤ κ * (wide s lam x / L)) :
    |charge (stT s L) (fld d (fun x => rho (P x))) - charge (stT s L) (fld (cr s L c P 1) (fun x => rho (P x)))| ≤
      10 ^ 6 * (243 * ((38 + κ) * Λ) * ∑ z : T × ZMod L, reg s (3100 + κ + 2 * (38 + κ) ^ 2) c P lam z + 162 * seam (L := L) (reg s (3100 + κ + 2 * (38 + κ) ^ 2) c P lam)) := by
  have l0 := h.lam_nonneg s
  have one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have m1 : mr P 1 = fun x => rho (P x) := by funext x; unfold mr; simp
  have ru : ∀ x, ‖rho (P x)‖ = 1 := fun x => rho_unit (h.pu x)
  have hdist : ∀ t ≤ L, ∀ x k, ‖d t x k - cr s L c P 1 t x k‖ ≤ (38 + κ) * lam x := fun t ht x k => by
    rw [show d t x k - cr s L c P 1 t x k = (d t x k - c 0 x k) - (cr s L c P 1 t x k - c 0 x k) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add (hn t ht x k) (h.cr_near s one ht x k)).trans_eq (by ring))
  set V : ℝ → ℕ → T → Fin 3 → Q := fun r t x k => (1 - r) • cr s L c P 1 t x k + r • d t x k with hV
  have hVn : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ≤ L, ∀ x k, ‖V r t x k - c 0 x k‖ ≤ 1 / 4 := fun r hr t ht x k => by
    have e1 : V r t x k - c 0 x k = (1 - r) • (cr s L c P 1 t x k - c 0 x k) + r • (d t x k - c 0 x k) := by rw [hV]; module
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]
    have q1 := h.cr_near s one ht x k
    have q2 := hn t ht x k
    have q3 : (38 + κ) * lam x ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (h.small x) (by linarith)).trans hΛ
    have q4 : 38 * lam x ≤ (38 + κ) * lam x := mul_le_mul_of_nonneg_right (by linarith) (l0 x)
    have q5 : κ * lam x ≤ (38 + κ) * lam x := mul_le_mul_of_nonneg_right (by linarith) (l0 x)
    calc _ ≤ (1 - r) * (1 / 4) + r * (1 / 4) := add_le_add (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hr.2)) (mul_le_mul_of_nonneg_left (by linarith) hr.1)
      _ = _ := by ring
  have key := move s (L := L) (c := V) (m := fun _ x => rho (P x)) (dm := fun _ _ => 0) (Λ := (38 + κ) * Λ) (g := reg s (3100 + κ + 2 * (38 + κ) ^ 2) c P lam)
    (v := fun _ t x k => d t x k - cr s L c P 1 t x k)
    (fun r _ t _ x k => by
      refine ((((hasDerivAt_id r).const_sub 1).smul_const (cr s L c P 1 t x k)).add ((hasDerivAt_id r).smul_const (d t x k))).congr_deriv ?_
      simp; abel)
    (fun r _ x => hasDerivAt_const _ _)
    (fun r hr t ht x k => by
      have h1 := hVn r hr t ht.le x k
      have h2 := norm_le_norm_add_norm_sub' (V r t x k) (c 0 x k)
      rw [h.cu] at h2; linarith)
    (fun r hr t ht x k => by
      have h1 := hVn r hr t ht.le x k
      have h2 := norm_le_norm_add_norm_sub' (c 0 x k) (V r t x k)
      rw [h.cu, norm_sub_rev] at h2; linarith)
    (fun r _ x => by rw [ru]; norm_num) (fun r _ x => by rw [ru]; norm_num)
    (fun r _ t ht x k => (hdist t ht.le x k).trans (mul_le_mul_of_nonneg_left (h.small x) (by linarith)))
    (fun r _ x => by rw [norm_zero]; norm_num)
    (fun r hr z => by
      refine size_le_reg s l0 h.pu h.close (fun x => ne_of_unit (ru x)) (fun x => (ru x).le) ?_ (by positivity) ?_ ?_ z
      · have h1 := h.cr_close s (r := 1)
        rw [m1] at h1
        funext x k
        show (1 - r) • cr s L c P 1 L x k + r • d L x k = _
        rw [h1, hdu]; unfold gauge
        simp only [hV, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
      · intro t ht i j x
        have e1 : curl s (V r t) i j x = _ := curl_mix s (cr s L c P 1 t) (d t) r i j x
        rw [e1]
        have q1 := h.cr_curl s one ht i j x
        have q2 := hcu t ht i j x
        have q3 : ‖curl s (fun x μ => d t x μ - cr s L c P 1 t x μ) i j x‖ ≤ 2 * ((38 + κ) ^ 2 * wide s lam x ^ 2) := by
          have cl := close_of s l0 (by linarith : (0 : ℝ) ≤ 38 + κ) (fun x k => hdist t ht x k) x
          have w0 := wide_nonneg s l0 x
          refine (curl_le s _ i j x).trans ?_
          calc _ ≤ (38 + κ) * wide s lam x * ((38 + κ) * wide s lam x) + (38 + κ) * wide s lam x * ((38 + κ) * wide s lam x) :=
                add_le_add (mul_le_mul (cl.1 i) (cl.2 i j) (norm_nonneg _) (by positivity)) (mul_le_mul (cl.1 j) (cl.2 j i) (norm_nonneg _) (by positivity))
            _ = _ := by ring
        have n1 := norm_nonneg (curl s (c t) i j x)
        have n2 := norm_nonneg (curl s (c 0) i j x)
        have n3 := sq_nonneg (wide s lam x)
        have r1 := sub_nonneg.2 hr.2
        refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1, abs_of_nonneg r1, abs_of_nonneg (mul_nonneg hr.1 r1)]
        have p1 : (1 - r) * ‖curl s (cr s L c P 1 t) i j x‖ ≤ 1 * (‖curl s (c t) i j x‖ + 3100 * ‖curl s (c 0) i j x‖ + 3100 * wide s lam x ^ 2) := mul_le_mul (by linarith [hr.1]) q1 (norm_nonneg _) (by norm_num)
        have p2 : r * ‖curl s (d t) i j x‖ ≤ 1 * (κ * ‖curl s (c 0) i j x‖ + κ * wide s lam x ^ 2) := mul_le_mul hr.2 q2 (norm_nonneg _) (by norm_num)
        have p3 : r * (1 - r) * ‖curl s (fun x μ => d t x μ - cr s L c P 1 t x μ) i j x‖ ≤ 1 * (2 * ((38 + κ) ^ 2 * wide s lam x ^ 2)) := mul_le_mul (mul_le_one₀ hr.2 r1 (by linarith [hr.1])) q3 (norm_nonneg _) (by norm_num)
        have p4 : 0 ≤ 2 * (38 + κ) ^ 2 * ‖curl s (c 0) i j x‖ := by positivity
        linarith
      · intro t ht x k
        have e1 : V r t x k - V r (t + 1) x k = (1 - r) • (cr s L c P 1 t x k - cr s L c P 1 (t + 1) x k) + r • (d t x k - d (t + 1) x k) := by rw [hV]; module
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]
        have q1 := h.cr_step s one t x k
        have q2 := hst t ht x k
        have w0 : 0 ≤ wide s lam x / L := div_nonneg (wide_nonneg s l0 x) (Nat.cast_nonneg _)
        have p1 := mul_le_mul (by linarith [hr.1] : 1 - r ≤ 1) q1 (norm_nonneg _) (by norm_num)
        have p2 := mul_le_mul hr.2 q2 (norm_nonneg _) (by norm_num)
        have p4 : 0 ≤ 2 * (38 + κ) ^ 2 * (wide s lam x / L) := by positivity
        linarith)
  have v1 : V 1 = d := by funext t x k; rw [hV]; simp
  have v0 : V 0 = cr s L c P 1 := by funext t x k; rw [hV]; simp
  rw [v1, v0] at key
  exact key

end one

end loop

end RH.ClogLimit

end

#print axioms RH.ClogLimit.stage_one
#print axioms RH.ClogLimit.stage_two
