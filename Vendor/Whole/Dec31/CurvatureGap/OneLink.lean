import Vendor.Whole.Dec31.CurvatureGap.OneStep
import Vendor.Whole.Dec31.CurvatureGap.Smoothing

/-!
# One link: how far its mean moves when its neighbours move

The law of one link with neighbours `A` has density `e^{Re Tr (A u)}` on `SU(N)`.

* `run_smooth`, `run_slope`, `run_apart`: `n` steps of the walk.
* **`mean_sub_le_smooth`**, **`mean_sub_le`**: if `A` and `B` move matrices by at most `k < N/2`, the means of a function with slope `a` differ by at most
  `a ‖A − B‖/(N/2 − k)`. No semigroup in continuous time is built and no equation is solved: `n ≈ T/s²` steps of the two walks from one point, `s → 0`, then `T → ∞`.
* **`lipInfl_wilson`**: for Wilson's weight one plaquette has influence at most `κ/(N/2 − 6κ)`, `κ = β/N`, on functions with a slope.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Matrix NormedSpace RH.SpectralWeight RH.HurwitzGauge RH.TransferOperator Real
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {f : Mat N → ℝ} {f' : Mat N → Mat N → ℝ} {M : ℝ}

theorem Smooth.mono (h : Smooth f f' M) {M' : ℝ} (hM : M ≤ M') : Smooth f f' M' where
  add := h.add
  smul := h.smul
  der := h.der
  bd U hU H := (h.bd U hU H).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  lip U hU V hV H := (h.lip U hU V hV H).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (norm_nonneg _))

theorem Slope.mono {a b : ℝ} (h : Slope f a) (hab : a ≤ b) : Slope f b := fun u X hX =>
  (h u X hX).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

/-- `n` steps. -/
def run (hN : N ≠ 0) (s : ℝ) (A : Mat N) (f : Mat N → ℝ) (n : ℕ) : Mat N → ℝ := (walk hN s A)^[n] f

theorem run_succ (hN : N ≠ 0) (s : ℝ) (A : Mat N) (f : Mat N → ℝ) (n : ℕ) : run hN s A f (n + 1) = walk hN s A (run hN s A f n) :=
  Function.iterate_succ_apply' _ _ _

/-- The constant of the errors of one step. -/
def cE (A : Mat N) : ℝ := cW A + (1 + ‖A‖ + 2 * ‖A‖ ^ 2)

theorem cE_ge (A : Mat N) : 1 + ‖A‖ + 2 * ‖A‖ ^ 2 ≤ cE A := by have := cW_nonneg A; unfold cE; linarith

theorem cE_nonneg (A : Mat N) : 0 ≤ cE A := by have := norm_nonneg A; exact le_trans (by positivity) (cE_ge A)

/-- **`n` steps keep the function smooth, and its slope falls**: by the factor `1 − δ` each step, up to `n C s³ M G^n`. -/
theorem run_data (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {A : Mat N} {k C : ℝ} (hA : OpBd A k) (hC : cE A ≤ C)
    (h : Smooth f f' M) {a : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hsl : Slope f a) {δ : ℝ} (hδ : δ = s ^ 2 / nd N / 4 * (N / 2 - k))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    ∃ F' : Mat N → Mat N → ℝ, Smooth (run hN s A f n) F' (M * (1 + C * s ^ 2) ^ n) ∧
      ∃ b : ℝ, 0 ≤ b ∧ b ≤ M * (1 + C * s ^ 2) ^ n ∧ b ≤ a * (1 - δ) ^ n + n * (C * s ^ 3 * (M * (1 + C * s ^ 2) ^ n)) ∧
        Slope (run hN s A f n) b := by
  have hM : 0 ≤ M := ha.trans haM
  have hC0 : 0 ≤ C := (cE_nonneg A).trans hC
  have hG : 1 ≤ 1 + C * s ^ 2 := by have : 0 ≤ C * s ^ 2 := by positivity
                                    linarith
  induction n with
  | zero =>
    have h0 : Smooth (run hN s A f 0) f' (M * (1 + C * s ^ 2) ^ 0) := by rw [pow_zero, mul_one]; exact h
    exact ⟨f', h0, a, ha, by simpa using haM, by simp, hsl⟩
  | succ n ih =>
    obtain ⟨F', hF, b, hb0, hbM, hb, hbs⟩ := ih
    set Mn := M * (1 + C * s ^ 2) ^ n with hMn
    have hMn0 : 0 ≤ Mn := by positivity
    have e : M * (1 + C * s ^ 2) ^ (n + 1) = Mn * (1 + C * s ^ 2) := by rw [hMn, pow_succ]; ring
    have hs2 : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one hs hs1 (by norm_num)
    have hcA := cE_ge A
    have hAn := norm_nonneg A
    have herr : (1 + ‖A‖ + 2 * ‖A‖ ^ 2) * s ^ 3 * Mn ≤ C * s ^ 3 * Mn :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcA.trans hC) (by positivity)) hMn0
    have h1 := walk_smooth hN hs hs1 A hF hMn0
    have h2 := walk_slope hN hs hs1 hA hF hb0 hbM hbs
    rw [← hδ] at h2
    have hle : Mn ≤ Mn * (1 + C * s ^ 2) := le_mul_of_one_le_right hMn0 hG
    have hcW : cW A * s ^ 2 ≤ C * s ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
      have h3 : 0 ≤ 1 + ‖A‖ + 2 * ‖A‖ ^ 2 := by positivity
      unfold cE at hC; linarith
    have hS : Smooth (run hN s A f (n + 1)) (fun U H => ∫ g, stepD A (run hN s A f n) F' U H g ∂stepM hN s)
        (M * (1 + C * s ^ 2) ^ (n + 1)) := by
      rw [run_succ, e]; exact h1.mono (mul_le_mul_of_nonneg_left (by linarith) hMn0)
    refine ⟨_, hS, b * (1 - δ) + C * s ^ 3 * Mn, ?_, ?_, ?_, ?_⟩
    · have : 0 ≤ b * (1 - δ) := mul_nonneg hb0 (by linarith)
      positivity
    · rw [e]
      have h3 : b * (1 - δ) ≤ Mn := (mul_le_of_le_one_right hb0 (by linarith)).trans hbM
      have h4 : C * s ^ 3 * Mn ≤ C * s ^ 2 * Mn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hC0) hMn0
      nlinarith
    · rw [e]
      have h3 := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 1 - δ)
      have h4 : (n : ℝ) * (C * s ^ 3 * Mn) * (1 - δ) ≤ n * (C * s ^ 3 * Mn) := mul_le_of_le_one_right (by positivity) (by linarith)
      have h5 : C * s ^ 3 * Mn ≤ C * s ^ 3 * (Mn * (1 + C * s ^ 2)) := mul_le_mul_of_nonneg_left hle (by positivity)
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ n + 1)
      push_cast
      rw [pow_succ (1 - δ) n]
      nlinarith
    · rw [run_succ]; exact h2.mono (by linarith)

/-- The arithmetic of `run_apart`. -/
theorem apart_arith {R D a S p b E E' W m : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hm : 0 ≤ m) (hE : 0 ≤ E) (hEE : E ≤ E')
    (hb : b ≤ a * p + m * E) (hW : W ≤ 2 * D * E) :
    R * D * (a * S) + (R * D * m ^ 2 + 2 * D * m) * E + (R * (b * D) + W) ≤
      R * D * (a * (S + p)) + (R * D * (m + 1) ^ 2 + 2 * D * (m + 1)) * E' := by
  have h1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ R * D)
  have h2 := mul_le_mul_of_nonneg_left hEE (by positivity : 0 ≤ R * D * (m + 1) ^ 2 + 2 * D * (m + 1))
  have h3 : 0 ≤ R * D * E * (m + 1) := by positivity
  nlinarith

/-- **Two walks from one point stay close**: `a ‖A − B‖/(N/2 − k)`, up to terms that vanish with `s`. -/
theorem run_apart (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {A B : Mat N} {k C : ℝ} (hA : OpBd A k) (hB : OpBd B k)
    (hCA : cE A ≤ C) (hCB : cE B ≤ C) (h : Smooth f f' M) {a : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hsl : Slope f a) {δ : ℝ}
    (hδ : δ = s ^ 2 / nd N / 4 * (N / 2 - k)) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ) (u : SUN N) :
    |run hN s A f n (u : Mat N) - run hN s B f n (u : Mat N)| ≤
      s ^ 2 / nd N / 4 * ‖A - B‖ * (a * ∑ j ∈ Finset.range n, (1 - δ) ^ j) +
        (s ^ 2 / nd N / 4 * ‖A - B‖ * n ^ 2 + 2 * ‖A - B‖ * n) * (C * s ^ 3 * (M * (1 + C * s ^ 2) ^ n)) := by
  have hM : 0 ≤ M := ha.trans haM
  have hC0 : 0 ≤ C := (cE_nonneg A).trans hCA
  have hG : 1 ≤ 1 + C * s ^ 2 := by have : 0 ≤ C * s ^ 2 := by positivity
                                    linarith
  have hD := norm_nonneg (A - B)
  have hr : 0 ≤ s ^ 2 / nd N / 4 := by have := nd_pos hN; positivity
  induction n generalizing u with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨FA, hFA, -⟩ := run_data hN hs hs1 hA hCA h ha haM hsl hδ hδ0 hδ1 n
    obtain ⟨FB, hFB, b, hb0, -, hb, hbs⟩ := run_data hN hs hs1 hB hCB h ha haM hsl hδ hδ0 hδ1 n
    set Mn := M * (1 + C * s ^ 2) ^ n with hMn
    have hMn0 : 0 ≤ Mn := by positivity
    have e : M * (1 + C * s ^ 2) ^ (n + 1) = Mn * (1 + C * s ^ 2) := by rw [hMn, pow_succ]; ring
    have hle : Mn ≤ Mn * (1 + C * s ^ 2) := le_mul_of_one_le_right hMn0 hG
    have h1 := walk_sup hN hs A hFA hMn0 hFB hMn0 ih u
    have h2 := walk_compare hN hs A B hFB hMn0 hb0 hbs u
    rw [run_succ, run_succ]
    refine (abs_sub_le _ (walk hN s A (run hN s B f n) (u : Mat N)) _).trans ((add_le_add h1 h2).trans ?_)
    rw [Finset.sum_range_succ, e]
    push_cast
    have hcA := cE_ge A
    have hcB := cE_ge B
    have hAn := norm_nonneg A
    have hBn := norm_nonneg B
    refine apart_arith hr hD (Nat.cast_nonneg n) (by positivity) (mul_le_mul_of_nonneg_left hle (by positivity)) hb ?_
    have h3 : 1 + ‖A‖ + ‖B‖ ≤ 2 * C := by nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]
    calc (1 + ‖A‖ + ‖B‖) * ‖A - B‖ * s ^ 3 * Mn = (1 + ‖A‖ + ‖B‖) * (‖A - B‖ * s ^ 3 * Mn) := by ring
      _ ≤ 2 * C * (‖A - B‖ * s ^ 3 * Mn) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

/-- The mean of the link with neighbours `A`. -/
def linkMean (A : Mat N) (φ : SUN N → ℝ) : ℝ := mean (sunHaar N) (fun u => Real.exp (tr A (u : Mat N))) φ

theorem continuous_weight (A : Mat N) : Continuous fun u : SUN N => Real.exp (tr A (u : Mat N)) :=
  Real.continuous_exp.comp (continuous_tr_coe A)

theorem linkMean_run (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (A : Mat N) (h : Smooth f f' M) (hM : 0 ≤ M) (n : ℕ) :
    (∃ F' M', 0 ≤ M' ∧ Smooth (run hN s A f n) F' M') ∧
      linkMean A (fun u => run hN s A f n (u : Mat N)) = linkMean A fun u => f (u : Mat N) := by
  induction n with
  | zero => exact ⟨⟨f', M, hM, h⟩, rfl⟩
  | succ n ih =>
    obtain ⟨⟨F', M', hM', hF⟩, hm⟩ := ih
    refine ⟨⟨_, M' * (1 + cW A * s ^ 2), by have := cW_nonneg A; positivity, by rw [run_succ]; exact walk_smooth hN hs hs1 A hF hM'⟩, ?_⟩
    rw [← hm, run_succ]
    unfold linkMean mean
    rw [walk_inv hN s A hF hM']

/-- A function with slope `b` moves by at most `b R` over the whole group. -/
theorem Slope.osc {b R : ℝ} (hb : 0 ≤ b) (h : Slope f b)
    (hR : ∀ u v : SUN N, ∃ X ∈ su N, ∃ Y ∈ su N, (v : Mat N) = u * NormedSpace.exp X * NormedSpace.exp Y ∧ ‖X‖ + ‖Y‖ ≤ R) (u v : SUN N) :
    |f (v : Mat N) - f (u : Mat N)| ≤ b * R := by
  obtain ⟨X, hX, Y, hY, hv, hle⟩ := hR u v
  have e : v = u * ex hX * ex hY := Subtype.ext hv
  rw [e]
  refine (abs_sub_le _ (f ((u * ex hX : SUN N) : Mat N)) _).trans ((add_le_add (h (u * ex hX) Y hY) (h u X hX)).trans ?_)
  have := mul_le_mul_of_nonneg_left hle hb
  linarith

theorem linkMean_near (A : Mat N) {φ : SUN N → ℝ} (hφ : Continuous φ) {c d : ℝ} (h : ∀ u, |φ u - c| ≤ d) : |linkMean A φ - c| ≤ d := by
  have h1 := abs_mean_sub_le (sunHaar N) (continuous_weight A) (fun _ => Real.exp_pos _) hφ (continuous_const (y := c)) h
  rwa [mean_const (sunHaar N) (continuous_weight A) (fun _ => Real.exp_pos _)] at h1

theorem linkMean_sub (A : Mat N) {φ ψ : SUN N → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) {d : ℝ} (h : ∀ u, |φ u - ψ u| ≤ d) :
    |linkMean A φ - linkMean A ψ| ≤ d :=
  abs_mean_sub_le (sunHaar N) (continuous_weight A) (fun _ => Real.exp_pos _) hφ hψ h

theorem geom_le {δ : ℝ} (h1 : δ ≤ 1) (n : ℕ) : δ * ∑ j ∈ Finset.range n, (1 - δ) ^ j ≤ 1 := by
  have h2 := geom_sum_mul (1 - δ) n
  have h3 : 0 ≤ (1 - δ) ^ n := pow_nonneg (by linarith) n
  nlinarith

theorem exists_steps {T s : ℝ} (hT : 0 ≤ T) (hs : 0 < s) (hs1 : s ≤ 1) : ∃ n : ℕ, T ≤ n * s ^ 2 ∧ n * s ^ 2 ≤ T + 1 := by
  have hs2 : 0 < s ^ 2 := by positivity
  refine ⟨⌈T / s ^ 2⌉₊, ?_, ?_⟩
  · have := Nat.le_ceil (T / s ^ 2)
    rwa [div_le_iff₀ hs2] at this
  · have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ T / s ^ 2)).le
    have h2 := mul_le_mul_of_nonneg_right h1 hs2.le
    rw [add_mul, div_mul_cancel₀ _ hs2.ne', one_mul] at h2
    have : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
    linarith

theorem pow_grow {C s T : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : n * s ^ 2 ≤ T + 1) : (1 + C * s ^ 2) ^ n ≤ Real.exp (C * (T + 1)) := by
  have h1 : 1 + C * s ^ 2 ≤ Real.exp (C * s ^ 2) := by have := Real.add_one_le_exp (C * s ^ 2); linarith
  refine (pow_le_pow_left₀ (by positivity) h1 n).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left hn hC
  linarith

theorem pow_decay {δ x : ℝ} (hδ : δ ≤ 1) {n : ℕ} (hx : x ≤ n * δ) : (1 - δ) ^ n ≤ Real.exp (-x) := by
  have h1 : 1 - δ ≤ Real.exp (-δ) := by have := Real.add_one_le_exp (-δ); linarith
  refine (pow_le_pow_left₀ (by linarith) h1 n).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by linarith)

/-- The mean is near the value of the walk after `n` steps from the identity. -/
theorem run_end (hN : N ≠ 0) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {A : Mat N} {k C : ℝ} (hA : OpBd A k) (hC : cE A ≤ C)
    (h : Smooth f f' M) {a : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hsl : Slope f a) {δ : ℝ} (hδ : δ = s ^ 2 / nd N / 4 * (N / 2 - k))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u v : SUN N, ∃ X ∈ su N, ∃ Y ∈ su N, (v : Mat N) = u * NormedSpace.exp X * NormedSpace.exp Y ∧ ‖X‖ + ‖Y‖ ≤ R) (n : ℕ) :
    |linkMean A (fun u => f (u : Mat N)) - run hN s A f n ((1 : SUN N) : Mat N)| ≤
      (a * (1 - δ) ^ n + n * (C * s ^ 3 * (M * (1 + C * s ^ 2) ^ n))) * R := by
  obtain ⟨F', hF, b, hb0, -, hb, hbs⟩ := run_data hN hs hs1 hA hC h ha haM hsl hδ hδ0 hδ1 n
  rw [← (linkMean_run hN hs hs1 A h (ha.trans haM) n).2]
  exact linkMean_near A hF.cont_coe fun u => (hbs.osc hb0 hR 1 u).trans (mul_le_mul_of_nonneg_right hb hR0)

/-- The arithmetic of `mean_sub_le_time`: `t = n s²` stays below `T + 1`. -/
theorem time_arith {a D ρ R C L s T t m q X S r : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hρ : 0 < ρ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hq0 : 0 ≤ q) (hm0 : 0 ≤ m) (ht : m * s ^ 2 = t) (htT : t ≤ T + 1) (hqL : q ≤ L)
    (hS : s ^ 2 * r * ρ * S ≤ 1) :
    2 * ((a * X + m * (C * s ^ 3 * q)) * R) + (s ^ 2 * r * D * (a * S) + (s ^ 2 * r * D * m ^ 2 + 2 * D * m) * (C * s ^ 3 * q)) ≤
      a * D / ρ + 2 * R * a * X + (r * D * (T + 1) ^ 2 + 2 * D * (T + 1) + 2 * R * (T + 1)) * (C * L) * s := by
  have ht0 : 0 ≤ t := by rw [← ht]; positivity
  have h1 : s ^ 2 * r * D * (a * S) ≤ a * D / ρ := by
    rw [le_div_iff₀ hρ]
    have := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ a * D)
    linarith
  have h2 : t * (C * q * s) ≤ (T + 1) * (C * L * s) :=
    mul_le_mul htT (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqL hC) hs) (by positivity) (ht0.trans htT)
  have h3 : t ^ 2 * (C * q * s) ≤ (T + 1) ^ 2 * (C * L * s) :=
    mul_le_mul (pow_le_pow_left₀ ht0 htT 2) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqL hC) hs) (by positivity)
      (by positivity)
  have e1 : m * (C * s ^ 3 * q) = t * (C * q * s) := by rw [← ht]; ring
  have e2 : (s ^ 2 * r * D * m ^ 2 + 2 * D * m) * (C * s ^ 3 * q) = r * D * (t ^ 2 * (C * q * s)) + 2 * D * (t * (C * q * s)) := by
    rw [← ht]; ring
  rw [e1, e2]
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * R + 2 * D)
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ r * D)
  linarith

theorem abs_three {x y p q e d : ℝ} (h1 : |x - p| ≤ e) (h2 : |y - q| ≤ e) (h3 : |p - q| ≤ d) : |x - y| ≤ 2 * e + d := by
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  have a3 := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem nd_eq (N : ℕ) : nd N = 2 * (N : ℝ) ^ 2 := by unfold nd; simp [Dir]; ring

theorem rate_le_one (hN : N ≠ 0) {s k : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hk0 : 0 ≤ k) (hk : k < N / 2) :
    s ^ 2 / nd N / 4 * (N / 2 - k) ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  rw [nd_eq, div_div, div_mul_eq_mul_div, div_le_one (by positivity)]
  have h1 : s ^ 2 ≤ 1 := pow_le_one₀ hs hs1
  have h2 : s ^ 2 * ((N : ℝ) / 2 - k) ≤ 1 * (N / 2 - k) := mul_le_mul_of_nonneg_right h1 (by linarith)
  nlinarith

/-- **The two walks at the time `T` with step `s`.** -/
theorem mean_sub_le_time (hN : N ≠ 0) {A B : Mat N} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < N / 2) (hA : OpBd A k) (hB : OpBd B k)
    (h : Smooth f f' M) {a : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hsl : Slope f a) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u v : SUN N, ∃ X ∈ su N, ∃ Y ∈ su N, (v : Mat N) = u * NormedSpace.exp X * NormedSpace.exp Y ∧ ‖X‖ + ‖Y‖ ≤ R)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → |linkMean A (fun u => f (u : Mat N)) - linkMean B fun u => f (u : Mat N)| ≤
      a * ‖A - B‖ / (N / 2 - k) + 2 * R * a * Real.exp (-(1 / nd N / 4 * (N / 2 - k) * T)) + H * s := by
  have hM : 0 ≤ M := ha.trans haM
  have hn := nd_pos hN
  have hρ : 0 < (N : ℝ) / 2 - k := by linarith
  have hCA : cE A ≤ max (cE A) (cE B) := le_max_left _ _
  have hCB : cE B ≤ max (cE A) (cE B) := le_max_right _ _
  have hC0 : 0 ≤ max (cE A) (cE B) := (cE_nonneg A).trans hCA
  generalize max (cE A) (cE B) = C at hCA hCB hC0
  have hD := norm_nonneg (A - B)
  have hr : 0 ≤ 1 / nd N / 4 := by positivity
  refine ⟨(1 / nd N / 4 * ‖A - B‖ * (T + 1) ^ 2 + 2 * ‖A - B‖ * (T + 1) + 2 * R * (T + 1)) * (C * (M * Real.exp (C * (T + 1)))),
    by positivity, fun s hs hs1 => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_steps hT hs hs1
  have hδ1 := rate_le_one hN hs.le hs1 hk0 hk
  have hδ0 : 0 ≤ s ^ 2 / nd N / 4 * (N / 2 - k) := by positivity
  have hgrow := mul_le_mul_of_nonneg_left (pow_grow hC0 hn2) hM
  have h1 := run_end hN hs.le hs1 hA hCA h ha haM hsl rfl hδ0 hδ1 hR0 hR n
  have h2 := run_end hN hs.le hs1 hB hCB h ha haM hsl rfl hδ0 hδ1 hR0 hR n
  have h3 := run_apart hN hs.le hs1 hA hB hCA hCB h ha haM hsl rfl hδ0 hδ1 n (1 : SUN N)
  have h4 := geom_le hδ1 n
  have h5 : (1 - s ^ 2 / nd N / 4 * (N / 2 - k)) ^ n ≤ Real.exp (-(1 / nd N / 4 * (N / 2 - k) * T)) := by
    refine pow_decay hδ1 ?_
    have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ 1 / nd N / 4 * (N / 2 - k))
    calc _ ≤ _ := this
      _ = _ := by ring
  have e : s ^ 2 / nd N / 4 = s ^ 2 * (1 / nd N / 4) := by ring
  rw [e] at h1 h2 h3 h4 h5
  have h6 := (abs_three h1 h2 h3).trans (time_arith ha hD hρ hR0 hC0 hs.le hr (by positivity) (Nat.cast_nonneg n) rfl hn2
    hgrow h4)
  refine h6.trans ?_
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * R * a)
  linarith

/-- **How far the mean of one link moves**, for a smooth function. -/
theorem mean_sub_le_smooth (hN : N ≠ 0) {A B : Mat N} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < N / 2) (hA : OpBd A k) (hB : OpBd B k)
    (h : Smooth f f' M) {a : ℝ} (ha : 0 ≤ a) (hsl : Slope f a) :
    |linkMean A (fun u => f (u : Mat N)) - linkMean B fun u => f (u : Mat N)| ≤ a * ‖A - B‖ / (N / 2 - k) := by
  obtain ⟨R, hR0, hR⟩ := exists_path N
  have hc : 0 < 1 / nd N / 4 * ((N : ℝ) / 2 - k) :=
    mul_pos (div_pos (div_pos one_pos (nd_pos hN)) (by norm_num)) (by linarith)
  have h' := h.mono (le_max_left M a)
  refine le_of_small (c := 2 * R * a) (by positivity) fun t ht ht1 => ?_
  have hT : 0 ≤ -Real.log t / (1 / nd N / 4 * ((N : ℝ) / 2 - k)) := div_nonneg (neg_nonneg.2 (Real.log_nonpos ht.le ht1)) hc.le
  obtain ⟨H, hH0, hH⟩ := mean_sub_le_time hN hk0 hk hA hB h' ha (le_max_right M a) hsl hR0 hR hT
  have e : Real.exp (-(1 / nd N / 4 * ((N : ℝ) / 2 - k) * (-Real.log t / (1 / nd N / 4 * ((N : ℝ) / 2 - k))))) = t := by
    rw [mul_div_cancel₀ _ hc.ne', neg_neg, Real.exp_log ht]
  rw [e] at hH
  exact le_of_small hH0 fun s hs hs1 => hH s hs hs1

/-- **How far the mean of one link moves**, for any function with slope `a`. -/
theorem mean_sub_le (hN : N ≠ 0) {A B : Mat N} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < N / 2) (hA : OpBd A k) (hB : OpBd B k)
    {φ : SUN N → ℝ} {a : ℝ} (ha : 0 ≤ a) (hφ : ∀ u v, |φ u - φ v| ≤ a * gd u v) :
    |linkMean A φ - linkMean B φ| ≤ a * ‖A - B‖ / (N / 2 - k) := by
  refine le_of_small (c := 2) (by norm_num) fun ε hε _ => ?_
  obtain ⟨F, F', M, hF, hFl, hFφ⟩ := exists_smooth_near ha hε hφ
  have hsl : Slope F a := fun u X hX => by
    refine (hFl _ _).trans (mul_le_mul_of_nonneg_left ?_ ha)
    rw [coe_mul_sun, mul_coe_sub_self, norm_unitary_mul]; exact norm_exp_sub_one_le hX
  have hc : Continuous φ := cont_of_gd hφ
  have h1 := mean_sub_le_smooth hN hk0 hk hA hB hF ha hsl
  have h2 := linkMean_sub A hF.cont_coe hc hFφ
  have h3 := linkMean_sub B hF.cont_coe hc hFφ
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have h3' := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2]

/-! ## Wilson's weight -/

/-- The neighbours of a link: `κ` times the sum of the staples. -/
def field (κ : ℝ) (l : List (SUN N)) : Mat N := κ • (List.map (fun x : SUN N => (x : Mat N)) l).sum

theorem field_cons (κ : ℝ) (a : SUN N) (l : List (SUN N)) : field κ (a :: l) = κ • (a : Mat N) + field κ l := by
  unfold field; rw [List.map_cons, List.sum_cons, smul_add]

theorem opBd_field {κ : ℝ} (hκ : 0 ≤ κ) (l : List (SUN N)) : OpBd (field κ l) (κ * l.length) := by
  induction l with
  | nil => exact ⟨fun X => by simp [field], fun X => by simp [field]⟩
  | cons a l ih =>
    have e : ∀ x : ℝ, κ * ((a :: l).length : ℝ) * x = κ * x + κ * l.length * x := fun x => by rw [List.length_cons]; push_cast; ring
    refine ⟨fun X => ?_, fun X => ?_⟩
    · rw [field_cons, add_mul, e]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (ih.left X))
      rw [smul_mul_assoc, norm_smul, Real.norm_of_nonneg hκ, norm_unitary_mul]
    · rw [field_cons, mul_add, e]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (ih.right X))
      rw [mul_smul_comm, norm_smul, Real.norm_of_nonneg hκ, norm_mul_unitary]

theorem wilson_apply {β : ℝ} (hβ : 0 ≤ β) (g x : SUN N) :
    (wilson N hβ).w (g * x) = Real.exp (-β) * Real.exp (tr ((β / N) • (x : Mat N)) (g : Mat N)) := by
  show Real.exp (-(β * plaq N (g * x))) = _
  rw [← Real.exp_add]
  congr 1
  unfold plaq tr
  rw [smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul, trace_mul_comm, coe_mul_sun]
  ring

theorem wilson_prod {β : ℝ} (hβ : 0 ≤ β) (l : List (SUN N)) (g : SUN N) :
    (l.map fun x => (wilson N hβ).w (g * x)).prod = Real.exp (-β) ^ l.length * Real.exp (tr (field (β / N) l) (g : Mat N)) := by
  induction l with
  | nil => simp [field, tr]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, wilson_apply, field_cons, List.length_cons, pow_succ]
    have : tr ((β / N) • (a : Mat N) + field (β / N) l) (g : Mat N) =
        tr ((β / N) • (a : Mat N)) (g : Mat N) + tr (field (β / N) l) (g : Mat N) := by
      unfold tr; rw [add_mul, trace_add, Complex.add_re]
    rw [this, Real.exp_add]; ring

/-- **The influence of one plaquette of Wilson's weight on functions with a slope**: `κ/(N/2 − 6κ)`, `κ = β/N`. -/
theorem lipInfl_wilson (hN : N ≠ 0) {β : ℝ} (hβ : 0 ≤ β) (h6 : 6 * (β / N) < N / 2) :
    LipInfl (wilson N hβ) (β / N / (N / 2 - 6 * (β / N))) := by
  have hκ : 0 ≤ β / N := by positivity
  have hρ : 0 < (N : ℝ) / 2 - 6 * (β / N) := by linarith
  refine ⟨by positivity, fun l hl a b φ d hd hφ => ?_⟩
  have hk : ∀ c : SUN N, OpBd (field (β / N) (c :: l)) (6 * (β / N)) := fun c => by
    have h1 := opBd_field hκ (c :: l)
    have h2 : β / N * ((c :: l).length : ℝ) ≤ 6 * (β / N) := by
      have : ((c :: l).length : ℝ) ≤ 6 := by rw [List.length_cons]; exact_mod_cast (by omega : l.length + 1 ≤ 6)
      nlinarith
    exact ⟨fun X => (h1.left X).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)),
      fun X => (h1.right X).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))⟩
  have hm : ∀ c : SUN N, mean (sunHaar N) (fun g => (wilson N hβ).w (g * c) * (l.map fun s => (wilson N hβ).w (g * s)).prod) φ =
      linkMean (field (β / N) (c :: l)) φ := fun c => by
    have e : (fun g : SUN N => (wilson N hβ).w (g * c) * (l.map fun s => (wilson N hβ).w (g * s)).prod) =
        fun g : SUN N => Real.exp (-β) ^ (c :: l).length * Real.exp (tr (field (β / N) (c :: l)) (g : Mat N)) := funext fun g => by
      rw [← wilson_prod hβ (c :: l) g, List.map_cons, List.prod_cons]
    rw [e]
    exact mean_const_mul _ _ _ (pow_ne_zero _ (Real.exp_ne_zero _))
  rw [hm a, hm b]
  refine (mean_sub_le hN (by positivity) h6 (hk a) (hk b) hd hφ).trans (le_of_eq ?_)
  have e : ‖field (β / N) (a :: l) - field (β / N) (b :: l)‖ = β / N * gd a b := by
    rw [field_cons, field_cons, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hκ]; rfl
  rw [e]
  field_simp

end RH.CurvatureGap

end
