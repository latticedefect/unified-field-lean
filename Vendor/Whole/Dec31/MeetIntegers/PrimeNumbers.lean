import Vendor.Whole.Dec24.PrimeErrors.PNTError
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# constantterm/gln's smoothed prime number theorem is a theorem

Tom, 2026-12-31: "keep going on gln what else".

constantterm/gln's accepted Lean (`Challenge.lean`, line 13727) has the class `PrimeNumbers`: for every continuous
`f` with compact support,
`Σ_p (log p / p) f(log p − t) → ∫ f` as `t → ∞`.
It is the smoothed prime number theorem: seen from `log p − t`, the primes weighted by `log p / p` look like
Lebesgue measure. Their rational primes `ratPrimes : Primes Flow.line` (line 15075) rest on it, and in their file its
instance is a `sorry`. The class is copied here word for word.

Here it is proved (`primeNumbers`), from the tree's sharp prime number theorem
`RH.PrimeErrors.theta_sharp`, `|θ(x) − x| ≤ C √x (log x)²` for `x ≥ 2`, which is OpenAI's effective prime number
theorem with its `RH ℚ` supplied by the tree's RH. Only `θ(x) = x + o(x)` is used (`theta_near`).

The route: the weights of a window `(a, b]` in `log p − t` lie between `(θ B − θ A)/B` and `(θ B − θ A)/A`,
`A = e^{a+t}`, `B = e^{b+t}` (`window_between`), so eventually between `1 − e^{a−b} − η` and `e^{b−a} − 1 + η`
(`window_bounds`): within `δ² + η` of the width `δ` (`window_near`). A step function on a grid of `N` windows
approximates `f` uniformly (`step_close`); both sides are compared on it (`primeSum_step`, `integral_step`), and the
errors are `O(ω)`, `O(δ)` and `O(N η)` (`primeSum_tendsto`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.GLnPrimes

open Filter Topology MeasureTheory Set

/-- **constantterm/gln's class** (`Challenge.lean` line 13727), word for word: the smoothed prime number theorem. -/
class PrimeNumbers : Prop where
  out (f : ℝ → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (fun t => ∑' p : Nat.Primes, Real.log p / p * f (Real.log p - t)) atTop (𝓝 (∫ t, f t))

/-- `θ(x) = x + o(x)`, from the sharp prime number theorem `theta_sharp`. -/
theorem theta_near {η : ℝ} (hη : 0 < η) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → |Chebyshev.theta x - x| ≤ η * x := by
  obtain ⟨C, hC, hb⟩ := RH.PrimeErrors.theta_sharp
  have h1 : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[atTop] fun x => x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop 2 (by norm_num)
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h1.def (c := η / C) (by positivity))
  refine ⟨max X 2, le_trans (by norm_num) (le_max_right _ _), fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have h2 := hX x (le_trans (le_max_left _ _) hx)
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)] at h2
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  calc |Chebyshev.theta x - x| ≤ C * Real.sqrt x * Real.log x ^ 2 := hb x hx2
    _ ≤ C * Real.sqrt x * (η / C * Real.sqrt x) := by gcongr
    _ = η * (Real.sqrt x * Real.sqrt x) := by field_simp
    _ = η * x := by rw [hs]

/-- A function on the primes that vanishes beyond `X` is summable. -/
theorem summable_primes {F : Nat.Primes → ℝ} (X : ℝ) (hF : ∀ p : Nat.Primes, X < ((p : ℕ) : ℝ) → F p = 0) :
    Summable F := by
  refine summable_of_ne_finset_zero (s := ((Finset.range (⌊X⌋₊ + 1)).subtype Nat.Prime : Finset Nat.Primes))
    fun p hp => hF p ?_
  have h : ¬ ((p : ℕ) < ⌊X⌋₊ + 1) := fun h => hp (Finset.mem_subtype.2 (Finset.mem_range.2 h))
  exact Nat.lt_of_floor_lt (by omega)

/-- `θ(x) = Σ_p log p · [p ≤ x]`, as a sum over the primes. -/
theorem theta_eq_tsum (x : ℝ) :
    Chebyshev.theta x = ∑' p : Nat.Primes, if ((p : ℕ) : ℝ) ≤ x then Real.log p else 0 := by
  have h := Finset.sum_subtype_eq_sum_filter (s := Finset.Icc 0 ⌊x⌋₊) (p := Nat.Prime)
    (fun n : ℕ => if (n : ℝ) ≤ x then Real.log n else 0)
  rw [Chebyshev.theta_eq_sum_Icc,
    tsum_eq_sum (f := fun p : Nat.Primes => if ((p : ℕ) : ℝ) ≤ x then Real.log p else 0)
      (s := (Finset.Icc 0 ⌊x⌋₊).subtype Nat.Prime)]
  · refine Eq.trans ?_ h.symm
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [if_pos ((Nat.le_floor_iff' hn.2.ne_zero).1 hn.1.2)]
  · intro p hp
    have h : ¬ ((p : ℕ) ≤ ⌊x⌋₊) := fun h => hp (Finset.mem_subtype.2 (Finset.mem_Icc.2 ⟨Nat.zero_le _, h⟩))
    rw [if_neg]
    intro hpx
    exact h ((Nat.le_floor_iff' p.prop.ne_zero).2 hpx)

/-- The prime sum of `g` at shift `t`: `Σ_p (log p / p) g(log p − t)`. -/
def primeSum (g : ℝ → ℝ) (t : ℝ) : ℝ := ∑' p : Nat.Primes, Real.log p / p * g (Real.log p - t)

/-- A function vanishing beyond `K` has a summable prime sum (finite support). -/
theorem summable_primeSum {g : ℝ → ℝ} {K : ℝ} (hg : ∀ x, K < x → g x = 0) (t : ℝ) :
    Summable fun p : Nat.Primes => Real.log p / p * g (Real.log p - t) :=
  summable_primes (Real.exp (K + t)) fun p hp => by
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have := (Real.lt_log_iff_exp_lt hp0).2 hp
    rw [hg _ (by linarith), mul_zero]

/-- `log p − t ∈ (a, b]` is `e^{a+t} < p ≤ e^{b+t}`. -/
theorem mem_window {a b t p : ℝ} (hp : 0 < p) :
    Real.log p - t ∈ Ioc a b ↔ Real.exp (a + t) < p ∧ p ≤ Real.exp (b + t) := by
  rw [mem_Ioc, ← Real.lt_log_iff_exp_lt hp, ← Real.log_le_iff_le_exp hp]
  constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)

/-- An indicator of `(a, b]` vanishes beyond `b`. -/
theorem indicator_zero {a b x : ℝ} (hx : b < x) : (Ioc a b).indicator (1 : ℝ → ℝ) x = 0 :=
  indicator_of_notMem (fun h => absurd h.2 (not_le.2 hx)) _

/-- **The window between two θ-differences**: `(θ B − θ A)/B ≤ W ≤ (θ B − θ A)/A`. -/
theorem window_between (a b t : ℝ) (hab : a ≤ b) :
    (Chebyshev.theta (Real.exp (b + t)) - Chebyshev.theta (Real.exp (a + t))) / Real.exp (b + t) ≤
        primeSum ((Ioc a b).indicator 1) t ∧
      primeSum ((Ioc a b).indicator 1) t ≤
        (Chebyshev.theta (Real.exp (b + t)) - Chebyshev.theta (Real.exp (a + t))) / Real.exp (a + t) := by
  set A := Real.exp (a + t)
  set B := Real.exp (b + t)
  have hA : 0 < A := Real.exp_pos _
  have hAB : A ≤ B := Real.exp_le_exp.2 (by linarith)
  let D : Nat.Primes → ℝ := fun p =>
    (if ((p : ℕ) : ℝ) ≤ B then Real.log p else 0) - (if ((p : ℕ) : ℝ) ≤ A then Real.log p else 0)
  have hsB : Summable fun p : Nat.Primes => if ((p : ℕ) : ℝ) ≤ B then Real.log p else 0 :=
    summable_primes B fun p hp => if_neg (not_le.2 hp)
  have hsA : Summable fun p : Nat.Primes => if ((p : ℕ) : ℝ) ≤ A then Real.log p else 0 :=
    summable_primes A fun p hp => if_neg (not_le.2 hp)
  have hD : ∑' p, D p = Chebyshev.theta B - Chebyshev.theta A := by
    rw [hsB.tsum_sub hsA, ← theta_eq_tsum, ← theta_eq_tsum]
  have hsD : Summable D := hsB.sub hsA
  have hsW := summable_primeSum (K := b) (g := (Ioc a b).indicator 1) (fun x hx => indicator_zero hx) t
  have key : ∀ p : Nat.Primes, D p / B ≤ Real.log p / p * (Ioc a b).indicator 1 (Real.log p - t) ∧
      Real.log p / p * (Ioc a b).indicator 1 (Real.log p - t) ≤ D p / A := by
    intro p
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have hlog : 0 ≤ Real.log ((p : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)
    by_cases h : Real.log ((p : ℕ) : ℝ) - t ∈ Ioc a b
    · rw [indicator_of_mem h, Pi.one_apply, mul_one]
      obtain ⟨h1, h2⟩ : A < ((p : ℕ) : ℝ) ∧ ((p : ℕ) : ℝ) ≤ B := (mem_window hp0).1 h
      simp only [D, if_pos h2, if_neg (not_le.2 h1), sub_zero]
      exact ⟨div_le_div_of_nonneg_left hlog hp0 h2, div_le_div_of_nonneg_left hlog hA h1.le⟩
    · rw [indicator_of_notMem h, mul_zero]
      rw [mem_window hp0] at h
      have h0 : D p = 0 := by
        simp only [D]
        by_cases h2 : ((p : ℕ) : ℝ) ≤ B
        · have h1 : ((p : ℕ) : ℝ) ≤ A := by
            by_contra h1
            exact h ⟨not_le.1 h1, h2⟩
          rw [if_pos h2, if_pos h1, sub_self]
        · rw [if_neg h2, if_neg (fun h1 => h2 (h1.trans hAB)), sub_self]
      rw [h0]
      simp
  constructor
  · rw [← hD, ← tsum_div_const]
    exact (hsD.div_const _).tsum_le_tsum (fun p => (key p).1) hsW
  · rw [← hD, ← tsum_div_const]
    exact hsW.tsum_le_tsum (fun p => (key p).2) (hsD.div_const _)

/-- **Window bounds**: eventually `1 − e^{a−b} − η ≤ W ≤ e^{b−a} − 1 + η`. -/
theorem window_bounds {a b : ℝ} (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, 1 - Real.exp (a - b) - η ≤ primeSum ((Ioc a b).indicator 1) t ∧
      primeSum ((Ioc a b).indicator 1) t ≤ Real.exp (b - a) - 1 + η := by
  set E := Real.exp (b - a)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith)
  set η' := η / (E + 2)
  have hη' : 0 < η' := by positivity
  have hηE : η' * (E + 2) = η := by simp only [η']; field_simp
  obtain ⟨X, hX1, hX⟩ := theta_near hη'
  filter_upwards [eventually_ge_atTop (Real.log X - a)] with t ht
  set A := Real.exp (a + t)
  set B := Real.exp (b + t)
  have hA : 0 < A := Real.exp_pos _
  have hAX : X ≤ A := by
    rw [← Real.exp_log (by linarith : 0 < X)]
    exact Real.exp_le_exp.2 (by linarith)
  have hBA : B = E * A := by simp only [B, E, A]; rw [← Real.exp_add]; ring_nf
  have hAB : A ≤ B := by rw [hBA]; nlinarith
  have hBX : X ≤ B := hAX.trans hAB
  have hab' : Real.exp (a - b) * B = A := by
    rw [hBA, ← mul_assoc, show Real.exp (a - b) * E = 1 by simp only [E]; rw [← Real.exp_add]; simp, one_mul]
  obtain ⟨h1, h2⟩ := window_between a b t hab
  have tA := abs_le.1 (hX A hAX)
  have tB := abs_le.1 (hX B hBX)
  have hB : 0 < B := hA.trans_le hAB
  have hEA : 0 ≤ η' * E * A := by positivity
  have hηA : η' * E * A + 2 * η' * A = η * A := by rw [← hηE]; ring
  constructor
  · refine le_trans ?_ h1
    rw [le_div_iff₀ hB, sub_mul, sub_mul, hab', one_mul]
    have : η' * B = η' * E * A := by rw [hBA]; ring
    nlinarith
  · refine h2.trans ?_
    rw [div_le_iff₀ hA]
    have : η' * B = η' * E * A := by rw [hBA]; ring
    nlinarith

/-- **A narrow window**: for `0 < δ ≤ 1`, eventually `|W − δ| ≤ δ² + η` on a window of width `δ`. -/
theorem window_near (a : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, |primeSum ((Ioc a (a + δ)).indicator 1) t - δ| ≤ δ ^ 2 + η := by
  filter_upwards [window_bounds (a := a) (b := a + δ) (by linarith) hη] with t ⟨h1, h2⟩
  rw [show a - (a + δ) = -δ by ring] at h1
  rw [show a + δ - a = δ by ring] at h2
  have e1 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := δ) (by rw [abs_of_pos hδ0]; exact hδ1))
  have e2 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -δ) (by rw [abs_neg, abs_of_pos hδ0]; exact hδ1))
  rw [neg_sq] at e2
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- `f` vanishes outside some `(−L, L]`, `L > 0`. -/
theorem exists_window {f : ℝ → ℝ} (hs : HasCompactSupport f) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, x ∉ Ioc (-L) L → f x = 0 := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine ⟨|R| + 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport fun hm => hx ?_⟩
  have h := hR hm
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
  have h' := abs_le.1 (h.trans (le_abs_self R))
  rw [mem_Ioc]
  constructor <;> linarith [h'.1, h'.2]

/-- The width `2L/N` of a window of the grid. -/
def width (L : ℝ) (N : ℕ) : ℝ := 2 * L / N

/-- The `j`-th grid point `−L + j · 2L/N`. -/
def node (L : ℝ) (N j : ℕ) : ℝ := -L + j * width L N

/-- The `j`-th window `(node j, node j + 2L/N]`. -/
def win (L : ℝ) (N j : ℕ) : Set ℝ := Ioc (node L N j) (node L N j + width L N)

/-- The step function of `f` on the grid of `N` windows of `(−L, L]`, valued `f (node j)` on window `j`. -/
def step (f : ℝ → ℝ) (L : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, f (node L N j) * (win L N j).indicator 1 x

/-- The indicator of `(a, b]` is integrable. -/
theorem integrable_ind (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))

section Grid

variable {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
include hL hN

/-- The width is positive. -/
theorem width_pos : 0 < width L N := by unfold width; positivity

/-- `N` windows fill `2L`. -/
theorem mul_width : (N : ℝ) * width L N = 2 * L := by
  unfold width; field_simp

/-- The windows of the grid lie in `(−L, L]`. -/
theorem win_subset {j : ℕ} (hj : j ∈ Finset.range N) : win L N j ⊆ Ioc (-L) L := by
  have hw := width_pos hL hN
  have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hj
  have hNw := mul_width hL hN
  intro x hx
  simp only [win, node, mem_Ioc] at hx ⊢
  constructor
  · nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · nlinarith

/-- `x` lies in window `j` exactly when `j + 1 = ⌈(x + L)/(2L/N)⌉₊`. -/
theorem mem_win_iff {j : ℕ} {x : ℝ} : x ∈ win L N j ↔ j + 1 = ⌈(x + L) / width L N⌉₊ := by
  have hw := width_pos hL hN
  rw [eq_comm, Nat.ceil_eq_iff (Nat.succ_ne_zero j), Nat.succ_sub_one, Nat.cast_succ, lt_div_iff₀ hw, div_le_iff₀ hw]
  simp only [win, node, mem_Ioc]
  constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)

/-- The step function vanishes outside `(−L, L]`. -/
theorem step_zero (f : ℝ → ℝ) {x : ℝ} (hx : x ∉ Ioc (-L) L) : step f L N x = 0 :=
  Finset.sum_eq_zero fun j hj => by
    rw [indicator_of_notMem (fun hm => hx (win_subset hL hN hj hm)), mul_zero]

/-- **The step function is close to `f`**: `|f − step f| ≤ ω · 1_{(−L, L]}`. -/
theorem step_close {f : ℝ → ℝ} (hf0 : ∀ x, x ∉ Ioc (-L) L → f x = 0) {ω : ℝ}
    (hω : ∀ x y, |x - y| ≤ width L N → |f x - f y| ≤ ω) (x : ℝ) :
    |f x - step f L N x| ≤ ω * (Ioc (-L) L).indicator 1 x := by
  have hw := width_pos hL hN
  by_cases hx : x ∈ Ioc (-L) L
  · set k := ⌈(x + L) / width L N⌉₊ with hk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos (by linarith [hx.1]) hw)).ne'
    have hkN : k ≤ N := by
      rw [hk, Nat.ceil_le, div_le_iff₀ hw, mul_width hL hN]
      linarith [hx.2]
    have hmem : x ∈ win L N (k - 1) := (mem_win_iff hL hN).2 (by omega)
    have hs : step f L N x = f (node L N (k - 1)) := by
      unfold step
      rw [Finset.sum_eq_single (k - 1)]
      · rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
      · intro j _ hj
        rw [indicator_of_notMem, mul_zero]
        intro hm
        have := (mem_win_iff hL hN).1 hm
        exact hj (by omega)
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    rw [hs, indicator_of_mem hx, Pi.one_apply, mul_one]
    apply hω
    have h1 := hmem.1
    have h2 := hmem.2
    rw [abs_le]
    constructor <;> linarith
  · rw [indicator_of_notMem hx, mul_zero, hf0 x hx, step_zero hL hN f hx, sub_zero, abs_zero]

/-- **The integral of the step function**: `∫ step f = Σ_j f (node j) · 2L/N`. -/
theorem integral_step (f : ℝ → ℝ) :
    ∫ x, step f L N x = ∑ j ∈ Finset.range N, f (node L N j) * width L N := by
  have hw := width_pos hL hN
  unfold step
  rw [integral_finsetSum (f := fun j x => f (node L N j) * (win L N j).indicator 1 x) _
    fun j _ => (integrable_ind _ _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, win, integral_indicator_one measurableSet_Ioc,
    Real.volume_real_Ioc_of_le (by linarith)]
  ring

/-- **The integral side**: `|∫ f − ∫ step f| ≤ 2L ω`. -/
theorem integral_close {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hf0 : ∀ x, x ∉ Ioc (-L) L → f x = 0) {ω : ℝ}
    (hω : ∀ x y, |x - y| ≤ width L N → |f x - f y| ≤ ω) :
    |(∫ x, f x) - ∫ x, step f L N x| ≤ ω * (2 * L) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hs
  have hsi : Integrable (step f L N) :=
    integrable_finsetSum _ fun j _ => (integrable_ind _ _).const_mul _
  rw [← integral_sub hfi hsi, ← Real.norm_eq_abs]
  calc ‖∫ x, f x - step f L N x‖ ≤ ∫ x, ω * (Ioc (-L) L).indicator 1 x :=
        norm_integral_le_of_norm_le ((integrable_ind _ _).const_mul ω)
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact step_close hL hN hf0 hω x)
    _ = ω * (2 * L) := by
        rw [integral_const_mul, integral_indicator_one measurableSet_Ioc,
          Real.volume_real_Ioc_of_le (by linarith)]
        ring

omit hL hN in
/-- **The prime sum of the step function**: `Σ_j f (node j) · W_j(t)`. -/
theorem primeSum_step (f : ℝ → ℝ) (t : ℝ) :
    primeSum (step f L N) t = ∑ j ∈ Finset.range N, f (node L N j) * primeSum ((win L N j).indicator 1) t := by
  unfold primeSum step
  have hsum : ∀ j ∈ Finset.range N, Summable fun p : Nat.Primes =>
      Real.log p / p * (f (node L N j) * (win L N j).indicator 1 (Real.log p - t)) := fun j _ =>
    ((summable_primeSum (K := node L N j + width L N) (g := (win L N j).indicator 1)
      (fun x hx => indicator_zero hx) t).mul_left (f (node L N j))).congr fun p => by ring
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tsum_mul_left]
  congr 1
  funext p
  ring

/-- **The prime side**: `|Σ_p w_p f − Σ_p w_p step f| ≤ ω · W_t(−L, L)`. -/
theorem primeSum_close {f : ℝ → ℝ} (hf0 : ∀ x, x ∉ Ioc (-L) L → f x = 0) {ω : ℝ}
    (hω : ∀ x y, |x - y| ≤ width L N → |f x - f y| ≤ ω) (t : ℝ) :
    |primeSum f t - primeSum (step f L N) t| ≤ ω * primeSum ((Ioc (-L) L).indicator 1) t := by
  have out : ∀ x, L < x → x ∉ Ioc (-L) L := fun x hx hm => absurd hm.2 (not_le.2 hx)
  have hsf := summable_primeSum (K := L) (g := f) (fun x hx => hf0 x (out x hx)) t
  have hss := summable_primeSum (K := L) (g := step f L N) (fun x hx => step_zero hL hN f (out x hx)) t
  have hsi := (summable_primeSum (K := L) (g := (Ioc (-L) L).indicator 1) (fun x hx => indicator_zero hx) t).mul_left ω
  have term : ∀ p : Nat.Primes,
      |Real.log p / p * f (Real.log p - t) - Real.log p / p * step f L N (Real.log p - t)| ≤
        ω * (Real.log p / p * (Ioc (-L) L).indicator 1 (Real.log p - t)) := fun p => by
    have hw : 0 ≤ Real.log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)) (Nat.cast_nonneg _)
    rw [← mul_sub, abs_mul, abs_of_nonneg hw, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (step_close hL hN hf0 hω _) hw
  unfold primeSum
  rw [← hsf.tsum_sub hss, ← tsum_mul_left, abs_le]
  constructor
  · rw [← tsum_neg]
    exact hsi.neg.tsum_le_tsum (fun p => (abs_le.1 (term p)).1) (hsf.sub hss)
  · exact (hsf.sub hss).tsum_le_tsum (fun p => (abs_le.1 (term p)).2) hsi

end Grid

/-- **The smoothed prime number theorem**: `Σ_p (log p / p) f(log p − t) → ∫ f` as `t → ∞`. -/
theorem primeSum_tendsto {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (primeSum f) atTop (𝓝 (∫ t, f t)) := by
  obtain ⟨L, hL, hf0⟩ := exists_window hs
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K := Real.exp (2 * L) + 2 * L + 1 with hK
  have hK0 : 0 < K := by positivity
  set ω := ε / (4 * K) with hωdef
  have hω0 : 0 < ω := by positivity
  obtain ⟨d0, hd0, hd⟩ := Metric.uniformContinuous_iff.1 (hs.uniformContinuous_of_continuous hf) ω hω0
  set q := ε / (4 * (2 * L * M + 1)) with hq
  have hq0 : 0 < q := by positivity
  set d := min (min (d0 / 2) 1) q with hd_def
  have hd_pos : 0 < d := lt_min (lt_min (by linarith) one_pos) hq0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * L / d)
  have hNr : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNr
  have hw := width_pos hL hN0
  have hNw := mul_width hL hN0
  have hwd : width L N < d := by
    rw [div_lt_iff₀ hd_pos] at hN
    have : width L N * N < d * N := by rw [mul_comm, hNw]; linarith
    exact lt_of_mul_lt_mul_right this hNr.le
  have hwd0 : width L N < d0 := by
    have := (hwd.trans_le ((min_le_left _ _).trans (min_le_left _ _))); linarith
  have hw1 : width L N ≤ 1 := (hwd.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hwq : width L N ≤ q := hwd.le.trans (min_le_right _ _)
  have hω : ∀ x y, |x - y| ≤ width L N → |f x - f y| ≤ ω := fun x y h => by
    have := hd (a := x) (b := y) (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  set η := ε / (4 * (N * M + 1)) with hηdef
  have hη0 : 0 < η := by positivity
  have hall : ∀ᶠ t in atTop, (∀ j ∈ Finset.range N,
      |primeSum ((win L N j).indicator 1) t - width L N| ≤ width L N ^ 2 + η) ∧
      primeSum ((Ioc (-L) L).indicator 1) t ≤ Real.exp (L - -L) - 1 + 1 := by
    refine ((eventually_all_finset _).2 fun j _ => ?_).and ?_
    · exact window_near (node L N j) hw hw1 hη0
    · filter_upwards [window_bounds (a := -L) (b := L) (by linarith) one_pos] with t ht
      exact ht.2
  obtain ⟨T, hT⟩ := eventually_atTop.1 hall
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨hwin, hbig⟩ := hT t ht
  rw [show L - -L = 2 * L by ring, sub_add_cancel] at hbig
  rw [Real.dist_eq]
  have h1 := primeSum_close hL hN0 hf0 hω t
  have h2 := integral_close hL hN0 hf hs hf0 hω
  have h3 : |primeSum (step f L N) t - ∫ x, step f L N x| ≤ N * M * (width L N ^ 2 + η) := by
    rw [primeSum_step, integral_step hL hN0, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range N, (f (node L N j) * primeSum ((win L N j).indicator 1) t -
          f (node L N j) * width L N)|
        ≤ ∑ j ∈ Finset.range N, |f (node L N j) * primeSum ((win L N j).indicator 1) t -
          f (node L N j) * width L N| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range N, M * (width L N ^ 2 + η) := Finset.sum_le_sum fun j hj => by
          rw [← mul_sub, abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using hM _) (hwin j hj) (abs_nonneg _) hM0
      _ = N * M * (width L N ^ 2 + η) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- the three errors
  have e1 : ω * primeSum ((Ioc (-L) L).indicator 1) t + ω * (2 * L) ≤ ε / 4 := by
    have hωK : ω * K = ε / 4 := by rw [hωdef]; field_simp
    have : ω * primeSum ((Ioc (-L) L).indicator 1) t ≤ ω * Real.exp (2 * L) :=
      mul_le_mul_of_nonneg_left hbig hω0.le
    nlinarith
  have e2 : (N : ℝ) * M * width L N ^ 2 ≤ ε / 4 := by
    have hqq : q * (2 * L * M + 1) = ε / 4 := by rw [hq]; field_simp
    have : (N : ℝ) * M * width L N ^ 2 = 2 * L * M * width L N := by
      rw [← hNw]; ring
    rw [this]
    have h2LM : 0 ≤ 2 * L * M := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hwq h2LM]
  have e3 : (N : ℝ) * M * η ≤ ε / 4 := by
    have hηN : η * (N * M + 1) = ε / 4 := by rw [hηdef]; field_simp
    nlinarith
  have hsplit : primeSum f t - ∫ x, f x = (primeSum f t - primeSum (step f L N) t) +
      (primeSum (step f L N) t - ∫ x, step f L N x) - ((∫ x, f x) - ∫ x, step f L N x) := by ring
  rw [hsplit]
  have habs := abs_sub (primeSum f t - primeSum (step f L N) t +
      (primeSum (step f L N) t - ∫ x, step f L N x)) ((∫ x, f x) - ∫ x, step f L N x)
  have habs2 := abs_add_le (primeSum f t - primeSum (step f L N) t)
      (primeSum (step f L N) t - ∫ x, step f L N x)
  nlinarith

/-- **constantterm/gln's `PrimeNumbers` is a theorem**, from the tree's sharp prime number theorem. -/
theorem primeNumbers : PrimeNumbers := ⟨fun _ hf hs => primeSum_tendsto hf hs⟩

instance : PrimeNumbers := primeNumbers

end RH.MeetIntegers.GLnPrimes
