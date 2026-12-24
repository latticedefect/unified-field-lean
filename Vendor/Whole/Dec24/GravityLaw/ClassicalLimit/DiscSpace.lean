import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.TraceSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-!
# The Banach space of the disc, nuclear operators and their trace

`W` is the space of the functions `∑ aⱼ (⅔(z − 1))ʲ` with `∑ |aⱼ| < ∞`: holomorphic on the disc `|z − 1| < 3/2`, continuous
on its closure (`fn`, `disc`). It is `ℓ¹` of the Taylor coefficients, with its norm.

* `IsNuclear`: a sum `∑ φₙ ⊗ xₙ` with `∑ ‖φₙ‖ ‖xₙ‖ < ∞`.
* `Tr`: the sum of the diagonal entries; `Tr_eq_of_nuclear`: it is `∑ φₙ(xₙ)` for every nuclear representation.
* `isNuclear_of_rowBound`: summable rows make an operator nuclear.
* `mtr_entry`: the traces of the powers of the matrix are the traces of the powers of the operator.

On the proof path: `W` is the space on which Mayer's transfer operator acts, and `Tr` the trace in its determinant.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology ENNReal
open Filter

/-- The Taylor coefficients of the functions on the disc: `ℓ¹`. -/
abbrev W := lp (fun _ : ℕ => ℂ) 1

theorem summable_W (a : W) : Summable fun j => ‖a j‖ := by
  have := (lp.memℓp a).summable (by simp)
  simpa using this

theorem norm_W (a : W) : ‖a‖ = ∑' j, ‖a j‖ := by
  have := lp.norm_eq_tsum_rpow (p := 1) (by simp) a
  simpa using this

/-- An element of `W` from an absolutely summable sequence. -/
def mkW (f : ℕ → ℂ) (h : Summable fun j => ‖f j‖) : W :=
  ⟨f, memℓp_gen (by simpa using h)⟩

@[simp] theorem mkW_apply (f : ℕ → ℂ) (h : Summable fun j => ‖f j‖) (j : ℕ) : mkW f h j = f j := rfl

/-- The basis vector `(⅔(z − 1))ᵏ`. -/
def e (k : ℕ) : W := lp.single 1 k (1 : ℂ)

theorem e_apply (k j : ℕ) : e k j = if j = k then 1 else 0 := by
  rw [e, lp.single_apply, Pi.single_apply]

theorem norm_e (k : ℕ) : ‖e k‖ = 1 := by
  rw [e, lp.norm_single (by simp)]; simp

/-- Every element is `∑ aₖ eₖ`. -/
theorem hasSum_e (a : W) : HasSum (fun k => a k • e k) a := by
  have := lp.hasSum_single (E := fun _ : ℕ => ℂ) (p := 1) (by simp) a
  convert! this using 2 with k
  ext j
  simp [e, lp.single_apply, Pi.single_apply]

/-- The `i`-th coefficient. -/
def ev (i : ℕ) : W →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 1 i

@[simp] theorem ev_apply (i : ℕ) (a : W) : ev i a = a i := rfl

/-- The value at `t`, `|t| ≤ 1`, of the power series with coefficients `a`. -/
def pt (t : ℂ) (ht : ‖t‖ ≤ 1) : W →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' j, a j * t ^ j
      map_add' := fun a b => by
        have h : ∀ a : W, Summable fun j => a j * t ^ j := fun a => Summable.of_norm_bounded (summable_W a) fun j => by
          rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
        rw [← (h a).tsum_add (h b)]
        exact tsum_congr fun j => by simp [add_mul]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← tsum_mul_left]
        exact tsum_congr fun j => by simp [mul_assoc] }
    1 fun a => by
      rw [one_mul, norm_W]
      exact tsum_of_norm_bounded (summable_W a).hasSum fun j => by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

theorem pt_apply (t : ℂ) (ht : ‖t‖ ≤ 1) (a : W) : pt t ht a = ∑' j, a j * t ^ j := rfl

theorem pt_e (t : ℂ) (ht : ‖t‖ ≤ 1) (k : ℕ) : pt t ht (e k) = t ^ k := by
  rw [pt_apply, tsum_eq_single k fun j hj => by simp [e_apply, hj]]
  simp [e_apply]

theorem summable_pt (a : W) {t : ℂ} (ht : ‖t‖ ≤ 1) : Summable fun j => ‖a j * t ^ j‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)) (summable_W a)

/-! ## Matrices and operators -/

/-- The matrix entry `(T eₖ)ᵢ`. -/
def entry (T : W →L[ℂ] W) (i k : ℕ) : ℂ := T (e k) i

/-- **The trace**: the sum of the diagonal entries. -/
def Tr (T : W →L[ℂ] W) : ℂ := ∑' i, entry T i i

theorem hasSum_apply (T : W →L[ℂ] W) (a : W) (i : ℕ) : HasSum (fun k => a k * entry T i k) (T a i) := by
  have := ((ev i).comp T).hasSum (hasSum_e a)
  simpa [entry] using this

theorem entry_mul (S T : W →L[ℂ] W) (i k : ℕ) : entry (S * T) i k = ∑' j, entry S i j * entry T j k := by
  have := (hasSum_apply S (T (e k)) i).tsum_eq
  show S (T (e k)) i = _
  rw [← this]
  exact tsum_congr fun j => by rw [mul_comm]; rfl

theorem entry_pow (T : W →L[ℂ] W) (n i k : ℕ) : entry (T ^ (n + 1)) i k = mpow (entry T) n i k := by
  induction n generalizing i k with
  | zero => simp [mpow]
  | succ n ih =>
    rw [pow_succ, entry_mul]
    simp only [mpow]
    exact tsum_congr fun j => by rw [ih]

/-- The traces of the powers of the matrix are the traces of the powers of the operator. -/
theorem mtr_entry (T : W →L[ℂ] W) (n : ℕ) : mtr (entry T) n = Tr (T ^ (n + 1)) :=
  tsum_congr fun i => (entry_pow T n i i).symm

/-- **The Fredholm determinant** `det (1 − T)` of an operator on `W`. -/
def Det (T : W →L[ℂ] W) : ℂ := fdet fun i k => -entry T i k

/-- **`det (1 − T) = exp (−∑ Tr(T^{n+1})/(n+1))`** when the trace series converges absolutely. -/
theorem Det_eq_exp {T : W →L[ℂ] W} {R : ℕ → ℝ} (h : RowBound (entry T) R)
    (hs : Summable fun n : ℕ => ‖Tr (T ^ (n + 1))‖ / (n + 1)) :
    Det T = Complex.exp (-∑' n : ℕ, Tr (T ^ (n + 1)) / (n + 1)) := by
  have := fdet_neg_eq_exp h (by simpa only [mtr_entry] using hs)
  simp only [mtr_entry] at this
  exact this

/-! ## Nuclear operators -/

/-- **A nuclear operator** on a normed space: `T v = ∑ φₙ(v) xₙ` with `∑ ‖φₙ‖ ‖xₙ‖ < ∞`. -/
def IsNuclear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E) : Prop :=
  ∃ (φ : ℕ → E →L[ℂ] ℂ) (x : ℕ → E), (Summable fun n => ‖φ n‖ * ‖x n‖) ∧ ∀ v, HasSum (fun n => φ n v • x n) (T v)

/-- An operator on `W` whose matrix has summable rows is nuclear. -/
theorem isNuclear_of_rowBound {T : W →L[ℂ] W} {R : ℕ → ℝ} (h : RowBound (entry T) R) : IsNuclear T := by
  refine ⟨fun i => (ev i).comp T, e, ?_, fun v => ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) h.sum
    rw [norm_e, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (h.nonneg i) fun a => ?_
    have h1 := hasSum_apply T a i
    show ‖T a i‖ ≤ _
    rw [← h1.tsum_eq, norm_W, ← tsum_mul_left]
    refine tsum_of_norm_bounded ((summable_W a).mul_left (R i)).hasSum fun k => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.entry_le i k) (norm_nonneg _)
  · simpa using hasSum_e (T v)

/-- **The trace does not depend on the representation**: `Tr T = ∑ φₙ(xₙ)` for every nuclear representation of `T`. -/
theorem Tr_eq_of_nuclear {T : W →L[ℂ] W} {φ : ℕ → W →L[ℂ] ℂ} {x : ℕ → W} (hs : Summable fun n => ‖φ n‖ * ‖x n‖)
    (hT : ∀ v, HasSum (fun n => φ n v • x n) (T v)) : Tr T = ∑' n, φ n (x n) := by
  have hle : ∀ n j, ‖φ n (e j) * x n j‖ ≤ ‖φ n‖ * ‖x n j‖ := fun n j => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (((φ n).le_opNorm _).trans (by rw [norm_e, mul_one])) (norm_nonneg _)
  have h2 : Summable (Function.uncurry fun n j => φ n (e j) * x n j) := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => ‖φ p.1‖ * ‖x p.1 p.2‖) ?_ fun p => hle p.1 p.2
    have h0 : 0 ≤ fun p : ℕ × ℕ => ‖φ p.1‖ * ‖x p.1 p.2‖ := fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have e1 : (fun n => ∑' j, ‖φ n‖ * ‖x n j‖) = fun n => ‖φ n‖ * ‖x n‖ :=
      funext fun n => by rw [tsum_mul_left, ← norm_W (x n)]
    refine (summable_prod_of_nonneg h0).2 ⟨fun n => (summable_W (x n)).mul_left ‖φ n‖, ?_⟩
    show Summable fun n => ∑' j, ‖φ n‖ * ‖x n j‖
    rw [e1]
    exact hs
  have h3 : ∀ i, entry T i i = ∑' n, φ n (e i) * x n i := fun i => by
    have := ((ev i).hasSum (hT (e i))).tsum_eq
    rw [entry, ← ev_apply, ← this]
    exact tsum_congr fun n => by simp
  rw [Tr, tsum_congr h3, Summable.tsum_comm h2]
  refine tsum_congr fun n => ?_
  have := ((φ n).hasSum (hasSum_e (x n))).tsum_eq
  rw [← this]
  exact tsum_congr fun j => by simp [mul_comm]

/-! ## Operators from arrays -/

/-- The operator with columns `c k`, `‖c k‖ ≤ B`. -/
def ofCol (c : ℕ → W) (B : ℝ) (hc : ∀ k, ‖c k‖ ≤ B) : W →L[ℂ] W :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' k, a k • c k
      map_add' := fun a b => by
        have h : ∀ a : W, Summable fun k => a k • c k := fun a =>
          Summable.of_norm_bounded ((summable_W a).mul_right B) fun k => by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hc k) (norm_nonneg _)
        rw [← (h a).tsum_add (h b)]
        exact tsum_congr fun j => by simp [add_smul]
      map_smul' := fun z a => by
        have h : Summable fun k => a k • c k :=
          Summable.of_norm_bounded ((summable_W a).mul_right B) fun k => by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hc k) (norm_nonneg _)
        rw [RingHom.id_apply, ← h.tsum_const_smul]
        exact tsum_congr fun j => by simp [mul_smul] }
    B fun a => by
      rw [norm_W a, mul_comm, ← tsum_mul_right]
      exact tsum_of_norm_bounded ((summable_W a).mul_right B).hasSum fun k => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hc k) (norm_nonneg _)

theorem ofCol_e (c : ℕ → W) (B : ℝ) (hc : ∀ k, ‖c k‖ ≤ B) (k : ℕ) : ofCol c B hc (e k) = c k := by
  show ∑' j, e k j • c j = c k
  rw [tsum_eq_single k fun j hj => by simp [e_apply, hj]]
  simp [e_apply]

theorem norm_ofCol_le (c : ℕ → W) (B : ℝ) (hc : ∀ k, ‖c k‖ ≤ B) : ‖ofCol c B hc‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ ((norm_nonneg _).trans (hc 0)) _

end RH.GravityLaw.ClassicalLimit
