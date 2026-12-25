import Vendor.Whole.Dec23.OneBox.Flux

/-!
# The twisted trace of a positive kernel against a charged function

`K` is a continuous symmetric kernel with a positive operator on a compact probability space, and `κ` an involution of it
(`RH.OneBox.Twist`, `Vendor/Whole/Dec23/OneBox/Flux.lean`). `trZ` is the trace of `T^n` and `tw` the trace of `T^n J`.

* `iter_twist_le`: `K^n(x, κx) ≤ K^n(x, x)` at every point, `n ≥ 2`.
* `iter_le_exp`: if `K(x, y) ≤ exp(-c (f x - f y)²)`, then `K^{n+1}(x, y) ≤ exp(-c (f x - f y)²/(n+1))`.
* `integral_insert`: `∫ F(u_0) ∏ K(u_t, u_{t+1}) = ∫ F(x) K^n(x, x)`.
* **`tw_le_of_charge`**: if `f` is odd under `κ`, `|f| ≤ 1`, and its square has the thermal average at least `δ`, then
  `tw ≤ (1 - δ + ε) trZ + exp(-4cε/n)`.

Used by name: `Twist`, `trZ`, `tw`, `iter_κ`, `iter`, `kerOp`, `rowVec`, `smooth`. New: the four statements.

Why it is here: with `K` the transfer kernel of the 4D lattice, `κ` the centre flip and `f` the trace of the Polyakov loop,
the last statement bounds the twisted partition function away from the untwisted one, which keeps the electric flux of a
fixed box from vanishing at weak coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.YmChainJoins

open MeasureTheory Filter Topology RH.TransferOperator RH.OneBox

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

/-- The iterated kernel is a matrix element of a power of the operator between two rows. -/
theorem iter_eq_inner (hK : ∀ x y, K (x, y) = K (y, x)) (k : ℕ) (x y : X) :
    iter μ K (k + 1) (x, y) = inner ℝ (rowVec μ K x) ((kerOp μ K ^ k) (rowVec μ K y)) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, show ((1 : L2 μ →L[ℝ] L2 μ) (rowVec μ K y)) = rowVec μ K y from rfl, inner_rowVec_rowVec]
    show ∫ z, K (x, z) * K (z, y) ∂μ = _
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hK z y])
  | succ k ih =>
    show ∫ z, K (x, z) * iter μ K (k + 1) (z, y) ∂μ = _
    rw [inner_rowVec]
    refine integral_congr_ae ?_
    have h : (kerOp μ K ^ (k + 1)) (rowVec μ K y) = kerOp μ K ((kerOp μ K ^ k) (rowVec μ K y)) := by
      rw [pow_succ']; rfl
    rw [h]
    filter_upwards [kerOp_ae_smooth μ K ((kerOp μ K ^ k) (rowVec μ K y))] with z hz
    rw [hz, smooth_apply, ih]

theorem pow_symm (hK : ∀ x y, K (x, y) = K (y, x)) (j : ℕ) (f g : L2 μ) :
    inner ℝ ((kerOp μ K ^ j) f) g = inner ℝ f ((kerOp μ K ^ j) g) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    have h : inner ℝ (kerOp μ K ((kerOp μ K ^ j) f)) g = inner ℝ ((kerOp μ K ^ j) f) (kerOp μ K g) :=
      kerOp_symm μ hK _ g
    calc inner ℝ ((kerOp μ K ^ (j + 1)) f) g = inner ℝ (kerOp μ K ((kerOp μ K ^ j) f)) g := by rw [pow_succ']; rfl
      _ = inner ℝ f ((kerOp μ K ^ j) (kerOp μ K g)) := by rw [h, ih]
      _ = _ := by rw [pow_succ]; rfl

/-- The powers of a symmetric operator with a positive form have a positive form. -/
theorem pow_form_nonneg (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) (k : ℕ)
    (f : L2 μ) : 0 ≤ inner ℝ f ((kerOp μ K ^ k) f) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have h : (kerOp μ K ^ (2 * j)) f = (kerOp μ K ^ j) ((kerOp μ K ^ j) f) := by rw [two_mul, pow_add]; rfl
    rw [h, ← pow_symm hK]
    exact real_inner_self_nonneg
  · have h : (kerOp μ K ^ (2 * j + 1)) f = (kerOp μ K ^ j) (kerOp μ K ((kerOp μ K ^ j) f)) := by
      rw [show 2 * j + 1 = j + (1 + j) by ring, pow_add, pow_add, pow_one]; rfl
    rw [h, ← pow_symm hK]
    exact hpos _

/-- **The twisted weight of a point is at most its weight**, for a period `≥ 2`. -/
theorem iter_twist_le (τ : Twist μ K) (hK : ∀ x y, K (x, y) = K (y, x))
    (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) (k : ℕ) (x : X) :
    iter μ K (k + 1) (x, τ.κ x) ≤ iter μ K (k + 1) (x, x) := by
  have h := pow_form_nonneg hK hpos k (rowVec μ K x - rowVec μ K (τ.κ x))
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← iter_eq_inner hK, ← iter_eq_inner hK,
    ← iter_eq_inner hK, ← iter_eq_inner hK, τ.iter_κ] at h
  have e : iter μ K (k + 1) (τ.κ x, x) = iter μ K (k + 1) (x, τ.κ x) := by
    conv_lhs => rw [← τ.invol x, τ.invol (τ.κ x)]
    exact τ.iter_κ _ _ _
  linarith

/-- **A Gaussian bound of one step gives one of `n + 1` steps**, with the constant divided by `n + 1`. -/
theorem iter_le_exp {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ p, 0 ≤ K p)
    (h : ∀ x y, K (x, y) ≤ Real.exp (-(c * (f x - f y) ^ 2))) (n : ℕ) (x y : X) :
    0 ≤ iter μ K n (x, y) ∧ iter μ K n (x, y) ≤ Real.exp (-(c * (f x - f y) ^ 2 / (n + 1))) := by
  induction n generalizing x with
  | zero =>
    refine ⟨h0 _, (h x y).trans (le_of_eq ?_)⟩
    simp
  | succ n ih =>
    have hcont : Continuous fun z => K (x, z) * iter μ K n (z, y) :=
      (K.continuous.comp (Continuous.prodMk_right x)).mul ((iter μ K n).continuous.comp (Continuous.prodMk_left y))
    refine ⟨integral_nonneg fun z => mul_nonneg (h0 _) (ih z).1, ?_⟩
    have hle : ∀ z, K (x, z) * iter μ K n (z, y) ≤ Real.exp (-(c * (f x - f y) ^ 2 / ((n + 1 : ℕ) + 1))) := fun z => by
      refine (mul_le_mul (h x z) (ih z).2 (ih z).1 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hn : (0 : ℝ) < n + 1 := by positivity
      have key : (f x - f y) ^ 2 / ((n + 1 : ℕ) + 1) ≤ (f x - f z) ^ 2 + (f z - f y) ^ 2 / (n + 1) := by
        rw [div_le_iff₀ (by positivity), ← sub_nonneg]
        push_cast
        have : ((f x - f z) ^ 2 + (f z - f y) ^ 2 / (n + 1)) * (↑n + 1 + 1) - (f x - f y) ^ 2 =
            ((n + 1) * (f x - f z) - (f z - f y)) ^ 2 / (n + 1) := by
          field_simp; ring
        rw [this]
        positivity
      have := mul_le_mul_of_nonneg_left key hc
      rw [mul_div_assoc, mul_div_assoc]
      linarith
    have := integral_mono (cint μ hcont) (integrable_const _) hle
    rw [integral_const, probReal_univ, one_smul] at this
    exact this

/-- **The cyclic integral with a function of one slice inserted.** -/
theorem integral_insert (K : C(X × X, ℝ)) {F : X → ℝ} (hF : Continuous F) (n : ℕ) :
    ∫ u : Fin (n + 1) → X, F (u 0) * ∏ t : Fin (n + 1), K (u t, u (t + 1)) ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ x, F x * iter μ K n (x, x) ∂μ := by
  simp only [prod_cyclic]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
  have hv : ∀ p : X × (Fin n → X),
      F (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0) *
      path K n (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0)
        (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0)
        (Fin.tail ((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X)) =
      F p.1 * path K n p.1 p.1 p.2 := fun p => by
    have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p : Fin (n + 1) → X) =
        Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
    rw [e, Fin.cons_zero, Fin.tail_cons]
  simp only [hv]
  have hc : Continuous fun p : X × (Fin n → X) => F p.1 * path K n p.1 p.1 p.2 :=
    (hF.comp continuous_fst).mul ((continuous_path K n).comp (f := fun p : X × (Fin n → X) => (p.1, p.1, p.2)) (by fun_prop))
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul, integral_path μ K n x x]

/-- **The twisted trace against a charged function.** Let `f` be odd under the involution, `|f| ≤ 1`, with
`K(x, y) ≤ exp(-c (f x - f y)²)`. In the twisted trace `f` returns to `-f`, so `f` is near `0` there; in the trace `f²` has an
average at least `δ`. So `tw ≤ (1 - δ + ε) trZ + exp(-4cε/n)`, `n = k + 2`. -/
theorem tw_le_of_charge (τ : Twist μ K) (hK : ∀ x y, K (x, y) = K (y, x)) (hK0 : ∀ p, 0 ≤ K p)
    (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {f : X → ℝ} (hf : Continuous f) (hf1 : ∀ x, f x ^ 2 ≤ 1)
    (hodd : ∀ x, f (τ.κ x) = -f x) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x y, K (x, y) ≤ Real.exp (-(c * (f x - f y) ^ 2)))
    (k : ℕ) {δ : ℝ} (hδ : δ * trZ μ K (k + 2) ≤ ∫ x, f x ^ 2 * iter μ K (k + 1) (x, x) ∂μ) {ε : ℝ} (hε : 0 < ε) :
    τ.tw (k + 2) ≤ (1 - δ + ε) * trZ μ K (k + 2) + Real.exp (-(4 * c * ε / (k + 2))) := by
  set G : X → ℝ := fun x => iter μ K (k + 1) (x, x) with hG
  set H : X → ℝ := fun x => iter μ K (k + 1) (x, τ.κ x) with hH
  have cG : Continuous G := (iter μ K (k + 1)).continuous.comp (by fun_prop)
  have cH : Continuous H := (iter μ K (k + 1)).continuous.comp (continuous_id.prodMk τ.cont)
  have hHG : ∀ x, H x ≤ G x := iter_twist_le τ hK hpos k
  have hH0 : ∀ x, 0 ≤ H x := fun x => (iter_le_exp hc hK0 hb (k + 1) x (τ.κ x)).1
  have hpt : ∀ x, H x ≤ (1 + ε) * G x - f x ^ 2 * G x + Real.exp (-(4 * c * ε / (k + 2))) := fun x => by
    have h1 : f x ^ 2 * H x ≤ ε * G x + Real.exp (-(4 * c * ε / (k + 2))) := by
      rcases le_or_gt (f x ^ 2) ε with h | h
      · have := mul_le_mul h (hHG x) (hH0 x) hε.le
        linarith [Real.exp_pos (-(4 * c * ε / (k + 2)))]
      · have h2 := (iter_le_exp hc hK0 hb (k + 1) x (τ.κ x) (μ := μ)).2
        rw [hodd] at h2
        have h3 : H x ≤ Real.exp (-(4 * c * ε / (k + 2))) := by
          refine h2.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
          have e : c * (f x - -f x) ^ 2 / ((k + 1 : ℕ) + 1) = 4 * c * f x ^ 2 / (k + 2) := by push_cast; ring
          rw [e]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.le (by positivity)) (by positivity)
        have h4 := mul_le_mul (hf1 x) h3 (hH0 x) zero_le_one
        have := mul_nonneg hε.le ((hH0 x).trans (hHG x))
        linarith
    have h5 := mul_le_mul_of_nonneg_left (hHG x) (sub_nonneg.2 (hf1 x))
    linarith
  have i1 := cint μ cG
  have i2 : Integrable (fun x => f x ^ 2 * G x) μ := cint μ ((hf.pow 2).mul cG)
  have i3 : Integrable (fun x => (1 + ε) * G x - f x ^ 2 * G x) μ := (i1.const_mul (1 + ε)).sub i2
  have h : ∫ x, H x ∂μ ≤ ∫ x, ((1 + ε) * G x - f x ^ 2 * G x + Real.exp (-(4 * c * ε / (k + 2)))) ∂μ :=
    integral_mono (cint μ cH) (i3.add (integrable_const _)) hpt
  have e : ∫ x, ((1 + ε) * G x - f x ^ 2 * G x + Real.exp (-(4 * c * ε / (k + 2)))) ∂μ =
      (1 + ε) * trZ μ K (k + 2) - ∫ x, f x ^ 2 * G x ∂μ + Real.exp (-(4 * c * ε / (k + 2))) := by
    rw [integral_add i3 (integrable_const _), integral_sub (i1.const_mul (1 + ε)) i2,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    rfl
  have h' : τ.tw (k + 2) ≤ (1 + ε) * trZ μ K (k + 2) - ∫ x, f x ^ 2 * G x ∂μ + Real.exp (-(4 * c * ε / (k + 2))) := by
    rw [← e]; exact h
  linarith

end RH.YmChainJoins

#print axioms RH.YmChainJoins.tw_le_of_charge
