import Definitions.Def_RH_HilbertPolya_Tower
import Vendor.Nov01.Throat
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Jacobi tower of the throat converges to the throat: `jacobi_throat`

Tom, 2026-12-29: "Close jacobi_throat", "Try the new quadrature theorem on the open sorry in JacobiTower".

`intake/raw/openai_bridge/lean/OAI/Bridge/JacobiTower.lean` (2026-10-20) builds the tower `J_N = ∑_{n<N} b_{n+1}(T_n + T_n*)` on `ℓ²(ℕ)`, `b_n = √(n(n − ½))`,
the Jacobi matrix of the throat measure, and leaves one `sorry`: that `⟨e₀, e^{iuJ_N} e₀⟩` tends to the throat coefficient `⟨ξ|U_u|ξ⟩ = 1/√cosh u`
(`RH.Thesis.Throat.throat_vendored`). Its note calls it Gauss quadrature of the throat measure, and its `b_n` were checked in exact rationals to `n ≤ 59`
(`prolate_gate127/a_exact_jacobi.py`). The definitions are carried here unchanged, on the tree's `RH.HilbertPolya.Tower`.

**The route.** Not quadrature: the evolution has a closed form. `J = K₊ + K₋` in the discrete series of `su(1, 1)` with Bargmann index `¼`, and the
coherent state `F_m(u) = c_m i^m tanh(u)^m / √(cosh u)`, `c_m = b₁ ⋯ b_m / m!`, solves `F' = i J F` coordinate by coordinate (`hasDerivAt_F`). Cut at `N`,
it solves the cut equation up to one term at the edge, `i b_{N+1} F_{N+1}(u) e_N` (`hasDerivAt_FN`). Since `e^{−isJ_N}` is unitary, Duhamel's formula
bounds the distance between `e^{iuJ_N} e₀` and the cut coherent state by `|u| (N + 1) tanh(|u|)^{N+1}` (`norm_evolution_sub_le`), and that tends to `0`.

* `jacobi_apply`: the coordinates of `J_N x`. `FN_apply`: the cut coherent state has coordinates `F_j(u)` for `j ≤ N`.
* **`hasDerivAt_F`**: `F_m' = i (b_m F_{m−1} + b_{m+1} F_{m+1})`, from `b_m c_{m−1} = m c_m` and `b_{m+1} c_{m+1} = (m + ½) c_m`.
* **`norm_evolution_sub_le`**: `‖e^{iuJ_N} e₀ − F^N(u)‖ ≤ |u| (N + 1) tanh(|u|)^{N+1}`.
* **`jacobi_throat_closed`**, **`jacobi_throat`**: the limit, in both of the bridge file's forms.

**What the quadrature theorem gives.** `RadauNodes.quadrature` makes a finite rule exact once its nodal polynomial is orthogonal. Here that would give
`⟨e₀, p(J_N) e₀⟩ = ∫ p dν` for `deg p ≤ 2N + 1` only after identifying the moments of the tower with those of `ν` (the computation checked to `n ≤ 59`),
and the limit would still need Markov's theorem for a determinate measure. The coherent state does both at once and is not used through moments.

**Triviality check.** The limit is not built in: `J_N` is defined from `b_n` alone, and `1/√cosh` enters only as the `0`-th coordinate of a vector whose
derivative is checked against `J_N`. Classical: the `su(1, 1)` coherent states (Perelomov) and the Meixner–Pollaczek recurrence.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JacobiThroat

open scoped InnerProductSpace
open Filter Topology RH.HilbertPolya

/-! ## 1. The tower (from `OAI/Bridge/JacobiTower.lean`) -/

/-- `ℓ²(ℕ)`. -/
abbrev E := lp (fun _ : ℕ => ℂ) 2

/-- The standard basis vector `e_n`. -/
def e (n : ℕ) : E := lp.single 2 n 1

/-- `T_n = |e_n⟩⟨e_{n+1}|`. -/
def shiftUp (n : ℕ) : E →L[ℂ] E := (innerSL ℂ (e (n + 1))).smulRight (e n)

/-- The Meixner–Pollaczek (`λ = ¼`) off-diagonal `b_n = √(n(n − ½))`. -/
def b (n : ℕ) : ℝ := √(n * (n - 1 / 2))

/-- **The level-`N` Jacobi matrix of the throat measure.** -/
def jacobi (N : ℕ) : E →L[ℂ] E :=
  ∑ n ∈ Finset.range N, ((b (n + 1) : ℝ) : ℂ) • (shiftUp n + star (shiftUp n))

/-- A real combination of `T + T*` is self-adjoint. -/
theorem combo_selfAdjoint (T : ℕ → E →L[ℂ] E) (c : ℕ → ℝ) (N : ℕ) :
    IsSelfAdjoint (∑ n ∈ Finset.range N, ((c n : ℝ) : ℂ) • (T n + star (T n))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    refine ih.add ?_
    have h1 : IsSelfAdjoint ((c N : ℝ) : ℂ) := by
      rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
    exact h1.smul (IsSelfAdjoint.add_star_self _)

theorem jacobi_selfAdjoint (N : ℕ) : IsSelfAdjoint (jacobi N) :=
  combo_selfAdjoint shiftUp (fun n => b (n + 1)) N

/-- **The Jacobi tower**, a `HilbertPolya.Tower` built from the throat measure alone. -/
def jacobiTower : Tower E := ⟨jacobi, jacobi_selfAdjoint⟩

theorem evolution_coe (N : ℕ) (t : ℝ) :
    (jacobiTower.evolution N t : E →L[ℂ] E) = NormedSpace.exp (Complex.I • ((t : ℂ) • jacobi N)) :=
  selfAdjoint.expUnitary_coe _

/-! ## 2. Coordinates -/

theorem e_apply (n j : ℕ) : (e n : ℕ → ℂ) j = if j = n then 1 else 0 := by
  rw [e, lp.single_apply, Pi.single_apply]

theorem inner_e (n : ℕ) (x : E) : ⟪e n, x⟫_ℂ = (x : ℕ → ℂ) n := by
  rw [e, lp.inner_single_left]
  simp

theorem norm_e (n : ℕ) : ‖e n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]
  simp

theorem shiftUp_apply (n : ℕ) (x : E) : shiftUp n x = (x : ℕ → ℂ) (n + 1) • e n := by
  rw [shiftUp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_e]

theorem star_shiftUp (n : ℕ) : star (shiftUp n) = (innerSL ℂ (e n)).smulRight (e (n + 1)) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, shiftUp_apply, inner_smul_left, inner_smul_right, inner_e, inner_e,
    ← inner_conj_symm, inner_e]
  ring

theorem star_shiftUp_apply (n : ℕ) (x : E) : star (shiftUp n) x = (x : ℕ → ℂ) n • e (n + 1) := by
  rw [star_shiftUp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_e]

/-- **The coordinates of `J_N x`.** -/
theorem jacobi_apply (N : ℕ) (x : E) (j : ℕ) :
    (jacobi N x : ℕ → ℂ) j = (if j < N then (b (j + 1) : ℂ) * (x : ℕ → ℂ) (j + 1) else 0) +
      (if 1 ≤ j ∧ j ≤ N then (b j : ℂ) * (x : ℕ → ℂ) (j - 1) else 0) := by
  have h1 : ∀ n, ((b (n + 1) : ℝ) : ℂ) * ((x : ℕ → ℂ) (n + 1) * (if j = n then 1 else 0) + (x : ℕ → ℂ) n * (if j = n + 1 then 1 else 0)) =
      (if j = n then (b (j + 1) : ℂ) * (x : ℕ → ℂ) (j + 1) else 0) + (if j + 1 = n + 1 + 1 - 1 + 1 - 1 then 0 else 0) +
        (if j = n + 1 then (b j : ℂ) * (x : ℕ → ℂ) (j - 1) else 0) := by
    intro n
    rcases eq_or_ne j n with rfl | h
    · simp
    · rcases eq_or_ne j (n + 1) with rfl | h'
      · simp
      · simp [h, h']
  simp only [jacobi, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, shiftUp_apply,
    star_shiftUp_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, lp.coeFn_add, Pi.add_apply, Pi.smul_apply, e_apply,
    smul_eq_mul]
  rw [Finset.sum_congr rfl fun n _ => h1 n, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [ite_self, Finset.sum_const_zero, add_zero]
  congr 1
  · rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  · rcases j with _ | j
    · simp
    · have : (∑ n ∈ Finset.range N, if j + 1 = n + 1 then (b (j + 1) : ℂ) * (x : ℕ → ℂ) (j + 1 - 1) else 0) =
          if j < N then (b (j + 1) : ℂ) * (x : ℕ → ℂ) j else 0 := by
        simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_sub_cancel]
      rw [this]
      by_cases hj : j < N
      · rw [if_pos hj, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]
      · rw [if_neg hj, if_neg (by omega)]

/-! ## 3. The coherent state -/

/-- `c_m = b₁ ⋯ b_m / m!`. -/
def c : ℕ → ℝ
  | 0 => 1
  | m + 1 => c m * b (m + 1) / (m + 1)

/-- The real profile `tanh(u)^m / √(cosh u)`. -/
def g (m : ℕ) (u : ℝ) : ℝ := Real.tanh u ^ m / √(Real.cosh u)

/-- The `m`-th coordinate of the coherent state, `c_m i^m tanh(u)^m / √(cosh u)`. -/
def F (m : ℕ) (u : ℝ) : ℂ := (c m : ℂ) * Complex.I ^ m * (g m u : ℂ)

theorem b_zero : b 0 = 0 := by simp [b]

theorem b_nonneg (n : ℕ) : 0 ≤ b n := Real.sqrt_nonneg _

theorem b_succ_sq (m : ℕ) : b (m + 1) ^ 2 = (m + 1) * (m + 1 / 2) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [b, Real.sq_sqrt (by push_cast; nlinarith)]
  push_cast
  ring

theorem b_succ_le (m : ℕ) : b (m + 1) ≤ m + 1 := by
  nlinarith [b_succ_sq m, b_nonneg (m + 1), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem c_nonneg : ∀ m, 0 ≤ c m
  | 0 => zero_le_one
  | m + 1 => div_nonneg (mul_nonneg (c_nonneg m) (b_nonneg _)) (by positivity)

theorem c_le_one : ∀ m, c m ≤ 1
  | 0 => le_rfl
  | m + 1 => by
      show c m * b (m + 1) / (m + 1) ≤ 1
      rw [div_le_one (by positivity)]
      calc c m * b (m + 1) ≤ 1 * (m + 1) := mul_le_mul (c_le_one m) (b_succ_le m) (b_nonneg _) zero_le_one
        _ = m + 1 := one_mul _

theorem c_succ (m : ℕ) : b (m + 1) * c m = c (m + 1) * (m + 1) := by
  show _ = c m * b (m + 1) / (m + 1) * (m + 1)
  field_simp

theorem c_succ_succ (m : ℕ) : 2 * (b (m + 1 + 1) * c (m + 1 + 1)) = c (m + 1) * (2 * m + 3) := by
  show 2 * (b (m + 1 + 1) * (c (m + 1) * b (m + 1 + 1) / ((m + 1 : ℕ) + 1))) = _
  have h := b_succ_sq (m + 1)
  push_cast at h ⊢
  field_simp
  rw [h]
  ring

theorem hasDerivAt_tanh (u : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  have hc := Real.cosh_pos u
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc.ne'
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  refine h.congr_deriv ?_
  field_simp

theorem hasDerivAt_g (m : ℕ) (u : ℝ) :
    HasDerivAt (g m) ((m * Real.tanh u ^ (m - 1) - (m + 1 / 2) * Real.tanh u ^ (m + 1)) / √(Real.cosh u)) u := by
  have hc := Real.cosh_pos u
  have hs : 0 < √(Real.cosh u) := Real.sqrt_pos.2 hc
  have hsq : HasDerivAt (fun x => √(Real.cosh x)) (Real.sinh u / (2 * √(Real.cosh u))) u :=
    (Real.hasDerivAt_cosh u).sqrt hc.ne'
  have h := ((hasDerivAt_tanh u).pow m).div hsq hs.ne'
  have hsinh : Real.sinh u = Real.tanh u * Real.cosh u := by rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have hss : Real.cosh u = √(Real.cosh u) ^ 2 := (Real.sq_sqrt hc.le).symm
  have e : g m = fun x => Real.tanh x ^ m / √(Real.cosh x) := rfl
  rw [e]
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [hsinh]
  generalize Real.tanh u = t at *
  generalize hS : √(Real.cosh u) = S at *
  rw [hss]
  rcases m with _ | k
  · field_simp
    ring
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- **The coherent state solves the evolution equation**: `F_m' = i (b_m F_{m−1} + b_{m+1} F_{m+1})`. -/
theorem hasDerivAt_F (m : ℕ) (u : ℝ) :
    HasDerivAt (F m) (Complex.I * ((b m : ℂ) * F (m - 1) u + (b (m + 1) : ℂ) * F (m + 1) u)) u := by
  have h := ((hasDerivAt_g m u).ofReal_comp).const_mul ((c m : ℂ) * Complex.I ^ m)
  refine h.congr_deriv ?_
  symm
  rcases m with _ | k
  · have hc0 : c 0 = 1 := rfl
    have hc1 : c 1 = b 1 := by simp [c]
    have e1 : 2 * (b 1 * c 1) = 1 := by
      have h1 := b_succ_sq 0
      simp only [Nat.cast_zero, zero_add, one_mul] at h1
      rw [hc1, ← sq, h1]
      norm_num
    have h0 : 2 * ((b 1 : ℂ) * (c 1 : ℂ)) = 1 := by exact_mod_cast e1
    simp only [F, g, b_zero, hc0, Nat.zero_sub, zero_add, pow_zero, pow_one, Nat.cast_zero]
    push_cast
    linear_combination (Complex.I ^ 2 * (Complex.tanh (u : ℂ) / (√(Real.cosh u) : ℂ)) / 2) * h0 +
      (Complex.tanh (u : ℂ) / (√(Real.cosh u) : ℂ) / 2) * Complex.I_sq
  · have h1 : ((b (k + 1) : ℝ) : ℂ) * (c k : ℂ) = (c (k + 1) : ℂ) * ((k : ℂ) + 1) := by exact_mod_cast c_succ k
    have h2 : 2 * (((b (k + 1 + 1) : ℝ) : ℂ) * (c (k + 1 + 1) : ℂ)) = (c (k + 1) : ℂ) * (2 * (k : ℂ) + 3) := by
      exact_mod_cast c_succ_succ k
    simp only [F, g, Nat.add_sub_cancel]
    push_cast
    linear_combination (Complex.I * Complex.I ^ k * (Complex.tanh (u : ℂ) ^ k / (√(Real.cosh u) : ℂ))) * h1 +
      (Complex.I * Complex.I ^ k * (Complex.tanh (u : ℂ) ^ (k + 1 + 1) / (√(Real.cosh u) : ℂ)) * Complex.I ^ 2 / 2) * h2 +
      (Complex.I * Complex.I ^ k * (Complex.tanh (u : ℂ) ^ (k + 1 + 1) / (√(Real.cosh u) : ℂ)) * (c (k + 1) : ℂ) * ((k : ℂ) + 3 / 2)) *
        Complex.I_sq

/-! ## 4. The cut coherent state -/

/-- The coherent state cut at `N`. -/
def FN (N : ℕ) (u : ℝ) : E := ∑ m ∈ Finset.range (N + 1), F m u • e m

theorem FN_apply (N : ℕ) (u : ℝ) (j : ℕ) : (FN N u : ℕ → ℂ) j = if j ≤ N then F j u else 0 := by
  simp only [FN, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, e_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem FN_zero (N : ℕ) : FN N 0 = e 0 := by
  apply lp.ext
  funext j
  rw [FN_apply, e_apply]
  rcases j with _ | j
  · simp [F, g, c]
  · simp [F, g]

/-- **The cut coherent state solves the cut equation up to the edge term** `i b_{N+1} F_{N+1}(u) e_N`. -/
theorem hasDerivAt_FN (N : ℕ) (u : ℝ) :
    HasDerivAt (FN N) (Complex.I • jacobi N (FN N u) + (Complex.I * (b (N + 1) : ℂ) * F (N + 1) u) • e N) u := by
  have h : HasDerivAt (FN N) (∑ m ∈ Finset.range (N + 1),
      (Complex.I * ((b m : ℂ) * F (m - 1) u + (b (m + 1) : ℂ) * F (m + 1) u)) • e m) u := by
    unfold FN
    exact HasDerivAt.fun_sum fun m _ => (hasDerivAt_F m u).smul_const (e m)
  convert h using 1
  apply lp.ext
  funext j
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, lp.coeFn_add, Pi.add_apply, Pi.smul_apply, e_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, jacobi_apply, FN_apply]
  by_cases hjN : j < N
  · rw [if_pos hjN, if_pos (show j + 1 ≤ N by omega), if_neg (show j ≠ N by omega), if_pos (show j < N + 1 by omega)]
    rcases j with _ | j
    · rw [if_neg (by omega), b_zero]
      push_cast
      ring
    · rw [if_pos ⟨by omega, by omega⟩, if_pos (show j + 1 - 1 ≤ N by omega)]
      ring
  · rw [if_neg hjN]
    by_cases hj : j = N
    · subst hj
      rw [if_pos rfl, if_pos (show j < j + 1 by omega)]
      rcases j with _ | j
      · rw [if_neg (by omega), b_zero]
        push_cast
        ring
      · rw [if_pos ⟨by omega, le_rfl⟩, if_pos (show j + 1 - 1 ≤ j + 1 by omega)]
        ring
    · rw [if_neg (by omega), if_neg hj, if_neg (show ¬ j < N + 1 by omega)]
      simp

/-! ## 5. Duhamel -/

/-- The `ℚ`-algebra structure that `NormedSpace.exp`'s lemmas ask for, as in `selfAdjoint.expUnitary`. -/
abbrev ratAlg : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)

attribute [local instance] ratAlg

/-- `e^{−isJ_N}`, written as `exp(s • (−i J_N))`. -/
theorem exp_eq_evolution (N : ℕ) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobi N)) = (jacobiTower.evolution N (-s) : E →L[ℂ] E) := by
  rw [evolution_coe, smul_smul, smul_smul]
  congr 2
  push_cast
  ring

theorem exp_evolution (N : ℕ) (u : ℝ) (v : E) :
    NormedSpace.exp ((u : ℂ) • ((-Complex.I) • jacobi N)) ((jacobiTower.evolution N u : E →L[ℂ] E) v) = v := by
  have hc : Commute ((u : ℂ) • ((-Complex.I) • jacobi N)) (Complex.I • ((u : ℂ) • jacobi N)) :=
    ((((Commute.refl (jacobi N)).smul_left (-Complex.I)).smul_left (u : ℂ)).smul_right (u : ℂ)).smul_right Complex.I
  rw [evolution_coe, ← ContinuousLinearMap.mul_apply, ← NormedSpace.exp_add_of_commute hc]
  have h0 : (u : ℂ) • ((-Complex.I) • jacobi N) + Complex.I • ((u : ℂ) • jacobi N) = 0 := by
    rw [smul_smul, smul_smul, ← add_smul]
    simp [mul_comm]
  rw [h0, NormedSpace.exp_zero, ContinuousLinearMap.one_apply]

/-- `s ↦ e^{−isJ_N} F^N(s)` moves only by the edge term. -/
theorem hasDerivAt_W (N : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobi N)) (FN N s))
      (NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobi N)) ((Complex.I * (b (N + 1) : ℂ) * F (N + 1) s) • e N)) s := by
  have hA : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobi N)))
      (NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobi N)) * ((-Complex.I) • jacobi N)) s :=
    by
      have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 s := by
        have h0 := (hasDerivAt_id s).ofReal_comp
        rwa [Complex.ofReal_one] at h0
      have h1 := (hasDerivAt_exp_smul_const ((-Complex.I) • jacobi N) (s : ℂ)).scomp s hof
      rw [one_smul] at h1
      exact h1
  have hR : HasDerivAt (fun s : ℝ => (NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobi N))).restrictScalars ℝ)
      ((NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobi N)) * ((-Complex.I) • jacobi N)).restrictScalars ℝ) s :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hA
  have h := hR.clm_apply (hasDerivAt_FN N s)
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.mul_apply, ← map_add]
  congr 1
  rw [ContinuousLinearMap.smul_apply, neg_smul, neg_add_cancel_left]

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hx) (Real.cosh_pos x).le

theorem abs_tanh_le {s u : ℝ} (h : |s| ≤ |u|) : |Real.tanh s| ≤ Real.tanh |u| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.tanh a ≤ Real.tanh b := fun a b ha hab => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
    have h1 := Real.sinh_sub b a
    have h2 : 0 ≤ Real.sinh (b - a) := Real.sinh_nonneg_iff.2 (by linarith)
    nlinarith
  have habs : |Real.tanh s| = Real.tanh |s| := by
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs, abs_of_nonneg (tanh_nonneg hs)]
    · have h3 := tanh_nonneg (neg_nonneg.2 hs.le)
      rw [Real.tanh_neg] at h3
      rw [abs_of_neg hs, abs_of_nonpos (by linarith), Real.tanh_neg]
  rw [habs]
  exact key _ _ (abs_nonneg s) h

/-- **Duhamel's bound**: `‖e^{iuJ_N} e₀ − F^N(u)‖ ≤ |u| (N + 1) tanh(|u|)^{N+1}`. -/
theorem norm_evolution_sub_le (N : ℕ) (u : ℝ) :
    ‖(jacobiTower.evolution N u : E →L[ℂ] E) (e 0) - FN N u‖ ≤ |u| * ((N + 1) * Real.tanh |u| ^ (N + 1)) := by
  set C := ((N : ℝ) + 1) * Real.tanh |u| ^ (N + 1) with hC
  have bound : ∀ x ∈ Set.uIcc 0 u,
      ‖NormedSpace.exp ((x : ℂ) • ((-Complex.I) • jacobi N)) ((Complex.I * (b (N + 1) : ℂ) * F (N + 1) x) • e N)‖ ≤ C := by
    intro x hx
    have hxu : |x| ≤ |u| := by
      rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.2 ⟨by linarith [neg_abs_le u, abs_nonneg u], by linarith [le_abs_self u, abs_nonneg u]⟩
    rw [exp_eq_evolution, Unitary.norm_map, norm_smul, norm_e, mul_one, F, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      norm_pow, Complex.norm_I, one_pow, one_mul, mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (b_nonneg _), abs_of_nonneg (c_nonneg _), g, abs_div, abs_pow,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs1 : 1 ≤ √(Real.cosh x) := Real.one_le_sqrt.2 (Real.one_le_cosh x)
    have ht := abs_tanh_le hxu
    have htp : |Real.tanh x| ^ (N + 1) ≤ Real.tanh |u| ^ (N + 1) := pow_le_pow_left₀ (abs_nonneg _) ht _
    have hq : |Real.tanh x| ^ (N + 1) / √(Real.cosh x) ≤ |Real.tanh x| ^ (N + 1) := div_le_self (by positivity) hs1
    have hb := b_succ_le N
    have hcm := c_le_one (N + 1)
    have hc0 := c_nonneg (N + 1)
    calc b (N + 1) * (c (N + 1) * (|Real.tanh x| ^ (N + 1) / √(Real.cosh x)))
        ≤ (N + 1) * (1 * Real.tanh |u| ^ (N + 1)) :=
          mul_le_mul hb (mul_le_mul hcm (hq.trans htp) (by positivity) zero_le_one) (by positivity) (by positivity)
      _ = C := by rw [one_mul]
  have hW := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobi N)) (FN N s))
    (fun x _ => (hasDerivAt_W N x).hasDerivWithinAt) bound Set.left_mem_uIcc Set.right_mem_uIcc
  have hW0 : NormedSpace.exp (((0 : ℝ) : ℂ) • ((-Complex.I) • jacobi N)) (FN N 0) = e 0 := by
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply, FN_zero]
  calc ‖(jacobiTower.evolution N u : E →L[ℂ] E) (e 0) - FN N u‖
      = ‖NormedSpace.exp ((u : ℂ) • ((-Complex.I) • jacobi N)) ((jacobiTower.evolution N u : E →L[ℂ] E) (e 0) - FN N u)‖ := by
        rw [exp_eq_evolution, Unitary.norm_map]
    _ = ‖e 0 - NormedSpace.exp ((u : ℂ) • ((-Complex.I) • jacobi N)) (FN N u)‖ := by rw [map_sub, exp_evolution]
    _ = ‖NormedSpace.exp ((u : ℂ) • ((-Complex.I) • jacobi N)) (FN N u) -
          NormedSpace.exp (((0 : ℝ) : ℂ) • ((-Complex.I) • jacobi N)) (FN N 0)‖ := by rw [hW0, norm_sub_rev]
    _ ≤ C * ‖u - 0‖ := hW
    _ = |u| * C := by rw [sub_zero, Real.norm_eq_abs, mul_comm]

/-! ## 6. The limit -/

/-- **The Jacobi tower converges to the throat**, in closed form: `⟨e₀, e^{iuJ_N} e₀⟩ → 1/√cosh u`. -/
theorem jacobi_throat_closed (u : ℝ) :
    Tendsto (fun N => ⟪e 0, (jacobiTower.evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 ((1 / √(Real.cosh u) : ℝ) : ℂ)) := by
  have hF0 : ∀ N, ⟪e 0, FN N u⟫_ℂ = ((1 / √(Real.cosh u) : ℝ) : ℂ) := fun N => by
    rw [inner_e, FN_apply, if_pos (Nat.zero_le _)]
    simp [F, g, c]
  have hr0 : 0 ≤ Real.tanh |u| := tanh_nonneg (abs_nonneg u)
  have hlim : Tendsto (fun N : ℕ => |u| * (((N : ℝ) + 1) * Real.tanh |u| ^ (N + 1))) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hr0 (Real.tanh_lt_one |u|)).comp (tendsto_add_atTop_nat 1)
    have h2 := h.const_mul |u|
    rw [mul_zero] at h2
    refine h2.congr fun N => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
  rw [← hF0 N, ← inner_sub_right]
  calc ‖⟪e 0, (jacobiTower.evolution N u : E →L[ℂ] E) (e 0) - FN N u⟫_ℂ‖
      ≤ ‖e 0‖ * ‖(jacobiTower.evolution N u : E →L[ℂ] E) (e 0) - FN N u‖ := norm_inner_le_norm _ _
    _ ≤ |u| * (((N : ℝ) + 1) * Real.tanh |u| ^ (N + 1)) := by rw [norm_e, one_mul]; exact norm_evolution_sub_le N u

/-- **`jacobi_throat`**, the bridge file's statement: the ground coefficient of the Jacobi tower tends to the throat coefficient `⟨ξ|U_u|ξ⟩`. -/
theorem jacobi_throat (u : ℝ) :
    Tendsto (fun N => ⟪e 0, (jacobiTower.evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 ((∫ v, RH.Thesis.Throat.xi v * RH.Thesis.Throat.dilate u RH.Thesis.Throat.xi v : ℝ) : ℂ)) := by
  rw [RH.Thesis.Throat.throat_vendored]
  exact jacobi_throat_closed u

end RH.JacobiThroat

#print axioms RH.JacobiThroat.hasDerivAt_F
#print axioms RH.JacobiThroat.hasDerivAt_FN
#print axioms RH.JacobiThroat.norm_evolution_sub_le
#print axioms RH.JacobiThroat.jacobi_throat_closed
#print axioms RH.JacobiThroat.jacobi_throat
