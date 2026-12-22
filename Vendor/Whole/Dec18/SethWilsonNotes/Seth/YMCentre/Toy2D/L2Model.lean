import Mathlib

/-!
# Character-coordinate Hilbert space of the toy (`YMCentre/Toy2D/L2Model.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §3.

`Ell2 = ℓ²(ℕ, ℝ)`, coordinate `j` ↔ centre-even character `χ_{2j}` (orthonormal in
`L²(Haar)` by (W)). For a sequence `|λ_j| ≤ 1`:
* `diag λ` is a bounded symmetric operator, `(diag λ)^[s] f = (λ_j^s f_j)_j`;
* `Ω = e₀` is fixed when `λ₀ = 1`; `⟪Ω, f⟫ = f₀`;
* `Dfin = {toH a | a : ℕ →₀ ℝ, a 0 = 0}` (finite character polynomials orthogonal to the vacuum)
  has `Ω^⊥ ⊆ closure Dfin`;
* `inner_toH_iterate`: `⟪toH a, S^s toH a⟫ = Σ_j λ_j^s a_j²` (the bridge to the cylinder Gram).
Mathlib only.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open scoped ENNReal

/-- `ℓ²(ℕ, ℝ)`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℝ) 2

lemma inner_real_apply (x y : ℝ) : inner ℝ x y = x * y := by
  simp [RCLike.inner_apply, mul_comm]

lemma summable_sq (f : Ell2) : Summable fun j => f j ^ 2 :=
  (lp.summable_inner (𝕜 := ℝ) f f).congr fun j => by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

lemma norm_sq_eq_tsum (f : Ell2) : ‖f‖ ^ 2 = ∑' j, f j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  congr 1; ext j; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

variable (lam : ℕ → ℝ) (hlam : ∀ j, |lam j| ≤ 1)

/-- Coordinatewise multiplication by `λ`. -/
def diagFun (f : Ell2) : Ell2 :=
  ⟨fun j => lam j * f j, (lp.memℓp f).norm.mono fun j => by
    rw [norm_mul, Real.norm_eq_abs (lam j)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hlam j)⟩

lemma diagFun_apply (f : Ell2) (j : ℕ) : diagFun lam hlam f j = lam j * f j := rfl

def diagLM : Ell2 →ₗ[ℝ] Ell2 where
  toFun := diagFun lam hlam
  map_add' f g := by ext j; simp [diagFun_apply, mul_add]
  map_smul' c f := by ext j; simp [diagFun_apply]; ring

lemma norm_diagFun_le (f : Ell2) : ‖diagFun lam hlam f‖ ≤ ‖f‖ := by
  have h : ‖diagFun lam hlam f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    refine Summable.tsum_le_tsum (fun j => ?_) (summable_sq _) (summable_sq _)
    rw [diagFun_apply, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hlam j))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The diagonal operator `diag λ` as a continuous linear map. -/
def diag : Ell2 →L[ℝ] Ell2 :=
  (diagLM lam hlam).mkContinuous 1 fun f => by
    rw [one_mul]; exact norm_diagFun_le lam hlam f

lemma diag_apply (f : Ell2) (j : ℕ) : diag lam hlam f j = lam j * f j := rfl

theorem diag_symm (x y : Ell2) : inner ℝ (diag lam hlam x) y = inner ℝ x (diag lam hlam y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; ext j
  simp only [diag_apply, inner_real_apply]; ring

theorem diag_iterate_apply (s : ℕ) (f : Ell2) (j : ℕ) :
    ((diag lam hlam)^[s] f) j = lam j ^ s * f j := by
  induction s generalizing f with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply, ih, diag_apply]; ring

/-- The vacuum `Ω = e₀` (constant character `χ₀ = 1`). -/
def vacuum : Ell2 := lp.single 2 0 1

theorem inner_vacuum (f : Ell2) : inner ℝ vacuum f = f 0 := by
  rw [vacuum, lp.inner_single_left, inner_real_apply, one_mul]

theorem diag_vacuum (h0 : lam 0 = 1) : diag lam hlam vacuum = vacuum := by
  ext j
  rw [diag_apply, vacuum, lp.single_apply, Pi.single_apply]
  split_ifs with hj
  · subst hj; rw [h0, one_mul]
  · rw [mul_zero]

/-- A finitely supported coefficient sequence as an `ℓ²` vector. -/
def toH (a : ℕ →₀ ℝ) : Ell2 :=
  ⟨⇑a, (memℓp_zero_iff.mpr (a.support.finite_toSet.subset fun _ hi =>
    Finsupp.mem_support_iff.mpr hi)).of_exponent_ge zero_le⟩

lemma toH_apply (a : ℕ →₀ ℝ) (j : ℕ) : toH a j = a j := rfl

/-- **Bridge identity.** `⟪toH a, S^s toH a⟫ = Σ_j λ_j^s a_j²`. -/
theorem inner_toH_iterate (a : ℕ →₀ ℝ) (s : ℕ) :
    inner ℝ (toH a) ((diag lam hlam)^[s] (toH a)) = ∑ j ∈ a.support, lam j ^ s * a j ^ 2 := by
  rw [lp.inner_eq_tsum]
  simp only [diag_iterate_apply, toH_apply, inner_real_apply]
  rw [tsum_eq_sum (s := a.support) fun j hj => by simp [Finsupp.notMem_support_iff.mp hj]]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Finite character polynomials orthogonal to the vacuum. -/
def Dfin : Set Ell2 := toH '' {a | a 0 = 0}

theorem inner_vacuum_of_mem_Dfin {ψ : Ell2} (hψ : ψ ∈ Dfin) : inner ℝ vacuum ψ = 0 := by
  obtain ⟨a, ha, rfl⟩ := hψ
  rw [inner_vacuum, toH_apply]; exact ha

/-- `Ω^⊥ ⊆ closure Dfin` (partial sums of `lp.hasSum_single`). -/
theorem perp_mem_closure_Dfin (φ : Ell2) (hφ : inner ℝ vacuum φ = 0) : φ ∈ closure Dfin := by
  rw [inner_vacuum] at hφ
  have hs := (lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) φ).tendsto_sum_nat
  refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun N => ?_)
  rw [Dfin, Set.mem_image]
  refine ⟨∑ i ∈ Finset.range N, Finsupp.single i (φ i), ?_, ?_⟩
  · show (∑ i ∈ Finset.range N, Finsupp.single i (φ i)) 0 = 0
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_ne i 0 with rfl | h
    · rw [Finsupp.single_eq_same]; exact hφ
    · exact Finsupp.single_eq_of_ne' h
  · ext j
    rw [toH_apply, Finsupp.finsetSum_apply, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne i j with rfl | h
    · rw [Finsupp.single_eq_same, lp.single_apply_self]
    · rw [Finsupp.single_eq_of_ne' h, lp.single_apply_ne _ _ _ h.symm]

end YMCentre.Toy2D
