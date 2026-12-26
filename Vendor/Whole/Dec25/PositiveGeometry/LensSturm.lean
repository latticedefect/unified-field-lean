import Vendor.Whole.Dec25.PositiveGeometry.LensDet
import Vendor.Whole.Dec25.IndexFlow.Crossing

/-!
# The number of negative squares of any bench is the number of times its ray crosses the axis

Tom, 2026-12-25: "try all 3" (the general count for every chain, toward the Gowdy modes; the Frobenius rewiring; a path where
`IndexFlow`'s index provably moves).

`LensIndex.tri_index_one` and `LensLaps.lap_index` count the negative squares of the rows of triangulations, where the ray's
heights vanish at the end of every lap. Here the count for every chain of lenses whose ray never sits on the axis.

* `solR c`: the heights `y_0 = 0, y_1 = 1, y_{j+2} = c_j y_{j+1} − y_j` of the ray of the bench (`bench_sol`: the bench
  `RH.PositiveGeometry.bench c` carries `(1, 1)` to `(y_{k+1}, y_{k+1} − y_k)`), and by `LensDet.det_triMat` the
  determinant of the chain of `k` lenses: the discrete theorem of Gel'fand and Yaglom.
* **`chain_ldl`**: when `y_1, …, y_K` do not vanish, the form of the chain is `Σ_k (y_{k+2}/y_{k+1}) z_k²` with
  `z_k = x_k − (y_{k+1}/y_{k+2}) x_{k+1}`: Lagrange's completion of squares, with the pivots the ratios of heights.
* **`chain_index`** (Jacobi and Sturm): when `y_1, …, y_{K+1}` do not vanish, the chain of `K` lenses has exactly as many
  negative squares as there are sign changes in `y_1, …, y_{K+1}`, the number of times the ray crosses the axis: `HasNeg m`
  and `¬ HasNeg (m + 1)` in `IndexFlow/InertiaFlow`'s words. The discrete Morse index theorem, in optics the count of the
  Gouy phase.
* `mode_index`: the same for the bench of a mode of frequencies `W_k` with step `h` (`RootIILimit/HeatBench.mode_step`:
  a flight and a lens of power `W²h`), `c_k = 2 − (W_k h)²`.
* **`chainOp_isSymmetric`**, **`shift_antitone`**: the operator of every chain is symmetric, and along the path
  `chainOp c K + s · 1` the slope is positive on every kernel, so `IndexFlow/Crossing.not_hasNeg_of_crossing` applies: no
  negative square appears as `s` grows.
* **`lap_index_moves`**: on the row of a triangulation taken `m` times around, that path starts with exactly `m` negative
  squares (`lap_index`), never has more, and has none from `s > 2` on: a path where the index provably moves from `m` to `0`
  and Crossing's hypothesis holds at every point.

**Triviality check.** `chain_ldl` and `chain_index` are classical (Lagrange, Jacobi, Sturm), proved here from the tree's
`chainForm`. `mode_index` is an instance with no content of its own beyond the reading of `c`; it is a statement about the
discrete mode, not about the solutions of `HeatBench`'s equation. `shift_antitone` uses only that the slope is the identity.
`lap_index_moves` joins `lap_index` to `Crossing`; what it tests is that `Crossing`'s hypotheses can be met on a family whose
index changes. Not here: the count when a height vanishes (the frieze case, done in `LensIndex` and `LensLaps`), and a map
from the discrete modes to `HeatBench`'s solutions.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.LensSturm

open Finset RH.PositiveGeometry RH.LensLaps YangMills.InertiaFlow Module Matrix

/-! ## 1. The ray of a bench -/

/-- The heights of the ray: `y_0 = 0`, `y_1 = 1`, `y_{j+2} = c_j y_{j+1} − y_j`. -/
def solR (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j + 2 => c j * solR c (j + 1) - solR c j

theorem solR_add_two (c : ℕ → ℝ) (j : ℕ) : solR c (j + 2) = c j * solR c (j + 1) - solR c j := rfl

/-- **The bench carries `(1, 1)` to the ray's height and slope.** -/
theorem bench_sol (c : ℕ → ℝ) (k : ℕ) :
    (bench c k).1 *ᵥ ![1, 1] = ![solR c (k + 1), solR c (k + 1) - solR c k] := by
  have h := bench_carries (a := c) (H := solR c) (K := k) (fun j _ => solR_add_two c j) k le_rfl
  simpa [solR] using h

/-- The heights of an integer chain are the cast of `LensDet.sol`, the determinants of `LensDet.det_triMat`. -/
theorem solR_intCast (a : ℕ → ℤ) : ∀ j, solR (fun i => (a i : ℝ)) j = (RH.LensDet.sol a j : ℝ)
  | 0 => by simp [solR, RH.LensDet.sol]
  | 1 => by simp [solR, RH.LensDet.sol]
  | j + 2 => by
    rw [solR_add_two, RH.LensDet.sol_add_two, solR_intCast a (j + 1), solR_intCast a j]
    push_cast; ring

/-! ## 2. Lagrange's completion of squares -/

/-- The new variable `z_k = x_k − (y_{k+1}/y_{k+2}) x_{k+1}`. -/
def zvar (c : ℕ → ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ := x k - x (k + 1) * solR c (k + 1) / solR c (k + 2)

/-- The pivot `y_{k+2}/y_{k+1}`. -/
def piv (c : ℕ → ℝ) (k : ℕ) : ℝ := solR c (k + 2) / solR c (k + 1)

theorem chain_ldl_partial (c : ℕ → ℝ) (K : ℕ) (hnz : ∀ j, 1 ≤ j → j ≤ K + 1 → solR c j ≠ 0) (x : ℕ → ℝ) :
    ∀ M, M ≤ K → ∑ k ∈ range M, piv c k * zvar c x k ^ 2 =
      ∑ k ∈ range M, (c k * x k ^ 2 - 2 * (x k * x (k + 1))) + x M ^ 2 * solR c M / solR c (M + 1) := by
  intro M
  induction M with
  | zero => intro _; simp [solR]
  | succ M ih =>
    intro hM
    have h1 := hnz (M + 1) (by omega) (by omega)
    have h2 := hnz (M + 2) (by omega) (by omega)
    rw [sum_range_succ, ih (by omega), sum_range_succ]
    have hrec := solR_add_two c M
    unfold piv zvar
    field_simp
    rw [hrec]
    ring

/-- **The form of a chain as a sum of squares with the pivots as weights.** -/
theorem chain_ldl (c : ℕ → ℝ) (K : ℕ) (hnz : ∀ j, 1 ≤ j → j ≤ K + 1 → solR c j ≠ 0) (x : ℕ → ℝ) (hK : x K = 0) :
    chainForm c K x = ∑ k ∈ range K, piv c k * zvar c x k ^ 2 := by
  rw [chain_ldl_partial c K hnz x K le_rfl, hK]
  unfold chainForm
  simp

/-! ## 3. The count -/

variable (c : ℕ → ℝ) (K : ℕ)

/-- The new variables as a linear map on `ℝᴷ`. -/
def zmap : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] (Fin K → ℝ) where
  toFun u := fun k => zvar c (extK u.ofLp) k
  map_add' u v := by
    funext k
    simp only [zvar, WithLp.ofLp_add, extK_add, Pi.add_apply]
    ring
  map_smul' a u := by
    funext k
    simp only [zvar, WithLp.ofLp_smul, extK_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem zmap_injective : Function.Injective (zmap c K) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hz : ∀ k, k < K → zvar c (extK u.ofLp) k = 0 := fun k hk => congrFun hu ⟨k, hk⟩
  have hall : ∀ i, i ≤ K → ∀ k, K - i ≤ k → extK u.ofLp k = 0 := by
    intro i
    induction i with
    | zero => intro _ k hk; exact extK_ge _ (by omega)
    | succ i ih =>
      intro hi k hk
      by_cases hk' : K - i ≤ k
      · exact ih (by omega) k hk'
      · have hkK : k < K := by omega
        have := hz k hkK
        unfold zvar at this
        rw [ih (by omega) (k + 1) (by omega), zero_mul, zero_div, sub_zero] at this
        exact this
  ext i
  have := hall K le_rfl i (by omega)
  rw [extK_fin] at this
  simpa using this

/-- `zmap` is a linear equivalence. -/
def zequiv : EuclideanSpace ℝ (Fin K) ≃ₗ[ℝ] (Fin K → ℝ) :=
  LinearEquiv.ofBijective (zmap c K) ⟨zmap_injective c K, by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun])]
    exact zmap_injective c K⟩

theorem form_eq_pivots (hnz : ∀ j, 1 ≤ j → j ≤ K + 1 → solR c j ≠ 0) (u : EuclideanSpace ℝ (Fin K)) :
    form (chainOp c K) u = ∑ k : Fin K, piv c k * (zmap c K u k) ^ 2 := by
  rw [form_chainOp, chain_ldl c K hnz _ (extK_ge _ le_rfl)]
  rw [← Fin.sum_univ_eq_sum_range (fun k => piv c k * zvar c (extK u.ofLp) k ^ 2)]
  rfl

/-- Extension by zero from a set of indices. -/
def extS (S : Finset (Fin K)) : (S → ℝ) →ₗ[ℝ] (Fin K → ℝ) where
  toFun f := fun k => if h : k ∈ S then f ⟨k, h⟩ else 0
  map_add' f g := by funext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a f := by funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem extS_injective (S : Finset (Fin K)) : Function.Injective (extS K S) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  funext k
  have := congrFun hf k
  simp only [extS, LinearMap.coe_mk, AddHom.coe_mk, dif_pos k.2, Pi.zero_apply] at this
  exact this

/-- The indices with a negative pivot. -/
def negSet : Finset (Fin K) := univ.filter fun k => piv c k < 0

/-- **The Jacobi–Sturm count.** When the ray's heights `y_1, …, y_{K+1}` do not vanish, the chain of `K` lenses has
exactly as many negative squares as there are negative pivots, that is sign changes between `y_{k+1}` and `y_{k+2}`. -/
theorem chain_index (hnz : ∀ j, 1 ≤ j → j ≤ K + 1 → solR c j ≠ 0) :
    HasNeg (chainOp c K) (negSet c K).card ∧ ¬ HasNeg (chainOp c K) ((negSet c K).card + 1) := by
  set S := negSet c K
  set e := zequiv c K
  have he : ∀ u, e u = zmap c K u := fun _ => rfl
  have hpivne : ∀ k : Fin K, piv c k ≠ 0 := fun k => by
    unfold piv
    exact div_ne_zero (hnz (k + 2) (by omega) (by have := k.isLt; omega)) (hnz (k + 1) (by omega) (by have := k.isLt; omega))
  -- the negative part
  have hneg : HasNeg (chainOp c K) S.card := by
    set f := e.symm.toLinearMap ∘ₗ extS K S
    have hf : Function.Injective f := e.symm.injective.comp (extS_injective K S)
    refine ⟨LinearMap.range f, by rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe], fun v hv hv0 => ?_⟩
    obtain ⟨g, rfl⟩ := hv
    rw [form_eq_pivots c K hnz]
    have hz : ∀ k, zmap c K (f g) k = extS K S g k := fun k => by
      rw [← he]; simp [f]
    simp only [hz]
    have hg : g ≠ 0 := by rintro rfl; exact hv0 (map_zero f)
    obtain ⟨k0, hk0⟩ : ∃ k0, g k0 ≠ 0 := by by_contra h; push_neg at h; exact hg (funext h)
    have hle : ∀ k ∈ (univ : Finset (Fin K)), piv c k * extS K S g k ^ 2 ≤ 0 := fun k _ => by
      by_cases hk : k ∈ S
      · have := (mem_filter.1 hk).2
        exact mul_nonpos_of_nonpos_of_nonneg this.le (sq_nonneg _)
      · simp [extS, hk]
    have hlt : piv c k0 * extS K S g k0 ^ 2 < 0 := by
      have hk := (mem_filter.1 k0.2).2
      have : extS K S g k0 = g k0 := by simp [extS, k0.2]
      rw [this]
      exact mul_neg_of_neg_of_pos hk (by positivity)
    have hp := sum_pos' (s := (univ : Finset (Fin K))) (f := fun k : Fin K => -(piv c k * extS K S g k ^ 2))
      (fun k hk => by have := hle k hk; linarith) ⟨k0, mem_univ _, by linarith⟩
    rw [sum_neg_distrib] at hp
    linarith
  -- the positive part
  have hpos : HasPos (chainOp c K) Sᶜ.card := by
    set f := e.symm.toLinearMap ∘ₗ extS K Sᶜ
    have hf : Function.Injective f := e.symm.injective.comp (extS_injective K Sᶜ)
    refine ⟨LinearMap.range f, by rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe], fun v hv hv0 => ?_⟩
    obtain ⟨g, rfl⟩ := hv
    rw [form_eq_pivots c K hnz]
    have hz : ∀ k, zmap c K (f g) k = extS K Sᶜ g k := fun k => by
      rw [← he]; simp [f]
    simp only [hz]
    have hg : g ≠ 0 := by rintro rfl; exact hv0 (map_zero f)
    obtain ⟨k0, hk0⟩ : ∃ k0, g k0 ≠ 0 := by by_contra h; push_neg at h; exact hg (funext h)
    have hge : ∀ k ∈ (univ : Finset (Fin K)), 0 ≤ piv c k * extS K Sᶜ g k ^ 2 := fun k _ => by
      by_cases hk : k ∈ Sᶜ
      · have h1 : ¬ piv c k < 0 := fun h => (mem_compl.1 hk) (mem_filter.2 ⟨mem_univ _, h⟩)
        exact mul_nonneg (not_lt.1 h1) (sq_nonneg _)
      · have hkS : k ∈ S := by simpa [mem_compl] using hk
        simp [extS, hkS]
    have hgt : 0 < piv c k0 * extS K Sᶜ g k0 ^ 2 := by
      have h1 : ¬ piv c k0 < 0 := fun h => (mem_compl.1 k0.2) (mem_filter.2 ⟨mem_univ _, h⟩)
      have h2 : 0 < piv c k0 := lt_of_le_of_ne (not_lt.1 h1) (hpivne k0).symm
      have : extS K Sᶜ g k0 = g k0 := by simp [extS, mem_compl.1 k0.2]
      rw [this]
      exact mul_pos h2 (by positivity)
    exact sum_pos' hge ⟨k0, mem_univ _, hgt⟩
  refine ⟨hneg, fun h => not_hasNeg_and_hasPos (chainOp c K) S.card ⟨h, ?_⟩⟩
  rw [finrank_euclideanSpace_fin]
  have : Sᶜ.card = K - S.card := by rw [card_compl, Fintype.card_fin]
  rw [← this]
  exact hpos

/-- The negative pivots are the sign changes of the ray's heights. -/
theorem negSet_eq : negSet c K = univ.filter fun k : Fin K => solR c (k + 1) * solR c (k + 2) < 0 := by
  ext k
  simp only [negSet, piv, mem_filter, mem_univ, true_and, div_neg_iff, mul_neg_iff]
  tauto

/-- **The Jacobi–Sturm count, in heights**: the number of negative squares is the number of `k < K` at which the ray's
heights `y_{k+1}`, `y_{k+2}` have opposite signs. -/
theorem chain_index_heights (hnz : ∀ j, 1 ≤ j → j ≤ K + 1 → solR c j ≠ 0) :
    HasNeg (chainOp c K) (univ.filter fun k : Fin K => solR c (k + 1) * solR c (k + 2) < 0).card ∧
      ¬ HasNeg (chainOp c K) ((univ.filter fun k : Fin K => solR c (k + 1) * solR c (k + 2) < 0).card + 1) := by
  rw [← negSet_eq]
  exact chain_index c K hnz

/-- **A discrete mode.** The bench of a mode of frequencies `W_k` with the step `h`, `c_k = 2 − (W_k h)²`, has as many
negative squares as its ray has sign changes. -/
theorem mode_index (W : ℕ → ℝ) (h : ℝ) (hnz : ∀ j, 1 ≤ j → j ≤ K + 1 → solR (fun k => 2 - (W k * h) ^ 2) j ≠ 0) :
    HasNeg (chainOp (fun k => 2 - (W k * h) ^ 2) K) (negSet (fun k => 2 - (W k * h) ^ 2) K).card ∧
      ¬ HasNeg (chainOp (fun k => 2 - (W k * h) ^ 2) K) ((negSet (fun k => 2 - (W k * h) ^ 2) K).card + 1) :=
  chain_index _ K hnz

/-! ## 4. A path along which the index moves -/

theorem inner_chainOp (u v : EuclideanSpace ℝ (Fin K)) :
    inner ℝ u (chainOp c K v) = ∑ i ∈ range K, (c i * extK u.ofLp i * extK v.ofLp i -
      (extK u.ofLp i * extK v.ofLp (i + 1) + extK u.ofLp (i + 1) * extK v.ofLp i)) := by
  set x := u.ofLp
  set y := v.ofLp
  have hin : inner ℝ u (chainOp c K v) = ∑ i : Fin K, x i * chainFun c K y i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, chainOp_apply]
    simp [dotProduct, mul_comm, x, y, star_trivial]
  rw [hin, ← Fin.sum_univ_eq_sum_range (fun i => c i * extK x i * extK y i - (extK x i * extK y (i + 1) + extK x (i + 1) * extK y i))]
  have hsum : ∑ i : Fin K, x i * chainFun c K y i = ∑ i ∈ range K,
      extK x i * (c i * extK y i - extK y (i + 1) - (if 0 < i then extK y (i - 1) else 0)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => extK x i * (c i * extK y i - extK y (i + 1) -
      (if 0 < i then extK y (i - 1) else 0)))]
    refine sum_congr rfl fun i _ => ?_
    simp only [chainFun, extK_fin]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun i => c i * extK x i * extK y i - (extK x i * extK y (i + 1) + extK x (i + 1) * extK y i))]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hshift : ∑ i ∈ range (K' + 1), extK x i * (if 0 < i then extK y (i - 1) else 0) =
      ∑ i ∈ range (K' + 1), extK x (i + 1) * extK y i := by
    rw [sum_range_succ', sum_range_succ (fun i => extK x (i + 1) * extK y i), extK_ge x (le_refl (K' + 1)), zero_mul,
      add_zero]
    simp only [lt_irrefl, if_false, mul_zero, add_zero, Nat.succ_pos, if_true, Nat.add_sub_cancel]
  have e : ∑ i ∈ range (K' + 1), extK x i * (c i * extK y i - extK y (i + 1) - (if 0 < i then extK y (i - 1) else 0)) =
      ∑ i ∈ range (K' + 1), (c i * extK x i * extK y i - extK x i * extK y (i + 1)) -
        ∑ i ∈ range (K' + 1), extK x i * (if 0 < i then extK y (i - 1) else 0) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, hshift, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **The operator of every chain is symmetric.** -/
theorem chainOp_isSymmetric : ((chainOp c K : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin K)).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, inner_chainOp, inner_chainOp]
  exact sum_congr rfl fun i _ => by ring

/-- The path `chainOp c K + s · 1`. -/
def shiftOp (s : ℝ) : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  chainOp c K + s • ContinuousLinearMap.id ℝ _

/-- **No negative square appears as `s` grows**: `Crossing.not_hasNeg_of_crossing`, whose hypothesis (the slope positive
on the kernel) holds because the slope is the identity. -/
theorem shift_antitone {a b : ℝ} (hab : a ≤ b) {k : ℕ} (ha : ¬ HasNeg (shiftOp c K a) k) : ¬ HasNeg (shiftOp c K b) k := by
  refine RH.IndexFlow.not_hasNeg_of_crossing (A' := fun _ => ContinuousLinearMap.id ℝ _) hab ?_ ?_ ?_ ?_ ha
  · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  · intro s _ u v
    simp only [shiftOp, ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [show inner ℝ (chainOp c K u) v = inner ℝ u (chainOp c K v) from chainOp_isSymmetric c K u v]
  · intro s _
    have h := ((hasDerivAt_id s).smul_const (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K)))).const_add (chainOp c K)
    have h2 : HasDerivAt (shiftOp c K) ((1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))) s := h
    rw [one_smul] at h2
    exact h2.hasDerivWithinAt
  · intro s _ v hv _
    simp only [form, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, RCLike.re_to_real]
    exact pow_pos (norm_pos_iff.2 hv) 2

theorem norm_sq_eq_sum (u : EuclideanSpace ℝ (Fin K)) : inner ℝ u u = ∑ i ∈ range K, extK u.ofLp i ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ← Fin.sum_univ_eq_sum_range (fun i => extK u.ofLp i ^ 2)]
  simp [dotProduct, extK_fin, sq, star_trivial]

/-- For lenses with `c ≥ 0`, from `s > 2` on the shifted chain is positive definite. -/
theorem shift_pos (hc : ∀ j, 0 ≤ c j) {s : ℝ} (hs : 2 < s) (v : EuclideanSpace ℝ (Fin K)) (hv : v ≠ 0) :
    0 < form (shiftOp c K s) v := by
  set y := extK v.ofLp
  have hform : form (shiftOp c K s) v = chainForm c K y + s * ∑ i ∈ range K, y i ^ 2 := by
    simp only [shiftOp, form, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      inner_add_right, real_inner_smul_right, RCLike.re_to_real]
    have := form_chainOp c K v
    simp only [form, RCLike.re_to_real] at this
    rw [this, norm_sq_eq_sum]
  have hpos : 0 < ∑ i ∈ range K, y i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, v.ofLp i ≠ 0 := by
      by_contra h; push_neg at h; exact hv (by ext i; simpa using h i)
    refine sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_range.2 i.isLt, ?_⟩
    rw [show y i = v.ofLp i from extK_fin _ i]
    positivity
  have hcross : ∑ i ∈ range K, 2 * (y i * y (i + 1)) ≤ 2 * ∑ i ∈ range K, y i ^ 2 := by
    have h1 : ∀ i ∈ range K, 2 * (y i * y (i + 1)) ≤ y i ^ 2 + y (i + 1) ^ 2 := fun i _ => by
      nlinarith [sq_nonneg (y i - y (i + 1))]
    have h2 : ∑ i ∈ range K, y (i + 1) ^ 2 ≤ ∑ i ∈ range K, y i ^ 2 := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · simp [hK]
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      rw [sum_range_succ (fun i => y (i + 1) ^ 2), sum_range_succ', show y (K' + 1) = 0 from extK_ge _ le_rfl]
      nlinarith [sq_nonneg (y 0)]
    calc ∑ i ∈ range K, 2 * (y i * y (i + 1)) ≤ ∑ i ∈ range K, (y i ^ 2 + y (i + 1) ^ 2) := sum_le_sum h1
      _ = ∑ i ∈ range K, y i ^ 2 + ∑ i ∈ range K, y (i + 1) ^ 2 := sum_add_distrib
      _ ≤ 2 * ∑ i ∈ range K, y i ^ 2 := by linarith
  have hdiag : 0 ≤ ∑ i ∈ range K, c i * y i ^ 2 := sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hcf : chainForm c K y = ∑ i ∈ range K, c i * y i ^ 2 - ∑ i ∈ range K, 2 * (y i * y (i + 1)) := by
    unfold chainForm; rw [sum_sub_distrib]
  rw [hform, hcf]
  nlinarith

theorem not_hasNeg_one_of_pos {A : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)}
    (h : ∀ v, v ≠ 0 → 0 < form A v) : ¬ HasNeg A 1 := by
  rintro ⟨V, hV, hneg⟩
  have hne : V ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hV; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact lt_asymm (hneg v hv hv0) (h v hv0)

/-- **The index moves.** On the row of a triangulation taken `m` times around, the path `lapOp T m + s · 1` starts with
exactly `m` negative squares, never has more along `s ≥ 0`, and has none from `s > 2` on. -/
theorem lap_index_moves (T : Tri) (m : ℕ) :
    (HasNeg (shiftOp (lapCount T) (m * (T.sides + 1)) 0) m ∧
        ¬ HasNeg (shiftOp (lapCount T) (m * (T.sides + 1)) 0) (m + 1)) ∧
      (∀ s, 0 ≤ s → ¬ HasNeg (shiftOp (lapCount T) (m * (T.sides + 1)) s) (m + 1)) ∧
      ∀ s, 2 < s → ¬ HasNeg (shiftOp (lapCount T) (m * (T.sides + 1)) s) 1 := by
  have h0 : shiftOp (lapCount T) (m * (T.sides + 1)) 0 = lapOp T m := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [shiftOp, lapOp]
  refine ⟨by rw [h0]; exact lap_index T m, fun s hs => shift_antitone _ _ hs (by rw [h0]; exact (lap_index T m).2),
    fun s hs => not_hasNeg_one_of_pos _ fun v hv => shift_pos _ _ (fun j => by simp [lapCount]) hs v hv⟩

end RH.LensSturm

#print axioms RH.LensSturm.bench_sol
#print axioms RH.LensSturm.solR_intCast
#print axioms RH.LensSturm.chain_ldl
#print axioms RH.LensSturm.chain_index
#print axioms RH.LensSturm.chain_index_heights
#print axioms RH.LensSturm.mode_index
#print axioms RH.LensSturm.chainOp_isSymmetric
#print axioms RH.LensSturm.shift_antitone
#print axioms RH.LensSturm.shift_pos
#print axioms RH.LensSturm.lap_index_moves
