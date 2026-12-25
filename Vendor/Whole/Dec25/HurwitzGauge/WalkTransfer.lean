import Vendor.Whole.Dec25.HurwitzWalk.Equidistribution
import Vendor.Whole.Dec24.TransferCluster.VacuumCluster

/-!
# The Hurwitz walk as a transfer step with a vacuum

The transfer operator's gap is `RH.TransferOperator.HasRatio` (`Vendor/Whole/Dec23/TransferOperator/KernelGap.lean`). The Brandt
walk has it on the classes (`RH.PictureJoins.halfStep_hasRatio`). The Hurwitz order has one class, and its walk lives on the spins.

* `SpinSpace N = ℝ ⊕ V 1 ⊕ ⋯ ⊕ V N`: the forms of spin `n/2`, `n ≤ N`, with one real line for spin 0; `spinStep N p` is the
  walk on each spin, and `1` on spin 0, which is the walk there (`walk_zero`: the photon's `p + 1` over `p + 1`).
* **`spin_hasRatio_ramanujan`**: under `RamanujanAtTwo n p` for `1 ≤ n ≤ N`, `HasRatio (spinStep N p) (2√p/(p+1))`, and the ratio
  is below one. **`spin_cluster_ramanujan`**: correlations of the walk decay at that rate (`hasRatio_cluster`).
* `spin_hasRatio_trivial`: with nothing assumed the ratio is `1`, which is no gap.
* **`spin_hasRatio_of_walkGap`**: what is needed for a gap is `WalkGap n p` for `1 ≤ n ≤ N` (`HurwitzWalk/Equidistribution.lean`):
  then there is a ratio `r < 1`.
* **`spin_hasRatio_three`**, `spin_cluster_three`: at `p = 3` and `N = 11`, with no hypothesis, the ratio is `√3/2`.

**Triviality.** The operator is a direct sum of the walks, so the ratio is the largest of theirs; the content is each block. Of the
eleven blocks at `N = 11` only `n = 6` and `n = 8` have invariant forms; on the others the walk is `0`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzGauge

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four RH.HurwitzWalk Finset
open RH.TransferOperator (HasRatio)

/-! ## The walk on one spin -/

/-- A bound of the invariant eigenvalues bounds the Hecke operator on every form (Parseval, as in
`norm_heckeOp_le_of_ramanujan`). -/
theorem norm_heckeOp_le_of_bound {n p : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a : Idx n, eigenval n a 1 = 1 → ‖eigenval n a p‖ ≤ R) (v : V n) : ‖heckeOp n p v‖ ≤ R * ‖v‖ := by
  have hall : ∀ a : Idx n, ‖eigenval n a p‖ ≤ R := fun a => by
    by_cases h1 : eigenval n a 1 = 1
    · exact h a h1
    · rw [eigenval_eq_zero_of_ne_one n a h1, norm_zero]; exact hR
  have hcoef : ∀ a, ‖inner ℂ (eigenbasis n a) (heckeOp n p v)‖ ≤ R * ‖inner ℂ (eigenbasis n a) v‖ := by
    intro a
    have hs := isSymmetric_TU n p (eigenbasis n a) v
    change inner ℂ (heckeOp n p (eigenbasis n a)) v = inner ℂ (eigenbasis n a) (heckeOp n p v) at hs
    rw [← hs, heckeOp_eigenbasis, inner_smul_left, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hall a) (norm_nonneg _)
  have hsq : ‖heckeOp n p v‖ ^ 2 ≤ (R * ‖v‖) ^ 2 := by
    rw [← (eigenbasis n).sum_sq_norm_inner_right, mul_pow, ← (eigenbasis n).sum_sq_norm_inner_right,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcoef a) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- The walk is the Hecke operator over `(p + 1) √pⁿ`. -/
theorem walk_eq {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (v : V n) :
    walk n p v = (((((p : ℝ) + 1) * Real.sqrt p ^ n)⁻¹ : ℝ) : ℂ) • heckeOp n p v := by
  have e : ∑ x ∈ S p, step n x v = (24 : ℂ) • heckeOp n p v := by
    rw [heckeOp_apply, smul_smul]; norm_num
  rw [walk_apply, e, smul_smul, card_S_prime' hp hp2]
  congr 1
  have h1 : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  push_cast
  rw [mul_inv, mul_inv, mul_inv]
  ring

theorem walk_symm {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (v w : V n) :
    inner ℂ (walk n p v) w = inner ℂ v (walk n p w) := by
  have hs : inner ℂ (heckeOp n p v) w = inner ℂ v (heckeOp n p w) := isSymmetric_TU n p v w
  rw [walk_eq hp hp2, walk_eq hp hp2, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hs]

/-- **At spin 0 the walk is the identity**: the photon's eigenvalue `p + 1` over `p + 1`. -/
theorem walk_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (v : V 0) : walk 0 p v = v := by
  have h1 : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have h : heckeOp 0 p = ((p : ℂ) + 1) • LinearMap.id := by
    refine (eigenbasis 0).toBasis.ext fun a => ?_
    rw [OrthonormalBasis.coe_toBasis, heckeOp_eigenbasis, eigenval_zero_prime a hp hp2]
    rfl
  rw [walk_eq hp hp2, h, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
  push_cast
  rw [pow_zero, mul_one, inv_mul_cancel₀ h1, one_smul]

theorem norm_walk_le_of_bound {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a : Idx n, eigenval n a 1 = 1 → ‖eigenval n a p‖ ≤ r * (((p : ℝ) + 1) * Real.sqrt p ^ n)) (v : V n) :
    ‖walk n p v‖ ≤ r * ‖v‖ := by
  have hs : 0 < Real.sqrt (p : ℝ) ^ n := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)) n
  rw [norm_walk_apply hp hp2, div_le_iff₀ (by positivity)]
  refine (norm_heckeOp_le_of_bound (by positivity) h v).trans (le_of_eq (by ring))

/-! ## The sum of the spins -/

/-- The forms of spins `1/2, …, N/2`. -/
abbrev Excited (N : ℕ) : Type := PiLp 2 fun n : Fin N => V (n + 1)

/-- **The spins `0, 1/2, …, N/2`**, one real line for spin 0. -/
abbrev SpinSpace (N : ℕ) : Type := WithLp 2 (ℝ × Excited N)

/-- The walk on every spin, as a real linear map. -/
def spinStepLin (N p : ℕ) : SpinSpace N →ₗ[ℝ] SpinSpace N where
  toFun f := WithLp.toLp 2 (f.fst, WithLp.toLp 2 fun n : Fin N => walk (n + 1) p (f.snd n))
  map_add' f g := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    refine WithLp.ofLp_injective 2 (funext fun n => ?_)
    exact map_add (walk (n + 1) p) (f.snd n) (g.snd n)
  map_smul' c f := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    refine WithLp.ofLp_injective 2 (funext fun n => ?_)
    exact (walk (n + 1) p).map_smul_of_tower c (f.snd n)

/-- **The Hurwitz walk on the spins up to `N/2`.** -/
def spinStep (N p : ℕ) : SpinSpace N →L[ℝ] SpinSpace N := LinearMap.toContinuousLinearMap (spinStepLin N p)

/-- **The vacuum**: spin 0. -/
def spinVacuum (N : ℕ) : SpinSpace N := WithLp.toLp 2 (1, 0)

theorem spinStep_fst (N p : ℕ) (f : SpinSpace N) : (spinStep N p f).fst = f.fst := rfl

theorem spinStep_snd (N p : ℕ) (f : SpinSpace N) (n : Fin N) :
    (spinStep N p f).snd n = walk (n + 1) p (f.snd n) := rfl

theorem norm_sq_spin (N : ℕ) (f : SpinSpace N) : ‖f‖ ^ 2 = f.fst ^ 2 + ∑ n, ‖f.snd n‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

theorem inner_spin (N : ℕ) (f g : SpinSpace N) :
    inner ℝ f g = f.fst * g.fst + ∑ n, (inner ℂ (f.snd n) (g.snd n)).re := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]
  congr 1
  · simp [mul_comm]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    rfl

theorem inner_vacuum (N : ℕ) (f : SpinSpace N) : inner ℝ (spinVacuum N) f = f.fst := by
  rw [inner_spin]; simp [spinVacuum]

theorem norm_spinVacuum (N : ℕ) : ‖spinVacuum N‖ = 1 := by
  have h : ‖spinVacuum N‖ ^ 2 = 1 := by rw [norm_sq_spin]; simp [spinVacuum]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem spinStep_vacuum (N p : ℕ) : spinStep N p (spinVacuum N) = spinVacuum N := by
  refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
  refine WithLp.ofLp_injective 2 (funext fun n => ?_)
  exact map_zero (walk (n + 1) p)

/-- The step is symmetric. -/
theorem spinStep_symm (N : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (spinStep N p : SpinSpace N →ₗ[ℝ] SpinSpace N).IsSymmetric := fun f g => by
  show inner ℝ (spinStep N p f) g = inner ℝ f (spinStep N p g)
  rw [inner_spin, inner_spin]
  simp only [spinStep_fst, spinStep_snd, walk_symm hp hp2]

/-- Off the vacuum the step shrinks by any common bound of the walks. -/
theorem norm_spinStep_le (N : ℕ) {p : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, 1 ≤ n → n ≤ N → ∀ v : V n, ‖walk n p v‖ ≤ r * ‖v‖) (f : SpinSpace N)
    (hf : inner ℝ (spinVacuum N) f = 0) : ‖spinStep N p f‖ ≤ r * ‖f‖ := by
  rw [inner_vacuum] at hf
  refine le_of_sq_le_sq ?_ (mul_nonneg hr (norm_nonneg f))
  rw [mul_pow, norm_sq_spin, norm_sq_spin, spinStep_fst, hf]
  simp only [spinStep_snd]
  rw [zero_pow two_ne_zero, zero_add, zero_add, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h (n + 1) (Nat.succ_le_succ (Nat.zero_le _)) n.2 _) 2

/-- **The Hurwitz walk is a step with a vacuum**: any common bound of the walks on the spins `1/2, …, N/2` is its ratio. -/
theorem spin_hasRatio (N : ℕ) {p : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, 1 ≤ n → n ≤ N → ∀ v : V n, ‖walk n p v‖ ≤ r * ‖v‖) : HasRatio (spinStep N p) r :=
  ⟨1, spinVacuum N, one_pos, norm_spinVacuum N, by rw [spinStep_vacuum, one_smul],
    fun f hf => by rw [mul_one]; exact norm_spinStep_le N hr h f hf⟩

theorem ramanujan_ratio_nonneg (p : ℕ) : 0 ≤ 2 * Real.sqrt p / ((p : ℝ) + 1) := by positivity

theorem ramanujan_ratio_lt_one {p : ℕ} (hp : p.Prime) : 2 * Real.sqrt p / ((p : ℝ) + 1) < 1 := by
  rw [div_lt_one (by positivity)]; exact two_sqrt_lt hp.one_lt

theorem norm_walk_le_ramanujan {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) (v : V n) :
    ‖walk n p v‖ ≤ 2 * Real.sqrt p / ((p : ℝ) + 1) * ‖v‖ := by
  refine norm_walk_le_of_bound hp hp2 (ramanujan_ratio_nonneg p) (fun a h1 => (h a h1).trans (le_of_eq ?_)) v
  rw [rpow_eq_sqrt_pow, pow_succ]; field_simp

/-- **Under Ramanujan at the spins `1/2, …, N/2` the ratio is `2√p/(p+1) < 1`.** -/
theorem spin_hasRatio_ramanujan (N : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : ∀ n, 1 ≤ n → n ≤ N → RamanujanAtTwo n p) :
    HasRatio (spinStep N p) (2 * Real.sqrt p / ((p : ℝ) + 1)) ∧ 2 * Real.sqrt p / ((p : ℝ) + 1) < 1 :=
  ⟨spin_hasRatio N (ramanujan_ratio_nonneg p) fun n h1 h2 => norm_walk_le_ramanujan hp hp2 (h n h1 h2),
    ramanujan_ratio_lt_one hp⟩

/-- **Correlations of the Hurwitz walk decay at the rate `2√p/(p+1)`** (`RH.TransferCluster.hasRatio_cluster`). -/
theorem spin_cluster_ramanujan (N : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : ∀ n, 1 ≤ n → n ≤ N → RamanujanAtTwo n p) (φ ψ : SpinSpace N) (t : ℕ) :
    |inner ℝ φ ((spinStep N p ^ t) ψ) - φ.fst * ψ.fst| ≤
      (2 * Real.sqrt p / ((p : ℝ) + 1)) ^ t * ‖φ‖ * ‖ψ‖ := by
  have hc := RH.TransferCluster.hasRatio_cluster (spinStep_symm N hp hp2) one_pos (ramanujan_ratio_nonneg p)
    (norm_spinVacuum N) (by rw [spinStep_vacuum, one_smul])
    (fun f hf => by
      rw [mul_one]
      exact norm_spinStep_le N (ramanujan_ratio_nonneg p)
        (fun n h1 h2 => norm_walk_le_ramanujan hp hp2 (h n h1 h2)) f hf) φ ψ t
  rw [real_inner_comm (spinVacuum N) φ, inner_vacuum, inner_vacuum, one_pow, div_one] at hc
  exact hc

/-- **With nothing assumed the ratio is `1`**, Hecke's trivial bound: no gap. -/
theorem spin_hasRatio_trivial (N : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : HasRatio (spinStep N p) 1 :=
  spin_hasRatio N zero_le_one fun n _ _ => norm_walk_le_of_bound hp hp2 zero_le_one fun a _ => by
    rw [one_mul]; exact norm_eigenval_prime_le n a hp hp2

/-- `WalkGap n p` gives a ratio below one on spin `n/2`. -/
theorem exists_walk_ratio {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : WalkGap n p) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ v : V n, ‖walk n p v‖ ≤ r * ‖v‖ := by
  have hB : 0 < ((p : ℝ) + 1) * Real.sqrt p ^ n :=
    mul_pos (by positivity) (pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)) n)
  have hf : ∀ s : Finset (Idx n), ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ a ∈ s, eigenval n a 1 = 1 →
      ‖eigenval n a p‖ ≤ r * (((p : ℝ) + 1) * Real.sqrt p ^ n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, one_pos, by simp⟩
    | insert a s _ ih =>
      obtain ⟨r, h0, h1, hr⟩ := ih
      by_cases ha : eigenval n a 1 = 1
      · refine ⟨max r (‖eigenval n a p‖ / (((p : ℝ) + 1) * Real.sqrt p ^ n)), h0.trans (le_max_left _ _),
          max_lt h1 ((div_lt_one hB).2 (h a ha)), fun b hb hb1 => ?_⟩
        rcases Finset.mem_insert.1 hb with rfl | hb
        · rw [← div_le_iff₀ hB]; exact le_max_right _ _
        · exact (hr b hb hb1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le)
      · refine ⟨r, h0, h1, fun b hb hb1 => ?_⟩
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd hb1 ha
        · exact hr b hb hb1
  obtain ⟨r, h0, h1, hr⟩ := hf univ
  exact ⟨r, h0, h1, norm_walk_le_of_bound hp hp2 h0 fun a ha => hr a (Finset.mem_univ a) ha⟩

/-- **What a gap needs**: `WalkGap n p` at the spins `1/2, …, N/2` gives a ratio below one. -/
theorem spin_hasRatio_of_walkGap (N : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : ∀ n, 1 ≤ n → n ≤ N → WalkGap n p) : ∃ r, 0 ≤ r ∧ r < 1 ∧ HasRatio (spinStep N p) r := by
  have key : ∀ M, M ≤ N → ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ n, 1 ≤ n → n ≤ M → ∀ v : V n, ‖walk n p v‖ ≤ r * ‖v‖ := by
    intro M
    induction M with
    | zero => exact fun _ => ⟨0, le_rfl, one_pos, fun n h1 h2 => by omega⟩
    | succ M ih =>
      intro hM
      obtain ⟨r, h0, h1, hr⟩ := ih (by omega)
      obtain ⟨r', h0', h1', hr'⟩ := exists_walk_ratio hp hp2 (h (M + 1) (by omega) hM)
      refine ⟨max r r', h0.trans (le_max_left _ _), max_lt h1 h1', fun n hn1 hn2 v => ?_⟩
      rcases Nat.lt_or_ge M n with hlt | hge
      · obtain rfl : n = M + 1 := by omega
        exact (hr' v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
      · exact (hr n hn1 hge v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  obtain ⟨r, h0, h1, hr⟩ := key N le_rfl
  exact ⟨r, h0, h1, spin_hasRatio N h0 hr⟩

/-! ## `p = 3` -/

/-- **Ramanujan at `p = 3` holds at every `1 ≤ n ≤ 11`**, with no hypothesis. -/
theorem ramanujan_three_le_eleven : ∀ n, 1 ≤ n → n ≤ 11 → RamanujanAtTwo n 3 := by
  intro n h1 h2
  by_cases h6 : n = 6
  · rw [h6]; exact ramanujanAtTwo_six_three
  by_cases h8 : n = 8
  · rw [h8]; exact ramanujanAtTwo_eight_three
  refine ramanujanAtTwo_of_invDim_eq_zero ((invDim_eq_zero_iff n).mpr ?_) 3
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, hk⟩ := he
    omega
  · exact Or.inl ho

/-- **The Hurwitz walk of norm `3` on the spins up to `11/2` has the ratio `2√3/4 = √3/2`**, with no hypothesis. -/
theorem spin_hasRatio_three :
    HasRatio (spinStep 11 3) (2 * Real.sqrt (3 : ℕ) / (((3 : ℕ) : ℝ) + 1)) ∧
      2 * Real.sqrt (3 : ℕ) / (((3 : ℕ) : ℝ) + 1) < 1 :=
  spin_hasRatio_ramanujan 11 Nat.prime_three (by norm_num) ramanujan_three_le_eleven

theorem spin_cluster_three (φ ψ : SpinSpace 11) (t : ℕ) :
    |inner ℝ φ ((spinStep 11 3 ^ t) ψ) - φ.fst * ψ.fst| ≤
      (2 * Real.sqrt (3 : ℕ) / (((3 : ℕ) : ℝ) + 1)) ^ t * ‖φ‖ * ‖ψ‖ :=
  spin_cluster_ramanujan 11 Nat.prime_three (by norm_num) ramanujan_three_le_eleven φ ψ t

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.walk_zero
#print axioms RH.HurwitzGauge.spin_hasRatio_ramanujan
#print axioms RH.HurwitzGauge.spin_cluster_ramanujan
#print axioms RH.HurwitzGauge.spin_hasRatio_trivial
#print axioms RH.HurwitzGauge.spin_hasRatio_of_walkGap
#print axioms RH.HurwitzGauge.spin_hasRatio_three
#print axioms RH.HurwitzGauge.spin_cluster_three
